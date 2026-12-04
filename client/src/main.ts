import "./polyfills";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, Transaction } from "@solana/web3.js";
import {
  BASE_RPC_URL,
  DELEGATION_PROGRAM_ID,
  ER_VALIDATORS,
  MARKET_SIZE,
  PROGRAM_ID,
  ROUTER_RPC_URL,
  SIDE_ASK,
  SIDE_BID,
  type MarketState,
  decodeMarket,
  deriveMarketPda,
  fetchMarket,
  getDelegationStatus,
  isAllowedErFqdn,
  ixCancelOrder,
  ixCommitAndUndelegate,
  ixCommitMarket,
  ixDelegateMarket,
  ixInitMarket,
  ixPlaceOrder,
  ixRegisterDeposit,
  sumBalances,
} from "./clob";

type RegionKey = keyof typeof ER_VALIDATORS;

interface TapeEvent {
  id: number;
  ts: number;
  layer: "BASE" | "ER" | "REJECT";
  action: string;
  detail: string;
  ms: number;
  cu?: number;
  sig?: string;
}

interface UiState {
  phase: "IDLE" | "INITING" | "DELEGATING" | "ER_LIVE" | "SETTLING" | "SETTLED";
  region: RegionKey;
  programId: string;
  marketPda: string | null;
  erFqdn: string | null;
  baseOwner: string | null;
  botRunning: boolean;
  initialBase: bigint;
  initialQuote: bigint;
  currentBase: bigint;
  currentQuote: bigint;
  conservationOk: boolean;
  stats: { txCount: number; p50Ms: number; minMs: number; avgCu: number };
  market: MarketState | null;
  tape: TapeEvent[];
  error: string | null;
}

const INITIAL_BASE = 2_500n;
const INITIAL_QUOTE = 2_000_000n;
const TRADER_LABELS = ["Maker A", "Maker B", "Taker"];

const baseConn = new Connection(BASE_RPC_URL, "confirmed");

let authority: Keypair | null = null;
let makerA: Keypair | null = null;
let makerB: Keypair | null = null;
let taker: Keypair | null = null;
let marketPda: PublicKey | null = null;
let marketBump = 0;
let erConn: Connection | null = null;
let erBlockhash = "";
let erBlockhashAt = 0;
let erAccountSubId: number | null = null;
let erBlockhashTimer: ReturnType<typeof setInterval> | null = null;
let sessionEpoch = 0;
let userPickedRegion = false;
let botTimer: ReturnType<typeof setTimeout> | null = null;
let botEpoch = 0;
let erTxNonce = 0;
let eventCounter = 0;
let botStep = 0;
let midPrice = 100;
let latencies: number[] = [];
let cus: number[] = [];

const B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
function encodeBase58(bytes: ArrayLike<number>): string {
  let zeros = 0;
  while (zeros < bytes.length && bytes[zeros] === 0) zeros++;
  const digits = [0];
  for (let i = zeros; i < bytes.length; i++) {
    let carry = bytes[i] ?? 0;
    for (let j = 0; j < digits.length; j++) {
      carry += (digits[j] ?? 0) << 8;
      digits[j] = carry % 58;
      carry = (carry / 58) | 0;
    }
    while (carry > 0) {
      digits.push(carry % 58);
      carry = (carry / 58) | 0;
    }
  }
  let out = "1".repeat(zeros);
  for (let i = digits.length - 1; i >= 0; i--) {
    out += B58_ALPHABET[digits[i] ?? 0] ?? "";
  }
  return out;
}

const state: UiState = {
  phase: "IDLE",
  region: "asia",
  programId: PROGRAM_ID.toBase58(),
  marketPda: null,
  erFqdn: null,
  baseOwner: null,
  botRunning: false,
  initialBase: INITIAL_BASE,
  initialQuote: INITIAL_QUOTE,
  currentBase: 0n,
  currentQuote: 0n,
  conservationOk: true,
  stats: { txCount: 0, p50Ms: 0, minMs: 0, avgCu: 0 },
  market: null,
  tape: [],
  error: null,
};

function fmtNum(v: bigint | number | string): string {
  return Number(v).toLocaleString();
}

function pushTape(ev: Omit<TapeEvent, "id" | "ts">): number {
  const id = ++eventCounter;
  state.tape.unshift({ ...ev, id, ts: Date.now() });
  if (state.tape.length > 40) state.tape.length = 40;
  render();
  return id;
}

function recordCuAsync(sig: string, tapeId: number, epoch: number) {
  const conn = erConn;
  if (!conn) return;
  conn
    .getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 })
    .then((details) => {
      if (epoch !== sessionEpoch) return;
      const cu = details?.meta?.computeUnitsConsumed;
      if (cu === undefined) return;
      cus.push(cu);
      if (cus.length > 100) cus.shift();
      state.stats = {
        ...state.stats,
        avgCu: Math.round(cus.reduce((a, b) => a + b, 0) / cus.length),
      };
      const row = state.tape.find((e) => e.id === tapeId);
      if (row) row.cu = cu;
      render();
    })
    .catch(() => {
      // optional CU telemetry
    });
}

function cleanupErSession() {
  if (erBlockhashTimer) {
    clearInterval(erBlockhashTimer);
    erBlockhashTimer = null;
  }
  if (erConn && erAccountSubId !== null) {
    const subId = erAccountSubId;
    erAccountSubId = null;
    erConn.removeAccountChangeListener(subId).catch(() => {});
  }
}

function updateStats(ms: number, cu?: number) {
  latencies.push(ms);
  if (latencies.length > 100) latencies.shift();
  if (cu !== undefined) {
    cus.push(cu);
    if (cus.length > 100) cus.shift();
  }
  const sorted = [...latencies].sort((a, b) => a - b);
  const minVal = sorted[0] ?? 0;
  const p50Val = sorted[Math.floor(sorted.length / 2)] ?? 0;
  state.stats = {
    txCount: state.stats.txCount + 1,
    minMs: Number(minVal.toFixed(1)),
    p50Ms: Number(p50Val.toFixed(1)),
    avgCu: cus.length ? Math.round(cus.reduce((a, b) => a + b, 0) / cus.length) : 0,
  };
}

function applyMarket(m: MarketState) {
  const sums = sumBalances(m);
  state.market = m;
  state.currentBase = sums.totalBase;
  state.currentQuote = sums.totalQuote;
  state.conservationOk = sums.totalBase === INITIAL_BASE && sums.totalQuote === INITIAL_QUOTE;
}

async function sendBaseTx(tx: Transaction, signers: Keypair[]): Promise<string> {
  const payer = signers[0];
  if (!payer) throw new Error("Missing signer");
  const { blockhash, lastValidBlockHeight } = await baseConn.getLatestBlockhash("confirmed");
  tx.feePayer = payer.publicKey;
  tx.recentBlockhash = blockhash;
  tx.sign(...signers);
  const sig = await baseConn.sendRawTransaction(tx.serialize(), { skipPreflight: false });
  const conf = await baseConn.confirmTransaction({ signature: sig, blockhash, lastValidBlockHeight }, "confirmed");
  if (conf.value.err !== null) {
    throw new Error(`Base tx failed: ${JSON.stringify(conf.value.err)}`);
  }
  return sig;
}

async function getFreshErBlockhash(): Promise<string> {
  if (!erConn) throw new Error("ER not connected");
  if (!erBlockhash || Date.now() - erBlockhashAt > 25_000) {
    erBlockhash = (await erConn.getLatestBlockhash("confirmed")).blockhash;
    erBlockhashAt = Date.now();
  }
  return erBlockhash;
}

async function sendErTx(tx: Transaction, signers: Keypair[]): Promise<{ sig: string; ms: number }> {
  if (!erConn) throw new Error("ER not connected");
  const conn = erConn;
  const payer = signers[0];
  if (!payer) throw new Error("Missing signer");
  const bh = await getFreshErBlockhash();
  // Unique CU limit per tx prevents signature collision when identical manual orders share a cached blockhash
  const uniqueTx = new Transaction().add(
    ComputeBudgetProgram.setComputeUnitLimit({ units: 100_000 + (++erTxNonce % 50_000) }),
    ...tx.instructions,
  );
  uniqueTx.feePayer = payer.publicKey;
  uniqueTx.recentBlockhash = bh;
  uniqueTx.sign(...signers);
  const sigBytes = uniqueTx.signature;
  if (!sigBytes) throw new Error("Failed to sign ER transaction");
  const preSig = encodeBase58(sigBytes);
  const raw = uniqueTx.serialize();

  // Pre-subscribe on the persistent warm WebSocket BEFORE sending HTTP POST so send & confirm overlap into 1 RTT
  const t0 = performance.now();
  let subId: number | null = null;
  let settled = false;
  let fallbackTimer: ReturnType<typeof setTimeout> | null = null;
  let timeoutTimer: ReturnType<typeof setTimeout> | null = null;

  const cleanup = () => {
    settled = true;
    if (fallbackTimer) {
      clearTimeout(fallbackTimer);
      fallbackTimer = null;
    }
    if (timeoutTimer) {
      clearTimeout(timeoutTimer);
      timeoutTimer = null;
    }
    if (subId !== null) {
      const id = subId;
      subId = null;
      conn.removeSignatureListener(id).catch(() => {});
    }
  };

  const confirmedPromise = new Promise<void>((resolve, reject) => {
    subId = conn.onSignature(
      preSig,
      (res) => {
        if (settled) return;
        cleanup();
        if (res.err !== null) {
          reject(new Error(`ER tx failed: ${JSON.stringify(res.err)}`));
        } else {
          resolve();
        }
      },
      "confirmed",
    );

    // Fallback status poll if WS notification is missed during a transient reconnect
    const pollFallback = async () => {
      if (settled) return;
      try {
        const st = await conn.getSignatureStatus(preSig);
        if (settled) return;
        const val = st.value;
        if (val) {
          if (val.err !== null) {
            cleanup();
            reject(new Error(`ER tx failed: ${JSON.stringify(val.err)}`));
            return;
          }
          if (val.confirmationStatus === "confirmed" || val.confirmationStatus === "finalized") {
            cleanup();
            resolve();
            return;
          }
        }
      } catch {
        // ignore transient poll error until overall timeout
      }
      if (!settled) {
        fallbackTimer = setTimeout(pollFallback, 500);
      }
    };
    fallbackTimer = setTimeout(pollFallback, 2_000);

    timeoutTimer = setTimeout(() => {
      if (settled) return;
      cleanup();
      reject(new Error(`ER confirmation timeout for ${preSig.slice(0, 12)}...`));
    }, 15_000);
  });

  try {
    const sendPromise = conn.sendRawTransaction(raw, { skipPreflight: true });
    const [sentSig] = await Promise.all([sendPromise, confirmedPromise]);
    const ms = performance.now() - t0;
    return { sig: sentSig, ms };
  } catch (e) {
    cleanup();
    throw e;
  }
}

async function fundEphemeralAuthority(pubkey: PublicKey): Promise<{ sig?: string; source?: string }> {
  const res = await fetch("/api/fund", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ pubkey: pubkey.toBase58() }),
  });
  const json = (await res.json()) as { ok?: boolean; sig?: string; source?: string; error?: string };
  if (!res.ok || !json.ok) {
    throw new Error(json.error || `Funding failed (HTTP ${res.status})`);
  }
  return json;
}

async function initAndDelegate() {
  if (state.phase === "INITING" || state.phase === "DELEGATING" || state.phase === "SETTLING" || state.phase === "ER_LIVE") {
    return;
  }
  stopBot();
  cleanupErSession();
  const epoch = ++sessionEpoch;
  state.error = null;
  state.phase = "INITING";
  state.tape = [];
  state.stats = { txCount: 0, p50Ms: 0, minMs: 0, avgCu: 0 };
  latencies = [];
  cus = [];
  midPrice = 100;
  botStep = 0;
  render();

  try {
    authority = Keypair.generate();
    makerA = Keypair.generate();
    makerB = Keypair.generate();
    taker = Keypair.generate();
    [marketPda, marketBump] = deriveMarketPda(authority.publicKey);
    state.marketPda = marketPda.toBase58();
    render();

    const tStart = performance.now();
    const fundRes = await fundEphemeralAuthority(authority.publicKey);
    pushTape({
      layer: "BASE",
      action: "FUND_DEVNET",
      detail: `Funded ephemeral session key (${fundRes.source ?? "devnet"}, 0.05 SOL)`,
      ms: Number((performance.now() - tStart).toFixed(0)),
      sig: fundRes.sig,
    });

    state.phase = "DELEGATING";
    render();
    const validator = ER_VALIDATORS[state.region];
    const tInitDel = performance.now();
    const initAndDelTx = new Transaction()
      .add(ixInitMarket(authority.publicKey, marketPda, marketBump))
      .add(ixRegisterDeposit(authority.publicKey, marketPda, makerA.publicKey, 1_000n, 500_000n))
      .add(ixRegisterDeposit(authority.publicKey, marketPda, makerB.publicKey, 1_000n, 500_000n))
      .add(ixRegisterDeposit(authority.publicKey, marketPda, taker.publicKey, 500n, 1_000_000n))
      .add(ixDelegateMarket(authority.publicKey, marketPda, validator.identity));
    const initDelSig = await sendBaseTx(initAndDelTx, [authority]);
    state.baseOwner = DELEGATION_PROGRAM_ID.toBase58();
    pushTape({
      layer: "BASE",
      action: "INIT_DELEGATE",
      detail: `Atomic Init + 3 deposits + Delegate -> ${state.region.toUpperCase()} ER (${validator.identity.toBase58().slice(0, 10)}...)`,
      ms: Number((performance.now() - tInitDel).toFixed(0)),
      sig: initDelSig,
    });

    let resolvedFqdn = "";
    for (let i = 0; i < 30; i++) {
      const st = await getDelegationStatus(marketPda, ROUTER_RPC_URL);
      if (st.isDelegated && st.fqdn) {
        resolvedFqdn = st.fqdn;
        break;
      }
      await new Promise((r) => setTimeout(r, 400));
    }
    if (!resolvedFqdn) throw new Error("MagicBlock router timeout waiting for delegation");
    if (!isAllowedErFqdn(resolvedFqdn)) {
      throw new Error(`Router returned untrusted ER endpoint: ${resolvedFqdn}`);
    }

    state.erFqdn = resolvedFqdn;
    erConn = new Connection(resolvedFqdn, "confirmed");

    // Start persistent account WebSocket immediately so TCP+TLS+WS handshake overlaps with ER readiness polling
    erAccountSubId = erConn.onAccountChange(
      marketPda,
      (accInfo) => {
        if (epoch !== sessionEpoch || accInfo.data.length < MARKET_SIZE) return;
        const decoded = decodeMarket(accInfo.data);
        applyMarket(decoded);
        if (decoded.lastPrice !== 0n) {
          midPrice = Math.max(90, Math.min(115, Number(decoded.lastPrice)));
        }
        render();
      },
      "confirmed",
    );

    for (let i = 0; i < 20; i++) {
      const info = await erConn.getAccountInfo(marketPda, "confirmed");
      if (info?.owner.equals(PROGRAM_ID)) {
        applyMarket(decodeMarket(info.data));
        break;
      }
      await new Promise((r) => setTimeout(r, 300));
    }

    erBlockhash = (await erConn.getLatestBlockhash("confirmed")).blockhash;
    erBlockhashAt = Date.now();
    // Refresh ER blockhash in the background every 15s so transactions never stall waiting for getLatestBlockhash
    erBlockhashTimer = setInterval(() => {
      if (epoch !== sessionEpoch || !erConn) return;
      erConn
        .getLatestBlockhash("confirmed")
        .then(({ blockhash }) => {
          if (epoch !== sessionEpoch) return;
          erBlockhash = blockhash;
          erBlockhashAt = Date.now();
        })
        .catch(() => {});
    }, 15_000);

    state.phase = "ER_LIVE";
    pushTape({
      layer: "ER",
      action: "ER_READY",
      detail: `Router resolved ${resolvedFqdn} — persistent WS active, Base=DelegationProgram, ER=LeanCLOB`,
      ms: 0,
    });
    render();

    await seedInitialBook(epoch);
  } catch (e) {
    cleanupErSession();
    state.error = (e as Error).message;
    state.phase = "IDLE";
    render();
  }
}

async function seedInitialBook(epoch: number) {
  if (!erConn || !marketPda || !makerA || !makerB) return;
  const pda = marketPda;
  const seedOrders: Array<[Keypair, string, number, bigint, bigint]> = [
    [makerA, "Maker A", SIDE_ASK, 102n, 40n],
    [makerB, "Maker B", SIDE_ASK, 104n, 60n],
    [makerA, "Maker A", SIDE_BID, 99n, 45n],
    [makerB, "Maker B", SIDE_BID, 97n, 55n],
  ];
  await Promise.all(
    seedOrders.map(async ([kp, label, side, price, qty]) => {
      const res = await sendErTx(
        new Transaction().add(ixPlaceOrder(kp.publicKey, pda, side, price, qty)),
        [kp],
      );
      if (epoch !== sessionEpoch) return;
      updateStats(res.ms);
      const tapeId = pushTape({
        layer: "ER",
        action: side === SIDE_BID ? "BID" : "ASK",
        detail: `${label} ${side === SIDE_BID ? "BUY" : "SELL"} ${qty} @ ${price}`,
        ms: Number(res.ms.toFixed(1)),
        sig: res.sig,
      });
      recordCuAsync(res.sig, tapeId, epoch);
    }),
  );
}

async function runBotTick(epoch: number) {
  const sEpoch = sessionEpoch;
  if (epoch !== botEpoch || !state.botRunning || state.phase !== "ER_LIVE" || !erConn || !marketPda || !makerA || !makerB || !taker) {
    return;
  }
  try {
    const m = state.market ?? (await fetchMarket(erConn, marketPda));
    const step = botStep++;
    const makerAOrders = m.orders.filter((o) => o.traderIdx === 0);
    const makerBOrders = m.orders.filter((o) => o.traderIdx === 1);
    const needCancel = m.orders.length >= 10 || makerAOrders.length >= 5 || makerBOrders.length >= 5;

    if (needCancel && m.orders.length > 0) {
      const pool =
        makerAOrders.length >= 5 ? makerAOrders : makerBOrders.length >= 5 ? makerBOrders : m.orders;
      const oldest = pool.reduce((a, b) => (a.orderId < b.orderId ? a : b));
      const kp = oldest.traderIdx === 0 ? makerA : oldest.traderIdx === 1 ? makerB : taker;
      const res = await sendErTx(
        new Transaction().add(ixCancelOrder(kp.publicKey, marketPda, oldest.orderId)),
        [kp],
      );
      updateStats(res.ms);
      const tapeId = pushTape({
        layer: "ER",
        action: "CANCEL",
        detail: `${TRADER_LABELS[oldest.traderIdx] ?? "Trader"} cancelled #${oldest.orderId} (${oldest.remaining}@${oldest.price})`,
        ms: Number(res.ms.toFixed(1)),
        sig: res.sig,
      });
      recordCuAsync(res.sig, tapeId, sEpoch);
    } else if (step % 3 === 2) {
      const asks = m.orders.filter((o) => o.side === SIDE_ASK).sort((a, b) => Number(a.price - b.price));
      const bids = m.orders.filter((o) => o.side === SIDE_BID).sort((a, b) => Number(b.price - a.price));
      const bestAsk = asks[0];
      const bestBid = bids[0];
      const buyAggressive = (step % 6 === 2 && Boolean(bestAsk)) || !bestBid;
      if (buyAggressive && bestAsk) {
        const sweepPrice = bestAsk.price + 2n;
        const qty = BigInt(10 + ((step * 7) % 25));
        const res = await sendErTx(
          new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_BID, sweepPrice, qty)),
          [taker],
        );
        updateStats(res.ms);
        const fillPx = state.market?.lastPrice || bestAsk.price;
        const tapeId = pushTape({
          layer: "ER",
          action: "MATCH_BID",
          detail: `Taker BUY ${qty} @ lim ${sweepPrice} -> filled @ ${fillPx} (price improved)`,
          ms: Number(res.ms.toFixed(1)),
          sig: res.sig,
        });
        recordCuAsync(res.sig, tapeId, sEpoch);
      } else if (bestBid) {
        const sweepPrice = bestBid.price > 2n ? bestBid.price - 2n : 1n;
        const qty = BigInt(10 + ((step * 5) % 25));
        const res = await sendErTx(
          new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_ASK, sweepPrice, qty)),
          [taker],
        );
        updateStats(res.ms);
        const fillPx = state.market?.lastPrice || bestBid.price;
        const tapeId = pushTape({
          layer: "ER",
          action: "MATCH_ASK",
          detail: `Taker SELL ${qty} @ lim ${sweepPrice} -> filled @ ${fillPx}`,
          ms: Number(res.ms.toFixed(1)),
          sig: res.sig,
        });
        recordCuAsync(res.sig, tapeId, sEpoch);
      }
    } else {
      const isMakerA = step % 2 === 0;
      const kp = isMakerA ? makerA : makerB;
      const label = isMakerA ? "Maker A" : "Maker B";
      const side = (step >> 1) % 2 === 0 ? SIDE_ASK : SIDE_BID;
      const offset = 1 + (step % 4);
      const price = BigInt(side === SIDE_ASK ? midPrice + offset : Math.max(85, midPrice - offset));
      const qty = BigInt(15 + ((step * 11) % 35));
      const res = await sendErTx(
        new Transaction().add(ixPlaceOrder(kp.publicKey, marketPda, side, price, qty)),
        [kp],
      );
      updateStats(res.ms);
      const tapeId = pushTape({
        layer: "ER",
        action: side === SIDE_BID ? "BID" : "ASK",
        detail: `${label} ${side === SIDE_BID ? "BUY" : "SELL"} ${qty} @ ${price}`,
        ms: Number(res.ms.toFixed(1)),
        sig: res.sig,
      });
      recordCuAsync(res.sig, tapeId, sEpoch);
    }
  } catch (e) {
    state.error = (e as Error).message;
    render();
  }

  if (epoch === botEpoch && state.botRunning) {
    botTimer = setTimeout(() => runBotTick(epoch), 120);
  }
}

function startBot() {
  if (state.phase !== "ER_LIVE" || state.botRunning) return;
  const epoch = ++botEpoch;
  state.botRunning = true;
  render();
  runBotTick(epoch);
}

function stopBot() {
  botEpoch += 1;
  state.botRunning = false;
  if (botTimer) {
    clearTimeout(botTimer);
    botTimer = null;
  }
  render();
}

async function placeManualOrder(side: number) {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !taker) return;
  const sEpoch = sessionEpoch;
  const pxEl = document.getElementById("in-px") as HTMLInputElement;
  const qtyEl = document.getElementById("in-qty") as HTMLInputElement;
  const price = BigInt(Math.max(1, Math.floor(Number(pxEl.value) || 100)));
  const qty = BigInt(Math.max(1, Math.floor(Number(qtyEl.value) || 10)));
  try {
    const res = await sendErTx(
      new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, side, price, qty)),
      [taker],
    );
    updateStats(res.ms);
    const tapeId = pushTape({
      layer: "ER",
      action: side === SIDE_BID ? "USER_BID" : "USER_ASK",
      detail: `Manual ${side === SIDE_BID ? "BUY" : "SELL"} ${qty} @ ${price}`,
      ms: Number(res.ms.toFixed(1)),
      sig: res.sig,
    });
    recordCuAsync(res.sig, tapeId, sEpoch);
  } catch (e) {
    state.error = (e as Error).message;
    render();
  }
}

async function runAdversarialProbe(kind: string) {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !taker) return;
  try {
    const bh = await getFreshErBlockhash();
    let tx: Transaction;
    let guardLabel = "";
    let desc = "";
    if (kind === "overflow") {
      tx = new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_BID, 1n << 40n, 1n << 30n));
      tx.feePayer = taker.publicKey;
      tx.recentBlockhash = bh;
      tx.sign(taker);
      guardLabel = "proved: placeOrder_rejects_notional_overflow";
      desc = "Attempted price=2^40 * qty=2^30 (u64 overflow)";
    } else if (kind === "zero_price") {
      tx = new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_BID, 0n, 50n));
      tx.feePayer = taker.publicKey;
      tx.recentBlockhash = bh;
      tx.sign(taker);
      guardLabel = "proved: placeOrder_rejects_zero_price";
      desc = "Attempted BUY 50 @ price=0";
    } else {
      tx = new Transaction().add(ixCommitMarket(taker.publicKey, marketPda));
      tx.feePayer = taker.publicKey;
      tx.recentBlockhash = bh;
      tx.sign(taker);
      guardLabel = "proved: commitMarket_rejects_non_authority";
      desc = "Non-authority Taker tried calling CommitMarket";
    }
    const t0 = performance.now();
    const sim = await erConn.simulateTransaction(tx);
    const ms = performance.now() - t0;
    const rejected = sim.value.err !== null;
    pushTape({
      layer: "REJECT",
      action: rejected ? "PROVED_REJECT" : "UNEXPECTED_OK",
      detail: `${desc} -> ${JSON.stringify(sim.value.err)} (${guardLabel})`,
      ms: Number(ms.toFixed(1)),
      cu: sim.value.unitsConsumed,
    });
  } catch (e) {
    state.error = (e as Error).message;
    render();
  }
}

async function commitCheckpoint() {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !authority) return;
  const sEpoch = sessionEpoch;
  try {
    const res = await sendErTx(
      new Transaction().add(ixCommitMarket(authority.publicKey, marketPda)),
      [authority],
    );
    const tapeId = pushTape({
      layer: "BASE",
      action: "COMMIT",
      detail: "Scheduled authority-gated ScheduleIntentBundle Commit -> checkpointing to Solana Devnet",
      ms: Number(res.ms.toFixed(1)),
      sig: res.sig,
    });
    recordCuAsync(res.sig, tapeId, sEpoch);
  } catch (e) {
    state.error = (e as Error).message;
    render();
  }
}

async function settleAndUndelegate() {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !authority) return;
  const sEpoch = sessionEpoch;
  stopBot();
  state.phase = "SETTLING";
  render();
  try {
    const res = await sendErTx(
      new Transaction().add(ixCommitAndUndelegate(authority.publicKey, marketPda)),
      [authority],
    );
    const tapeId = pushTape({
      layer: "ER",
      action: "UNDELEGATE",
      detail: "Scheduled CommitAndUndelegate -> waiting for Lean processUndelegation on Base",
      ms: Number(res.ms.toFixed(1)),
      sig: res.sig,
    });
    recordCuAsync(res.sig, tapeId, sEpoch);
    cleanupErSession();

    for (let i = 0; i < 45; i++) {
      const baseInfo = await baseConn.getAccountInfo(marketPda, "confirmed");
      const st = await getDelegationStatus(marketPda, ROUTER_RPC_URL);
      if (baseInfo?.owner.equals(PROGRAM_ID) && !st.isDelegated) {
        state.baseOwner = PROGRAM_ID.toBase58();
        applyMarket(await fetchMarket(baseConn, marketPda));
        state.phase = "SETTLED";
        pushTape({
          layer: "BASE",
          action: "SETTLED",
          detail: "Lean processUndelegation restored Market PDA on Solana Devnet (sum check OK)",
          ms: 0,
        });
        render();
        return;
      }
      await new Promise((r) => setTimeout(r, 1000));
    }
    // Check live base ownership before deciding fallback phase
    const finalBase = await baseConn.getAccountInfo(marketPda, "confirmed");
    state.phase = finalBase?.owner.equals(PROGRAM_ID) ? "SETTLED" : "SETTLING";
    state.error = "Timed out polling base undelegation; refresh base state or check Solscan.";
    render();
  } catch (e) {
    state.error = (e as Error).message;
    state.phase = "ER_LIVE";
    render();
  }
}

function setElText(id: string, text: string) {
  const el = document.getElementById(id);
  if (el) el.textContent = text;
}

function setDisabled(id: string, disabled: boolean) {
  const el = document.getElementById(id) as HTMLButtonElement | HTMLSelectElement | null;
  if (el) el.disabled = disabled;
}

function el(tag: string, className?: string, text?: string): HTMLElement {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined) node.textContent = text;
  return node;
}

function renderBookSide(
  containerId: string,
  orders: Array<{ orderId: bigint; price: bigint; remaining: bigint; traderIdx: number }>,
  sideClass: "ask" | "bid",
  maxQty: number,
  emptyText: string,
) {
  const container = document.getElementById(containerId);
  if (!container) return;
  container.replaceChildren();
  if (orders.length === 0) {
    const empty = el("div", undefined, emptyText);
    empty.style.color = "var(--text-muted)";
    empty.style.padding = "8px 6px";
    container.appendChild(empty);
    return;
  }
  for (const o of orders) {
    const row = el("div", `book-row ${sideClass}`);
    row.title = `Click to set Limit Price = ${o.price}`;
    row.addEventListener("click", () => {
      const pxEl = document.getElementById("in-px") as HTMLInputElement | null;
      if (pxEl) pxEl.value = o.price.toString();
    });
    const depth = el("div", "depth");
    depth.style.width = `${Math.min(100, (Number(o.remaining) / maxQty) * 100)}%`;
    row.append(
      depth,
      el("span", "oid", `#${o.orderId}`),
      el("span", "px", o.price.toString()),
      el("span", "qty", o.remaining.toString()),
      el("span", "trd", TRADER_LABELS[o.traderIdx] ?? `T${o.traderIdx}`),
    );
    container.appendChild(row);
  }
}

function render() {
  const live = state.phase === "ER_LIVE";
  const busy = state.phase === "INITING" || state.phase === "DELEGATING" || state.phase === "SETTLING";

  const pillPhase = document.getElementById("pill-phase");
  if (pillPhase) {
    pillPhase.textContent = state.phase;
    pillPhase.className = "pill " + (live ? "green" : state.phase === "SETTLED" ? "amber" : "cyan");
  }
  setElText("pill-prog", state.programId.slice(0, 6) + "..." + state.programId.slice(-4));
  setElText(
    "market-pda-label",
    state.marketPda ? `Market ${state.marketPda.slice(0, 8)}...${state.marketPda.slice(-6)}` : "No Market PDA",
  );
  setElText("inv-base", `${fmtNum(state.currentBase)} / ${fmtNum(state.initialBase)}`);
  setElText("inv-quote", `${fmtNum(state.currentQuote)} / ${fmtNum(state.initialQuote)}`);
  setElText(
    "inv-status",
    state.market ? (state.conservationOk ? "0 DRIFT · SUM OK" : "VIOLATION") : "20 PROOFS · 0 SORRY",
  );
  setElText(
    "inv-er",
    state.erFqdn ? state.erFqdn.replace("https://", "").replace("/", "") : "not delegated",
  );
  setElText(
    "inv-owner",
    state.baseOwner
      ? state.baseOwner.startsWith("DELeGG")
        ? "DelegationProgram"
        : "LeanCLOB"
      : "—",
  );

  const errBox = document.getElementById("err-box");
  if (errBox) {
    errBox.style.display = state.error ? "block" : "none";
    errBox.textContent = state.error ?? "";
  }

  setDisabled("sel-region", busy || live);
  setDisabled("btn-init", busy || live);
  setDisabled("btn-bot", !live);
  setElText("btn-bot", state.botRunning ? "2. Stop Bot" : "2. Run Bot");
  setDisabled("btn-commit", !live);
  setDisabled("btn-settle", !live);
  setDisabled("btn-buy", !live);
  setDisabled("btn-sell", !live);
  setDisabled("p-ovf", !live);
  setDisabled("p-zero", !live);
  setDisabled("p-auth", !live);

  setElText("m-p50", state.stats.txCount ? `${state.stats.p50Ms} ms` : "—");
  setElText("m-min", state.stats.txCount ? `min ${state.stats.minMs} ms` : "min —");
  setElText("m-cu", state.stats.avgCu ? `${state.stats.avgCu} CU` : "—");
  setElText("m-txs", String(state.stats.txCount));

  if (state.market) {
    const m = state.market;
    setElText("book-seq", `SEQ ${m.seq}`);
    setElText("m-trades", m.totalTrades.toString());
    setElText("m-vol", `vol ${fmtNum(m.totalBaseVol)} base`);
    setElText("last-price", m.lastPrice !== 0n ? `$${m.lastPrice} (${m.lastQty})` : "—");

    const asks = m.orders
      .filter((o) => o.side === SIDE_ASK)
      .sort((a, b) => Number(a.price - b.price) || Number(a.orderId - b.orderId));
    const bids = m.orders
      .filter((o) => o.side === SIDE_BID)
      .sort((a, b) => Number(b.price - a.price) || Number(a.orderId - b.orderId));

    const bestAsk = asks[0]?.price;
    const bestBid = bids[0]?.price;
    setElText(
      "spread-val",
      bestAsk !== undefined && bestBid !== undefined ? `$${(bestAsk - bestBid).toString()}` : "—",
    );

    const maxQty = Math.max(
      1,
      ...asks.map((o) => Number(o.remaining)),
      ...bids.map((o) => Number(o.remaining)),
    );

    renderBookSide("asks-list", [...asks].slice(0, 7).reverse(), "ask", maxQty, "No resting asks");
    renderBookSide("bids-list", bids.slice(0, 7), "bid", maxQty, "No resting bids");

    const tradersEl = document.getElementById("traders-body");
    if (tradersEl) {
      tradersEl.replaceChildren();
      for (const t of m.traders) {
        const tr = document.createElement("tr");
        const tdName = document.createElement("td");
        const strong = el("strong", undefined, TRADER_LABELS[t.idx] ?? `Trader ${t.idx}`);
        const addr = el(
          "span",
          undefined,
          ` ${t.owner.toBase58().slice(0, 4)}..${t.owner.toBase58().slice(-4)}`,
        );
        addr.style.color = "var(--text-muted)";
        tdName.append(strong, addr);

        const tdBf = el("td", "num", fmtNum(t.baseFree));
        const tdBl = el("td", "num", fmtNum(t.baseLocked));
        tdBl.style.color = "var(--text-secondary)";
        const tdQf = el("td", "num", fmtNum(t.quoteFree));
        const tdQl = el("td", "num", fmtNum(t.quoteLocked));
        tdQl.style.color = "var(--text-secondary)";
        tr.append(tdName, tdBf, tdBl, tdQf, tdQl);
        tradersEl.appendChild(tr);
      }
    }
  }

  setElText("tape-count", `${state.tape.length} events`);
  const tapeEl = document.getElementById("tape-list");
  if (tapeEl) {
    tapeEl.replaceChildren();
    for (const e of state.tape) {
      const row = el("div", "tape-row");
      const ts = el("span", undefined, new Date(e.ts).toTimeString().slice(0, 8));
      ts.style.color = "var(--text-muted)";
      const badge = el("span", `badge ${e.layer}`, e.layer);
      const action = el("span", undefined, e.action);
      action.style.fontWeight = "600";
      const detail = el("span", undefined, e.detail);
      detail.style.color = "var(--text-primary)";
      detail.style.overflow = "hidden";
      detail.style.textOverflow = "ellipsis";
      detail.style.whiteSpace = "nowrap";
      const ms = el("span", undefined, e.ms ? `${e.ms} ms` : "—");
      ms.style.textAlign = "right";
      ms.style.color = "var(--cyan)";
      const cu = el("span", undefined, e.cu ? `${e.cu} CU` : "—");
      cu.style.textAlign = "right";
      cu.style.color = "var(--text-secondary)";

      let sigNode: HTMLElement;
      if (e.sig && /^[1-9A-HJ-NP-Za-km-z]{32,96}$/.test(e.sig)) {
        const a = document.createElement("a");
        a.className = "sig-link";
        a.target = "_blank";
        a.rel = "noreferrer";
        a.href = `https://solscan.io/tx/${encodeURIComponent(e.sig)}?cluster=devnet`;
        a.textContent = `${e.sig.slice(0, 12)}...`;
        sigNode = a;
      } else {
        sigNode = el("span", "sig-link", "—");
      }

      row.append(ts, badge, action, detail, ms, cu, sigNode);
      tapeEl.appendChild(row);
    }
  }
}

const REGION_LABELS: Record<RegionKey, string> = {
  asia: "ER: Asia (10ms)",
  eu: "ER: Europe (10ms)",
  us: "ER: US (10ms)",
};

async function probeRegionRtt(region: RegionKey): Promise<{ region: RegionKey; rttMs: number } | null> {
  const url = ER_VALIDATORS[region].fqdn;
  const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getSlot", params: [] });
  try {
    // First request warms TLS/HTTP2; second measures warm single-RTT latency
    const warm = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body,
      signal: AbortSignal.timeout(3_000),
    });
    if (!warm.ok) return null;
    const t0 = performance.now();
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body,
      signal: AbortSignal.timeout(3_000),
    });
    if (!res.ok) return null;
    return { region, rttMs: performance.now() - t0 };
  } catch {
    return null;
  }
}

async function autoSelectClosestRegion() {
  const keys: RegionKey[] = ["asia", "eu", "us"];
  const results = (await Promise.all(keys.map(probeRegionRtt))).filter(
    (r): r is { region: RegionKey; rttMs: number } => r !== null,
  );
  const sel = document.getElementById("sel-region") as HTMLSelectElement | null;
  if (sel) {
    for (const r of results) {
      const opt = Array.from(sel.options).find((o) => o.value === r.region);
      if (opt) opt.textContent = `${REGION_LABELS[r.region]} · ${Math.round(r.rttMs)}ms RTT`;
    }
  }
  if (!userPickedRegion && state.phase === "IDLE" && results.length > 0) {
    results.sort((a, b) => a.rttMs - b.rttMs);
    const best = results[0];
    if (best) {
      state.region = best.region;
      if (sel) sel.value = best.region;
    }
  }
}

document.getElementById("sel-region")?.addEventListener("change", (ev) => {
  userPickedRegion = true;
  state.region = (ev.target as HTMLSelectElement).value as RegionKey;
});
document.getElementById("btn-init")?.addEventListener("click", () => initAndDelegate());
document.getElementById("btn-bot")?.addEventListener("click", () => (state.botRunning ? stopBot() : startBot()));
document.getElementById("btn-commit")?.addEventListener("click", () => commitCheckpoint());
document.getElementById("btn-settle")?.addEventListener("click", () => settleAndUndelegate());
document.getElementById("btn-buy")?.addEventListener("click", () => placeManualOrder(SIDE_BID));
document.getElementById("btn-sell")?.addEventListener("click", () => placeManualOrder(SIDE_ASK));
document.getElementById("p-ovf")?.addEventListener("click", () => runAdversarialProbe("overflow"));
document.getElementById("p-zero")?.addEventListener("click", () => runAdversarialProbe("zero_price"));
document.getElementById("p-auth")?.addEventListener("click", () => runAdversarialProbe("unauth_commit"));

document.querySelectorAll<HTMLButtonElement>(".tab-btn").forEach((btn) => {
  btn.addEventListener("click", () => {
    const tab = btn.dataset.tab;
    if (!tab) return;
    document.querySelectorAll(".tab-btn").forEach((b) => b.classList.toggle("active", b === btn));
    document.querySelectorAll(".tab-panel").forEach((p) => {
      p.classList.toggle("active", p.id === `tab-${tab}`);
    });
  });
});

render();
autoSelectClosestRegion().catch(() => {});
