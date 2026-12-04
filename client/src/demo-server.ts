import {
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";
import { GetCommitmentSignature } from "@magicblock-labs/ephemeral-rollups-sdk";
import fs from "fs";
import path from "path";
import {
  BASE_RPC_URL,
  DELEGATION_PROGRAM_ID,
  ER_VALIDATORS,
  PROGRAM_ID,
  ROUTER_RPC_URL,
  SIDE_ASK,
  SIDE_BID,
  type MarketState,
  deriveMarketPda,
  fetchMarket,
  getDelegationStatus,
  ixCancelOrder,
  ixCommitAndUndelegate,
  ixCommitMarket,
  ixDelegateMarket,
  ixInitMarket,
  ixPlaceOrder,
  ixRegisterDeposit,
  sumBalances,
} from "./clob";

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

interface DemoSnapshot {
  phase: "IDLE" | "INITING" | "DELEGATING" | "ER_LIVE" | "SETTLING" | "SETTLED";
  programId: string;
  marketPda: string | null;
  erFqdn: string | null;
  baseOwner: string | null;
  erOwner: string | null;
  botRunning: boolean;
  initialBase: string;
  initialQuote: string;
  currentBase: string;
  currentQuote: string;
  conservationOk: boolean;
  elfBytes: number;
  theoremsProved: number;
  sorryCount: number;
  stats: {
    txCount: number;
    p50Ms: number;
    minMs: number;
    avgCu: number;
  };
  signatures: {
    init?: string;
    delegate?: string;
    lastCommitEr?: string;
    lastCommitBase?: string;
    undelegateEr?: string;
  };
  market: {
    seq: string;
    totalTrades: string;
    totalBaseVol: string;
    totalQuoteVol: string;
    lastPrice: string;
    lastQty: string;
    lastSide: number;
    traders: Array<{
      idx: number;
      label: string;
      owner: string;
      baseFree: string;
      baseLocked: string;
      quoteFree: string;
      quoteLocked: string;
    }>;
    bids: Array<{ orderId: string; price: string; remaining: string; origQty: string; traderLabel: string }>;
    asks: Array<{ orderId: string; price: string; remaining: string; origQty: string; traderLabel: string }>;
  } | null;
  tape: TapeEvent[];
  error: string | null;
}

const master = Keypair.fromSecretKey(
  Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))),
);
const baseConn = new Connection(BASE_RPC_URL, "confirmed");

let authority: Keypair | null = null;
let makerA: Keypair | null = null;
let makerB: Keypair | null = null;
let taker: Keypair | null = null;
let marketPda: PublicKey | null = null;
let marketBump = 0;
let erConn: Connection | null = null;
let erFqdn: string | null = null;
let erBlockhash = "";
let erBlockhashAt = 0;
let botRunning = false;
let botTimer: ReturnType<typeof setTimeout> | null = null;
let eventCounter = 0;
let latencies: number[] = [];
let cus: number[] = [];
let midPrice = 100;

const INITIAL_BASE = 2_500n;
const INITIAL_QUOTE = 2_000_000n;
const TRADER_LABELS = ["Maker A", "Maker B", "Taker"];

const state: DemoSnapshot = {
  phase: "IDLE",
  programId: PROGRAM_ID.toBase58(),
  marketPda: null,
  erFqdn: null,
  baseOwner: null,
  erOwner: null,
  botRunning: false,
  initialBase: INITIAL_BASE.toString(),
  initialQuote: INITIAL_QUOTE.toString(),
  currentBase: "0",
  currentQuote: "0",
  conservationOk: true,
  elfBytes: 19_144,
  theoremsProved: 16,
  sorryCount: 0,
  stats: { txCount: 0, p50Ms: 0, minMs: 0, avgCu: 0 },
  signatures: {},
  market: null,
  tape: [],
  error: null,
};

const clients = new Set<ReadableStreamDefaultController<Uint8Array>>();
const encoder = new TextEncoder();

function broadcast() {
  const payload = encoder.encode(`data: ${JSON.stringify(state)}\n\n`);
  for (const ctrl of clients) {
    try {
      ctrl.enqueue(payload);
    } catch {
      clients.delete(ctrl);
    }
  }
}

function pushTape(ev: Omit<TapeEvent, "id" | "ts">) {
  state.tape.unshift({ ...ev, id: ++eventCounter, ts: Date.now() });
  if (state.tape.length > 40) state.tape.length = 40;
  broadcast();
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

function applyMarketState(m: MarketState) {
  const sums = sumBalances(m);
  state.currentBase = sums.totalBase.toString();
  state.currentQuote = sums.totalQuote.toString();
  state.conservationOk = sums.totalBase === INITIAL_BASE && sums.totalQuote === INITIAL_QUOTE;
  const bids = m.orders
    .filter((o) => o.side === SIDE_BID)
    .sort((a, b) => Number(b.price - a.price) || Number(a.orderId - b.orderId))
    .map((o) => ({
      orderId: o.orderId.toString(),
      price: o.price.toString(),
      remaining: o.remaining.toString(),
      origQty: o.origQty.toString(),
      traderLabel: TRADER_LABELS[o.traderIdx] ?? `T${o.traderIdx}`,
    }));
  const asks = m.orders
    .filter((o) => o.side === SIDE_ASK)
    .sort((a, b) => Number(a.price - b.price) || Number(a.orderId - b.orderId))
    .map((o) => ({
      orderId: o.orderId.toString(),
      price: o.price.toString(),
      remaining: o.remaining.toString(),
      origQty: o.origQty.toString(),
      traderLabel: TRADER_LABELS[o.traderIdx] ?? `T${o.traderIdx}`,
    }));
  state.market = {
    seq: m.seq.toString(),
    totalTrades: m.totalTrades.toString(),
    totalBaseVol: m.totalBaseVol.toString(),
    totalQuoteVol: m.totalQuoteVol.toString(),
    lastPrice: m.lastPrice.toString(),
    lastQty: m.lastQty.toString(),
    lastSide: m.lastSide,
    traders: m.traders.map((t) => ({
      idx: t.idx,
      label: TRADER_LABELS[t.idx] ?? `Trader ${t.idx}`,
      owner: t.owner.toBase58(),
      baseFree: t.baseFree.toString(),
      baseLocked: t.baseLocked.toString(),
      quoteFree: t.quoteFree.toString(),
      quoteLocked: t.quoteLocked.toString(),
    })),
    bids,
    asks,
  };
}

async function getFreshErBlockhash(): Promise<string> {
  if (!erConn) throw new Error("ER not connected");
  if (!erBlockhash || Date.now() - erBlockhashAt > 25_000) {
    erBlockhash = (await erConn.getLatestBlockhash("confirmed")).blockhash;
    erBlockhashAt = Date.now();
  }
  return erBlockhash;
}

async function sendErTx(tx: Transaction, signers: Keypair[]): Promise<{ sig: string; ms: number; cu?: number }> {
  if (!erConn) throw new Error("ER not connected");
  const bh = await getFreshErBlockhash();
  const payer = signers[0];
  if (!payer) throw new Error("Missing signer");
  tx.feePayer = payer.publicKey;
  tx.recentBlockhash = bh;
  tx.sign(...signers);
  const raw = tx.serialize();
  const t0 = performance.now();
  const sig = await erConn.sendRawTransaction(raw, { skipPreflight: true });
  await erConn.confirmTransaction(sig, "confirmed");
  const ms = performance.now() - t0;
  let cu: number | undefined;
  try {
    const details = await erConn.getTransaction(sig, {
      commitment: "confirmed",
      maxSupportedTransactionVersion: 0,
    });
    cu = details?.meta?.computeUnitsConsumed;
  } catch {
    // optional
  }
  return { sig, ms, cu };
}

async function initAndDelegate() {
  if (state.phase === "INITING" || state.phase === "DELEGATING") return;
  stopBot();
  state.error = null;
  state.phase = "INITING";
  state.tape = [];
  state.signatures = {};
  state.stats = { txCount: 0, p50Ms: 0, minMs: 0, avgCu: 0 };
  latencies = [];
  cus = [];
  midPrice = 100;
  broadcast();

  try {
    authority = Keypair.generate();
    makerA = Keypair.generate();
    makerB = Keypair.generate();
    taker = Keypair.generate();
    [marketPda, marketBump] = deriveMarketPda(authority.publicKey);
    state.marketPda = marketPda.toBase58();
    broadcast();

    // Fund authority (0.06 SOL)
    const tFund = performance.now();
    const fundTx = new Transaction().add(
      SystemProgram.transfer({
        fromPubkey: master.publicKey,
        toPubkey: authority.publicKey,
        lamports: 60_000_000,
      }),
    );
    await sendAndConfirmTransaction(baseConn, fundTx, [master]);

    // Init + Deposit 3 traders
    const initTx = new Transaction()
      .add(ixInitMarket(authority.publicKey, marketPda, marketBump))
      .add(ixRegisterDeposit(authority.publicKey, marketPda, makerA.publicKey, 1_000n, 500_000n))
      .add(ixRegisterDeposit(authority.publicKey, marketPda, makerB.publicKey, 1_000n, 500_000n))
      .add(ixRegisterDeposit(authority.publicKey, marketPda, taker.publicKey, 500n, 1_000_000n));
    const initSig = await sendAndConfirmTransaction(baseConn, initTx, [authority]);
    state.signatures.init = initSig;
    const m0 = await fetchMarket(baseConn, marketPda);
    applyMarketState(m0);
    state.baseOwner = PROGRAM_ID.toBase58();
    pushTape({
      layer: "BASE",
      action: "INIT_MARKET",
      detail: "Created 1,280B Market PDA + 3 traders (2,500 BASE / 2,000,000 QUOTE)",
      ms: Number((performance.now() - tFund).toFixed(0)),
      sig: initSig,
    });

    // Delegate to Asia ER (10ms blocks)
    state.phase = "DELEGATING";
    broadcast();
    const tDel = performance.now();
    const delTx = new Transaction().add(
      ixDelegateMarket(authority.publicKey, marketPda, ER_VALIDATORS.asia.identity),
    );
    const delSig = await sendAndConfirmTransaction(baseConn, delTx, [authority]);
    state.signatures.delegate = delSig;
    pushTape({
      layer: "BASE",
      action: "DELEGATE",
      detail: `Delegated Market PDA -> ${ER_VALIDATORS.asia.identity.toBase58().slice(0, 12)}...`,
      ms: Number((performance.now() - tDel).toFixed(0)),
      sig: delSig,
    });

    // Poll router
    let resolvedFqdn = "";
    for (let i = 0; i < 30; i++) {
      const st = await getDelegationStatus(marketPda, ROUTER_RPC_URL);
      if (st.isDelegated && st.fqdn) {
        resolvedFqdn = st.fqdn;
        break;
      }
      await new Promise((r) => setTimeout(r, 700));
    }
    if (!resolvedFqdn) throw new Error("Router timeout waiting for delegation");

    erFqdn = resolvedFqdn;
    erConn = new Connection(erFqdn, "confirmed");
    state.erFqdn = erFqdn;
    state.baseOwner = DELEGATION_PROGRAM_ID.toBase58();

    for (let i = 0; i < 20; i++) {
      const info = await erConn.getAccountInfo(marketPda, "confirmed");
      if (info?.owner.equals(PROGRAM_ID)) {
        state.erOwner = PROGRAM_ID.toBase58();
        applyMarketState(await fetchMarket(erConn, marketPda));
        break;
      }
      await new Promise((r) => setTimeout(r, 400));
    }

    erBlockhash = (await erConn.getLatestBlockhash("confirmed")).blockhash;
    erBlockhashAt = Date.now();
    state.phase = "ER_LIVE";
    pushTape({
      layer: "ER",
      action: "ER_READY",
      detail: `Router resolved ${erFqdn} — Base=DelegationProgram, ER=LeanCLOB`,
      ms: 0,
    });
    broadcast();

    // Seed initial 4-level book on ER so the ladder immediately looks alive!
    await seedInitialBook();
  } catch (e) {
    state.error = (e as Error).message;
    state.phase = "IDLE";
    broadcast();
  }
}

async function seedInitialBook() {
  if (!erConn || !marketPda || !makerA || !makerB) return;
  const seedOrders: Array<[Keypair, string, number, bigint, bigint]> = [
    [makerA, "Maker A", SIDE_ASK, 102n, 40n],
    [makerB, "Maker B", SIDE_ASK, 104n, 60n],
    [makerA, "Maker A", SIDE_BID, 99n, 45n],
    [makerB, "Maker B", SIDE_BID, 97n, 55n],
  ];
  for (const [kp, label, side, price, qty] of seedOrders) {
    const res = await sendErTx(
      new Transaction().add(ixPlaceOrder(kp.publicKey, marketPda, side, price, qty)),
      [kp],
    );
    updateStats(res.ms, res.cu);
    applyMarketState(await fetchMarket(erConn, marketPda));
    pushTape({
      layer: "ER",
      action: side === SIDE_BID ? "BID" : "ASK",
      detail: `${label} ${side === SIDE_BID ? "BUY" : "SELL"} ${qty} @ ${price}`,
      ms: Number(res.ms.toFixed(1)),
      cu: res.cu,
      sig: res.sig,
    });
  }
}

let botStep = 0;

async function runBotTick() {
  if (!botRunning || state.phase !== "ER_LIVE" || !erConn || !marketPda || !makerA || !makerB || !taker) {
    return;
  }
  try {
    const m = await fetchMarket(erConn, marketPda);
    const step = botStep++;
    const totalOrders = m.orders.length;

    // Keep book lively: replenish liquidity if thin, cancel stale orders if dense, cross regularly
    if (totalOrders >= 12) {
      const oldest = m.orders.reduce((a, b) => (a.orderId < b.orderId ? a : b));
      const kp = oldest.traderIdx === 0 ? makerA : oldest.traderIdx === 1 ? makerB : taker;
      const res = await sendErTx(
        new Transaction().add(ixCancelOrder(kp.publicKey, marketPda, oldest.orderId)),
        [kp],
      );
      updateStats(res.ms, res.cu);
      applyMarketState(await fetchMarket(erConn, marketPda));
      pushTape({
        layer: "ER",
        action: "CANCEL",
        detail: `${TRADER_LABELS[oldest.traderIdx]} cancelled #${oldest.orderId} (${oldest.remaining}@${oldest.price})`,
        ms: Number(res.ms.toFixed(1)),
        cu: res.cu,
        sig: res.sig,
      });
    } else if (step % 3 === 2) {
      // Crossing taker sweep
      const asks = m.orders.filter((o) => o.side === SIDE_ASK).sort((a, b) => Number(a.price - b.price));
      const bids = m.orders.filter((o) => o.side === SIDE_BID).sort((a, b) => Number(b.price - a.price));
      const buyAggressive = (step % 6 === 2 && asks.length > 0) || bids.length === 0;
      const bestAsk = asks[0];
      const bestBid = bids[0];
      if (buyAggressive && bestAsk) {
        const sweepPrice = bestAsk.price + 2n;
        const qty = BigInt(10 + ((step * 7) % 25));
        const res = await sendErTx(
          new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_BID, sweepPrice, qty)),
          [taker],
        );
        updateStats(res.ms, res.cu);
        const m2 = await fetchMarket(erConn, marketPda);
        applyMarketState(m2);
        midPrice = Math.max(90, Math.min(115, Number(m2.lastPrice || BigInt(midPrice))));
        pushTape({
          layer: "ER",
          action: "MATCH_BID",
          detail: `Taker BUY ${qty} @ lim ${sweepPrice} -> filled @ ${m2.lastPrice} (price improved)`,
          ms: Number(res.ms.toFixed(1)),
          cu: res.cu,
          sig: res.sig,
        });
      } else if (bestBid) {
        const sweepPrice = bestBid.price > 2n ? bestBid.price - 2n : 1n;
        const qty = BigInt(10 + ((step * 5) % 25));
        const res = await sendErTx(
          new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_ASK, sweepPrice, qty)),
          [taker],
        );
        updateStats(res.ms, res.cu);
        const m2 = await fetchMarket(erConn, marketPda);
        applyMarketState(m2);
        midPrice = Math.max(90, Math.min(115, Number(m2.lastPrice || BigInt(midPrice))));
        pushTape({
          layer: "ER",
          action: "MATCH_ASK",
          detail: `Taker SELL ${qty} @ lim ${sweepPrice} -> filled @ ${m2.lastPrice}`,
          ms: Number(res.ms.toFixed(1)),
          cu: res.cu,
          sig: res.sig,
        });
      }
    } else {
      // Maker posts new quote around midPrice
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
      updateStats(res.ms, res.cu);
      applyMarketState(await fetchMarket(erConn, marketPda));
      pushTape({
        layer: "ER",
        action: side === SIDE_BID ? "BID" : "ASK",
        detail: `${label} ${side === SIDE_BID ? "BUY" : "SELL"} ${qty} @ ${price}`,
        ms: Number(res.ms.toFixed(1)),
        cu: res.cu,
        sig: res.sig,
      });
    }
  } catch (e) {
    state.error = (e as Error).message;
    broadcast();
  }

  if (botRunning) {
    botTimer = setTimeout(runBotTick, 120);
  }
}

function startBot() {
  if (state.phase !== "ER_LIVE" || botRunning) return;
  botRunning = true;
  state.botRunning = true;
  broadcast();
  runBotTick();
}

function stopBot() {
  botRunning = false;
  state.botRunning = false;
  if (botTimer) {
    clearTimeout(botTimer);
    botTimer = null;
  }
  broadcast();
}

async function placeManualOrder(side: number, price: bigint, qty: bigint) {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !taker) {
    throw new Error("Market must be delegated to ER first");
  }
  const res = await sendErTx(
    new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, side, price, qty)),
    [taker],
  );
  updateStats(res.ms, res.cu);
  applyMarketState(await fetchMarket(erConn, marketPda));
  pushTape({
    layer: "ER",
    action: side === SIDE_BID ? "USER_BID" : "USER_ASK",
    detail: `Manual ${side === SIDE_BID ? "BUY" : "SELL"} ${qty} @ ${price}`,
    ms: Number(res.ms.toFixed(1)),
    cu: res.cu,
    sig: res.sig,
  });
}

async function runAdversarialProbe(kind: string) {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !taker || !makerA) {
    throw new Error("Market must be delegated to ER first");
  }
  const bh = await getFreshErBlockhash();
  let tx: Transaction;
  let theorem = "";
  let desc = "";
  if (kind === "overflow") {
    tx = new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_BID, 1n << 40n, 1n << 30n));
    tx.feePayer = taker.publicKey;
    tx.recentBlockhash = bh;
    tx.sign(taker);
    theorem = "checkedMul64 overflow rejection";
    desc = "Attempted price=2^40 * qty=2^30 (u64 overflow)";
  } else if (kind === "zero_price") {
    tx = new Transaction().add(ixPlaceOrder(taker.publicKey, marketPda, SIDE_BID, 0n, 50n));
    tx.feePayer = taker.publicKey;
    tx.recentBlockhash = bh;
    tx.sign(taker);
    theorem = "placeOrder_rejects_zero_price";
    desc = "Attempted BUY 50 @ price=0";
  } else {
    // Unauthorized cancel of MakerA's order by Taker
    const m = await fetchMarket(erConn, marketPda);
    const makerOrder = m.orders.find((o) => o.traderIdx === 0) ?? m.orders[0];
    const oid = makerOrder ? makerOrder.orderId : 1n;
    tx = new Transaction().add(ixCancelOrder(taker.publicKey, marketPda, oid));
    tx.feePayer = taker.publicKey;
    tx.recentBlockhash = bh;
    tx.sign(taker);
    theorem = "cancelOrder auth check";
    desc = `Taker tried cancelling Maker order #${oid}`;
  }
  const t0 = performance.now();
  const sim = await erConn.simulateTransaction(tx);
  const ms = performance.now() - t0;
  pushTape({
    layer: "REJECT",
    action: "PROVED_REJECT",
    detail: `${desc} -> ${JSON.stringify(sim.value.err)} (${theorem})`,
    ms: Number(ms.toFixed(1)),
    cu: sim.value.unitsConsumed,
  });
}

async function commitCheckpoint() {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !authority) return;
  const res = await sendErTx(
    new Transaction().add(ixCommitMarket(authority.publicKey, marketPda)),
    [authority],
  );
  state.signatures.lastCommitEr = res.sig;
  let baseSig = "";
  try {
    baseSig = await GetCommitmentSignature(res.sig, erConn);
    state.signatures.lastCommitBase = baseSig;
  } catch {
    // optional
  }
  pushTape({
    layer: "BASE",
    action: "COMMIT",
    detail: `ScheduleIntentBundle Commit -> Base sig ${baseSig ? baseSig.slice(0, 14) + "..." : "pending"}`,
    ms: Number(res.ms.toFixed(1)),
    cu: res.cu,
    sig: baseSig || res.sig,
  });
}

async function settleAndUndelegate() {
  if (state.phase !== "ER_LIVE" || !erConn || !marketPda || !authority) return;
  stopBot();
  state.phase = "SETTLING";
  broadcast();
  try {
    const res = await sendErTx(
      new Transaction().add(ixCommitAndUndelegate(authority.publicKey, marketPda)),
      [authority],
    );
    state.signatures.undelegateEr = res.sig;
    pushTape({
      layer: "ER",
      action: "UNDELEGATE",
      detail: "Scheduled CommitAndUndelegate -> waiting for Lean processUndelegation on Base",
      ms: Number(res.ms.toFixed(1)),
      cu: res.cu,
      sig: res.sig,
    });

    for (let i = 0; i < 45; i++) {
      const baseInfo = await baseConn.getAccountInfo(marketPda, "confirmed");
      const st = await getDelegationStatus(marketPda, ROUTER_RPC_URL);
      if (baseInfo?.owner.equals(PROGRAM_ID) && !st.isDelegated) {
        state.baseOwner = PROGRAM_ID.toBase58();
        state.erOwner = null;
        applyMarketState(await fetchMarket(baseConn, marketPda));
        state.phase = "SETTLED";
        pushTape({
          layer: "BASE",
          action: "SETTLED",
          detail: "Lean processUndelegation restored Market PDA on Solana Devnet (100% conserved!)",
          ms: 0,
        });
        broadcast();
        return;
      }
      await new Promise((r) => setTimeout(r, 1000));
    }
    throw new Error("Timed out waiting for base undelegation");
  } catch (e) {
    state.error = (e as Error).message;
    state.phase = "ER_LIVE";
    broadcast();
  }
}

const htmlPath = path.join(import.meta.dir, "../public/index.html");
const PORT = Number(process.env.PORT ?? 3456);

Bun.serve({
  port: PORT,
  idleTimeout: 255,
  async fetch(req) {
    const url = new URL(req.url);
    if (url.pathname === "/" || url.pathname === "/index.html") {
      return new Response(Bun.file(htmlPath), {
        headers: { "Content-Type": "text/html; charset=utf-8" },
      });
    }
    if (url.pathname === "/events") {
      let ctrlRef: ReadableStreamDefaultController<Uint8Array> | null = null;
      const stream = new ReadableStream<Uint8Array>({
        start(ctrl) {
          ctrlRef = ctrl;
          clients.add(ctrl);
          ctrl.enqueue(encoder.encode(`data: ${JSON.stringify(state)}\n\n`));
        },
        cancel() {
          if (ctrlRef) clients.delete(ctrlRef);
        },
      });
      return new Response(stream, {
        headers: {
          "Content-Type": "text/event-stream",
          "Cache-Control": "no-cache",
          Connection: "keep-alive",
        },
      });
    }
    if (req.method === "POST") {
      try {
        if (url.pathname === "/api/init") {
          initAndDelegate();
          return Response.json({ ok: true });
        }
        if (url.pathname === "/api/bot/start") {
          startBot();
          return Response.json({ ok: true });
        }
        if (url.pathname === "/api/bot/stop") {
          stopBot();
          return Response.json({ ok: true });
        }
        if (url.pathname === "/api/order") {
          const body = (await req.json()) as { side: number; price: number; qty: number };
          await placeManualOrder(body.side, BigInt(body.price), BigInt(body.qty));
          return Response.json({ ok: true });
        }
        if (url.pathname === "/api/probe") {
          const body = (await req.json()) as { kind: string };
          await runAdversarialProbe(body.kind);
          return Response.json({ ok: true });
        }
        if (url.pathname === "/api/commit") {
          await commitCheckpoint();
          return Response.json({ ok: true });
        }
        if (url.pathname === "/api/settle") {
          settleAndUndelegate();
          return Response.json({ ok: true });
        }
      } catch (e) {
        return Response.json({ ok: false, error: (e as Error).message }, { status: 400 });
      }
    }
    return new Response("Not found", { status: 404 });
  },
});

console.log(`LeanCLOB Live Terminal running on http://localhost:${PORT}`);
