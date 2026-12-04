import {
  Connection,
  Keypair,
  SystemProgram,
  Transaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";
import { GetCommitmentSignature } from "@magicblock-labs/ephemeral-rollups-sdk";
import fs from "fs";
import {
  BASE_RPC_URL,
  DELEGATION_PROGRAM_ID,
  ER_VALIDATORS,
  PROGRAM_ID,
  ROUTER_RPC_URL,
  SIDE_ASK,
  SIDE_BID,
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

function assert(cond: boolean, msg: string) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

async function sendErTx(
  erConn: Connection,
  tx: Transaction,
  signers: Keypair[],
  cachedBlockhash?: string,
): Promise<{ sig: string; ms: number; cu?: number }> {
  const blockhash = cachedBlockhash ?? (await erConn.getLatestBlockhash("confirmed")).blockhash;
  const payer = signers[0];
  if (!payer) throw new Error("Missing signer");
  tx.feePayer = payer.publicKey;
  tx.recentBlockhash = blockhash;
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
    // optional telemetry
  }
  return { sig, ms, cu };
}

async function main() {
  const master = Keypair.fromSecretKey(
    Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))),
  );

  // Fresh authority per run so every E2E run exercises Init -> Delegate -> ER -> Commit -> Undelegate
  const authority = Keypair.generate();
  const makerA = Keypair.generate();
  const makerB = Keypair.generate();
  const taker = Keypair.generate();

  const [market, bump] = deriveMarketPda(authority.publicKey);
  const baseConn = new Connection(BASE_RPC_URL, "confirmed");

  console.log("=== LeanCLOB on MagicBlock ER — Full Devnet E2E ===");
  console.log("Program ID :", PROGRAM_ID.toBase58());
  console.log("Authority  :", authority.publicKey.toBase58());
  console.log("Market PDA :", market.toBase58(), `(bump ${bump})`);

  // 1. Fund authority with 0.08 SOL from master payer (covers market rent + delegation PDAs + fees)
  console.log("\n[1/7] Funding fresh market authority on Solana Devnet...");
  const fundTx = new Transaction().add(
    SystemProgram.transfer({
      fromPubkey: master.publicKey,
      toPubkey: authority.publicKey,
      lamports: 80_000_000,
    }),
  );
  const fundSig = await sendAndConfirmTransaction(baseConn, fundTx, [master]);
  console.log("  Funded 0.08 SOL:", fundSig);

  // 2. InitMarket + Register & Deposit 3 traders on Base Layer
  console.log("\n[2/7] Initializing Market PDA & depositing trader balances on Base Layer...");
  const initTx = new Transaction()
    .add(ixInitMarket(authority.publicKey, market, bump))
    .add(ixRegisterDeposit(authority.publicKey, market, makerA.publicKey, 1_000n, 500_000n))
    .add(ixRegisterDeposit(authority.publicKey, market, makerB.publicKey, 1_000n, 500_000n))
    .add(ixRegisterDeposit(authority.publicKey, market, taker.publicKey, 500n, 1_000_000n));
  const initSig = await sendAndConfirmTransaction(baseConn, initTx, [authority]);
  console.log("  Init + Deposit sig:", initSig);

  const m0 = await fetchMarket(baseConn, market);
  const bal0 = sumBalances(m0);
  console.log(
    `  Initial Base state: traders=${m0.numTraders} totalBase=${bal0.totalBase} totalQuote=${bal0.totalQuote}`,
  );
  assert(m0.numTraders === 3, "expected 3 traders");
  assert(bal0.totalBase === 2_500n && bal0.totalQuote === 2_000_000n, "initial balance mismatch");

  // 3. Delegate Market PDA to MagicBlock ER (Asia 10ms)
  const targetValidator = ER_VALIDATORS.asia;
  console.log(
    `\n[3/7] Delegating Market PDA on Base Layer -> ${targetValidator.identity.toBase58()}...`,
  );
  const delTx = new Transaction().add(
    ixDelegateMarket(authority.publicKey, market, targetValidator.identity),
  );
  const delSig = await sendAndConfirmTransaction(baseConn, delTx, [authority]);
  console.log("  Delegate sig:", delSig);

  // 4. Poll Router for delegation status & verify base/ER ownership invariant
  console.log("\n[4/7] Polling MagicBlock Router for ER placement...");
  let fqdn = "";
  for (let i = 0; i < 30; i++) {
    const status = await getDelegationStatus(market, ROUTER_RPC_URL);
    if (status.isDelegated && status.fqdn) {
      fqdn = status.fqdn;
      break;
    }
    await new Promise((r) => setTimeout(r, 1000));
  }
  assert(fqdn.length > 0, "Router never reported isDelegated=true within 30s");
  console.log("  Router resolved ER FQDN:", fqdn);

  const baseInfoDel = await baseConn.getAccountInfo(market, "confirmed");
  assert(
    baseInfoDel?.owner.equals(DELEGATION_PROGRAM_ID) ?? false,
    `Expected base owner DelegationProgram, got ${baseInfoDel?.owner.toBase58()}`,
  );

  const erConn = new Connection(fqdn, "confirmed");
  let erReady = false;
  for (let i = 0; i < 20; i++) {
    const erInfo = await erConn.getAccountInfo(market, "confirmed");
    const erStatus = await getDelegationStatus(market, fqdn);
    if (erInfo?.owner.equals(PROGRAM_ID) && erStatus.isDelegated) {
      erReady = true;
      break;
    }
    await new Promise((r) => setTimeout(r, 500));
  }
  assert(erReady, "ER did not clone delegated Market owned by LeanCLOB program");
  console.log("  Ownership invariant verified: Base=DelegationProgram, ER=LeanCLOB");

  // 5. Execute CLOB matching scenarios + 12-tx latency burst on ER!
  console.log("\n[5/7] Executing CLOB orders, price-time matching, price improvement & cancels on ER...");
  const erBlockhash = (await erConn.getLatestBlockhash("confirmed")).blockhash;

  // 5a. Maker A posts Ask: sell 100 @ 105 (orderId 1)
  const r1 = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, 105n, 100n)),
    [makerA],
    erBlockhash,
  );
  console.log(`  MakerA Ask 100@105   -> ${r1.ms.toFixed(1)} ms | ${r1.cu ?? "?"} CU | ${r1.sig.slice(0, 16)}...`);

  // 5b. Maker B posts better Ask: sell 60 @ 100 (orderId 2)
  const r2 = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerB.publicKey, market, SIDE_ASK, 100n, 60n)),
    [makerB],
    erBlockhash,
  );
  console.log(`  MakerB Ask  60@100   -> ${r2.ms.toFixed(1)} ms | ${r2.cu ?? "?"} CU | ${r2.sig.slice(0, 16)}...`);

  // 5c. Taker posts aggressive Bid: buy 90 @ 110!
  //     Must match MakerB's 60@100 FIRST (price priority!), then 30@105 from MakerA!
  //     Taker pays 60*100 + 30*105 = 9,150 quote (price improvement = 90*110 - 9150 = 750 refunded!).
  const r3 = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(taker.publicKey, market, SIDE_BID, 110n, 90n)),
    [taker],
    erBlockhash,
  );
  console.log(`  Taker  Bid  90@110   -> ${r3.ms.toFixed(1)} ms | ${r3.cu ?? "?"} CU | ${r3.sig.slice(0, 16)}... (2-level sweep!)`);

  const mAfterSweep = await fetchMarket(erConn, market);
  const balAfterSweep = sumBalances(mAfterSweep);
  assert(
    balAfterSweep.totalBase === bal0.totalBase && balAfterSweep.totalQuote === bal0.totalQuote,
    `Conservation violated after sweep!`,
  );
  assert(mAfterSweep.totalTrades === 2n, `Expected 2 trades, got ${mAfterSweep.totalTrades}`);
  const takerState = mAfterSweep.traders[2]!;
  const resting0 = mAfterSweep.orders[0]!;
  assert(takerState.baseFree === 590n, `Taker base expected 590, got ${takerState.baseFree}`);
  assert(
    takerState.quoteFree === 1_000_000n - 9_150n,
    `Taker quote expected ${1_000_000n - 9_150n}, got ${takerState.quoteFree}`,
  );
  assert(
    takerState.quoteLocked === 0n,
    `Taker locked quote expected 0, got ${takerState.quoteLocked}`,
  );
  assert(mAfterSweep.orders.length === 1 && resting0.remaining === 70n, "Expected MakerA 70 remaining");
  console.log("  Verified exact 2-level price-priority sweep + 750 quote price improvement + strict conservation!");

  // 5d. Unauthorized cancel attempt by Taker on MakerA's order #1 must fail cleanly
  const badCancelTx = new Transaction().add(ixCancelOrder(taker.publicKey, market, 1n));
  badCancelTx.feePayer = taker.publicKey;
  badCancelTx.recentBlockhash = erBlockhash;
  badCancelTx.sign(taker);
  const badSim = await erConn.simulateTransaction(badCancelTx);
  assert(badSim.value.err !== null, "Unauthorized cancel should have been rejected!");
  console.log(`  Unauthorized cancel rejected cleanly (${JSON.stringify(badSim.value.err)})`);

  // 5e. Cancel MakerA's remaining 70@105 (orderId 1)
  const r4 = await sendErTx(
    erConn,
    new Transaction().add(ixCancelOrder(makerA.publicKey, market, 1n)),
    [makerA],
    erBlockhash,
  );
  console.log(`  MakerA Cancel #1     -> ${r4.ms.toFixed(1)} ms | ${r4.cu ?? "?"} CU | ${r4.sig.slice(0, 16)}...`);
  const mAfterCancel = await fetchMarket(erConn, market);
  assert(mAfterCancel.orders.length === 0, "Orderbook should be empty after cancel");
  assert(mAfterCancel.traders[0]!.baseLocked === 0n, "MakerA baseLocked should be 0 after cancel");

  // 5f. Rapid 12-tx trading burst on ER to measure real latency + CUs
  console.log("\n  Running 12-tx high-frequency order/match/cancel burst on MagicBlock ER...");
  const latencies: number[] = [];
  const cus: number[] = [];
  for (let i = 0; i < 6; i++) {
    const px = 100n + BigInt(i % 3);
    const askRes = await sendErTx(
      erConn,
      new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, px, 10n)),
      [makerA],
      erBlockhash,
    );
    latencies.push(askRes.ms);
    if (askRes.cu) cus.push(askRes.cu);

    const bidRes = await sendErTx(
      erConn,
      new Transaction().add(ixPlaceOrder(taker.publicKey, market, SIDE_BID, px + 1n, 10n)),
      [taker],
      erBlockhash,
    );
    latencies.push(bidRes.ms);
    if (bidRes.cu) cus.push(bidRes.cu);
  }
  latencies.sort((a, b) => a - b);
  const p50 = latencies[Math.floor(latencies.length / 2)] ?? 0;
  const minMs = latencies[0] ?? 0;
  const maxMs = latencies[latencies.length - 1] ?? 0;
  console.log(
    `  Burst complete: min=${minMs.toFixed(1)}ms p50=${p50.toFixed(1)}ms max=${maxMs.toFixed(1)}ms | avg CU=${cus.length ? Math.round(cus.reduce((a, b) => a + b, 0) / cus.length) : "?"}`,
  );

  // Leave 2 resting orders (1 bid, 1 ask) to prove orderbook state settles intact back to base!
  await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, 104n, 25n)),
    [makerA],
  );
  await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerB.publicKey, market, SIDE_BID, 98n, 20n)),
    [makerB],
  );

  const mErFinal = await fetchMarket(erConn, market);
  const balErFinal = sumBalances(mErFinal);
  assert(balErFinal.totalBase === bal0.totalBase && balErFinal.totalQuote === bal0.totalQuote, "ER conservation failed");
  console.log(
    `  Final ER state: seq=${mErFinal.seq} trades=${mErFinal.totalTrades} baseVol=${mErFinal.totalBaseVol} quoteVol=${mErFinal.totalQuoteVol} restingOrders=${mErFinal.orders.length}`,
  );

  // 6. Commit checkpoint on ER -> observe base settlement
  console.log("\n[6/7] Scheduling ScheduleIntentBundle Commit on ER...");
  const commitRes = await sendErTx(
    erConn,
    new Transaction().add(ixCommitMarket(authority.publicKey, market)),
    [authority],
  );
  console.log(`  ER Commit sig: ${commitRes.sig} (${commitRes.ms.toFixed(1)} ms)`);
  try {
    const baseCommitSig = await GetCommitmentSignature(commitRes.sig, erConn);
    console.log("  Base Commit sig:", baseCommitSig);
  } catch (e) {
    console.log("  (Note: GetCommitmentSignature note:", (e as Error).message, ")");
  }

  // 7. CommitAndUndelegate on ER -> verify Lean `processUndelegation` callback restores Market PDA on Base!
  console.log("\n[7/7] Scheduling CommitAndUndelegate on ER -> settling back to Solana Devnet Base Layer...");
  const undelRes = await sendErTx(
    erConn,
    new Transaction().add(ixCommitAndUndelegate(authority.publicKey, market)),
    [authority],
  );
  console.log(`  ER CommitAndUndelegate sig: ${undelRes.sig} (${undelRes.ms.toFixed(1)} ms)`);

  let settledOnBase = false;
  for (let i = 0; i < 45; i++) {
    const baseInfo = await baseConn.getAccountInfo(market, "confirmed");
    const status = await getDelegationStatus(market, ROUTER_RPC_URL);
    if (baseInfo?.owner.equals(PROGRAM_ID) && !status.isDelegated) {
      settledOnBase = true;
      break;
    }
    await new Promise((r) => setTimeout(r, 1000));
  }
  assert(settledOnBase, "Market PDA did not undelegate back to LeanCLOB program on Base within 45s");

  const mBaseSettled = await fetchMarket(baseConn, market);
  const balBaseSettled = sumBalances(mBaseSettled);
  assert(mBaseSettled.seq === mErFinal.seq, `Seq mismatch: base=${mBaseSettled.seq} er=${mErFinal.seq}`);
  assert(
    mBaseSettled.totalTrades === mErFinal.totalTrades &&
      mBaseSettled.totalBaseVol === mErFinal.totalBaseVol &&
      mBaseSettled.totalQuoteVol === mErFinal.totalQuoteVol,
    "Settled trade stats mismatch",
  );
  assert(
    balBaseSettled.totalBase === bal0.totalBase && balBaseSettled.totalQuote === bal0.totalQuote,
    "Settled base-layer conservation failed!",
  );

  console.log("\n=== FULL E2E VERIFIED ON SOLANA DEVNET + MAGICBLOCK ER ===");
  console.log(
    `  Base settled state: owner=LeanCLOB seq=${mBaseSettled.seq} trades=${mBaseSettled.totalTrades} baseVol=${mBaseSettled.totalBaseVol} quoteVol=${mBaseSettled.totalQuoteVol}`,
  );
  console.log(
    `  Strict conservation verified: Base=${balBaseSettled.totalBase}/${bal0.totalBase}, Quote=${balBaseSettled.totalQuote}/${bal0.totalQuote}`,
  );
  console.log("  Resting orders preserved across undelegation:", mBaseSettled.orders.length);

  // Return leftover SOL from ephemeral authority back to master so devnet wallet stays topped up
  try {
    const rem = await baseConn.getBalance(authority.publicKey, "confirmed");
    if (rem > 10_000) {
      const sweep = new Transaction().add(
        SystemProgram.transfer({
          fromPubkey: authority.publicKey,
          toPubkey: master.publicKey,
          lamports: rem - 5_000,
        }),
      );
      await sendAndConfirmTransaction(baseConn, sweep, [authority]);
    }
  } catch {
    // ignore cleanup errors
  }
}

main().catch((e) => {
  console.error("E2E FAILED:", e);
  process.exit(1);
});
