import {
  ComputeBudgetProgram,
  Connection,
  Keypair,
  SystemProgram,
  Transaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";
import { GetCommitmentSignature } from "@magicblock-labs/ephemeral-rollups-sdk";
import crypto from "crypto";
import fs from "fs";
import path from "path";
import { execFileSync } from "child_process";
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

function assert(cond: boolean, msg: string) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

let erTxNonce = 0;

async function sendErTx(
  erConn: Connection,
  tx: Transaction,
  signers: Keypair[],
  cachedBlockhash?: string,
): Promise<{ sig: string; ms: number; cu?: number }> {
  const payer = signers[0];
  if (!payer) throw new Error("Missing signer");
  // Add unique compute-unit limit per tx so cached ER blockhash never produces duplicate signatures
  const uniqueTx = new Transaction().add(
    ComputeBudgetProgram.setComputeUnitLimit({ units: 100_000 + (++erTxNonce % 50_000) }),
    ...tx.instructions,
  );
  const blockhash = cachedBlockhash ?? (await erConn.getLatestBlockhash("confirmed")).blockhash;
  uniqueTx.feePayer = payer.publicKey;
  uniqueTx.recentBlockhash = blockhash;
  uniqueTx.sign(...signers);
  const raw = uniqueTx.serialize();
  const t0 = performance.now();
  const sig = await erConn.sendRawTransaction(raw, { skipPreflight: true });
  const conf = await erConn.confirmTransaction(sig, "confirmed");
  const ms = performance.now() - t0;
  if (conf.value.err !== null) {
    throw new Error(`ER tx ${sig} failed on-chain: ${JSON.stringify(conf.value.err)}`);
  }
  let cu: number | undefined;
  try {
    const details = await erConn.getTransaction(sig, {
      commitment: "confirmed",
      maxSupportedTransactionVersion: 0,
    });
    cu = details?.meta?.computeUnitsConsumed;
  } catch {
    // optional CU telemetry
  }
  return { sig, ms, cu };
}

function verifyDevnetBinaryMatchesLocal() {
  const localSo = path.resolve(import.meta.dir, "../../program/build/lean_clob.so");
  if (!fs.existsSync(localSo)) {
    throw new Error(`Local binary not found: ${localSo}`);
  }
  const localBytes = fs.readFileSync(localSo);
  const localHash = crypto.createHash("sha256").update(new Uint8Array(localBytes)).digest("hex");
  const dumpPath = `/tmp/lean_clob_dump_${Date.now()}.so`;
  const solanaBin = `${process.env.HOME}/.local/share/solana/install/releases/4.1.2/solana-release/bin/solana`;
  execFileSync(solanaBin, [
    "program",
    "dump",
    PROGRAM_ID.toBase58(),
    dumpPath,
    "--url",
    "https://api.devnet.solana.com",
  ]);
  const dumped = fs.readFileSync(dumpPath);
  fs.unlinkSync(dumpPath);
  // Program data account is padded to allocated size; compare exact local ELF prefix
  const onChainHash = crypto
    .createHash("sha256")
    .update(new Uint8Array(dumped.subarray(0, localBytes.length)))
    .digest("hex");
  assert(
    localHash === onChainHash,
    `Devnet binary mismatch! local=${localHash} vs devnet=${onChainHash}`,
  );
  console.log(`  ELF sha256 verified bit-for-bit on Devnet: ${localHash} (${localBytes.length} bytes)`);
}

async function main() {
  const master = Keypair.fromSecretKey(
    Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))),
  );

  const authority = Keypair.generate();
  const makerA = Keypair.generate();
  const makerB = Keypair.generate();
  const taker = Keypair.generate();

  const [market, bump] = deriveMarketPda(authority.publicKey);
  const baseConn = new Connection(BASE_RPC_URL, "confirmed");

  console.log("=== LeanCLOB on MagicBlock ER — Hardened Devnet E2E ===");
  console.log("Program ID :", PROGRAM_ID.toBase58());
  console.log("Authority  :", authority.publicKey.toBase58());
  console.log("Market PDA :", market.toBase58(), `(bump ${bump})`);

  // 0. Verify on-chain devnet ELF matches local certified build bit-for-bit
  console.log("\n[0/7] Verifying on-chain Devnet ELF matches local certified build...");
  verifyDevnetBinaryMatchesLocal();

  // 1. Fund authority with 0.08 SOL from master payer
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

  // 2. InitMarket + Register & Deposit 3 traders + Authority self-registration (proves resolveDup!)
  console.log("\n[2/7] Initializing Market PDA & depositing traders (including authority self-register)...");
  const initTx = new Transaction()
    .add(ixInitMarket(authority.publicKey, market, bump))
    .add(ixRegisterDeposit(authority.publicKey, market, makerA.publicKey, 1_000n, 500_000n))
    .add(ixRegisterDeposit(authority.publicKey, market, makerB.publicKey, 1_000n, 500_000n))
    .add(ixRegisterDeposit(authority.publicKey, market, taker.publicKey, 500n, 1_000_000n))
    .add(ixRegisterDeposit(authority.publicKey, market, authority.publicKey, 100n, 100_000n));
  const initSig = await sendAndConfirmTransaction(baseConn, initTx, [authority]);
  console.log("  Init + Deposit sig:", initSig);

  const m0 = await fetchMarket(baseConn, market);
  const bal0 = sumBalances(m0);
  console.log(
    `  Initial Base state: traders=${m0.numTraders} totalBase=${bal0.totalBase} totalQuote=${bal0.totalQuote}`,
  );
  assert(m0.numTraders === 4, `expected 4 traders, got ${m0.numTraders}`);
  assert(
    m0.traders[3]!.owner.equals(authority.publicKey),
    "Authority self-registration (resolveDup) failed to store exact authority pubkey!",
  );
  assert(bal0.totalBase === 2_600n && bal0.totalQuote === 2_100_000n, "initial balance mismatch");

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
  assert(fqdn.length > 0 && isAllowedErFqdn(fqdn), `Unexpected or missing ER FQDN: ${fqdn}`);
  console.log("  Router resolved allowlisted ER FQDN:", fqdn);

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

  // 5. Execute CLOB matching, Cancel-Maker STP, auth checks & 12-unique-tx burst on ER
  console.log("\n[5/7] Executing CLOB orders, sweeps, Cancel-Maker STP, auth checks & 12-tx burst on ER...");
  const erBlockhash = (await erConn.getLatestBlockhash("confirmed")).blockhash;
  const seqStart = (await fetchMarket(erConn, market)).seq;

  // 5a. Maker A Ask 100@105 (order #1), Maker B Ask 60@100 (order #2), Taker Bid 90@110 (2-level sweep)
  const r1 = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, 105n, 100n)),
    [makerA],
    erBlockhash,
  );
  console.log(`  MakerA Ask 100@105   -> ${r1.ms.toFixed(1)} ms | ${r1.cu ?? "?"} CU`);

  const r2 = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerB.publicKey, market, SIDE_ASK, 100n, 60n)),
    [makerB],
    erBlockhash,
  );
  console.log(`  MakerB Ask  60@100   -> ${r2.ms.toFixed(1)} ms | ${r2.cu ?? "?"} CU`);

  const r3 = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(taker.publicKey, market, SIDE_BID, 110n, 90n)),
    [taker],
    erBlockhash,
  );
  console.log(`  Taker  Bid  90@110   -> ${r3.ms.toFixed(1)} ms | ${r3.cu ?? "?"} CU (2-level sweep!)`);

  const mAfterSweep = await fetchMarket(erConn, market);
  const balAfterSweep = sumBalances(mAfterSweep);
  assert(balAfterSweep.totalBase === bal0.totalBase && balAfterSweep.totalQuote === bal0.totalQuote, "Conservation violated");
  assert(mAfterSweep.totalTrades === 2n, `Expected 2 trades, got ${mAfterSweep.totalTrades}`);
  const takerState = mAfterSweep.traders[2]!;
  assert(takerState.baseFree === 590n, `Taker base expected 590, got ${takerState.baseFree}`);
  assert(takerState.quoteFree === 1_000_000n - 9_150n, `Taker quote mismatch`);
  assert(takerState.quoteLocked === 0n, `Taker quoteLocked expected 0`);
  assert(mAfterSweep.orders.length === 1 && mAfterSweep.orders[0]!.remaining === 70n, "Expected MakerA 70 remaining");

  // 5b. Test Cancel-Maker STP: MakerA places Bid 10@110 against own resting Ask 70@105 (#1)
  //     Must cancel own Ask #1 and rest Bid 10@110 without creating a crossed book!
  const rStp = await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_BID, 110n, 10n)),
    [makerA],
    erBlockhash,
  );
  console.log(`  MakerA STP Bid@110   -> ${rStp.ms.toFixed(1)} ms | ${rStp.cu ?? "?"} CU (Cancel-Maker STP)`);
  const mAfterStp = await fetchMarket(erConn, market);
  assert(mAfterStp.orders.length === 1 && mAfterStp.orders[0]!.side === SIDE_BID, "Cancel-Maker STP failed to cancel self-ask!");
  assert(mAfterStp.traders[0]!.baseLocked === 0n, "MakerA baseLocked should be 0 after self-ask cancelled");

  // Cancel MakerA's resting bid (#3) to clear book
  const rCancel = await sendErTx(
    erConn,
    new Transaction().add(ixCancelOrder(makerA.publicKey, market, mAfterStp.orders[0]!.orderId)),
    [makerA],
    erBlockhash,
  );
  console.log(`  MakerA Cancel #3     -> ${rCancel.ms.toFixed(1)} ms | ${rCancel.cu ?? "?"} CU`);

  // 5c. Non-authority CommitMarket must fail cleanly (protects 10-commit quota!)
  const badCommit = new Transaction().add(ixCommitMarket(taker.publicKey, market));
  badCommit.feePayer = taker.publicKey;
  badCommit.recentBlockhash = erBlockhash;
  badCommit.sign(taker);
  const badCommitSim = await erConn.simulateTransaction(badCommit);
  assert(badCommitSim.value.err !== null, "Non-authority CommitMarket should have been rejected!");
  console.log(`  Non-authority Commit rejected cleanly (${JSON.stringify(badCommitSim.value.err)})`);

  // 5d. Unauthorized cancel must fail cleanly
  await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, 108n, 20n)),
    [makerA],
    erBlockhash,
  );
  const mForAuth = await fetchMarket(erConn, market);
  const makerOid = mForAuth.orders[0]!.orderId;
  const badCancel = new Transaction().add(ixCancelOrder(taker.publicKey, market, makerOid));
  badCancel.feePayer = taker.publicKey;
  badCancel.recentBlockhash = erBlockhash;
  badCancel.sign(taker);
  const badCancelSim = await erConn.simulateTransaction(badCancel);
  assert(badCancelSim.value.err !== null, "Unauthorized cancel should have been rejected!");
  console.log(`  Unauthorized cancel rejected cleanly (${JSON.stringify(badCancelSim.value.err)})`);
  await sendErTx(
    erConn,
    new Transaction().add(ixCancelOrder(makerA.publicKey, market, makerOid)),
    [makerA],
    erBlockhash,
  );

  // 5e. 12 strictly unique burst transactions on ER (distinct sigs + verified seq delta == 12!)
  const seqBeforeBurst = (await fetchMarket(erConn, market)).seq;
  console.log("\n  Running 12-tx strictly unique high-frequency burst on MagicBlock ER...");
  const burstSigs = new Set<string>();
  const latencies: number[] = [];
  const cus: number[] = [];
  for (let i = 0; i < 6; i++) {
    const px = 100n + BigInt(i);
    const qty = 10n + BigInt(i);
    const askRes = await sendErTx(
      erConn,
      new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, px, qty)),
      [makerA],
      erBlockhash,
    );
    burstSigs.add(askRes.sig);
    latencies.push(askRes.ms);
    if (askRes.cu) cus.push(askRes.cu);

    const bidRes = await sendErTx(
      erConn,
      new Transaction().add(ixPlaceOrder(taker.publicKey, market, SIDE_BID, px + 1n, qty)),
      [taker],
      erBlockhash,
    );
    burstSigs.add(bidRes.sig);
    latencies.push(bidRes.ms);
    if (bidRes.cu) cus.push(bidRes.cu);
  }
  const seqAfterBurst = (await fetchMarket(erConn, market)).seq;
  assert(burstSigs.size === 12, `Expected 12 unique burst sigs, got ${burstSigs.size}`);
  assert(seqAfterBurst - seqBeforeBurst === 12n, `Expected seq delta 12, got ${seqAfterBurst - seqBeforeBurst}`);

  latencies.sort((a, b) => a - b);
  const minMs = latencies[0] ?? 0;
  const p50 = latencies[Math.floor(latencies.length / 2)] ?? 0;
  const maxMs = latencies[latencies.length - 1] ?? 0;
  console.log(
    `  12/12 unique burst txs verified (seq +12): min=${minMs.toFixed(1)}ms p50=${p50.toFixed(1)}ms max=${maxMs.toFixed(1)}ms | avg CU=${cus.length ? Math.round(cus.reduce((a, b) => a + b, 0) / cus.length) : "?"}`,
  );

  // Leave 2 resting orders to prove orderbook state settles intact back to base
  await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerA.publicKey, market, SIDE_ASK, 104n, 25n)),
    [makerA],
    erBlockhash,
  );
  await sendErTx(
    erConn,
    new Transaction().add(ixPlaceOrder(makerB.publicKey, market, SIDE_BID, 98n, 20n)),
    [makerB],
    erBlockhash,
  );

  const mErFinal = await fetchMarket(erConn, market);
  const balErFinal = sumBalances(mErFinal);
  assert(balErFinal.totalBase === bal0.totalBase && balErFinal.totalQuote === bal0.totalQuote, "ER conservation failed");
  console.log(
    `  Final ER state: seq=${mErFinal.seq} (start=${seqStart}) trades=${mErFinal.totalTrades} baseVol=${mErFinal.totalBaseVol} quoteVol=${mErFinal.totalQuoteVol} resting=${mErFinal.orders.length}`,
  );

  // 6. Commit checkpoint on ER -> assert Base commitment signature confirmed on Base!
  console.log("\n[6/7] Scheduling authority-gated ScheduleIntentBundle Commit on ER...");
  const commitRes = await sendErTx(
    erConn,
    new Transaction().add(ixCommitMarket(authority.publicKey, market)),
    [authority],
  );
  console.log(`  ER Commit sig: ${commitRes.sig} (${commitRes.ms.toFixed(1)} ms)`);
  const baseCommitSig = await GetCommitmentSignature(commitRes.sig, erConn);
  assert(Boolean(baseCommitSig), "GetCommitmentSignature returned empty signature");
  const baseCommitConf = await baseConn.confirmTransaction(baseCommitSig, "confirmed");
  assert(baseCommitConf.value.err === null, `Base commit tx failed: ${JSON.stringify(baseCommitConf.value.err)}`);
  console.log("  Base Commit confirmed:", baseCommitSig);

  // 7. CommitAndUndelegate on ER -> verify Lean processUndelegation restores Market PDA on Base!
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

  console.log("\n=== FULL HARDENED E2E VERIFIED ON SOLANA DEVNET + MAGICBLOCK ER ===");
  console.log(
    `  Base settled state: owner=LeanCLOB seq=${mBaseSettled.seq} trades=${mBaseSettled.totalTrades} baseVol=${mBaseSettled.totalBaseVol} quoteVol=${mBaseSettled.totalQuoteVol}`,
  );
  console.log(
    `  Strict conservation verified: Base=${balBaseSettled.totalBase}/${bal0.totalBase}, Quote=${balBaseSettled.totalQuote}/${bal0.totalQuote}`,
  );
  console.log("  Resting orders preserved across undelegation:", mBaseSettled.orders.length);

  // Sweep leftover SOL from ephemeral authority back to master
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
