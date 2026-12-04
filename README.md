# LeanCLOB on MagicBlock Ephemeral Rollups

A formally verified, zero-heap Micro-CLOB matching engine written in pure **Lean 4**, compiled directly to a certified Solana **sBPF v3** ELF64 binary (19,144 bytes) via `lean-svm`, and running end-to-end on **MagicBlock Ephemeral Rollups**.

No Rust, no Anchor, no LLVM, no C runtime, no `sorry`.

## Verified Devnet Deployment & Benchmarks

- **Program ID (Solana Devnet)**: `GF5cfoVEv2295XBYNrcv1qTe7FMrWsm58PDjxLGZZnya`
- **Binary size**: `19,144 bytes` (`.text`: 18,808 B, `.rodata`: 0 B, heap: 0 B)
- **Compiler certification**: `certifyLoweredProg = true`, `validateOptProgram = true` (494 verified pass steps), `validateProgramRefinement = true` (0 unverified peephole rewrites)
- **Formal proofs**: 16 kernel-checked theorems in [`program/LeanCLOB/Proofs.lean`](program/LeanCLOB/Proofs.lean), strictly `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 bv_decide`)
- **Live ER execution (`devnet-as.magicblock.app`, 10 ms blocks)**:
  - Place resting order: **517–555 CU**
  - 2-level price-time sweep with price improvement: **1,093 CU**
  - Cancel resting order: **211 CU**
  - 12-tx burst: **78.3 ms min / 78.5 ms p50**, **600 avg CU**

### Live Devnet Lifecycle Proof

| Step | Layer | Signature |
|---|---|---|
| Init + Deposit (3 traders) | Devnet Base | `2QhRVmr7kXMykJxvphEihTygeEd5MkmVqpAzdoQo6UhH7ppA3DJ42XRiZGRXdqHhwi1DxmQybCRE6RpuaSC9ZbAU` |
| Delegate Market PDA | Devnet Base | `hiYKYXJt7L9EyfW84NXbBF3z68t3yRakSmfYMiJkNn9jEbwTFUbtftEVqUFMtmWv1bu8K2zE8Rb75iBVSGPh7gN` |
| Commit (`ScheduleIntentBundle`) | ER -> Base | `5xmy1rmej8mSp9MxZbyGxYR8vnKD5J32GnA8BPiJnpdAx6dKLhK4PANV3GyJ7WKhpCyzkHr1sjTNHoxnGpALxTfY` |
| CommitAndUndelegate + Lean `processUndelegation` callback | ER -> Base | `Houszva6wpJVgrVwoVyD8d75b6mXWR8r5ydrPG4BFxQTdYxrKsYnZzBxCpYfA5582mHNLDB2vZCvtnsa3ZkrQR8` |

## What Is Proved (0 `sorry`)

- **Strict balance conservation** (`bid_fill_conserves_base_and_quote`, `ask_fill_conserves_base_and_quote`, `lock_conserves_balances`, `unlock_conserves_balances`): total `base_free + base_locked` and `quote_free + quote_locked` across all traders never drift by even 1 unit.
- **Exact price improvement** (`bid_fill_price_improvement_exact`): crossing bids execute at the resting maker's price and refund `(takerPrice - makerPrice) * fillQty` to the taker.
- **Partial-fill solvency & cancel roundtrip** (`bid_fill_preserves_remaining_collateral_solvency`, `cancel_after_lock_exact_roundtrip`).
- **Deterministic FIFO price-time priority** (`canMatch_bid_iff`, `canMatch_ask_iff`, `isBetterMatch_irrefl`, `isBetterMatch_trans`).
- **Direct `SolanaM` / `SvmState` reject safety** (`placeOrder_rejects_non_signer`, `placeOrder_rejects_wrong_owner`, `placeOrder_rejects_invalid_side`, `placeOrder_rejects_zero_price`, `cancelOrder_rejects_non_signer`): invalid calls reject with zero VM memory mutation.

## Project Layout

- [`lean-svm/`](lean-svm/) — `aeyakovenko/lean-svm` plus `sysTryFindProgramAddress` (`sol_try_find_program_address`) support.
- [`program/LeanCLOB/MagicBlock.lean`](program/LeanCLOB/MagicBlock.lean) — Reusable zero-heap MagicBlock Ephemeral Rollups bindings in Lean 4 (`delegateAccount2Seed`, `scheduleIntentSingle` via `ScheduleIntentBundle` variant 11, `processUndelegation` callback, integer `rentMinimumBalance`).
- [`program/LeanCLOB/Market.lean`](program/LeanCLOB/Market.lean) — Single-PDA 1,280-byte Micro-CLOB matching engine with self-trade prevention and price-time priority.
- [`program/LeanCLOB/Proofs.lean`](program/LeanCLOB/Proofs.lean) — 16 kernel-checked Lean 4 theorems.
- [`client/src/e2e.ts`](client/src/e2e.ts) — Full 7-step devnet + MagicBlock ER E2E test.
- [`client/src/demo-server.ts`](client/src/demo-server.ts) & [`client/public/index.html`](client/public/index.html) — Live web terminal for recording demos.

## Build, Verify & Run

```bash
# 1. Build Lean proofs & compile certified sBPF v3 .so
cd program
lake build
lake exe build-clob LeanCLOB LeanCLOB.entrypoint build/lean_clob.so

# 2. Deploy to Solana Devnet (requires Solana CLI >= 4.1 for sBPF v3)
solana program deploy build/lean_clob.so --url https://api.devnet.solana.com

# 3. Run full 7-step Devnet + MagicBlock ER E2E test
cd ../client
bun install
bun run e2e

# 4. Launch live trading terminal UI locally (http://localhost:3456)
bun run dev

# 5. Build static bundle for Vercel (Root Directory: client, Preset: Vite, Output: dist)
bun run build
```

### Deploying the live demo to Vercel

- **Root Directory**: `client`
- **Framework Preset**: `Vite`
- **Build Command**: `vite build`
- **Output Directory**: `dist`
- **Environment Variable (recommended)**: `DEVNET_FUNDER_SECRET` (JSON byte array of a devnet-only wallet) so `/api/fund` sends `0.05 SOL` instantly without hitting public Devnet faucet rate limits.

## Disclaimer

Experimental research prototype built on `aeyakovenko/lean-svm`. Not audited for mainnet custody.
