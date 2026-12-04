# LeanCLOB on MagicBlock Ephemeral Rollups

A formally verified, zero-heap Micro-CLOB matching engine written in pure **Lean 4**, compiled directly to a certified Solana **sBPF v3** ELF64 binary (24,320 bytes) via `lean-svm`, and running end-to-end on **MagicBlock Ephemeral Rollups**.

No Rust, no Anchor, no LLVM, no C runtime, no `sorry`.

## Verified Devnet deployment and benchmarks

- **Program ID (Solana Devnet)**: `GF5cfoVEv2295XBYNrcv1qTe7FMrWsm58PDjxLGZZnya`
- **Binary size**: `24,320 bytes` (`.text`: 23,984 B, `.rodata`: 0 B, heap: 0 B)
- **Binary sha256 (verified bit-for-bit against Devnet via `solana program dump`)**: `213f92cff74355e89d967a1674239e806f5d724fb4ea217abdca93b84ada7534`
- **Compiler certification**: `certifyLoweredProg = true`, `validateOptProgram = true` (485 verified pass steps), `validateProgramRefinement = true` (0 unverified peephole rewrites)
- **Formal proofs**: 20 kernel-checked theorems in [`program/LeanCLOB/Proofs.lean`](program/LeanCLOB/Proofs.lean), strictly `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 bv_decide`)
- **Live ER execution (`devnet-as.magicblock.app`, 10 ms blocks)**:
  - Place resting order: **897 to 935 CU**
  - 2-level price-time sweep with price improvement: **1,244 CU**
  - Cancel-Maker self-trade prevention: **1,188 CU**
  - Cancel resting order: **386 CU**
  - 12-tx strictly unique burst (`seq + 12`): **78.5 ms min / 78.9 ms p50**, **868 avg CU**

### Live Devnet lifecycle proof

| Step | Layer | Signature |
|---|---|---|
| Deploy hardened binary | Devnet Base | `5UMbazczMLGwWmB5Ac5Rz8G1EfgmNKSXj2nRLo3Ko9xLr58nShHwx474mZLAobfkFBopMcD2iAP5zMhdcDreM3Pt` |
| Init + Deposit (4 traders, incl. authority self-register) | Devnet Base | `486X8JVMWzQMEKUK21DN8GQxiu7i4wnHV35ohbZQXo2r5wVHCRatGg66VNdkbhopGeQddarwy6ruHZjx7EU3fejc` |
| Delegate Market PDA | Devnet Base | `cZQHmoooZ61zRqB2tKPe1UACM9iF1hmcgpm4SoRY5HaaxKNug96A7XAAm7cazeSkZ9EnQEMv2hAsbwo35MsMVFe` |
| Commit (`ScheduleIntentBundle`, authority-gated) | ER | `5P3PZYmLNipyToqQmgz9mByaP7bzNMDaFcfh6hr3qUN4Xx2neqAfxMwUpAyVywWV6SQxPEXEZLUREgaoo6bSysAa` |
| Commit confirmation | Devnet Base | `2Ko5maDxkuZ7f5LVAftUVBvQi2vjMyg131T8JVse289G29dXo6P6aum8BDdLirfoseP6aCDF2MgiZnpDkPerA6yK` |
| CommitAndUndelegate + Lean `processUndelegation` callback | ER -> Base | `5MJiGhfpeEhbjTgY7nwQctMdrTfsGkb6G489VjQbgfHQNPdW3dUS9uuGE638pZHX5jzF1t818XrYSE5xdYZnn3zy` |

## What is proved (20 theorems, 0 `sorry`)

1. **Pure `Nat` accounting model (7 theorems)**:
   - Strict supply conservation across fills, locks, and unlocks (`bid_fill_conserves_base_and_quote`, `ask_fill_conserves_base_and_quote`, `lock_conserves_balances`, `unlock_conserves_balances`).
   - Exact price improvement refund (`bid_fill_price_improvement_exact`), remaining collateral solvency (`bid_fill_preserves_remaining_collateral_solvency`), and lock/cancel roundtrip (`cancel_after_lock_exact_roundtrip`).
2. **Compiled on-chain matching comparators (4 theorems)**:
   - Crossing conditions (`canMatch_bid_iff`, `canMatch_ask_iff`) and strict FIFO price-time order (`isBetterMatch_irrefl`, `isBetterMatch_trans`) proved directly on `Market.canMatch` and `Market.isBetterMatch`.
3. **Direct `SolanaM` / `SvmState` pre-write guards (9 theorems)**:
   - Duplicate-market rejection (`placeOrder_rejects_dup_market`), signer checks (`placeOrder_rejects_non_signer`, `cancelOrder_rejects_non_signer`), full 4-word owner check (`placeOrder_rejects_wrong_owner`), side/price/quantity validation (`placeOrder_rejects_invalid_side`, `placeOrder_rejects_zero_price`, `placeOrder_rejects_zero_qty`), `UInt64` notional overflow rejection (`placeOrder_rejects_notional_overflow`), and authority-only commit gating (`commitMarket_rejects_non_authority`).
   - These reject before any VM memory write. Failures deeper in the matching loop rely on Solana's runtime atomic transaction rollback.

### Trusted computing base

The `lean-svm` compiler certifies IR lowering, optimization passes, and sBPF v3 bytecode refinement from `LeanSVM`'s IR. Translating Lean LCNF to IR, the `SvmState` syscall semantics, and the Solana validator host runtime remain part of the trusted computing base.

## Project layout

- [`lean-svm/`](lean-svm/): `aeyakovenko/lean-svm` plus `sysTryFindProgramAddress` (`sol_try_find_program_address`) with Ed25519 off-curve bump search and seed validation.
- [`patches/lean-svm-try-find-pda.patch`](patches/lean-svm-try-find-pda.patch): Minimal unified patch against upstream `aeyakovenko/lean-svm`.
- [`program/LeanCLOB/MagicBlock.lean`](program/LeanCLOB/MagicBlock.lean): Reusable zero-heap MagicBlock Ephemeral Rollups bindings in Lean 4 (`delegateAccount2Seed` with pre-funding-safe `Allocate`+`Assign`, `scheduleIntentSingle` via `ScheduleIntentBundle` variant 11, `processUndelegation` callback, integer `rentMinimumBalance`).
- [`program/LeanCLOB/Market.lean`](program/LeanCLOB/Market.lean): Single-PDA 1,280-byte Micro-CLOB matching engine with Cancel-Maker self-trade prevention, per-trader active order cap, duplicate-account guards, canonical PDA verification, and authority-gated ER commits.
- [`program/LeanCLOB/Proofs.lean`](program/LeanCLOB/Proofs.lean): 20 kernel-checked Lean 4 theorems.
- [`client/src/e2e.ts`](client/src/e2e.ts): Full 7-step Devnet + MagicBlock ER E2E test with `solana program dump` sha256 verification.
- [`client/index.html`](client/index.html), [`client/src/main.ts`](client/src/main.ts), [`client/api/fund.ts`](client/api/fund.ts), [`client/vite.config.ts`](client/vite.config.ts): Vercel-ready Vite 8 trading terminal UI.

## Build, verify, and run

```bash
# 1. Build Lean proofs and compile certified sBPF v3 .so
cd program
lake build
lake exe build-clob LeanCLOB LeanCLOB.entrypoint build/lean_clob.so

# 2. Deploy to Solana Devnet (requires Solana CLI >= 4.1 for sBPF v3)
solana program deploy build/lean_clob.so --url https://api.devnet.solana.com

# 3. Run full 7-step Devnet + MagicBlock ER E2E test
cd ../client
bun install
bun run e2e

# 4. Launch live trading terminal UI locally (binds 127.0.0.1:3456 by default)
bun run dev

# 5. Build static bundle for Vercel (Root Directory: client, Preset: Vite, Output: dist)
bun run build
```

### Deploying the live demo to Vercel

- **Root Directory**: `client`
- **Framework Preset**: `Vite`
- **Build Command**: `vite build`
- **Output Directory**: `dist`
- **Environment variables**:
  - `DEVNET_FUNDER_SECRET` (recommended): JSON byte array of a dedicated devnet-only wallet so `/api/fund` sends `0.05 SOL` without hitting public Devnet faucet limits.
  - `ALLOWED_ORIGIN` (optional): restrict `/api/fund` to your deployed Vercel origin.

## Disclaimer

Experimental research prototype built on `aeyakovenko/lean-svm`. Market deposits are internal ledger balances (not SPL token vaults), and the prototype is not audited for mainnet custody.
