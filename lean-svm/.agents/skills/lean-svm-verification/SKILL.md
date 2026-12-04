---
name: lean-svm-verification
description: >-
  Formal verification methodology and `LeanSVM.Verify` proof toolkit guide for
  Solana programs written in Lean 4 with `lean-svm`. Activate whenever writing,
  architecting, reviewing, or refactoring formal proofs for a `lean-svm` Solana
  program (e.g., DeFi protocols, vaults, AMMs, lending markets, escrows) to
  structure succinct, non-circular, kernel-pure proofs using `Std.Do`/`mvcgen`,
  `WritesWithin`/`ReadsWithin` footprints, `ValidSerializedInput`, `FieldSpan`
  disjointness, enforced CPI isolation, Account-Database `ChainTrace`, and
  `VaultLedgerTrace`.
---

# `lean-svm` Formal Verification Methodology & Proof Toolkit

Write **succinct, non-circular, fast-checking, pure-kernel Lean 4 proofs** directly over real `SolanaM` handlers (`Program.dispatch`), using `LeanSVM.Verify` instead of ad-hoc memory/monad boilerplate.

---

## 1. Non-Negotiable Anti-Circularity & Proof-Hygiene Rules

Apply these rules at **every** verification step:

1. **Minimal, auditable TCB (`Assumptions.lean`):** Hypotheses may ONLY be:
   - runtime-enforced SVM rules (account ownership, signers, writable flags, CPI privileges, SHA-256 PDA derivation, serialized input layout, atomic tx revert), and
   - named deployment facts (checked against mainnet state by a script: e.g., admin keys burned/zero, mint is classic SPL Token v1, immutable fee vaults).
   Keep all assumptions in a single `Assumptions.lean` file with a one-line justification each.
2. **Before naming an assumption, try to prove its negation:** A hypothesis that is false makes every theorem using it vacuous! For example, global SHA-256 PDA injectivity over infinite `List UInt8` is **provably false** by pigeonhole (`LeanSVM.Verify.not_global_pda_injective`). Always prefer finite computable distinctness (`PdaListDistinct`), Ed25519 curve separation (`IsOffCurvePda`), or fixed-target second-preimage resistance (`PdaTargetSeedUnique`).
3. **NEVER put conclusions in a step relation or `Valid` structure:** If a `Valid` struct or step inductive contains a field named `*Pres`, `*Bound`, or `*Delta`, the proof is circular. Every handler preservation property MUST be **proved** from the real `SolanaM` code.
4. **Compute ledger & spec values deterministically from state:** Never pass caller-chosen free variables for PnL, fees, balances, or vault deltas. Read actual SPL balances via `splBalance s vaultTok` or `ChainAcct.splAmount`.
5. **Never silently restrict the adversary:** Do not freeze prices, assume idle users, or fix position sets unless the restriction is explicitly named in the theorem identifier and docstring.
6. **Non-vacuity witness at every layer:** Always include a concrete witness running the *real* `dispatch` / handlers from a reachable genesis state (e.g., `init → deposit → trade → withdraw`, plus an unauthorized tx reverting atomically) — never use `fun _ => pure ()`.
7. **Strict pure-kernel axiom census:** Run `Lean.collectAxioms` on every headline theorem. Target **strictly `[propext, Classical.choice, Quot.sound]` ONLY** — 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 custom axioms.
8. **Keep proofs fast and small:**
   - **Never raise `maxHeartbeats` or `maxRecDepth` above defaults.** If a proof needs more, split it or use `mvcgen` + `WritesWithin`.
   - Target **<5 s per lemma**, **<30 s per file**, one file per headline theorem + `Assumptions.lean` + `Composition.lean`.
   - Prefer `mvcgen` (`LeanSVM.Verify.Specs`) + write footprints (`WritesWithin`) + `FieldSpan` `decide` over manual `bind_ok_elim` chains and per-field frame lemmas.

### Proof-Driven Development (PDD) for ALL Smart Contract Bug Fixes

Apply this workflow to **ALL** smart contract bug fixes (and formal model fixes) — **both internally discovered AND especially externally reported** (NEVER trust external reporter patches without independent audit!):

1. **Independently audit from first principles:** Analyze the root cause and check for griefing, DoS, account aliasing, rounding, and cross-instruction edge cases. Never blindly apply an external patch.
2. **Prove the bug first:** Construct a concrete Lean counterexample / refutation theorem (e.g., an exploit witness violating the invariant, or `not_global_pda_injective` refuting a false assumption) AND a failing LiteSVM/sBPF exploit test reproducing the exact violation on the unfixed code.
3. **Implement the minimal clean-room fix:** Fix the root cause cleanly while preserving on-chain ABI compatibility where possible.
4. **Prove the invariant on the fixed code & re-run the exploit test:** Prove the safety/conservation invariant (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) on the fixed code and confirm the exact same LiteSVM/sBPF exploit test now rejects cleanly!

---

## 2. ROI-Ordered Solana Verification Checklist (13 Steps)

Work top-to-bottom. **Steps 1–6** catch the vast majority of real-world Solana exploits and should be done for every program. **Steps 7–9** complete the safety story. **Steps 10–13** add user-level bounds, liveness, and binary-level assurance.

| Priority | Step | What to Prove (Over Real `dispatch` / Handlers) | Key `LeanSVM.Verify` Tool |
|---|---|---|---|
| **Core (Do Always)** | **1. Dispatch completeness & admin surface** | Every opcode enumerated; unknown/short input errors cleanly; every privileged op is key-gated or always fails when admin key is zero. | `dispatchTag_preserves_of_handlers`, `parseAndDispatch_preserves` |
| **Core** | **2. Authorization** | Every write to a user-owned record requires that owner's signature (or an explicitly permissionless spec condition like unhealthy liquidation / stale wind-down). | `requireSigner_spec`, `requireKeyEq_spec`, `mvcgen` |
| **Core** | **3. Account validation & binding** | Owner program, discriminator/magic, exact size (`==`), canonical PDA bump & seeds, `has_one` cross-links, token mint/owner/program pinning, writable non-aliasing — **prove what the compared keys actually are**, not merely that a check ran. | `ValidSerializedInput`, `serializeTx_valid_input`, `slots_disjoint`, `data_disjoint`, `PdaListDistinct`, `PdaTargetSeedUnique`, `IsOffCurvePda` |
| **Core** | **4. CPI safety** | Every CPI target program ID pinned; PDA signer seeds match intended authority (unsigned CPIs pass no seeds); source/dest/amount bound to validated accounts; untrusted callees cannot touch our accounts. | `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data`, `defaultCpiHandler_*_ok` (incl. `TransferChecked`, `InitializeAccount3`) |
| **Core** | **5. Arithmetic & rounding** | Zero unchecked overflow/underflow/div-by-zero/truncating casts; **every rounding favors the protocol** (one lemma per `mulDiv64` / `mulDiv64Ceil` site). | `checked{Add,Sub,Mul}64_spec`, `mulDiv64_spec`, `mulDiv64Ceil_spec`, `mulDiv64_exists_ok_iff` |
| **Core** | **6. Per-handler conservation (prices free)** | For every opcode: `Δ(splBalance vaultTok) = Δ(internal accounting)` and stock equation (e.g., `C+I+R+S+F ≤ V`) holds with oracle prices unconstrained. | `WritesWithin`, `VaultLedgerTrace`, `vaultLedger_of_splTransferChecked_{credit,debit}`, `vault_delta_eq_signed_transfers` |
| **Safety** | **7. Account lifecycle** | Init-once (from dirty memory); close writes permanent nonzero tombstone + zeroes body + drains lamports (no same-tx revival); realloc preserves layout. | `CPI.zeroWords_exact`, `WritesWithin.zeroWords`, `defaultCpiHandler_splInitializeAccount3_ok`, `FieldSpan` |
| **Safety** | **8. Oracle authenticity (DeFi)** | Feed owner & feed ID pinned; staleness, confidence, and clamp (`maxMoveBps`) enforced; stale oracle blocks risky ops while permitting exits. | `requireKeyEq_spec`, `getClockSlot_spec`, `ReadsWithin` |
| **Safety** | **9. Trace-level invariants & authorization** | Solvency against real `ChainAcct.splAmount` AND non-signer authorization hold across arbitrary interleaved target txs (with unforgeable on-curve `signers`), slot ticks, oracle updates, and unsolicited SPL donations (`V ≤ splAmount`). | `Chain`, `serializeTx_valid_input`, `serializeTx_isSigner_iff`, `ChainStep`, `ChainTrace`, `chainTrace_preserves`, `externalTx_pda_vault_non_debit` |
| **User / Liveness** | **10. Non-signer loss bounds** | Without owner's signature, user claim drops ONLY via spec mechanisms (PnL, funding, unhealthy liquidation, pro-rata ADL); idle-user immunity & cross-market non-interference. | `serializeTx_isSigner_iff`, `ReadsWithin.cross_market_noninterference`, `forRange_invariant` |
| **User / Liveness** | **11. Signed-tx bounds & economic spec** | Signed trade loses at most declared limits over the whole handler; LP share mint/redeem favors vault; insurance fronting bounded. | `mvcgen`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec` |
| **User / Liveness** | **12. Liveness & DoS** | Single-signer exit succeeds with bounded CUs/accounts in any honest-leader slot; no state reachable during censorship blocks later exit; exits never fault. | `*_succeeds` specs, `defaultCpiHandler_*_succeeds`, `validateCfgRefinement_fault_free_halted` |
| **Binary** | **13. Binary-level assurance** | Certify production pipeline via `lean-svm certify` (or prove over `Svm.step`); pin `.so` SHA-256 and reproducible build command. | `lean-svm certify`, `validateProgramRefinement`, `EquivAsymmetricSvm` |

### Adversarial Minority Leader Model (DeFi Protocols: `K = 4` Slots)

A minority block producer controls 4 consecutive slots per rotation and can reorder, bundle, sandwich oracle updates, **censor** cranks/exits/oracle pushes, and skip slots (but cannot forge signatures, break atomicity, or arbitrarily jump consensus slots):

- **Safety theorems (Steps 1–9)** require **no change** as long as `ChainStep.tick` allows arbitrary slot jumps (`c.slot ≤ c'.slot`) and `externalTx` allows skipped oracle updates and arbitrary external account mutations (both built into `LeanSVM.Verify.World`).
- **K-slot oracle blackout bound (`T7`):** Prove via `Nat` arithmetic over clamp/margin parameters (`maxMoveBps` compounded over `K + 1 = 5` slots, `mmBps + maxMoveBps ≤ imBps`, `liqFeeBps ≤ mmBps`) + Step 8 frame that no healthy portfolio goes bankrupt within a `K`-slot blackout (`shortfall = 0`).
- **Toxic / informed flow edge bound (`T8`):** For AMMs/matchers, bound taker edge per fill and per window by `maxInv · max(0, Δ_max(maxFeedAge + K) − confPad − baseSpread)` using worst-of-two reference prices (`max(markP, feedP) + confPad` / `min(markP, feedP) − confPad`).
- **Censorship-resilient liveness:** State liveness as *"succeeds in any slot with an honest leader; no state reachable during censorship causes the exit to expire or reset cooldowns."*

---

## 3. Using `LeanSVM.Verify` (Succinct Proof Patterns)

Import the entire verification toolkit with a single line:

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify Std.Do
```

### 3.1 Replace `bind_ok_elim` Chains with `Std.Do` / `mvcgen`

Every `SolanaM` primitive (`loadU*`, `storeU*`, `checkedAdd64`, `checkedSub64`, `checkedMul64`, `Math.mulDiv64`, `Math.mulDiv64Ceil`, `pubkeyEq`, `pubkeyCopy`, `requireSigner`, `requireWritable`, `requireNonDup`, `requireKeyEq`, `requireKeyNe`, `addU64At`, `subU64At`, `stackAlloc`, `getClockSlot`, `AccountView.*`) has a registered `@[spec]` Hoare triple in `LeanSVM.Verify.Specs`:

```lean
set_option linter.deprecated.syntax false in
theorem withdraw_guard_spec (ownerAcc vaultAcc : AccountView) (expectedOwner delta : UInt64)
    (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      (do
        requireSigner ownerAcc
        requireWritable vaultAcc
        requireKeyEq (AccountView.keyPtr ownerAcc) expectedOwner
        subU64At vaultAcc 88 delta)
    ⦃post⟨fun r s => ⌜s0.readU8 (ownerAcc + ABI.accIsSignerOffset) ≠ 0 ∧
                      s0.readU8 (vaultAcc + ABI.accIsWritableOffset) ≠ 0 ∧
                      readPubkey s0 (AccountView.keyPtr ownerAcc) = readPubkey s0 expectedOwner ∧
                      r.toNat = (s0.readU64 (vaultAcc + 88)).toNat - delta.toNat ∧
                      s = s0.writeU64 (vaultAcc + 88) r⌝,
          fun _ s => ⌜s = s0⌝⟩⦄ := by
  mvcgen
  all_goals simp_all [ExceptConds.entails, SPred.entails]
```

*(Note: in Lean 4.36, `mvcgen` emits a syntax deprecation warning while `vcgen` is still experimental; place `set_option linter.deprecated.syntax false in` directly above theorems using `mvcgen` for 0 warnings.)*

### 3.2 Replace Per-Field Frame Lemmas with `WritesWithin` + `FieldSpan`

1. Prove `WritesWithin (inSpan (AccountView.dataPtr acc) size) myHandler` once using combinators (`WritesWithin.bind`, `WritesWithin.of_pureM_any`, `WritesWithin.storeU64`, `WritesWithin.addU64At`, etc.).
2. Preserve ANY untouched account/field in 1 line via `WritesWithin.readU64_disjoint_span` / `WritesWithin.readPubkey_disjoint_span`.
3. For intra-struct fields at constant offsets, declare a `List FieldSpan`, prove `StructLayout.pairwiseDisjoint myLayout = true := by decide`, and discharge read-over-write goals in 1 line via `readU64_writeU64_field_disj` (passing `by decide` for `FieldSpan.disjoint`).

### 3.3 Module Map & Full API Reference

See [`references/api-cheatsheet.md`](references/api-cheatsheet.md) for the complete symbol-by-symbol API reference across all 7 modules:
- `LeanSVM.Verify.Memory` — `Pubkey`, SPL Token v1 constants/accessors, `inSpan`/`spansDisjoint`/`memEqRange`/`memEqOutside`, stack discipline.
- `LeanSVM.Verify.Pure` — `PureM` combinators & instances for all read-only primitives & `Input.parse*`.
- `LeanSVM.Verify.Specs` — `LawfulMonad SolanaM`, `WP`/`WPMonad`, `_ok_iff`/`_succeeds`, `@[spec]` triples.
- `LeanSVM.Verify.Footprint` — `WritesWithin`, `ReadsWithin`, `cross_market_noninterference`, `forRange`/`forRange_triple`/`forU64`/`natCountdown_invariant`.
- `LeanSVM.Verify.Layout` — `ValidSerializedInput`, `slots_disjoint`, `data_disjoint`, `parse1..8_valid`, `requireNonDup_at`, `FieldSpan`/`StructLayout`.
- `LeanSVM.Verify.Cpi` — `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data`, `defaultCpiHandler_*_{ok,succeeds}` (incl. `splTransferChecked`, `splInitializeAccount3`, `systemTransfer`, `systemAllocate`, `systemAssign`), `not_global_pda_injective`, `PdaListDistinct`/`pdaListDistinct_sound`, `PdaTargetSeedUnique`/`pda3_target_seed_unique`, `IsOffCurvePda`/`offCurve_ne_onCurve`/`offCurve_not_in_signers`.
- `LeanSVM.Verify.World` — `executeTxn`, `dispatchTag_preserves_of_handlers`, Account-Database `Chain`/`ChainAcct`/`TxAccMeta`/`serializeTx`/`serializeTx_valid_input`/`serializeTx_isSigner_iff`/`commitTx`/`executeChainTxn`/`ChainStep`/`ChainTrace`/`chainTrace_preserves`/`externalTx_pda_vault_non_debit`, `VaultLedgerTrace`/`vaultLedger_of_splTransferChecked_{credit,debit}`/`vault_delta_eq_signed_transfers`.

---

## 4. Verification & Audit Runbook

Run all four checks before merging any proof PR:

```bash
# 1. Clean build (must have 0 errors, 0 warnings, 0 sorry)
lake build

# 2. Axiom census (must report 0 violations outside [propext, Classical.choice, Quot.sound])
lake env lean --stdin <<'EOF'
import MyProtocol.Composition
import Lean
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    if n.toString.startsWith "MyProtocol." then
      if let .thmInfo _ := info then
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then throwError s!"Disallowed axioms in {n}: {extra}"
  IO.println "Axiom census PASSED (strictly [propext, Classical.choice, Quot.sound])"
EOF

# 3. Per-file / per-lemma timing check (target <5s/lemma, <30s/file)
lake env lean -Dprofiler=true MyProtocol/T1Conservation.lean

# 4. Certified sBPF v3 ELF build + LiteSVM adversarial tests
lake exe lean-svm certify MyProtocol MyProtocol.entrypoint
lake exe lean-svm build MyProtocol MyProtocol.entrypoint -o target/my_protocol.so --certify
```
