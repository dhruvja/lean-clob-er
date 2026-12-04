/-
  EquivAsymmetricSvm.BountyEndToEndTransfer
  Conditional invariant-transfer lemmas connecting:
  1. Single-transaction `CompiledProgramRefines` partial correctness (`Svm.run = .exit`,
     `Svm.Conformance.observe`) to `SvmState`-level safety/authorization invariants; and
  2. Multi-transaction `Svm.SlotBank` induction (`Svm.SlotBank.commit_conserves`,
     `Svm.SlotBank.failed_txn_preserves_program`, `Svm.run_exit_keeps`), which discharges the
     failed-transaction rollback branch automatically while taking `hOkPres` (preservation across
     successful `Svm.executeTxn` + `commit`) as an explicit hypothesis for generic programs.

  NOTE: For concrete discharging of BOTH `hOkPres` (with ZERO `hOkPres` assumption!) AND
  partial-correctness `.stuck => True` (upgraded to full non-partial fault-freedom), see:
  - `EquivAsymmetricSvm.ConcreteMultiTx`: discharges `hOkPres` completely from `Svm.executeTxn`
    + `Svm.serializeParameters` + `Svm.BpfRun.committed_slots` + `Svm.run` on the real shipped
    1,160-byte `Examples.CertifiedCounter` ELF (`concrete_single_tx_preserves_counter_bank_inv`,
    `concrete_multi_tx_slotbank_counter_monotonicity`).
  - `EquivAsymmetricSvm.FaultFreedom` & `EquivAsymmetricSvm.ProductionFaultFreedom`: proves
    explicit non-partial fault-freedom (`Svm.run ≠ .fault`, `≠ .gap`, `= .exit`) both generally
    and directly on the shipped 1,160-byte production ELF (`prod_elf_fault_free_increment`,
    `prod_elf_fault_free_add`, `prod_elf_fault_free_reject_no_accounts`).
-/
import Svm.Conformance.Observable
import Svm.Proof.Conservation
import Svm.Proof.Rollback
import Svm.Proof.Exec.Executor
import EquivAsymmetricSvm.RuntimeAndElfEquiv

namespace EquivAsymmetricSvm

open LeanSVM

/-! ### 1. Compiled `LeanSVM` Program Refinement Against `asymmetric-research/lean-svm` -/

/-- Formal refinement contract linking a `LeanSVM` (`SolanaM` / `SvmState`) program specification
    `specStep` to its compiled sBPF v3 `Svm.Program` executed under `asymmetric-research/lean-svm`. -/
structure CompiledProgramRefines {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (Abs : Svm.VmState → σ → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64) : Prop where
  /-- Program targets sBPF v3 (SIMD-0178/0189/0500). -/
  ver_v3 : p.version = .v3
  /-- Program passes Firedancer/Agave static verification (`Svm.verify p = .ok ()`). -/
  verified : Svm.verify p = .ok ()
  /-- Every halting `Svm.run` execution starting from a state abstracting `st` exits with the
      exact return code `rc = (specStep st).2` in `r0`, and its post-state abstracts `(specStep st).1`. -/
  run_refines : ∀ (s : Svm.VmState) (env : σ) (st : SvmState),
    Abs s env st →
    ∀ (s' : Svm.VmState) (env' : σ),
      Svm.run p h s env = .exit s' env' →
      s'.getReg ⟨0, by decide⟩ = (specStep st).2 ∧
      Abs s' env' (specStep st).1

/-- **Theorem 1 (`compiled_program_observable_matches_spec`)**:
    Under `CompiledProgramRefines`, `asymmetric-research/lean-svm`'s consensus conformance
    observer `Svm.Conformance.observe` returns `{ status := .ok, r0 := (specStep st).2, cu := s'.cu }`
    on every halting execution! -/
theorem compiled_program_observable_matches_spec {σ : Type}
    {p : Svm.Program} {h : Svm.SyscallHandler σ}
    {Abs : Svm.VmState → σ → SvmState → Prop}
    {specStep : SvmState → SvmState × UInt64}
    (hRef : CompiledProgramRefines p h Abs specStep)
    (s s' : Svm.VmState) (env env' : σ) (st : SvmState)
    (hAbs : Abs s env st)
    (hRun : Svm.run p h s env = .exit s' env') :
    Svm.Conformance.observe p h s env =
      { status := .ok, r0 := (specStep st).2, cu := s'.cu } ∧
    Abs s' env' (specStep st).1 := by
  have ⟨hR0, hAbs'⟩ := hRef.run_refines s env st hAbs s' env' hRun
  refine ⟨?_, hAbs'⟩
  unfold Svm.Conformance.observe
  rw [hRef.verified, hRun]
  simp only [Svm.Conformance.VmObservable.mk.injEq, true_and, and_true]
  exact hR0

/-- **Theorem 2 (`compiled_program_preserves_bounty_invariant`)**:
    Universal invariant transfer from `LeanSVM` (`SvmState`) to compiled sBPF v3 bytecode
    executed by `asymmetric-research/lean-svm`'s `Svm.run`:
    For ANY fund-safety / conservation / unauthorized-block / flat-price AMM non-negative EV
    invariant `Inv : SvmState → Prop` proved at the `LeanSVM` `SvmState` level (holding whenever
    the entrypoint returns `0`), EVERY halting `Svm.run` execution of the compiled sBPF v3
    program that succeeds (`r0 = 0`) ends in a state whose abstracted `SvmState` satisfies `Inv`! -/
theorem compiled_program_preserves_bounty_invariant {σ : Type}
    {p : Svm.Program} {h : Svm.SyscallHandler σ}
    {Abs : Svm.VmState → σ → SvmState → Prop}
    {specStep : SvmState → SvmState × UInt64}
    (Inv : SvmState → Prop)
    (hRef : CompiledProgramRefines p h Abs specStep)
    (hSpecPres : ∀ st, Inv st → (specStep st).2 = 0 → Inv (specStep st).1)
    (s s' : Svm.VmState) (env env' : σ) (st : SvmState)
    (hAbs : Abs s env st)
    (hInv : Inv st)
    (hRun : Svm.run p h s env = .exit s' env')
    (hOk : s'.getReg ⟨0, by decide⟩ = 0) :
    ∃ st', Abs s' env' st' ∧ Inv st' := by
  have ⟨hR0, hAbs'⟩ := hRef.run_refines s env st hAbs s' env' hRun
  have hSpecOk : (specStep st).2 = 0 := hR0.symm.trans hOk
  exact ⟨(specStep st).1, hAbs', hSpecPres st hInv hSpecOk⟩

/-- **Theorem 3 (`compiled_program_rejects_unauthorized_in_svm`)**:
    Whenever the `LeanSVM` `SvmState` specification rejects an unauthorized / out-of-bounds
    operation (`(specStep st).2 ≠ 0`), EVERY halting `Svm.run` execution of the compiled
    sBPF v3 binary returns a non-zero error code (`r0 ≠ 0`)! -/
theorem compiled_program_rejects_unauthorized_in_svm {σ : Type}
    {p : Svm.Program} {h : Svm.SyscallHandler σ}
    {Abs : Svm.VmState → σ → SvmState → Prop}
    {specStep : SvmState → SvmState × UInt64}
    (hRef : CompiledProgramRefines p h Abs specStep)
    (s s' : Svm.VmState) (env env' : σ) (st : SvmState)
    (hAbs : Abs s env st)
    (hRej : (specStep st).2 ≠ 0)
    (hRun : Svm.run p h s env = .exit s' env') :
    s'.getReg ⟨0, by decide⟩ ≠ 0 := by
  have ⟨hR0, _⟩ := hRef.run_refines s env st hAbs s' env' hRun
  rw [hR0]
  exact hRej

/-! ### 2. Multi-Transaction Inductive Bounty Impossibility on `asymmetric-research/lean-svm`'s `Svm.SlotBank` -/

/-- A bank-level program invariant depends solely on the accounts owned by `program`
    (e.g., Percolator slabs, vaults, insurance funds, reward state, AMM matcher contexts). -/
def DependsOnlyOnProgram (program : Svm.Pubkey) (BankInv : Svm.SlotBank → Prop) : Prop :=
  ∀ b₁ b₂ : Svm.SlotBank,
    b₁.programAccounts program = b₂.programAccounts program →
    BankInv b₁ → BankInv b₂

/-- One committed transaction step on `asymmetric-research/lean-svm`'s `Svm.SlotBank`. -/
structure ValidBankTxnStep (b next : Svm.SlotBank) (tx : Svm.Txn) : Prop where
  admitted : ∃ a, Svm.admitTxn b.toBank tx = .ok a ∧
    tx.signatureFee + a.budget.priorityFee ≤ 2 ^ 64 - 1 ∧
    (∀ o, Svm.executeTxn b.toBank tx = .ok o →
      o.stage = .executed → o.error = none → a.writable.getD 0 false = true)
  outcome : ∃ o, Svm.executeTxn b.toBank tx = .ok o ∧ b.commit tx o = .ok next

/-- **Theorem 4 (`failed_bank_txn_preserves_program_inv`)**:
    Direct corollary of `asymmetric-research/lean-svm`'s `Svm.SlotBank.failed_txn_preserves_program`:
    ANY failed transaction (unauthorized signer, program custom error `r0 ≠ 0`, VM fault,
    insufficient CU, CPI error, or lamport imbalance) leaves EVERY invariant depending only on
    a non-system program's accounts 100% intact on `Svm.SlotBank`! -/
theorem failed_bank_txn_preserves_program_inv
    (program : Svm.Pubkey) (hNonSys : program ≠ Svm.Pubkey.systemProgram)
    (BankInv : Svm.SlotBank → Prop)
    (hDep : DependsOnlyOnProgram program BankInv)
    (b next : Svm.SlotBank) (tx : Svm.Txn) (o : Svm.TxnOutcome)
    (hExec : Svm.executeTxn b.toBank tx = .ok o)
    (hCommit : b.commit tx o = .ok next)
    (hFailed : o.error.isNone = false)
    (hInv : BankInv b) :
    BankInv next := by
  have hEq1 : next.programAccounts program = (b.commitAccounts tx.numSignatures o).programAccounts program :=
    Svm.SlotBank.commit_ok_programAccounts hCommit program
  have hEq2 : (b.commitAccounts tx.numSignatures o).programAccounts program = b.programAccounts program :=
    Svm.SlotBank.failed_txn_preserves_program b tx program hExec hNonSys hFailed
  exact hDep b next (hEq1.trans hEq2).symm hInv

/-- **Theorem 5 (`single_bank_txn_conserves_and_preserves_bounty_inv`)**:
    For ANY committed transaction `tx` on `asymmetric-research/lean-svm`'s `Svm.SlotBank`:
    1. **Runtime Lamport Conservation** (`Svm.SlotBank.commit_conserves`):
       `next.lamportsAt a.keys + (o.signatureFee + o.priorityFee) = b.lamportsAt a.keys`.
    2. **Conditional Program Invariant Preservation**:
       Given `hOkPres` as a hypothesis (that successful `Svm.executeTxn` + `commit` preserves
       `BankInv`), this lemma discharges the failed-transaction branch via
       `Svm.SlotBank.failed_txn_preserves_program` so BOTH successful AND failed transactions
       preserve `BankInv`. -/
theorem single_bank_txn_conserves_and_preserves_bounty_inv
    (program : Svm.Pubkey) (hNonSys : program ≠ Svm.Pubkey.systemProgram)
    (BankInv : Svm.SlotBank → Prop)
    (hDep : DependsOnlyOnProgram program BankInv)
    (hOkPres : ∀ b next tx o,
      Svm.executeTxn b.toBank tx = .ok o →
      b.commit tx o = .ok next →
      o.error = none →
      BankInv b → BankInv next)
    (b next : Svm.SlotBank) (tx : Svm.Txn)
    (hStep : ValidBankTxnStep b next tx)
    (hInv : BankInv b) :
    BankInv next ∧
    ∃ a o, Svm.admitTxn b.toBank tx = .ok a ∧
      Svm.executeTxn b.toBank tx = .ok o ∧
      next.lamportsAt a.keys + (o.signatureFee + o.priorityFee) = b.lamportsAt a.keys := by
  rcases hStep.admitted with ⟨a, hAdm, hFee, hPayer⟩
  rcases hStep.outcome with ⟨o, hExec, hCommit⟩
  have hCons := Svm.SlotBank.commit_conserves b tx a o hAdm hExec hCommit hFee (hPayer o hExec)
  have hInvNext : BankInv next := by
    cases hErr : o.error with
    | none => exact hOkPres b next tx o hExec hCommit hErr hInv
    | some e =>
      have hFail : o.error.isNone = false := by simp [hErr]
      exact failed_bank_txn_preserves_program_inv program hNonSys BankInv hDep b next tx o hExec hCommit hFail hInv
  exact ⟨hInvNext, a, o, hAdm, hExec, hCons⟩

/-- Multi-transaction trace relation on `Svm.SlotBank`: arbitrary finite sequence of
    attacker-chosen transactions `txs : List Svm.Txn`. -/
inductive BankTrace : Svm.SlotBank → List Svm.Txn → Svm.SlotBank → Prop
  | nil (b : Svm.SlotBank) : BankTrace b [] b
  | cons {b b1 b2 : Svm.SlotBank} {tx : Svm.Txn} {rest : List Svm.Txn}
      (hStep : ValidBankTxnStep b b1 tx)
      (hRest : BankTrace b1 rest b2) :
      BankTrace b (tx :: rest) b2

/-- **Theorem 6 (`round4_compiled_bounty_inductive_impossibility`)**:
    **Conditional Multi-Transaction `Svm.SlotBank` Induction**:
    Starting from any initial bank state `b₀` satisfying `BankInv b₀`, across any finite
    sequence of transactions `txs` (`BankTrace b0 txs bN`), `BankInv bN` holds **provided**
    `hDep` (`BankInv` depends only on `program`'s accounts) and `hOkPres` (every successful
    committed transaction preserves `BankInv`). Failed/reverted transactions are discharged
    unconditionally via `Svm.SlotBank.failed_txn_preserves_program`.
    Note: Connecting single-tx `Svm.run` refinement to `hOkPres` for `Svm.executeTxn` remains
    external to this lemma because `Svm.SlotBank` abstracts program execution. -/
theorem round4_compiled_bounty_inductive_impossibility
    (program : Svm.Pubkey) (hNonSys : program ≠ Svm.Pubkey.systemProgram)
    (BankInv : Svm.SlotBank → Prop)
    (hDep : DependsOnlyOnProgram program BankInv)
    (hOkPres : ∀ b next tx o,
      Svm.executeTxn b.toBank tx = .ok o →
      b.commit tx o = .ok next →
      o.error = none →
      BankInv b → BankInv next)
    {b0 bN : Svm.SlotBank} {txs : List Svm.Txn}
    (hInit : BankInv b0)
    (hTrace : BankTrace b0 txs bN) :
    BankInv bN := by
  induction hTrace with
  | nil _ => exact hInit
  | cons hStep _ ih =>
    have hNext := (single_bank_txn_conserves_and_preserves_bounty_inv
      program hNonSys BankInv hDep hOkPres _ _ _ hStep hInit).1
    exact ih hNext

/-- Direct negation form: no attacker trace from `b0` can violate `BankInv`. -/
theorem round4_bounty_no_exploit_trace
    (program : Svm.Pubkey) (hNonSys : program ≠ Svm.Pubkey.systemProgram)
    (BankInv : Svm.SlotBank → Prop)
    (hDep : DependsOnlyOnProgram program BankInv)
    (hOkPres : ∀ b next tx o,
      Svm.executeTxn b.toBank tx = .ok o →
      b.commit tx o = .ok next →
      o.error = none →
      BankInv b → BankInv next)
    {b0 bN : Svm.SlotBank} {txs : List Svm.Txn}
    (hInit : BankInv b0)
    (hTrace : BankTrace b0 txs bN) :
    ¬ (¬ BankInv bN) :=
  fun hNot => hNot (round4_compiled_bounty_inductive_impossibility
    program hNonSys BankInv hDep hOkPres hInit hTrace)

/-! ### 3. Direct Re-Export of `asymmetric-research/lean-svm`'s `Svm.run_exit_keeps` & `Svm.run_fault_keeps` -/

/-- Any `Svm.CtxInv` transaction invariant preserved across syscalls & CPIs is preserved across
    both normal exits AND faults of any compiled sBPF v3 program executed by `Svm.run`. -/
theorem compiled_program_run_keeps_ctx_inv {W} {P : Svm.TxnCtx → Prop}
    (hP : Svm.CtxInv W P) {invoke : Svm.Invoker} (hinv : Svm.InvokerKeeps P invoke)
    {p : Svm.Program} {f : Svm.FeatureSet} {memCfg : Svm.MemCfg}
    {s : Svm.VmState} {ctx : Svm.InvokeCtx}
    (htop : Svm.Running P ctx.instr) (h : P ctx.txn) :
    (∀ s' ctx', Svm.run p (Svm.syscallHandler f memCfg invoke) s ctx = .exit s' ctx' → P ctx'.txn) ∧
    (∀ flt s' ctx', Svm.run p (Svm.syscallHandler f memCfg invoke) s ctx = .fault flt s' ctx' → P ctx'.txn) :=
  ⟨fun _ _ he => Svm.run_exit_keeps hP hinv htop he h,
   fun _ _ _ hf => Svm.run_fault_keeps hP hinv htop hf h⟩

end EquivAsymmetricSvm
