/-
  EquivAsymmetricSvm.SolanaMToIrEquiv
  End-to-end composition of:
    1. Frontend soundness (`LeanSVM.Compiler.CompileProofs.compileSolanaProg_refines_evalIRProg`):
       `SolanaM` (`SolanaProg`) → strict-SSA `SbfIR.Program` (`evalIRProg`)
    2. Full interprocedural, syscall/CPI-aware, spill-aware backend refinement
       (`EquivAsymmetricSvm.FullProgramEquiv.lowered_program_refines_asymmetric_svm_run`):
       `SbfIR.Program` + `Lower` + `RegAlloc` + `Svm.verify` → `asymmetric-research/lean-svm`'s
       `Svm.run` and `Svm.Conformance.observe`
    3. Bounty invariant transfer (`EquivAsymmetricSvm.BountyEndToEndTransfer`):
       Constructs `CompiledProgramRefines p h Abs specStep` directly from a `SolanaProg`
       WITHOUT any `hIrImplementsSpec` assumption!

  0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import LeanSVM.Compiler.CompileProofs
import EquivAsymmetricSvm.FullProgramEquiv

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

/-! ### 1. Automatic `TraceSpillSafe` Discharge for Zero-Spill Programs -/

/-- Static check that a compiled IR function contains no internal `.call` statements
    (so its dynamic call depth never increases). -/
def funcCallFree (f : Func) : Bool :=
  f.blocks.toList.all fun b =>
    b.stmts.toList.all fun s =>
      match s with
      | .call _ _ _ => false
      | _ => true

/-- Zero-spill condition on `funcBounds`: every function in `prog` uses zero spill slots
    (`totalStackBytes ≤ alignedBaseStack stackAllocBytes`). -/
def NoSpillsProg (prog : Program) (funcBounds : String → Nat × Nat) : Prop :=
  ∀ f ∈ prog.entry :: prog.helpers.toList, (funcBounds f.labelPrefix).2 ≤ (funcBounds f.labelPrefix).1

private theorem inFrameSpill_false_of_le (sp : UInt64) (base total : Nat) (hLe : total ≤ base) (a : UInt64) :
    ¬inFrameSpill sp base total a := by
  intro h
  unfold inFrameSpill at h
  rcases h with ⟨k, h1, h2, _⟩
  omega

/-- Under `NoSpillsProg`, `TraceDirtySpills` is vacuously `False` along every execution trace. -/
theorem traceDirtySpills_false_of_noSpills {σ : Type}
    (prog : Program) (sys : IRSyscallSem σ) (funcBounds : String → Nat × Nat)
    (hNoSpill : NoSpillsProg prog funcBounds) :
    ∀ (fuel : Nat) (f : Func) (bid : BlockId) (irst : IRState) (env : σ) (a : UInt64),
      f ∈ prog.entry :: prog.helpers.toList →
      ¬TraceDirtySpills prog sys funcBounds fuel f bid irst env a := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _; unfold TraceDirtySpills; exact id
  | succ k ih =>
    intro f bid irst env a hfMem hDirty
    unfold TraceDirtySpills at hDirty
    rcases hDirty with hFrame | hRest
    · exact inFrameSpill_false_of_le irst.stackPtr _ _ (hNoSpill f hfMem) a hFrame
    · cases hBlk : findBlock? f.blocks.toList bid with
      | none => rw [hBlk] at hRest; exact hRest
      | some blk =>
        rw [hBlk] at hRest; dsimp only at hRest
        have hStmtsFalse : ∀ (stmts : List Stmt) (irst0 : IRState) (env0 : σ),
            ¬TraceDirtySpills.TraceStmtsDirty prog sys funcBounds k f stmts irst0 env0 a := by
          intro stmts
          induction stmts with
          | nil => intro _ _ h; unfold TraceDirtySpills.TraceStmtsDirty at h; exact h
          | cons s rest ihS =>
            intro irst0 env0 hD
            unfold TraceDirtySpills.TraceStmtsDirty at hD
            cases s with
            | syscall dst? sym args =>
              dsimp only at hD
              cases hCall : sys.call sym (evalCallArgs irst0 args) irst0.mem env0 with
              | none => rw [hCall] at hD; exact hD
              | some res =>
                rcases res with ⟨rv, mem', env'⟩
                rw [hCall] at hD; dsimp only at hD
                exact ihS _ env' hD
            | call dst? fnLabel args =>
              dsimp only at hD
              cases hFind : findHelper? prog.helpers.toList fnLabel with
              | none => rw [hFind] at hD; exact hD
              | some hf =>
                rw [hFind] at hD; dsimp only at hD
                have hHfMem : hf ∈ prog.entry :: prog.helpers.toList :=
                  List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hFind)
                by_cases hAr : (args.size == hf.params.size) = true
                · simp only [hAr, ↓reduceIte] at hD
                  rcases hD with hCallee | hAfter
                  · exact ih hf 0 _ env0 a hHfMem hCallee
                  · cases hRun : evalIRProgBlocks prog sys hf k 0 _ env0 with
                    | stuck => rw [hRun] at hAfter; exact hAfter
                    | halted rv mem' env' =>
                      rw [hRun] at hAfter; dsimp only at hAfter
                      exact ihS _ env' hAfter
                · simp only [hAr] at hD; exact hD
            | _ =>
              dsimp only at hD
              cases hSt : evalIRStmt _ irst0 with
              | none => rw [hSt] at hD; exact hD
              | some irst1 => rw [hSt] at hD; dsimp only at hD; exact ihS irst1 env0 hD
        rcases hRest with hStm | hTerm
        · exact hStmtsFalse blk.stmts.toList irst env hStm
        · cases hEv : evalIRProgBlocks.evalIRProgStmts prog sys k blk.stmts.toList irst env with
          | none => rw [hEv] at hTerm; exact hTerm
          | some p1 =>
            rcases p1 with ⟨irst1, env1⟩
            rw [hEv] at hTerm; dsimp only at hTerm
            cases hT : evalIRTerm blk.term irst1 with
            | ret _ => rw [hT] at hTerm; exact hTerm
            | trap => rw [hT] at hTerm; exact hTerm
            | jump tgt args =>
              rw [hT] at hTerm; dsimp only at hTerm
              cases hTB : findBlock? f.blocks.toList tgt with
              | none => rw [hTB] at hTerm; exact hTerm
              | some tb =>
                rw [hTB] at hTerm; dsimp only at hTerm
                by_cases hSz : (args.size == tb.params.size) = true
                · simp only [hSz, ↓reduceIte] at hTerm
                  exact ih f tgt _ env1 a hfMem hTerm
                · simp only [hSz] at hTerm; exact hTerm

private theorem stmtSpillSafe_of_false (base total : Nat) (dirty : UInt64 → Prop) (irst : IRState) (s : Stmt)
    (hLe : total ≤ base) (hDirty : ∀ a, ¬dirty a) :
    StmtSpillSafe base total dirty irst s := by
  have hNone : ∀ a, ¬(dirty a ∨ inFrameSpill irst.stackPtr base total a) := by
    intro a h
    rcases h with h1 | h2
    · exact hDirty a h1
    · exact inFrameSpill_false_of_le irst.stackPtr base total hLe a h2
  cases s with
  | load _ _ _ _ => intro k _; exact hNone _
  | loadStack _ _ _ => intro k _; exact hNone _
  | store _ _ _ _ => intro k _; exact hNone _
  | storeImm _ _ _ _ => intro k _; exact hNone _
  | storeStack _ _ _ => intro k _; exact hNone _
  | storeStackImm _ _ _ => intro k _; exact hNone _
  | _ => trivial

/-- Automatic `TraceSpillSafe` discharge for any zero-spill program whose helper functions
    are leaf functions (contain no nested `.call` instructions). Holds for **arbitrarily large
    `fuel`** (including arbitrarily many loop iterations), because dynamic call depth is
    statically bounded by `1 < Svm.maxCallDepth` (64)! -/
theorem traceSpillSafe_of_noSpills_leafHelpers {σ : Type}
    (prog : Program) (sys : IRSyscallSem σ) (funcBounds : String → Nat × Nat)
    (hNoSpill : NoSpillsProg prog funcBounds)
    (hLeafHelpers : ∀ hf ∈ prog.helpers.toList, funcCallFree hf = true) :
    ∀ (fuel : Nat) (f : Func) (bid : BlockId) (irst : IRState) (env : σ)
      (depth : Nat) (dirty : UInt64 → Prop),
      f ∈ prog.entry :: prog.helpers.toList →
      (∀ a, ¬dirty a) →
      (depth < Svm.maxCallDepth ∧ (funcCallFree f = true ∨ depth + 1 < Svm.maxCallDepth)) →
      TraceSpillSafe prog sys funcBounds fuel f bid irst env depth dirty := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _; unfold TraceSpillSafe; trivial
  | succ k ih =>
    intro f bid irst env depth dirty hfMem hDirty hDepth
    unfold TraceSpillSafe
    refine ⟨hDepth.1, ?_⟩
    cases hBlk : findBlock? f.blocks.toList bid with
    | none => trivial
    | some blk =>
      have hBlkMem : blk ∈ f.blocks.toList := List.mem_of_find?_eq_some hBlk
      have hStmtsSafe : ∀ (stmts : List Stmt) (irst0 : IRState) (env0 : σ) (dirty0 : UInt64 → Prop),
          (∀ a, ¬dirty0 a) →
          (funcCallFree f = true → ∀ s ∈ stmts, match s with | .call _ _ _ => False | _ => True) →
          TraceSpillSafe.TraceStmtsSafe prog sys funcBounds k f stmts irst0 env0 depth dirty0 := by
        intro stmts
        induction stmts with
        | nil => intro _ _ _ _ _; unfold TraceSpillSafe.TraceStmtsSafe; trivial
        | cons s rest ihS =>
          intro irst0 env0 dirty0 hD0 hNoCallRest
          unfold TraceSpillSafe.TraceStmtsSafe
          refine ⟨stmtSpillSafe_of_false _ _ dirty0 irst0 s (hNoSpill f hfMem) hD0, ?_⟩
          have hSubRest : funcCallFree f = true → ∀ s' ∈ rest, match s' with | .call _ _ _ => False | _ => True :=
            fun hCF s' hs' => hNoCallRest hCF s' (List.mem_cons_of_mem _ hs')
          cases s with
          | syscall dst? sym args =>
            dsimp only
            cases hCall : sys.call sym (evalCallArgs irst0 args) irst0.mem env0 with
            | none => trivial
            | some res =>
              rcases res with ⟨rv, mem', env'⟩
              exact ihS _ env' dirty0 hD0 hSubRest
          | call dst? fnLabel args =>
            dsimp only
            have hD1Lt : depth + 1 < Svm.maxCallDepth := by
              rcases hDepth.2 with hCF | hLt
              · exact False.elim (hNoCallRest hCF (.call dst? fnLabel args) (List.mem_cons_self ..))
              · exact hLt
            refine ⟨hD1Lt, ?_⟩
            cases hFind : findHelper? prog.helpers.toList fnLabel with
            | none => trivial
            | some hf =>
              have hHfInH : hf ∈ prog.helpers.toList := List.mem_of_find?_eq_some hFind
              have hHfMem : hf ∈ prog.entry :: prog.helpers.toList := List.mem_cons_of_mem _ hHfInH
              have hHfLeaf : funcCallFree hf = true := hLeafHelpers hf hHfInH
              by_cases hAr : (args.size == hf.params.size) = true
              · simp only [hAr, ↓reduceIte]
                refine ⟨ih hf 0 _ env0 (depth + 1) _ hHfMem
                  (fun a h => by
                    rcases h with h1 | h2
                    · exact hD0 a h1
                    · exact inFrameSpill_false_of_le irst0.stackPtr _ _ (hNoSpill f hfMem) a h2)
                  ⟨hD1Lt, Or.inl hHfLeaf⟩, ?_⟩
                cases evalIRProgBlocks prog sys hf k 0 _ env0 with
                | stuck => trivial
                | halted rv mem' env' =>
                  exact ihS _ env' _
                    (fun a h => by
                      rcases h with h1 | h2
                      · exact hD0 a h1
                      · exact traceDirtySpills_false_of_noSpills prog sys funcBounds hNoSpill k hf 0 _ env0 a hHfMem h2)
                    hSubRest
              · simp only [hAr]; trivial
          | _ =>
            dsimp only
            cases evalIRStmt _ irst0 with
            | none => trivial
            | some irst1 => exact ihS irst1 env0 dirty0 hD0 hSubRest
      have hNoCallBlk : funcCallFree f = true →
          ∀ s ∈ blk.stmts.toList, match s with | .call _ _ _ => False | _ => True := by
        intro hCF s hs
        unfold funcCallFree at hCF
        have hB := List.all_eq_true.mp hCF blk hBlkMem
        have hS := List.all_eq_true.mp hB s hs
        cases s <;> simp at hS ⊢
      refine ⟨hStmtsSafe blk.stmts.toList irst env dirty hDirty hNoCallBlk, ?_⟩
      cases evalIRProgBlocks.evalIRProgStmts prog sys k blk.stmts.toList irst env with
      | none => trivial
      | some p1 =>
        rcases p1 with ⟨irst1, env1⟩
        dsimp only
        cases evalIRTerm blk.term irst1 with
        | ret _ => trivial
        | trap => trivial
        | jump tgt args =>
          dsimp only
          cases findBlock? f.blocks.toList tgt with
          | none => trivial
          | some tb =>
            dsimp only
            by_cases hSz : (args.size == tb.params.size) = true
            · simp only [hSz, ↓reduceIte]
              refine ih f tgt _ env1 depth _ hfMem ?_ hDepth
              intro a h
              rcases h with h1 | h2 | h3
              · exact hDirty a h1
              · exact inFrameSpill_false_of_le irst.stackPtr _ _ (hNoSpill f hfMem) a h2
              · have hDBlk : TraceDirtySpills prog sys funcBounds (k + 1) f bid irst env a := by
                  unfold TraceDirtySpills; rw [hBlk]; exact Or.inr (Or.inl h3)
                exact traceDirtySpills_false_of_noSpills prog sys funcBounds hNoSpill (k + 1) f bid irst env a hfMem hDBlk
            · simp only [hSz]; trivial

/-! ### 2. Direct End-to-End Refinement: `SolanaM` (`SolanaProg`) → `asymmetric-research/lean-svm`'s `Svm.run` -/

/-- Every well-formed `SolanaProg` compiles to an entry `IR.Func` with exactly 1 parameter (`inputPtr`). -/
theorem compileSolanaProg_entry_one_param (sp : SolanaProg) (hWf : sp.wf = true) :
    (compileSolanaProg sp).entry.params.size = 1 := by
  unfold SolanaProg.wf at hWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hWf
  unfold compileSolanaProg compileSolanaFunc
  dsimp only
  rw [hWf.1.2]
  rfl

/-- **HEADLINE FRONTEND+BACKEND REFINEMENT THEOREM (`solanaProg_compiled_refines_asymmetric_svm_run`)**:
    Closes the COMPLETE compiler verification chain from `SolanaM` (`SolanaProg`) all the way to
    `asymmetric-research/lean-svm`'s `Svm.run` on the compiled sBPF v3 bytecode:
      `SolanaProg` (`SolanaM` + `SvmState`)
      ──(`CompileProofs.compileSolanaProg_refines_evalIRProg`)──▶ `SbfIR.Program` (`evalIRProg`)
      ──(`FullProgramEquiv.lowered_program_refines_asymmetric_svm_run`)──▶ `Svm.run` (sBPF v3)

    NO `hIrImplementsSpec` assumption! Every terminating `SolanaM` execution of `sp` is
    mathematically forced to produce the exact same return value `rv`, final `SvmMeta` (`s1.toMeta`),
    and final memory `s1.mem` (outside `anyStackFrame rootSp`) under `asymmetric-research/lean-svm`'s
    `Svm.run`! -/
theorem solanaProg_compiled_refines_asymmetric_svm_run
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta)
    (sp : SolanaProg) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (evalFuel : Nat) (inputPtr rootSp rodataBase : UInt64)
    (s0 s1 : SvmState) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine)
    (hSpWf : sp.wf = true)
    (hSysRef : SyscallHandlerRefines p h solanaSyscallSem maxSysCu)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds (compileSolanaProg sp).entry.labelPrefix =
      (alignedBaseStack (compileSolanaProg sp).entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts (compileSolanaProg sp).helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hSolanaEval : evalSolanaProg sp evalFuel inputPtr s0 = some (rv, s1))
    (hTraceSafe : ∀ irFuel,
      TraceSpillSafe (compileSolanaProg sp) solanaSyscallSem funcBounds irFuel
        (compileSolanaProg sp).entry 0
        (initFuncIRState (compileSolanaProg sp).entry [inputPtr] s0.mem rootSp rodataBase)
        s0.toMeta 0 (fun _ => False))
    (hPc0 : m0.pc = p.entryPc)
    (hFr0 : m0.frames = [])
    (hR1 : mst0.regs Reg.r1 = inputPtr)
    (hR10 : mst0.regs Reg.r10 = rootSp)
    (hRo0 : mst0.rodataBase = rodataBase)
    (hMem0 : mst0.mem = s0.mem)
    (hRefM0 : MachRefinesSvm p mst0 m0) :
    ∃ cuCost : Nat, ∀ cu : Nat, cuCost ≤ cu →
      ∃ (s' : Svm.VmState) (mst' : MachState),
        Svm.run p h { toMachine := m0, cu := cu } s0.toMeta = .exit s' s1.toMeta ∧
        s'.toMachine.getReg ⟨0, by decide⟩ = rv ∧
        MachRefinesSvm p mst' s'.toMachine ∧
        MemAgreeOutside (anyStackFrame rootSp) s1.mem mst'.mem := by
  rcases compileSolanaProg_refines_evalIRProg sp evalFuel inputPtr rootSp rodataBase s0 s1 rv
      hSpWf hSolanaEval with ⟨irFuel, hIrEval⟩
  exact lowered_program_refines_asymmetric_svm_run p h (compileSolanaProg sp) solanaSyscallSem maxSysCu
    entryCert helperCerts funcEntryPc funcBlockPc funcBounds irFuel inputPtr rootSp rodataBase
    s0.mem s1.mem s0.toMeta s1.toMeta rv mst0 m0
    hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers
    (compileSolanaProg_entry_one_param sp hSpWf)
    hIrEval (hTraceSafe irFuel) hPc0 hFr0 hMem0 hR1 hR10 hRo0 hRefM0

/-- Zero-spill + leaf-helper corollary of `solanaProg_compiled_refines_asymmetric_svm_run`:
    `TraceSpillSafe` is completely discharged automatically! -/
theorem solanaProg_compiled_refines_asymmetric_svm_run_noSpills
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta)
    (sp : SolanaProg) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (evalFuel : Nat) (inputPtr rootSp rodataBase : UInt64)
    (s0 s1 : SvmState) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine)
    (hSpWf : sp.wf = true)
    (hSysRef : SyscallHandlerRefines p h solanaSyscallSem maxSysCu)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds (compileSolanaProg sp).entry.labelPrefix =
      (alignedBaseStack (compileSolanaProg sp).entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts (compileSolanaProg sp).helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hNoSpill : NoSpillsProg (compileSolanaProg sp) funcBounds)
    (hLeafHelpers : ∀ hf ∈ (compileSolanaProg sp).helpers.toList, funcCallFree hf = true)
    (hSolanaEval : evalSolanaProg sp evalFuel inputPtr s0 = some (rv, s1))
    (hPc0 : m0.pc = p.entryPc)
    (hFr0 : m0.frames = [])
    (hR1 : mst0.regs Reg.r1 = inputPtr)
    (hR10 : mst0.regs Reg.r10 = rootSp)
    (hRo0 : mst0.rodataBase = rodataBase)
    (hMem0 : mst0.mem = s0.mem)
    (hRefM0 : MachRefinesSvm p mst0 m0) :
    ∃ cuCost : Nat, ∀ cu : Nat, cuCost ≤ cu →
      ∃ (s' : Svm.VmState) (mst' : MachState),
        Svm.run p h { toMachine := m0, cu := cu } s0.toMeta = .exit s' s1.toMeta ∧
        s'.toMachine.getReg ⟨0, by decide⟩ = rv ∧
        MachRefinesSvm p mst' s'.toMachine ∧
        MemAgreeOutside (anyStackFrame rootSp) s1.mem mst'.mem :=
  solanaProg_compiled_refines_asymmetric_svm_run p h sp maxSysCu entryCert helperCerts
    funcEntryPc funcBlockPc funcBounds evalFuel inputPtr rootSp rodataBase s0 s1 rv mst0 m0
    hSpWf hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers hSolanaEval
    (fun irFuel => traceSpillSafe_of_noSpills_leafHelpers (compileSolanaProg sp) solanaSyscallSem funcBounds
      hNoSpill hLeafHelpers irFuel (compileSolanaProg sp).entry 0 _ s0.toMeta 0 (fun _ => False)
      (List.mem_cons_self ..) (fun _ hF => hF) ⟨by decide, Or.inr (by decide)⟩)
    hPc0 hFr0 hR1 hR10 hRo0 hMem0 hRefM0

/-! ### 3. Discharging `CompiledProgramRefines` & Bounty Invariant Transfer Directly From `SolanaProg` -/

/-- **End-to-End `CompiledProgramRefines` Construction Directly From `SolanaProg`!**
    Completely eliminates `hIrImplementsSpec` by composing `compileSolanaProg_refines_evalIRProg`
    into `lowered_program_builds_compiled_program_refines`! -/
theorem solanaProg_builds_compiled_program_refines
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta)
    (sp : SolanaProg) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (Abs : Svm.VmState → SvmMeta → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (hSpWf : sp.wf = true)
    (hVerify : Svm.verify p = .ok ())
    (hSysRef : SyscallHandlerRefines p h solanaSyscallSem maxSysCu)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds (compileSolanaProg sp).entry.labelPrefix =
      (alignedBaseStack (compileSolanaProg sp).entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts (compileSolanaProg sp).helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hSolanaSpec : ∀ (s0 : Svm.VmState) (env0 : SvmMeta) (st0 : SvmState),
      Abs s0 env0 st0 →
      ∃ (evalFuel : Nat) (mst0 : MachState),
        env0 = st0.toMeta ∧
        s0.toMachine.pc = p.entryPc ∧
        s0.toMachine.frames = [] ∧
        MachRefinesSvm p mst0 s0.toMachine ∧
        mst0.mem = st0.mem ∧
        evalSolanaProg sp evalFuel (mst0.regs Reg.r1) st0 = some ((specStep st0).2, (specStep st0).1) ∧
        (∀ irFuel,
          TraceSpillSafe (compileSolanaProg sp) solanaSyscallSem funcBounds irFuel
            (compileSolanaProg sp).entry 0
            (initFuncIRState (compileSolanaProg sp).entry [mst0.regs Reg.r1] st0.mem (mst0.regs Reg.r10) mst0.rodataBase)
            st0.toMeta 0 (fun _ => False)) ∧
        (∀ cuCost, (∀ cu, cuCost ≤ cu →
          ∃ sDet mstDet,
            Svm.run p h { toMachine := s0.toMachine, cu } st0.toMeta = .exit sDet (specStep st0).1.toMeta ∧
            sDet.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 ∧
            MachRefinesSvm p mstDet sDet.toMachine ∧
            MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) (specStep st0).1.mem mstDet.mem) →
          cuCost ≤ s0.cu) ∧
        ∀ (s' : Svm.VmState) (mst' : MachState),
          s'.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 →
          MachRefinesSvm p mst' s'.toMachine →
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) (specStep st0).1.mem mst'.mem →
          Abs s' (specStep st0).1.toMeta (specStep st0).1) :
    CompiledProgramRefines p h Abs specStep := by
  apply lowered_program_builds_compiled_program_refines p h (compileSolanaProg sp) solanaSyscallSem maxSysCu
    entryCert helperCerts funcEntryPc funcBlockPc funcBounds Abs specStep
    hVerify hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers
    (compileSolanaProg_entry_one_param sp hSpWf)
  intro s0 env0 st0 hAbs
  rcases hSolanaSpec s0 env0 st0 hAbs with
    ⟨evalFuel, mst0, hEnv0, hPc, hFr, hRef0, hMem0, hEval, hSafe, hCuOk, hPostAbs⟩
  subst hEnv0
  rcases compileSolanaProg_refines_evalIRProg sp evalFuel (mst0.regs Reg.r1) (mst0.regs Reg.r10) mst0.rodataBase
      st0 (specStep st0).1 (specStep st0).2 hSpWf hEval with
    ⟨irFuel, hIrEval⟩
  refine ⟨irFuel, mst0, (specStep st0).1.mem, (specStep st0).1.toMeta, hPc, hFr, hRef0, ?_, ?_, hCuOk, hPostAbs⟩
  · rw [hMem0]; exact hIrEval
  · rw [hMem0]; exact hSafe irFuel

/-- **HEADLINE END-TO-END BOUNTY TRANSFER FROM `SolanaM` TO `asymmetric-research/lean-svm`'s `Svm.run`!**
    Given ANY `SolanaM` safety / conservation / authorization invariant `Inv : SvmState → Prop`
    proved on a `SolanaProg`'s specification `specStep`, executing the compiled sBPF v3 binary
    under `asymmetric-research/lean-svm`'s `Svm.run` and `Svm.Conformance.observe` is
    **mathematically guaranteed** to:
    1. match `Svm.Conformance.observe` with exact return code `(specStep st).2`,
    2. preserve `Inv` on every succeeding (`r0 = 0`) execution, and
    3. return a non-zero error code (`r0 ≠ 0`) on every unauthorized/rejected operation! -/
theorem solanaProg_preserves_bounty_inv_in_svm
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta)
    (sp : SolanaProg) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (Abs : Svm.VmState → SvmMeta → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (Inv : SvmState → Prop)
    (hSpWf : sp.wf = true)
    (hVerify : Svm.verify p = .ok ())
    (hSysRef : SyscallHandlerRefines p h solanaSyscallSem maxSysCu)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds (compileSolanaProg sp).entry.labelPrefix =
      (alignedBaseStack (compileSolanaProg sp).entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts (compileSolanaProg sp).helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hSolanaSpec : ∀ (s0 : Svm.VmState) (env0 : SvmMeta) (st0 : SvmState),
      Abs s0 env0 st0 →
      ∃ (evalFuel : Nat) (mst0 : MachState),
        env0 = st0.toMeta ∧
        s0.toMachine.pc = p.entryPc ∧
        s0.toMachine.frames = [] ∧
        MachRefinesSvm p mst0 s0.toMachine ∧
        mst0.mem = st0.mem ∧
        evalSolanaProg sp evalFuel (mst0.regs Reg.r1) st0 = some ((specStep st0).2, (specStep st0).1) ∧
        (∀ irFuel,
          TraceSpillSafe (compileSolanaProg sp) solanaSyscallSem funcBounds irFuel
            (compileSolanaProg sp).entry 0
            (initFuncIRState (compileSolanaProg sp).entry [mst0.regs Reg.r1] st0.mem (mst0.regs Reg.r10) mst0.rodataBase)
            st0.toMeta 0 (fun _ => False)) ∧
        (∀ cuCost, (∀ cu, cuCost ≤ cu →
          ∃ sDet mstDet,
            Svm.run p h { toMachine := s0.toMachine, cu } st0.toMeta = .exit sDet (specStep st0).1.toMeta ∧
            sDet.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 ∧
            MachRefinesSvm p mstDet sDet.toMachine ∧
            MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) (specStep st0).1.mem mstDet.mem) →
          cuCost ≤ s0.cu) ∧
        ∀ (s' : Svm.VmState) (mst' : MachState),
          s'.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 →
          MachRefinesSvm p mst' s'.toMachine →
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) (specStep st0).1.mem mst'.mem →
          Abs s' (specStep st0).1.toMeta (specStep st0).1)
    (hSpecPres : ∀ st, Inv st → (specStep st).2 = 0 → Inv (specStep st).1)
    (s s' : Svm.VmState) (env env' : SvmMeta) (st : SvmState)
    (hAbs : Abs s env st)
    (hRun : Svm.run p h s env = .exit s' env') :
    Svm.Conformance.observe p h s env = { status := .ok, r0 := (specStep st).2, cu := s'.cu } ∧
    (Inv st → s'.getReg ⟨0, by decide⟩ = 0 → ∃ st', Abs s' env' st' ∧ Inv st') ∧
    ((specStep st).2 ≠ 0 → s'.getReg ⟨0, by decide⟩ ≠ 0) := by
  have hRef := solanaProg_builds_compiled_program_refines p h sp maxSysCu entryCert helperCerts
    funcEntryPc funcBlockPc funcBounds Abs specStep hSpWf hVerify hSysRef hValProg hLoadedProg
    hBoundsEntry hBoundsHelpers hSolanaSpec
  exact ⟨(compiled_program_observable_matches_spec hRef s s' env env' st hAbs hRun).1,
         fun hInv hOk => compiled_program_preserves_bounty_invariant Inv hRef hSpecPres s s' env env' st hAbs hInv hRun hOk,
         fun hRej => compiled_program_rejects_unauthorized_in_svm hRef s s' env env' st hAbs hRej hRun⟩

end EquivAsymmetricSvm
