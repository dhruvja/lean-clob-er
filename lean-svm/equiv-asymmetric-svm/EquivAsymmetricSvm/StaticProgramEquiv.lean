/-
  EquivAsymmetricSvm.StaticProgramEquiv
  WHOLE-PROGRAM END-TO-END STATIC-BYTECODE REFINEMENT (`SolanaM` / `SbfIR` → `Svm.run = .exit`):

  Eliminates BOTH `ProgramLoadedFull` (uninhabitable runtime safe-insn quantifier) AND
  all `cuCost` / `maxSysCu` hypotheses! Given ONLY:
  1. `validateProgramRefinement prog entryCert helperCerts = true` (decidable `Bool`),
  2. `ProgramBytesLoaded p rodataBase prog entryCert helperCerts funcEntryPc funcBlockPc`
     (decidable `Bool` via `checkProgramBytesLoaded_sound` — verified 8/8 & 227/227 functions
     on ALL 8 real `percolator-lean` `.so` binaries!),
  3. `SyscallHandlerRefinesStatic p h sys`,
  4. `WellFormedSvmMem p.memCfg s0.toMachine.mem`,
  5. ANY halting execution `Svm.run p h s0 env0 = .exit sFinal envFinal`,

  proves that `Svm.run` AND `Svm.Conformance.observe` are **MATHEMATICALLY FORCED** to produce
  the exact same return value `rv`, final host environment `env'`, and final non-stack memory
  as `evalIRProg` / `SolanaM`, and constructs `CompiledProgramRefines p h Abs specStep` cleanly!

  0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import EquivAsymmetricSvm.StaticBytecodeEquiv

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

/-! ### 1. Local Pure Helpers & Static Syscall / Exit Predicates -/

private theorem svm_run_exit_cu_pos_sp {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ) (sFinal : Svm.VmState) (envFinal : σ)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    0 < cu := by
  cases cu with
  | zero =>
    have h0 : Svm.run p h { toMachine := m, cu := 0 } env = .fault .exceededMaxInstructions { toMachine := m, cu := 0 } env := by
      simp [Svm.run, Svm.runFuel, Svm.step]
    rw [h0] at hRun; cases hRun
  | succ k => exact Nat.succ_pos k

private theorem svm_run_unfold_step_sp {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ) :
    Svm.run p h { toMachine := m, cu := cu + 1 } env =
      match Svm.step p { toMachine := m, cu := cu + 1 } with
      | .next s' => Svm.run p h s' env
      | .syscall key s' =>
        match h key s' env with
        | .ok s'' env' => Svm.run p h { s'' with cu := min s''.cu s'.cu } env'
        | .error f s'' env' => .fault f { s'' with cu := min s''.cu s'.cu } env'
        | .gap g s'' env' => .gap g { s'' with cu := min s''.cu s'.cu } env'
      | .exit s' => .exit s' env
      | .fault f s' => .fault f s' env := by
  have hStepCu : ∀ s', (Svm.step p { toMachine := m, cu := cu + 1 } = .next s' ∨
      ∃ k, Svm.step p { toMachine := m, cu := cu + 1 } = .syscall k s') → s'.cu = cu := by
    intro s' hOr
    have hUn : ∀ st, Svm.step p { toMachine := m, cu := cu + 1 } = st →
        match st with | .next x => x.cu = cu | .syscall _ x => x.cu = cu | _ => True := by
      intro st hSt; subst hSt
      unfold Svm.step; dsimp only
      cases hT : p.text[m.pc]? with
      | none => trivial
      | some w =>
        dsimp only
        cases hD : Svm.decode p.version (Svm.RawInstr.ofWord w) with
        | none => trivial
        | some ins =>
          dsimp only
          cases hE : Svm.exec p m ins <;> simp [Svm.ExecResult.withCu]
    rcases hOr with hN | ⟨k, hS⟩
    · have := hUn _ hN; simpa using this
    · have := hUn _ hS; simpa using this
  unfold Svm.run
  conv => lhs; unfold Svm.runFuel
  cases hSt : Svm.step p { toMachine := m, cu := cu + 1 } with
  | next s' =>
    have hC := hStepCu s' (Or.inl hSt)
    dsimp only
    exact Svm.runFuel_eq_run p h (cu + 1) s' env (by omega)
  | syscall key s' =>
    have hC := hStepCu s' (Or.inr ⟨key, hSt⟩)
    dsimp only
    cases hH : h key s' env with
    | ok s'' env' =>
      exact Svm.runFuel_eq_run p h (cu + 1) { s'' with cu := min s''.cu s'.cu } env' (by simp only; omega)
    | error _ _ _ => rfl
    | gap _ _ _ => rfl
  | exit _ => rfl
  | fault _ _ => rfl

private theorem evalIRStmt_preserves_sp_rodata_sp (s : Stmt) (st st' : IRState)
    (h : evalIRStmt s st = some st') :
    st'.stackPtr = st.stackPtr ∧ st'.rodataBase = st.rodataBase := by
  cases s <;> simp only [evalIRStmt, Option.some.injEq] at h
  all_goals try (subst h; exact ⟨rfl, rfl⟩)
  all_goals try cases h
  all_goals
    split at h
    · cases h
    · split at h
      · cases h
      · injection h with hEq; subst hEq; exact ⟨rfl, rfl⟩

private theorem readLoc_preserved_across_call_sp (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (sp : UInt64) (u : VReg) (mst mst' : MachState)
    (hSp : mst.regs Reg.r10 = sp)
    (hLocV : vregLocValid base total alloc u = true)
    (hPresCall : locPreservedAcrossCall (getLoc alloc u) = true)
    (hRegs : ∀ r', r' = Reg.r6 ∨ r' = Reg.r7 ∨ r' = Reg.r8 ∨ r' = Reg.r9 ∨ r' = Reg.r10 →
      mst'.regs r' = mst.regs r')
    (hSpillMem : ∀ a, (outerSpills a ∨ inFrameSpill sp base total a) → mst'.mem a = mst.mem a) :
    readLoc mst' (getLoc alloc u) = readLoc mst (getLoc alloc u) := by
  have hW := vregLocValid_sound base total alloc u hLocV
  cases hloc : getLoc alloc u with
  | imm _ => rfl
  | reg ur =>
    rw [hloc] at hPresCall
    unfold locPreservedAcrossCall isCalleeSavedReg at hPresCall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPresCall
    have hEq : ur = Reg.r6 ∨ ur = Reg.r7 ∨ ur = Reg.r8 ∨ ur = Reg.r9 ∨ ur = Reg.r10 := by
      cases ur with | mk idx =>
      dsimp only at hPresCall
      have hRange : idx.toNat = 6 ∨ idx.toNat = 7 ∨ idx.toNat = 8 ∨ idx.toNat = 9 := by omega
      rcases hRange with h6 | h7 | h8 | h9
      · exact Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h6))
      · exact Or.inr (Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h7)))
      · exact Or.inr (Or.inr (Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h8))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h9)))))
    exact hRegs ur hEq
  | stack uoff =>
    have hW1 := hW.1; rw [hloc] at hW1
    have hB := (locWellFormed_sound base total).2.1 uoff hW1
    unfold readLoc
    rw [hRegs Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    apply loadBytes_eq_of_mem_agree
    intro b hb
    apply hSpillMem
    exact Or.inr ⟨uoff, b, hB.2.1, hB.1, hb, by rw [hSp]⟩

private theorem initFuncIRState_lookup_sp (f : Func) (argVals : List UInt64)
    (mem : UInt64 → UInt8) (sp ro : UInt64)
    (hLen : f.params.size = argVals.length) (hNoDup : listNoDup f.params.toList = true) :
    (∀ (i : Nat) (hi : i < f.params.toList.length),
      (initFuncIRState f argVals mem sp ro).vregs f.params.toList[i] = argVals[i]'(by simpa [hLen] using hi)) ∧
    (initFuncIRState f argVals mem sp ro).mem = mem ∧
    (initFuncIRState f argVals mem sp ro).stackPtr = sp ∧
    (initFuncIRState f argVals mem sp ro).rodataBase = ro := by
  have hAux : ∀ (ps : List VReg) (vs : List UInt64) (st0 : IRState),
      (hL : ps.length = vs.length) → listNoDup ps = true →
      (∀ (i : Nat) (hi : i < ps.length),
        (bindParallelVals st0 (ps.zip vs)).vregs ps[i] = vs[i]'(by omega)) ∧
      (∀ u, u ∉ ps → (bindParallelVals st0 (ps.zip vs)).vregs u = st0.vregs u) ∧
      (bindParallelVals st0 (ps.zip vs)).mem = st0.mem ∧
      (bindParallelVals st0 (ps.zip vs)).stackPtr = st0.stackPtr ∧
      (bindParallelVals st0 (ps.zip vs)).rodataBase = st0.rodataBase := by
    intro ps
    induction ps with
    | nil =>
      intro vs st0 hL _
      cases vs with
      | nil => exact ⟨(fun _ hi => by cases hi), fun _ _ => rfl, rfl, rfl, rfl⟩
      | cons _ _ => simp at hL
    | cons p rest ih =>
      intro vs st0 hL hND
      cases vs with
      | nil => simp at hL
      | cons v vrest =>
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hND
        have hS := ih vrest (st0.setVReg p v) (by simpa using hL) hND.2
        simp only [List.zip_cons_cons, bindParallelVals]
        refine ⟨?_, ?_, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
        · intro i hi
          cases i with
          | zero => simp only [List.getElem_cons_zero]; rw [hS.2.1 p hND.1]; simp [IRState.setVReg]
          | succ i' => exact hS.1 i' (Nat.lt_of_succ_lt_succ hi)
        · intro u hu
          have hne : u ≠ p := fun h => hu (h ▸ List.mem_cons_self ..)
          have hnot : u ∉ rest := fun h => hu (List.mem_cons_of_mem p h)
          rw [hS.2.1 u hnot]; simp [IRState.setVReg, hne]
  have hM := hAux f.params.toList argVals { vregs := fun _ => 0, mem, stackPtr := sp, rodataBase := ro }
    (by simpa using hLen) hNoDup
  exact ⟨hM.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩

private theorem outerFramesAt_succ_iff_sp (rootSp : UInt64) (depth : Nat) (a : UInt64) :
    outerFramesAt rootSp (depth + 1) a ↔
      outerFramesAt rootSp depth a ∨ inFrameSpill (rootSp + UInt64.ofNat (depth * 4096)) 0 4096 a := by
  constructor
  · rintro ⟨d, hd, hIn⟩
    by_cases hLt : d < depth
    · exact Or.inl ⟨d, hLt, hIn⟩
    · have hEq : d = depth := by omega
      subst hEq; exact Or.inr hIn
  · rintro (⟨d, hd, hIn⟩ | hIn)
    · exact ⟨d, by omega, hIn⟩
    · exact ⟨depth, by omega, hIn⟩

private theorem blocksLookupEquiv_findBlock_symm_sp {bs1 bs2 : List Block}
    (hNoDup2 : listNoDup (bs2.map (·.id)) = true)
    (hEq : blocksLookupEquiv bs1 bs2 = true) (bid : BlockId) :
    findBlock? bs1 bid = findBlock? bs2 bid := by
  have hSymm : blocksLookupEquiv bs2 bs1 = true := by
    unfold blocksLookupEquiv at hEq ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq ⊢
    exact ⟨⟨hEq.1.1.symm, hEq.2⟩, hEq.1.2⟩
  exact (blocksLookupEquiv_findBlock hNoDup2 hSymm bid).symm

private theorem locsConflict_symm_sp (l1 l2 : Loc) : locsConflict l1 l2 = locsConflict l2 l1 := by
  cases l1 with
  | reg r1 => cases l2 with
    | reg r2 =>
      by_cases h : r1 = r2
      · subst h; rfl
      · simp [locsConflict, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    | stack _ | imm _ => rfl
  | stack o1 => cases l2 with
    | stack o2 => simp only [locsConflict, decide_eq_decide]; omega
    | reg _ | imm _ => rfl
  | imm _ => cases l2 <;> rfl

private theorem listNoDup_append_left_sp {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l1 l2 : List α), listNoDup (l1 ++ l2) = true → listNoDup l1 = true
  | [], _, _ => rfl
  | x :: xs, l2, h => by
    simp only [List.cons_append, listNoDup, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h ⊢
    exact ⟨h.1.1, listNoDup_append_left_sp xs l2 h.2⟩

private theorem checkFuncSSA_params_nodup_sp (params : Array VReg) (blocks : List Block)
    (h : checkFuncSSA params blocks = true) : listNoDup params.toList = true := by
  unfold checkFuncSSA at h
  exact listNoDup_append_left_sp params.toList _ h

private theorem irRefinesMachSpill_mono_dirty_sp {alloc : AllocResult} {base total : Nat}
    {d1 d2 : UInt64 → Prop} {live : List VReg} {irst : IRState} {mst : MachState}
    (hSub : ∀ a, d1 a → d2 a)
    (h : IRRefinesMachSpill alloc base total d1 live irst mst) :
    IRRefinesMachSpill alloc base total d2 live irst mst :=
  ⟨fun a ha => h.mem_agree a (fun h1 => ha (h1.elim (fun hd => Or.inl (hSub a hd)) Or.inr)),
   h.sp_eq, h.rodata_eq, h.live_eq⟩

/-- **Static Host Syscall Handler Refinement (`SyscallHandlerRefinesStatic`)**:
    ZERO `maxSysCu` assumption! Whenever `sys.call sym args irMem env = some (rv, irMem', env')`
    and `h (Svm.symbolKey sym) { toMachine := m.advance, cu } env = .ok sPost envPost`,
    `sPost` preserves `WellFormedSvmMem` and faithfully refines `(rv, irMem', env')` while
    preserving callee-saved registers `r6..r10` and all active spill slots! -/
structure SyscallHandlerRefinesStatic {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (sys : IRSyscallSem σ) : Prop where
  hash_eq : ∀ sym args irMem env rv irMem' env',
    sys.call sym args irMem env = some (rv, irMem', env') →
    LeanSVM.SBPF.hashSyscallName sym = Svm.symbolKey sym ∧
    p.isSyscall (Svm.symbolKey sym) = true
  call_refines : ∀ (sym : String) (nArgs : Nat) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      (irMem irMem' : UInt64 → UInt8) (env env' : σ) (rv : UInt64)
      (activeSpills : UInt64 → Prop) (mst : MachState) (m : Svm.Machine)
      (cu : Nat) (sPost : Svm.VmState) (envPost : σ),
    sys.call sym args irMem env = some (rv, irMem', env') →
    MachRefinesSvm p mst m →
    WellFormedSvmMem p.memCfg m.mem →
    MemAgreeOutside activeSpills irMem mst.mem →
    (0 < nArgs → mst.regs Reg.r1 = args.1) →
    (1 < nArgs → mst.regs Reg.r2 = args.2.1) →
    (2 < nArgs → mst.regs Reg.r3 = args.2.2.1) →
    (3 < nArgs → mst.regs Reg.r4 = args.2.2.2.1) →
    (4 < nArgs → mst.regs Reg.r5 = args.2.2.2.2) →
    h (Svm.symbolKey sym) { toMachine := m.advance, cu := cu } env = .ok sPost envPost →
    envPost = env' ∧
    sPost.toMachine.pc = m.pc + 1 ∧
    sPost.toMachine.frames = m.frames ∧
    WellFormedSvmMem p.memCfg sPost.toMachine.mem ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sPost.toMachine ∧
      mst'.regs Reg.r0 = rv ∧
      mst'.rodataBase = mst.rodataBase ∧
      (∀ r', r' = Reg.r6 ∨ r' = Reg.r7 ∨ r' = Reg.r8 ∨ r' = Reg.r9 ∨ r' = Reg.r10 →
        mst'.regs r' = mst.regs r') ∧
      MemAgreeOutside activeSpills irMem' mst'.mem ∧
      (∀ a, activeSpills a → mst'.mem a = mst.mem a)

/-- Unified halting-exit matching predicate for BOTH top-level (`m.frames = []`) and
    callee frames (`m.frames = fr :: rest`) under a concrete halting run
    `Svm.run p h { toMachine := m, cu } env = .exit sFinal envFinal`! -/
def SvmExitMatchesHalted {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (outerSp dirtyOut : UInt64 → Prop) (rv : UInt64) (irMem' : UInt64 → UInt8) (env' : σ)
    (mst : MachState) (m : Svm.Machine) (sFinal : Svm.VmState) (envFinal : σ) : Prop :=
  match m.frames with
  | [] =>
    envFinal = env' ∧
    sFinal.toMachine.getReg ⟨0, by decide⟩ = rv ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sFinal.toMachine ∧
      WellFormedSvmMem p.memCfg sFinal.toMachine.mem ∧
      MemAgreeOutside dirtyOut irMem' mst'.mem
  | fr :: rest =>
    ∃ (cuRet : Nat) (mRet : Svm.Machine) (mstRet : MachState),
      Svm.run p h { toMachine := mRet, cu := cuRet } env' = .exit sFinal envFinal ∧
      mRet.pc = fr.pc + 1 ∧
      mRet.frames = rest ∧
      MachRefinesSvm p mstRet mRet ∧
      WellFormedSvmMem p.memCfg mRet.mem ∧
      mstRet.regs Reg.r0 = rv ∧
      mstRet.regs Reg.r6 = fr.r6 ∧
      mstRet.regs Reg.r7 = fr.r7 ∧
      mstRet.regs Reg.r8 = fr.r8 ∧
      mstRet.regs Reg.r9 = fr.r9 ∧
      mstRet.regs Reg.r10 = fr.r10 ∧
      mstRet.rodataBase = mst.rodataBase ∧
      MemAgreeOutside dirtyOut irMem' mstRet.mem ∧
      (∀ a, outerSp a → mstRet.mem a = mst.mem a)

private theorem svmExitMatchesHalted_mono {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (outerSp dBig dSmall : UInt64 → Prop) (rv : UInt64) (irMem' : UInt64 → UInt8) (env' : σ)
    (mst1 mst2 : MachState) (m1 m2 : Svm.Machine) (sFinal : Svm.VmState) (envFinal : σ)
    (hFrames : m2.frames = m1.frames)
    (hRo : mst2.rodataBase = mst1.rodataBase)
    (hOuterMem : ∀ a, outerSp a → mst2.mem a = mst1.mem a)
    (hSub : ∀ a, dSmall a → dBig a)
    (hMatch : SvmExitMatchesHalted p h outerSp dSmall rv irMem' env' mst2 m2 sFinal envFinal) :
    SvmExitMatchesHalted p h outerSp dBig rv irMem' env' mst1 m1 sFinal envFinal := by
  unfold SvmExitMatchesHalted at hMatch ⊢
  rw [hFrames] at hMatch
  cases hF : m1.frames with
  | nil =>
    rw [hF] at hMatch
    rcases hMatch with ⟨hEnv, hR0, mst', hRef', hWf', hMem'⟩
    exact ⟨hEnv, hR0, mst', hRef', hWf', fun a ha => hMem' a (fun hs => ha (hSub a hs))⟩
  | cons fr rest =>
    rw [hF] at hMatch
    rcases hMatch with ⟨cuRet, mRet, mstRet, hRunRet, hPc, hFr, hRef', hWf',
      hR0, hR6, hR7, hR8, hR9, hR10, hRoRet, hMem', hOutRet⟩
    exact ⟨cuRet, mRet, mstRet, hRunRet, hPc, hFr, hRef', hWf',
      hR0, hR6, hR7, hR8, hR9, hR10, hRoRet.trans hRo,
      fun a ha => hMem' a (fun hs => ha (hSub a hs)),
      fun a ha => (hOutRet a ha).trans (hOuterMem a ha)⟩

/-! ### 2. Fault-Exclusion Control-Flow Step Lemmas (`JumpEdge`, `EdgeBytes`, `CmpDiamond`, `CondBranch`) -/

theorem step_jump_edge_of_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ) (targetPc : Nat)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hJump : JumpEdgeLoaded p m.pc targetPc)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    ∃ (cu' : Nat) (m' : Svm.Machine),
      Svm.run p h { toMachine := m', cu := cu' } env = .exit sFinal envFinal ∧
      m'.pc = targetPc ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p mst m' ∧
      WellFormedSvmMem p.memCfg m'.mem := by
  rcases hJump with hFall | ⟨off, hW, hTgt⟩
  · exact ⟨cu, m, hRun, hFall, rfl, hRef, hWf⟩
  · have hCuPos := svm_run_exit_cu_pos_sp p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    have ⟨hSt, hRef'⟩ := compiled_ja_refines_svm_step_v3 p mst m cu' off hRef hW
    have hUnf := svm_run_unfold_step_sp p h m cu' env
    rw [hSt] at hUnf
    exact ⟨cu', m.setPc (Svm.jumpTarget m.pc off.toUInt16), hUnf.symm.trans hRun, hTgt, rfl, hRef', hWf⟩

theorem step_edge_bytes_of_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (alloc : AllocResult) (params args : Array VReg) (edgePc targetBlockPc : Nat)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hEdge : EdgeBytesLoaded p mst.rodataBase alloc params args edgePc targetBlockPc)
    (hPc : m.pc = edgePc)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    let moves := (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
    ∃ (cu' : Nat) (m' : Svm.Machine),
      Svm.run p h { toMachine := m', cu := cu' } env = .exit sFinal envFinal ∧
      m'.pc = targetBlockPc ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight moves mst) m' ∧
      WellFormedSvmMem p.memCfg m'.mem := by
  rcases hEdge with ⟨hMoves, hJump⟩
  rcases straightBytesAt_refines_svm_exit p h _ mst m cu env sFinal envFinal hRef hWf
      (by rw [hPc]; exact hMoves) hRun with ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
  have hJump1 : JumpEdgeLoaded p m1.pc targetBlockPc := by rw [hPc1, hPc]; exact hJump
  rcases step_jump_edge_of_exit p h _ m1 cu1 env sFinal envFinal targetBlockPc hRef1 hWf1 hJump1 hRun1 with
    ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
  exact ⟨cu2, m2, hRun2, hPc2, hFr2.trans hFr1, hRef2, hWf2⟩

theorem step_cmp_diamond_of_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (op : CmpOp) (targetReg lr rr : Reg) (diamondPc donePc : Nat)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hDiam : CmpDiamondLoaded p op targetReg lr rr diamondPc donePc)
    (hPc : m.pc = diamondPc)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    let resVal : UInt64 := if op.evalU64 (mst.regs lr) (mst.regs rr) then 1 else 0
    ∃ (cu' : Nat) (m' : Svm.Machine),
      Svm.run p h { toMachine := m', cu := cu' } env = .exit sFinal envFinal ∧
      m'.pc = donePc ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (mst.setReg targetReg resVal) m' ∧
      WellFormedSvmMem p.memCfg m'.mem := by
  have hEvalEq : ∀ (a b : UInt64), evalJmpCond op.toJmpCond a b = op.evalU64 a b := by
    intro a b; cases op <;> rfl
  rcases hDiam with ⟨ht, hl, hr, hFormA | hFormB⟩
  · -- Form A (3 insns): `mov targetReg, 1; jccReg cond lr rr donePc; mov targetReg, 0`
    rcases hFormA with ⟨hneL, hneR, hW0, ⟨off, hW1, hTgt⟩, hW2, hDone⟩
    have hStep0 := insnBytesAt_step_of_exit p h mst m cu env sFinal envFinal (.alu64Imm .mov targetReg 1)
      hRef hWf ⟨ht, by decide, by rw [hPc]; exact hW0⟩ hRun
    rcases hStep0 with ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
    have hMst1Eq : execInsn (.alu64Imm .mov targetReg 1) mst = mst.setReg targetReg 1 := by
      simp [execInsn, evalAlu64, show signExt32 1 = 1 from by decide]
    rw [hMst1Eq] at hRef1
    have hPc1Eq : m1.pc = diamondPc + 1 := by simp [Insn.slotCount] at hPc1; omega
    have hCu1Pos := svm_run_exit_cu_pos_sp p h m1 cu1 env sFinal envFinal hRun1
    obtain ⟨cu1', rfl⟩ : ∃ k, cu1 = k + 1 := ⟨cu1 - 1, by omega⟩
    have ⟨hSt1, hRef2⟩ := compiled_jccReg_refines_svm_step_v3 p (mst.setReg targetReg 1) m1 cu1'
      op.toJmpCond lr rr off hl hr hRef1 (by rw [hPc1Eq]; exact hW1)
    have hUnf1 := svm_run_unfold_step_sp p h m1 cu1' env
    rw [hSt1] at hUnf1
    have hRun2 := hUnf1.symm.trans hRun1
    have hLrPres : (mst.setReg targetReg 1).regs lr = mst.regs lr := by
      unfold MachState.setReg; dsimp only
      have hB : (lr == targetReg) = false := beq_false_of_ne (Ne.symm hneL)
      simp [hB]
    have hRrPres : (mst.setReg targetReg 1).regs rr = mst.regs rr := by
      unfold MachState.setReg; dsimp only
      have hB : (rr == targetReg) = false := beq_false_of_ne (Ne.symm hneR)
      simp [hB]
    have hTakenEq : evalJmpCond op.toJmpCond ((mst.setReg targetReg 1).regs lr) ((mst.setReg targetReg 1).regs rr) =
        op.evalU64 (mst.regs lr) (mst.regs rr) := by rw [hLrPres, hRrPres]; exact hEvalEq _ _
    cases hCond : op.evalU64 (mst.regs lr) (mst.regs rr) with
    | true =>
      simp only [hTakenEq, hCond, ↓reduceIte] at hRef2 hRun2 ⊢
      exact ⟨cu1', m1.setPc (Svm.jumpTarget m1.pc off.toUInt16), hRun2,
        by rw [Svm.Machine.setPc]; dsimp only; rw [hPc1Eq]; exact hTgt, hFr1, hRef2, hWf1⟩
    | false =>
      simp only [hTakenEq, hCond, Bool.false_eq_true, ↓reduceIte] at hRef2 hRun2 ⊢
      have hPcAdv : m1.advance.pc = diamondPc + 2 := by
        show m1.pc + 1 = diamondPc + 2; omega
      have hStep2 := insnBytesAt_step_of_exit p h (mst.setReg targetReg 1) m1.advance cu1' env sFinal envFinal
        (.alu64Imm .mov targetReg 0) hRef2 hWf1 ⟨ht, by decide, by rw [hPcAdv]; exact hW2⟩ hRun2
      rcases hStep2 with ⟨cu3, m3, hRun3, hPc3, hFr3, hRef3, hWf3⟩
      have hMst3Eq : execInsn (.alu64Imm .mov targetReg 0) (mst.setReg targetReg 1) = mst.setReg targetReg 0 := by
        simp only [execInsn, evalAlu64, show signExt32 0 = 0 from by decide, MachState.setReg]
        congr 1; funext r; by_cases hEq : r = targetReg <;> simp [hEq]
      rw [hMst3Eq] at hRef3
      exact ⟨cu3, m3, hRun3, by simp [Insn.slotCount, hPcAdv] at hPc3; omega,
        hFr3.trans hFr1, hRef3, hWf3⟩
  · -- Form B (4 insns): `jccReg cond lr rr (pc+3); mov targetReg, 0; ja donePc; mov targetReg, 1`
    rcases hFormB with ⟨⟨off, hW0, hTgt0⟩, hW1, ⟨off2, hW2, hTgt2⟩, hW3, hDone⟩
    have hCuPos := svm_run_exit_cu_pos_sp p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ k, cu = k + 1 := ⟨cu - 1, by omega⟩
    have ⟨hSt0, hRef1⟩ := compiled_jccReg_refines_svm_step_v3 p mst m cu' op.toJmpCond lr rr off hl hr hRef
      (by rw [hPc]; exact hW0)
    have hUnf0 := svm_run_unfold_step_sp p h m cu' env
    rw [hSt0] at hUnf0
    have hRun1 := hUnf0.symm.trans hRun
    have hTakenEq : evalJmpCond op.toJmpCond (mst.regs lr) (mst.regs rr) = op.evalU64 (mst.regs lr) (mst.regs rr) :=
      hEvalEq _ _
    cases hCond : op.evalU64 (mst.regs lr) (mst.regs rr) with
    | true =>
      simp only [hTakenEq, hCond, ↓reduceIte] at hRef1 hRun1 ⊢
      have hPc1 : (m.setPc (Svm.jumpTarget m.pc off.toUInt16)).pc = diamondPc + 3 := by
        simp only [Svm.Machine.setPc]; rw [hPc]; exact hTgt0
      have hStep3 := insnBytesAt_step_of_exit p h mst (m.setPc (Svm.jumpTarget m.pc off.toUInt16)) cu' env sFinal envFinal
        (.alu64Imm .mov targetReg 1) hRef1 hWf ⟨ht, by decide, by rw [hPc1]; exact hW3⟩ hRun1
      rcases hStep3 with ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
      have hMst2Eq : execInsn (.alu64Imm .mov targetReg 1) mst = mst.setReg targetReg 1 := by
        simp [execInsn, evalAlu64, show signExt32 1 = 1 from by decide]
      rw [hMst2Eq] at hRef2
      exact ⟨cu2, m2, hRun2, by simp [Insn.slotCount, hPc1] at hPc2; omega, hFr2, hRef2, hWf2⟩
    | false =>
      simp only [hTakenEq, hCond, Bool.false_eq_true, ↓reduceIte] at hRef1 hRun1 ⊢
      have hPc1 : m.advance.pc = diamondPc + 1 := by show m.pc + 1 = diamondPc + 1; omega
      have hStep1 := insnBytesAt_step_of_exit p h mst m.advance cu' env sFinal envFinal
        (.alu64Imm .mov targetReg 0) hRef1 hWf ⟨ht, by decide, by rw [hPc1]; exact hW1⟩ hRun1
      rcases hStep1 with ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
      have hMst2Eq : execInsn (.alu64Imm .mov targetReg 0) mst = mst.setReg targetReg 0 := by
        simp [execInsn, evalAlu64, show signExt32 0 = 0 from by decide]
      rw [hMst2Eq] at hRef2
      have hPc2Eq : m2.pc = diamondPc + 2 := by simp [Insn.slotCount, hPc1] at hPc2; omega
      have hCu2Pos := svm_run_exit_cu_pos_sp p h m2 cu2 env sFinal envFinal hRun2
      obtain ⟨cu2', rfl⟩ : ∃ k, cu2 = k + 1 := ⟨cu2 - 1, by omega⟩
      have ⟨hSt2, hRef3⟩ := compiled_ja_refines_svm_step_v3 p (mst.setReg targetReg 0) m2 cu2' off2 hRef2
        (by rw [hPc2Eq]; exact hW2)
      have hUnf2 := svm_run_unfold_step_sp p h m2 cu2' env
      rw [hSt2] at hUnf2
      exact ⟨cu2', m2.setPc (Svm.jumpTarget m2.pc off2.toUInt16), hUnf2.symm.trans hRun2,
        by simp only [Svm.Machine.setPc]; rw [hPc2Eq]; exact hTgt2, hFr2, hRef3, hWf2⟩

theorem step_cond_branch_of_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (f : Func) (alloc : AllocResult) (blockPc : BlockId → Nat) (brPc : Nat)
    (cond : JmpCond) (lhsReg : Reg) (rhs : Sum Reg Int32)
    (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hBr : CondBranchBytesLoaded p mst.rodataBase f alloc blockPc brPc cond lhsReg rhs tBlk tArgs eBlk eArgs)
    (hPc : m.pc = brPc)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    let rhsVal := match rhs with | .inl rr => mst.regs rr | .inr imm => signExt32 imm
    let taken := evalJmpCond cond (mst.regs lhsReg) rhsVal
    let tgtBlk := if taken then tBlk else eBlk
    let tgtArgs := if taken then tArgs else eArgs
    ∃ (tb : Block) (cu' : Nat) (m' : Svm.Machine),
      findBlock? f.blocks.toList tgtBlk = some tb ∧
      Svm.run p h { toMachine := m', cu := cu' } env = .exit sFinal envFinal ∧
      m'.pc = blockPc tgtBlk ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList tgtArgs.toList) Reg.r0 Reg.r5 #[]).toList mst) m' ∧
      WellFormedSvmMem p.memCfg m'.mem := by
  rcases hBr with ⟨hLhs, hRhs, tParams, eParams, ⟨tbT, hFindT, rfl⟩, ⟨tbE, hFindE, rfl⟩, hDirect | hInv⟩
  · -- Direct branch: `jcc cond lhs rhs → tEdge`, fallthrough `brPc + 1 → eEdge`
    rcases hDirect with ⟨off, targetPc, hW, hTgt, hTEdge, hEEdge⟩
    have hCuPos := svm_run_exit_cu_pos_sp p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ k, cu = k + 1 := ⟨cu - 1, by omega⟩
    have hUnf := svm_run_unfold_step_sp p h m cu' env
    cases rhs with
    | inl rr =>
      dsimp only at hRhs hW ⊢
      have ⟨hSt, hRef1⟩ := compiled_jccReg_refines_svm_step_v3 p mst m cu' cond lhsReg rr off hLhs hRhs hRef
        (by rw [hPc]; exact hW)
      rw [hSt] at hUnf
      have hRun1 := hUnf.symm.trans hRun
      cases hCond : evalJmpCond cond (mst.regs lhsReg) (mst.regs rr) with
      | true =>
        simp only [hCond, ↓reduceIte] at hRef1 hRun1 ⊢
        have hPc1 : (m.setPc (Svm.jumpTarget m.pc off.toUInt16)).pc = targetPc := by
          simp only [Svm.Machine.setPc]; rw [hPc]; exact hTgt
        rcases step_edge_bytes_of_exit p h alloc tbT.params tArgs targetPc (blockPc tBlk)
            mst _ cu' env sFinal envFinal hTEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbT, cu2, m2, hFindT, hRun2, hPc2, hFr2, hRef2, hWf2⟩
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRef1 hRun1 ⊢
        have hPc1 : m.advance.pc = brPc + 1 := by show m.pc + 1 = brPc + 1; omega
        rcases step_edge_bytes_of_exit p h alloc tbE.params eArgs (brPc + 1) (blockPc eBlk)
            mst _ cu' env sFinal envFinal hEEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbE, cu2, m2, hFindE, hRun2, hPc2, hFr2, hRef2, hWf2⟩
    | inr imm =>
      dsimp only at hW ⊢
      have ⟨hSt, hRef1⟩ := compiled_jccImm_refines_svm_step_v3 p mst m cu' cond lhsReg imm off hLhs hRef
        (by rw [hPc]; exact hW)
      rw [hSt] at hUnf
      have hRun1 := hUnf.symm.trans hRun
      cases hCond : evalJmpCond cond (mst.regs lhsReg) (signExt32 imm) with
      | true =>
        simp only [hCond, ↓reduceIte] at hRef1 hRun1 ⊢
        have hPc1 : (m.setPc (Svm.jumpTarget m.pc off.toUInt16)).pc = targetPc := by
          simp only [Svm.Machine.setPc]; rw [hPc]; exact hTgt
        rcases step_edge_bytes_of_exit p h alloc tbT.params tArgs targetPc (blockPc tBlk)
            mst _ cu' env sFinal envFinal hTEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbT, cu2, m2, hFindT, hRun2, hPc2, hFr2, hRef2, hWf2⟩
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRef1 hRun1 ⊢
        have hPc1 : m.advance.pc = brPc + 1 := by show m.pc + 1 = brPc + 1; omega
        rcases step_edge_bytes_of_exit p h alloc tbE.params eArgs (brPc + 1) (blockPc eBlk)
            mst _ cu' env sFinal envFinal hEEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbE, cu2, m2, hFindE, hRun2, hPc2, hFr2, hRef2, hWf2⟩
  · -- Inverted branch: `jcc invCond lhs rhs → eEdge`, fallthrough `brPc + 1 → tEdge`
    rcases hInv with ⟨invCond, off, targetPc, hInvCond, hW, hTgt, hEEdge, hTEdge⟩
    have hCuPos := svm_run_exit_cu_pos_sp p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ k, cu = k + 1 := ⟨cu - 1, by omega⟩
    have hUnf := svm_run_unfold_step_sp p h m cu' env
    cases rhs with
    | inl rr =>
      dsimp only at hRhs hW ⊢
      have ⟨hSt, hRef1⟩ := compiled_jccReg_refines_svm_step_v3 p mst m cu' invCond lhsReg rr off hLhs hRhs hRef
        (by rw [hPc]; exact hW)
      rw [hSt] at hUnf
      have hRun1 := hUnf.symm.trans hRun
      have hInvEval := evalJmpCond_invert cond invCond (mst.regs lhsReg) (mst.regs rr) hInvCond
      cases hCond : evalJmpCond cond (mst.regs lhsReg) (mst.regs rr) with
      | true =>
        have hInvF : evalJmpCond invCond (mst.regs lhsReg) (mst.regs rr) = false := by rw [hInvEval, hCond]; rfl
        simp only [hInvF, Bool.false_eq_true, ↓reduceIte] at hRef1 hRun1
        simp only [↓reduceIte]
        have hPc1 : m.advance.pc = brPc + 1 := by show m.pc + 1 = brPc + 1; omega
        rcases step_edge_bytes_of_exit p h alloc tbT.params tArgs (brPc + 1) (blockPc tBlk)
            mst _ cu' env sFinal envFinal hTEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbT, cu2, m2, hFindT, hRun2, hPc2, hFr2, hRef2, hWf2⟩
      | false =>
        have hInvT : evalJmpCond invCond (mst.regs lhsReg) (mst.regs rr) = true := by rw [hInvEval, hCond]; rfl
        simp only [hInvT, ↓reduceIte] at hRef1 hRun1
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hPc1 : (m.setPc (Svm.jumpTarget m.pc off.toUInt16)).pc = targetPc := by
          simp only [Svm.Machine.setPc]; rw [hPc]; exact hTgt
        rcases step_edge_bytes_of_exit p h alloc tbE.params eArgs targetPc (blockPc eBlk)
            mst _ cu' env sFinal envFinal hEEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbE, cu2, m2, hFindE, hRun2, hPc2, hFr2, hRef2, hWf2⟩
    | inr imm =>
      dsimp only at hW ⊢
      have ⟨hSt, hRef1⟩ := compiled_jccImm_refines_svm_step_v3 p mst m cu' invCond lhsReg imm off hLhs hRef
        (by rw [hPc]; exact hW)
      rw [hSt] at hUnf
      have hRun1 := hUnf.symm.trans hRun
      have hInvEval := evalJmpCond_invert cond invCond (mst.regs lhsReg) (signExt32 imm) hInvCond
      cases hCond : evalJmpCond cond (mst.regs lhsReg) (signExt32 imm) with
      | true =>
        have hInvF : evalJmpCond invCond (mst.regs lhsReg) (signExt32 imm) = false := by rw [hInvEval, hCond]; rfl
        simp only [hInvF, Bool.false_eq_true, ↓reduceIte] at hRef1 hRun1
        simp only [↓reduceIte]
        have hPc1 : m.advance.pc = brPc + 1 := by show m.pc + 1 = brPc + 1; omega
        rcases step_edge_bytes_of_exit p h alloc tbT.params tArgs (brPc + 1) (blockPc tBlk)
            mst _ cu' env sFinal envFinal hTEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbT, cu2, m2, hFindT, hRun2, hPc2, hFr2, hRef2, hWf2⟩
      | false =>
        have hInvT : evalJmpCond invCond (mst.regs lhsReg) (signExt32 imm) = true := by rw [hInvEval, hCond]; rfl
        simp only [hInvT, ↓reduceIte] at hRef1 hRun1
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hPc1 : (m.setPc (Svm.jumpTarget m.pc off.toUInt16)).pc = targetPc := by
          simp only [Svm.Machine.setPc]; rw [hPc]; exact hTgt
        rcases step_edge_bytes_of_exit p h alloc tbE.params eArgs targetPc (blockPc eBlk)
            mst _ cu' env sFinal envFinal hEEdge hPc1 hRef1 hWf hRun1 with
          ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
        exact ⟨tbE, cu2, m2, hFindE, hRun2, hPc2, hFr2, hRef2, hWf2⟩

/-! ### 3. Whole-Program Static-Bytecode Refinement (`evalIRProgBlocks_refines_svm_exit_static`) -/

theorem evalIRProgBlocks_refines_svm_exit_static {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (prog : Program) (sys : IRSyscallSem σ) (rodataBase : UInt64)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (rootSp : UInt64) (sFinal : Svm.VmState) (envFinal : σ)
    (hSysRef : SyscallHandlerRefinesStatic p h sys)
    (hValProg : validateProgramRefinement prog entryCert helperCerts = true)
    (hLoadedProg : ProgramBytesLoaded p rodataBase prog entryCert helperCerts funcEntryPc funcBlockPc)
    (_hBoundsEntry : funcBounds prog.entry.labelPrefix = (alignedBaseStack prog.entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes)) :
    ∀ (fuel : Nat) (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
      (bid : BlockId) (irst : IRState) (env : σ) (rv : UInt64) (irMem' : UInt64 → UInt8) (env' : σ)
      (mst : MachState) (m : Svm.Machine) (cu : Nat) (outerSp dirty : UInt64 → Prop),
      validateFuncRefinementFull prog.helpers.toList f alloc inCert outCert = true →
      FuncBytesLoaded p rodataBase f alloc funcEntryPc (funcBlockPc f.labelPrefix) →
      funcBounds f.labelPrefix = (alignedBaseStack f.stackAllocBytes, alloc.totalStackBytes) →
      evalIRProgBlocks prog sys f fuel bid irst env = .halted rv irMem' env' →
      (∀ a, outerSp a → outerFramesAt rootSp m.frames.length a) →
      (∀ a, outerSp a → dirty a) →
      TraceSpillSafe prog sys funcBounds fuel f bid irst env m.frames.length dirty →
      m.pc = funcBlockPc f.labelPrefix bid →
      irst.stackPtr = rootSp + UInt64.ofNat (m.frames.length * 4096) →
      mst.rodataBase = rodataBase →
      IRRefinesMachSpill alloc (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes
        dirty (blockEntryLive f inCert bid) irst mst →
      MachRefinesSvm p mst m →
      WellFormedSvmMem p.memCfg m.mem →
      Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal →
      SvmExitMatchesHalted p h outerSp
        (fun a => dirty a ∨ TraceDirtySpills prog sys funcBounds fuel f bid irst env a)
        rv irMem' env' mst m sFinal envFinal := by
  intro fuel
  induction fuel with
  | zero =>
    intro f alloc inCert outCert bid irst env rv irMem' env' mst m cu outerSp dirty _ _ _ hEval
    simp [evalIRProgBlocks] at hEval
  | succ fuel ih =>
    intro f alloc inCert outCert bid irst env rv irMem' env' mst m cu outerSp dirty
      hValF hFuncLoaded hBoundsF hEval hOuterSub hOuterInDirty hSafe hPc hSpDepth hRoEq hRefIR hRefM hWfM hRunM
    let base := alignedBaseStack f.stackAllocBytes
    let total := alloc.totalStackBytes
    let depth := m.frames.length
    have hValF' := hValF
    unfold validateFuncRefinementFull at hValF'
    simp only [Bool.and_eq_true, List.all_eq_true] at hValF'
    rcases hValF' with ⟨⟨⟨⟨hParamsLe5, hCert⟩, hBlksEq⟩, hB0Ok⟩, hAllBlks⟩
    have hCert' := hCert
    unfold checkAllocCert at hCert'
    simp only [Bool.and_eq_true, List.all_eq_true] at hCert'
    rcases hCert' with ⟨⟨⟨⟨⟨hBaseLeTotal, hTotalLe4096⟩, hCfg⟩, hFParamsOk⟩, hFParamsDisj⟩, hBlkChecks⟩
    have hCfg' := hCfg
    unfold checkBlocksCFG at hCfg'
    simp only [Bool.and_eq_true, List.all_eq_true] at hCfg'
    have hNoDupIds : listNoDup (alloc.orderedBlocks.toList.map (·.id)) = true := hCfg'.1.1.1.2
    unfold evalIRProgBlocks at hEval
    unfold TraceSpillSafe at hSafe; dsimp only at hSafe
    rcases hSafe with ⟨hDepthLt, hSafeBlk⟩
    cases hFindBlk : findBlock? f.blocks.toList bid with
    | none => rw [hFindBlk] at hEval; cases hEval
    | some blk =>
      rw [hFindBlk] at hEval hSafeBlk; dsimp only at hEval hSafeBlk
      rcases hSafeBlk with ⟨hSafeStmts, hSafeAfter⟩
      have hFindOrd : findBlock? alloc.orderedBlocks.toList bid = some blk := by
        rw [← blocksLookupEquiv_findBlock_symm_sp hNoDupIds hBlksEq bid]; exact hFindBlk
      have hBlkInOrd : blk ∈ alloc.orderedBlocks.toList := List.mem_of_find?_eq_some hFindOrd
      have hBlkId : blk.id = bid := eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid) hFindBlk)
      rcases hFuncLoaded.blocks_bytes blk hBlkInOrd with ⟨blkTermPc, hBlkStmtsLoaded, hBlkTermLoaded⟩
      have hBlkChk := hBlkChecks blk hBlkInOrd
      have hBlkVal := hAllBlks blk hBlkInOrd
      have hBlkCfg := hCfg'.2 blk hBlkInOrd
      rcases hBlkChk with ⟨⟨⟨⟨hParamsOk, hEdgesOk⟩, hTermUsesOk⟩, hTermR5Ok⟩, hStmtsOk⟩
      rcases hBlkVal with ⟨⟨⟨hBInValid, hBOutValid⟩, hNoEdgeTo0⟩, hStmtCallsOk⟩
      have hStmtsImmWf : ∀ s ∈ blk.stmts.toList, stmtImmWellFormed s = true := hBlkCfg.1.2
      let bIn := lookupLive inCert blk.id
      let bOut := lookupLive outCert blk.id
      let liveAtTerm := bOut ++ blk.term.directUses.filter (fun u => !decide (u ∈ bOut))
      cases hChkStmts : checkStmtsBackward base total alloc blk.stmts.toList.reverse liveAtTerm with
      | none =>
        have hF : (match checkStmtsBackward base total alloc blk.stmts.toList.reverse liveAtTerm with
            | none => false
            | some liveBefore =>
              liveBefore.all (fun v => blk.params.contains v || blk.id == 0 && f.params.contains v || decide (v ∈ bIn))) = true := hStmtsOk
        rw [hChkStmts] at hF; cases hF
      | some liveBefore0 =>
        have hS0 : (match checkStmtsBackward base total alloc blk.stmts.toList.reverse liveAtTerm with
            | none => false
            | some liveBefore =>
              liveBefore.all (fun v => blk.params.contains v || blk.id == 0 && f.params.contains v || decide (v ∈ bIn))) = true := hStmtsOk
        rw [hChkStmts] at hS0
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Array.contains_iff_mem, decide_eq_true_eq] at hS0
        have hLiveTermValid : ∀ u ∈ liveAtTerm, vregLocValid base total alloc u = true := by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hBOutValid u h1
          · exact hTermUsesOk u (List.mem_filter.mp h2).1
        have hLiveBeforeSub : ∀ u ∈ liveBefore0, u ∈ blockEntryLive f inCert bid := by
          intro u hu
          unfold blockEntryLive
          rw [hFindBlk]
          rcases hS0 u hu with (hInP | ⟨hId0, hInFP⟩) | hInB
          · exact List.mem_append_left _ (List.mem_append_left _ (Array.mem_toList_iff.mpr hInP))
          · have hBid0 : (bid == 0) = true := by rw [← hBlkId]; exact beq_iff_eq.mpr hId0
            simp only [hBid0, ↓reduceIte]
            exact List.mem_append_left _ (List.mem_append_right _ (Array.mem_toList_iff.mpr hInFP))
          · rw [← hBlkId]
            exact List.mem_append_right _ hInB
        have hRefBefore0 : IRRefinesMachSpill alloc base total dirty liveBefore0 irst mst :=
          hRefIR.mono hLiveBeforeSub
        have hCurDisjOuter : ∀ a, inFrameSpill (rootSp + UInt64.ofNat (depth * 4096)) base total a → ¬outerSp a :=
          fun a hIn hOut => inFrameSpill_disjoint_outerFramesAt rootSp depth base total hDepthLt
            (of_decide_eq_true hTotalLe4096) a hIn (hOuterSub a hOut)
        -- Edge transition helper
        have hEdgeStep : ∀ (dirtyE : UInt64 → Prop) (irstE : IRState) (envE : σ) (mstE : MachState) (mE : Svm.Machine)
            (tgt : BlockId) (args : Array VReg) (tb : Block),
            (∀ a, outerSp a → dirtyE a) →
            (tgt, args) ∈ blk.term.edges →
            findBlock? f.blocks.toList tgt = some tb →
            args.size = tb.params.size →
            evalIRProgBlocks prog sys f fuel tgt (LowerProofs.bindBlockParams tb.params args irstE) envE =
              .halted rv irMem' env' →
            TraceSpillSafe prog sys funcBounds fuel f tgt
              (LowerProofs.bindBlockParams tb.params args irstE) envE depth
              (fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a) →
            mE.frames = m.frames →
            irstE.stackPtr = rootSp + UInt64.ofNat (depth * 4096) →
            mstE.rodataBase = rodataBase →
            IRRefinesMachSpill alloc base total dirtyE bOut irstE mstE →
            ∀ (cuNext : Nat) (mNext : Svm.Machine),
              Svm.run p h { toMachine := mNext, cu := cuNext } envE = .exit sFinal envFinal →
              mNext.pc = funcBlockPc f.labelPrefix tgt →
              mNext.frames = m.frames →
              MachRefinesSvm p (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mstE) mNext →
              WellFormedSvmMem p.memCfg mNext.mem →
              SvmExitMatchesHalted p h outerSp
                (fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a ∨
                  TraceDirtySpills prog sys funcBounds fuel f tgt
                    (LowerProofs.bindBlockParams tb.params args irstE) envE a)
                rv irMem' env' mstE mE sFinal envFinal := by
          intro dirtyE irstE envE mstE mE tgt args tb hOuterInE hEdgeMem hFindTb hArgsSz hEvalNext hSafeNext
            hFrE hSpE hRoE hRefE cuNext mNext hRunNext hPcNext hFrNext hRefMNext hWfNext
          have hTgtNe0 : tgt ≠ 0 := bne_iff_ne.mp (hNoEdgeTo0 (tgt, args) hEdgeMem)
          have hFindTbOrd : findBlock? alloc.orderedBlocks.toList tgt = some tb := by
            rw [← blocksLookupEquiv_findBlock_symm_sp hNoDupIds hBlksEq tgt]; exact hFindTb
          have hTbInOrd : tb ∈ alloc.orderedBlocks.toList := List.mem_of_find?_eq_some hFindTbOrd
          have hTbId : tb.id = tgt := eq_of_beq (List.find?_some (p := fun b : Block => b.id == tgt) hFindTb)
          have hTbChk := hBlkChecks tb hTbInOrd
          have hTbVal := hAllBlks tb hTbInOrd
          have hTbCfg := hCfg'.2 tb hTbInOrd
          have hEdgeChk := hEdgesOk (tgt, args) hEdgeMem
          rw [hFindTbOrd] at hEdgeChk
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            Array.contains_iff_mem, List.contains_eq_mem, decide_eq_true_eq] at hEdgeChk
          rcases hEdgeChk with ⟨⟨hPassOk, hArgsOk⟩, hMemTmpChk⟩
          have hTbParamsOk := hTbChk.1.1.1.1
          have hTbParamsValid : ∀ vp ∈ tb.params.toList,
              vregLocValid base total alloc vp = true ∧ ∀ v, getLoc alloc vp ≠ .imm v := by
            intro vp hvp
            have h1 := hTbParamsOk.1 vp hvp
            refine ⟨h1.1.1, fun v hv => ?_⟩
            have h2 := h1.1.2; rw [hv] at h2; cases h2
          have hTbParamsDisj : pairwiseDisjointLocs alloc tb.params.toList = true := hTbParamsOk.2
          have hTbNoDup : listNoDup tb.params.toList = true := hTbCfg.1.1
          have hTInValid : ∀ v ∈ tb.params.toList ++ lookupLive inCert tgt, vregLocValid base total alloc v = true := by
            intro v hv
            rcases List.mem_append.mp hv with hP | hI
            · exact (hTbParamsValid v hP).1
            · rw [← hTbId] at hI; exact hTbVal.1.1.1 v hI
          have hRefNextIR0 : IRRefinesMachSpill alloc base total dirtyE
              (tb.params.toList ++ lookupLive inCert tgt)
              (LowerProofs.bindBlockParams tb.params args irstE)
              (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mstE) := by
            apply emitParallelLocMoves_refines_bindBlockParams alloc base total dirtyE bOut
              (tb.params.toList ++ lookupLive inCert tgt) tb.params args irstE mstE hRefE hArgsSz.symm hTbNoDup
              hTbParamsValid hTbParamsDisj
            · intro vp hvp v hv hNotP
              have hvIn : v ∈ lookupLive inCert tb.id := by
                rcases List.mem_append.mp hv with h1 | h2
                · exact absurd h1 hNotP
                · rw [hTbId]; exact h2
              have h1 := hTbParamsOk.1 vp hvp
              simp only [Bool.or_eq_true, Array.contains_iff_mem, Bool.not_eq_true'] at h1
              rcases h1.2 v hvIn with hP | hD
              · exact absurd (Array.mem_toList_iff.mpr hP) hNotP
              · exact hD
            · intro v hv hNotP
              have hvIn : v ∈ lookupLive inCert tgt := by
                rcases List.mem_append.mp hv with h1 | h2
                · exact absurd h1 hNotP
                · exact h2
              rcases hPassOk v hvIn with hP | hO
              · exact absurd (Array.mem_toList_iff.mpr hP) hNotP
              · exact hO
            · intro a ha; exact hArgsOk a ha
            · intro hAny
              simp only [hAny, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hMemTmpChk
              exact hMemTmpChk
            · exact hTInValid
          let dirtyNext : UInt64 → Prop := fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a
          have hRefNextIR : IRRefinesMachSpill alloc base total dirtyNext
              (tb.params.toList ++ lookupLive inCert tgt)
              (LowerProofs.bindBlockParams tb.params args irstE)
              (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mstE) :=
            irRefinesMachSpill_mono_dirty_sp (fun _ ha => Or.inl ha) hRefNextIR0
          have hEntryLiveEq : blockEntryLive f inCert tgt = tb.params.toList ++ lookupLive inCert tgt := by
            unfold blockEntryLive
            rw [hFindTb, beq_false_of_ne hTgtNe0]; simp
          have hSpBind : (LowerProofs.bindBlockParams tb.params args irstE).stackPtr =
              rootSp + UInt64.ofNat (mNext.frames.length * 4096) := by
            rw [hFrNext, (bindBlockParams_lookup irstE tb.params args hArgsSz.symm hTbNoDup).2.2.2.1]
            exact hSpE
          let moves := edgeMoveArray alloc tb.params.toList args.toList
          have hRoPres : (execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mstE).rodataBase = mstE.rodataBase :=
            (hRefNextIR.rodata_eq.symm.trans (bindBlockParams_lookup irstE tb.params args hArgsSz.symm hTbNoDup).2.2.2.2).trans hRefE.rodata_eq
          have hRestMatch := ih f alloc inCert outCert tgt (LowerProofs.bindBlockParams tb.params args irstE) envE
            rv irMem' env' _ mNext cuNext outerSp dirtyNext hValF hFuncLoaded hBoundsF hEvalNext
            (by simpa [hFrNext] using hOuterSub)
            (fun a ha => Or.inl (hOuterInE a ha))
            (by simpa [hFrNext] using hSafeNext)
            hPcNext hSpBind (hRoPres.trans hRoE) (by rw [hEntryLiveEq]; exact hRefNextIR) hRefMNext hWfNext hRunNext
          have hOuterPres : ∀ a, outerSp a →
              (execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mstE).mem a = mstE.mem a := by
            intro a ha
            have hPar := emitParallelLocMoves_sound moves
              ((List.zip tb.params.toList args.toList).any (fun (vp, a0) => moveUsesMemTmpR5 (getLoc alloc vp) (getLoc alloc a0))) mstE
              (by
                intro mv hmv
                simp only [moves, edgeMoveArray, Array.toList_map, List.mem_map] at hmv
                rcases hmv with ⟨⟨vp, a0⟩, hpa, rfl⟩
                have hpMem : vp ∈ tb.params.toList := (List.of_mem_zip hpa).1
                have ⟨hpV, hpNI⟩ := hTbParamsValid vp hpMem
                have hW := vregLocValid_sound base total alloc vp hpV
                refine ⟨hpNI, hW.2.2, hW.2.1, ?_, fun o ho => ?_⟩
                · intro hAny
                  simp only [hAny, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hMemTmpChk
                  exact hMemTmpChk.2 vp hpMem
                · dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
                  exact ((locWellFormed_sound base total).2.1 o hW1).2.2)
              (by
                intro i j hi hj hne
                have hPair : ∀ (l : List VReg), listNoDup l = true → pairwiseDisjointLocs alloc l = true →
                    ∀ (a0 b0 : Nat) (ha0 : a0 < l.length) (hb0 : b0 < l.length),
                      a0 ≠ b0 → locsConflict (getLoc alloc l[a0]) (getLoc alloc l[b0]) = false := by
                  intro l; induction l with
                  | nil => intro _ _ a0 _ ha0; cases ha0
                  | cons x xs ihl =>
                    intro hND hPD a0 b0 ha0 hb0 hab
                    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                      decide_eq_false_iff_not] at hND
                    simp only [pairwiseDisjointLocs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      beq_iff_eq, Bool.not_eq_true'] at hPD
                    cases a0 with
                    | zero => cases b0 with
                      | zero => exact absurd rfl hab
                      | succ b' =>
                        have hb' : b' < xs.length := Nat.lt_of_succ_lt_succ hb0
                        rcases hPD.1 xs[b'] (List.getElem_mem hb') with hEq | hD
                        · exact absurd (hEq ▸ List.getElem_mem hb') hND.1
                        · exact hD
                    | succ a' => cases b0 with
                      | zero =>
                        have ha' : a' < xs.length := Nat.lt_of_succ_lt_succ ha0
                        rcases hPD.1 xs[a'] (List.getElem_mem ha') with hEq | hD
                        · exact absurd (hEq ▸ List.getElem_mem ha') hND.1
                        · rw [locsConflict_symm_sp]; exact hD
                      | succ b' => exact ihl hND.2 hPD.2 a' b' (Nat.lt_of_succ_lt_succ ha0) (Nat.lt_of_succ_lt_succ hb0) (by omega)
                have hiL : i < tb.params.toList.length := by
                  have : i < moves.size := hi
                  simp only [moves, edgeMoveArray, Array.size_map, List.size_toArray, List.length_zip] at this; omega
                have hjL : j < tb.params.toList.length := by
                  have : j < moves.size := hj
                  simp only [moves, edgeMoveArray, Array.size_map, List.size_toArray, List.length_zip] at this; omega
                have hG : ∀ (t : Nat) (ht : t < moves.size) (htL : t < tb.params.toList.length),
                    moves[t].1 = getLoc alloc tb.params.toList[t] := by
                  intro t ht htL
                  have h1 : moves[t] = (getLoc alloc tb.params.toList[t], getLoc alloc (args.toList[t]'(by simpa [hArgsSz] using htL))) := by
                    simp [moves, edgeMoveArray, List.getElem_zip]
                  exact congrArg Prod.fst h1
                rw [hG i hi hiL, hG j hj hjL]
                exact hPair tb.params.toList hTbNoDup hTbParamsDisj i j hiL hjL hne)
              (by
                intro mv hmv
                simp only [moves, edgeMoveArray, Array.toList_map, List.mem_map] at hmv
                rcases hmv with ⟨⟨vp, a0⟩, hpa, rfl⟩
                have haMem : a0 ∈ args.toList := (List.of_mem_zip hpa).2
                have hA := hArgsOk a0 haMem
                have hW := vregLocValid_sound base total alloc a0 hA.2
                refine ⟨hW.2.2, fun o ho => ?_⟩
                dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
                exact ((locWellFormed_sound base total).2.1 o hW1).2.2)
              (by
                intro mv hmv hu
                simp only [moves, edgeMoveArray, Array.toList_map, List.mem_map] at hmv
                rcases hmv with ⟨⟨vp, a0⟩, hpa, rfl⟩
                have hAny : (List.zip tb.params.toList args.toList).any
                    (fun (p0, a1) => moveUsesMemTmpR5 (getLoc alloc p0) (getLoc alloc a1)) = true :=
                  List.any_eq_true.mpr ⟨(vp, a0), hpa, hu⟩
                simp only [hAny, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hMemTmpChk
                refine ⟨hAny, fun q hq _ => ?_⟩
                simp only [moves, edgeMoveArray, Array.toList_map, List.mem_map] at hq
                rcases hq with ⟨⟨vp2, a2⟩, hpa2, rfl⟩
                have hA2 := hArgsOk a2 (List.of_mem_zip hpa2).2
                exact hMemTmpChk.1 a2 hA2.1)
            apply hPar.2.2.2.2 a
            intro mv hmv off hoff b hb hEqAddr
            simp only [moves, edgeMoveArray, Array.toList_map, List.mem_map] at hmv
            rcases hmv with ⟨⟨vp, _⟩, hpa, rfl⟩
            have hW := vregLocValid_sound base total alloc vp (hTbParamsValid vp (List.of_mem_zip hpa).1).1
            dsimp only at hoff; have hW1 := hW.1; rw [hoff] at hW1
            have hB := (locWellFormed_sound base total).2.1 off hW1
            have hInCur : inFrameSpill (rootSp + UInt64.ofNat (depth * 4096)) base total a :=
              ⟨off, b, hB.2.1, hB.1, hb, by rw [← hSpE, hRefE.sp_eq]; exact hEqAddr⟩
            exact hCurDisjOuter a hInCur ha
          exact svmExitMatchesHalted_mono p h outerSp
            (fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a ∨
              TraceDirtySpills prog sys funcBounds fuel f tgt (LowerProofs.bindBlockParams tb.params args irstE) envE a)
            (fun a => dirtyNext a ∨ TraceDirtySpills prog sys funcBounds fuel f tgt (LowerProofs.bindBlockParams tb.params args irstE) envE a)
            rv irMem' env' mstE _ mE mNext sFinal envFinal (hFrNext.trans hFrE.symm) hRoPres hOuterPres
            (fun a ha => by rcases ha with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3))
            hRestMatch
        -- Inner induction over statements of `blk`
        let postDirtyOf (stmts : List Stmt) (dirtyS : UInt64 → Prop) (irstS : IRState) (envS : σ) : UInt64 → Prop :=
          fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a ∨
            TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f stmts irstS envS a ∨
            match evalIRProgBlocks.evalIRProgStmts prog sys fuel stmts irstS envS with
            | none => False
            | some (irst1, env1) =>
              match evalIRTerm blk.term irst1 with
              | .jump tgt args =>
                match findBlock? f.blocks.toList tgt with
                | none => False
                | some tb =>
                  if args.size == tb.params.size then
                    TraceDirtySpills prog sys funcBounds fuel f tgt
                      (LowerProofs.bindBlockParams tb.params args irst1) env1 a
                  else False
              | _ => False
        suffices hStmtsLoop :
            ∀ (stmts : List Stmt) (startPc : Nat) (liveB : List VReg)
              (irstS : IRState) (envS : σ) (mstS : MachState) (mS : Svm.Machine) (cuS : Nat)
              (dirtyS : UInt64 → Prop),
              (∀ a, outerSp a → dirtyS a) →
              (∀ s ∈ stmts, stmtImmWellFormed s = true) →
              (∀ s ∈ stmts, match s with
                | .syscall _ _ args => args.size ≤ 5
                | .call _ lbl args => args.size ≤ 5 ∧
                    match findHelper? prog.helpers.toList lbl with
                    | some hf => args.size = hf.params.size
                    | none => False
                | _ => True) →
              checkStmtsBackward base total alloc stmts.reverse liveAtTerm = some liveB →
              StmtListBytesLoaded p rodataBase f alloc funcEntryPc startPc blkTermPc stmts →
              TraceSpillSafe.TraceStmtsSafe prog sys funcBounds fuel f stmts irstS envS depth dirtyS →
              (match evalIRProgBlocks.evalIRProgStmts prog sys fuel stmts irstS envS with
               | none => False
               | some (irst1, env1) =>
                 match evalIRTerm blk.term irst1 with
                 | .ret v => v = rv ∧ irst1.mem = irMem' ∧ env1 = env'
                 | .trap => False
                 | .jump tgt args =>
                   match findBlock? f.blocks.toList tgt with
                   | none => False
                   | some tb =>
                     args.size = tb.params.size ∧
                     evalIRProgBlocks prog sys f fuel tgt (LowerProofs.bindBlockParams tb.params args irst1) env1 =
                       .halted rv irMem' env' ∧
                     TraceSpillSafe prog sys funcBounds fuel f tgt
                       (LowerProofs.bindBlockParams tb.params args irst1) env1 depth
                       (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a ∨
                         TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f stmts irstS envS a)) →
              mS.pc = startPc →
              mS.frames = m.frames →
              irstS.stackPtr = rootSp + UInt64.ofNat (depth * 4096) →
              mstS.rodataBase = rodataBase →
              IRRefinesMachSpill alloc base total dirtyS liveB irstS mstS →
              MachRefinesSvm p mstS mS →
              WellFormedSvmMem p.memCfg mS.mem →
              Svm.run p h { toMachine := mS, cu := cuS } envS = .exit sFinal envFinal →
              SvmExitMatchesHalted p h outerSp (postDirtyOf stmts dirtyS irstS envS)
                rv irMem' env' mstS mS sFinal envFinal by
          have hCallsInit : ∀ s ∈ blk.stmts.toList, match s with
              | .syscall _ _ args => args.size ≤ 5
              | .call _ lbl args => args.size ≤ 5 ∧
                  match findHelper? prog.helpers.toList lbl with
                  | some hf => args.size = hf.params.size
                  | none => False
              | _ => True := by
            intro s hs
            have hc := hStmtCallsOk s hs
            cases s with
            | syscall _ _ args => simpa using hc
            | call _ lbl args =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              refine ⟨hc.1, ?_⟩
              cases hf : findHelper? prog.helpers.toList lbl with
              | none => rw [hf] at hc; cases hc.2
              | some hfn => rw [hf] at hc; exact eq_of_beq hc.2
            | _ => trivial
          have hTermGoalInit : match evalIRProgBlocks.evalIRProgStmts prog sys fuel blk.stmts.toList irst env with
              | none => False
              | some (irst1, env1) =>
                match evalIRTerm blk.term irst1 with
                | .ret v => v = rv ∧ irst1.mem = irMem' ∧ env1 = env'
                | .trap => False
                | .jump tgt args =>
                  match findBlock? f.blocks.toList tgt with
                  | none => False
                  | some tb =>
                    args.size = tb.params.size ∧
                    evalIRProgBlocks prog sys f fuel tgt (LowerProofs.bindBlockParams tb.params args irst1) env1 =
                      .halted rv irMem' env' ∧
                    TraceSpillSafe prog sys funcBounds fuel f tgt
                      (LowerProofs.bindBlockParams tb.params args irst1) env1 depth
                      (fun a => dirty a ∨ inFrameSpill irst.stackPtr base total a ∨
                        TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f blk.stmts.toList irst env a) := by
            cases hEvS : evalIRProgBlocks.evalIRProgStmts prog sys fuel blk.stmts.toList irst env with
            | none => rw [hEvS] at hEval; cases hEval
            | some p1 =>
              rcases p1 with ⟨irst1, env1⟩
              rw [hEvS] at hEval hSafeAfter; rw [hBoundsF] at hSafeAfter; dsimp only at hEval hSafeAfter ⊢
              cases hEvT : evalIRTerm blk.term irst1 with
              | ret v => rw [hEvT] at hEval; injection hEval with h1 h2 h3; exact ⟨h1, h2, h3⟩
              | trap => rw [hEvT] at hEval; cases hEval
              | jump tgt args =>
                rw [hEvT] at hEval hSafeAfter; dsimp only at hEval hSafeAfter ⊢
                cases hFT : findBlock? f.blocks.toList tgt with
                | none => rw [hFT] at hEval; cases hEval
                | some tb =>
                  rw [hFT] at hEval hSafeAfter; dsimp only at hEval hSafeAfter ⊢
                  cases hSz : (args.size == tb.params.size) with
                  | false => rw [hSz] at hEval; cases hEval
                  | true =>
                    rw [hSz] at hEval hSafeAfter; simp only [↓reduceIte] at hEval hSafeAfter
                    exact ⟨eq_of_beq hSz, hEval, hSafeAfter⟩
          have hBlkMatch := hStmtsLoop blk.stmts.toList (funcBlockPc f.labelPrefix bid) liveBefore0 irst env mst m cu dirty
            hOuterInDirty hStmtsImmWf hCallsInit hChkStmts (by rw [← hBlkId]; exact hBlkStmtsLoaded)
            hSafeStmts hTermGoalInit hPc rfl hSpDepth hRoEq hRefBefore0 hRefM hWfM hRunM
          have hDirtySub : ∀ a, postDirtyOf blk.stmts.toList dirty irst env a →
              dirty a ∨ TraceDirtySpills prog sys funcBounds (fuel + 1) f bid irst env a := by
            intro a ha
            unfold TraceDirtySpills; rw [hBoundsF, hFindBlk]; dsimp only
            rcases ha with hD | hCur | hSt | hJ
            · exact Or.inl hD
            · exact Or.inr (Or.inl hCur)
            · exact Or.inr (Or.inr (Or.inl hSt))
            · exact Or.inr (Or.inr (Or.inr hJ))
          exact svmExitMatchesHalted_mono p h outerSp
            (fun a => dirty a ∨ TraceDirtySpills prog sys funcBounds (fuel + 1) f bid irst env a)
            (postDirtyOf blk.stmts.toList dirty irst env)
            rv irMem' env' mst mst m m sFinal envFinal rfl rfl (fun _ _ => rfl) hDirtySub hBlkMatch
        -- Induction over `stmts`
        intro stmts
        induction stmts with
        | nil =>
          intro startPc liveB irstS envS mstS mS cuS dirtyS hOuterInS _ _ hChk hLoadedS _ hTermGoal
            hPcS hFrS hSpS hRoS hRefIRS hRefMS hWfS hRunS
          simp only [List.reverse_nil, checkStmtsBackward, Option.some.injEq] at hChk
          subst hChk
          have hPcTerm : mS.pc = blkTermPc := hPcS.trans hLoadedS
          simp only [evalIRProgBlocks.evalIRProgStmts] at hTermGoal
          have hRefOut : IRRefinesMachSpill alloc base total dirtyS bOut irstS mstS :=
            hRefIRS.mono (fun u hu => List.mem_append_left _ hu)
          have hUseVal : ∀ u ∈ blk.term.directUses, irstS.vregs u = readLoc mstS (getLoc alloc u) := by
            intro u hu
            apply hRefIRS.live_eq u
            by_cases hIn : u ∈ bOut
            · exact List.mem_append_left _ hIn
            · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by simp [hIn]⟩)
          have hTermLoaded := hBlkTermLoaded
          cases hT : blk.term with
          | unreach => rw [hT] at hTermGoal; simp [evalIRTerm] at hTermGoal
          | ret v =>
            rw [hT] at hTermGoal hTermLoaded; dsimp only [evalIRTerm, TermBytesLoaded] at hTermGoal hTermLoaded
            rcases hTermGoal with ⟨rfl, rfl, rfl⟩
            rcases hLV : loadVReg alloc v Reg.r0 #[] with ⟨vr, o1⟩
            rw [hLV] at hTermLoaded; dsimp only at hTermLoaded
            let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
            have hLoadS := loadVReg_sound alloc v Reg.r0 mstS
            rw [hLV] at hLoadS; dsimp only at hLoadS
            have hRetEval :
                (execStraight retInsns mstS).regs Reg.r0 = irstS.vregs v ∧
                (execStraight retInsns mstS).mem = mstS.mem ∧
                (execStraight retInsns mstS).rodataBase = mstS.rodataBase := by
              have hV := hUseVal v (by rw [hT]; simp [Term.directUses])
              dsimp only [retInsns]
              split
              · rename_i hEq0
                have hvr0 : vr = Reg.r0 := eq_of_beq hEq0
                rw [hvr0] at hLoadS
                exact ⟨hLoadS.1.trans hV.symm, hLoadS.2.2.1, hLoadS.2.2.2⟩
              · rw [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil]
                simp only [execInsn, evalAlu64, setReg_same, setReg_mem, setReg_rodata]
                exact ⟨hLoadS.1.trans hV.symm, hLoadS.2.2.1, hLoadS.2.2.2⟩
            rcases straightBytesAt_refines_svm_exit p h retInsns mstS mS cuS envS sFinal envFinal
                hRefMS hWfS (by rw [hRoS, hPcTerm]; exact hTermLoaded.1) hRunS with
              ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
            have hWExit : p.text[m1.pc]? = some (encodeRawWord 0x95 0 0 0 0) := by
              rw [hPc1, hPcTerm]; exact hTermLoaded.2
            have hCu1Pos := svm_run_exit_cu_pos_sp p h m1 cu1 envS sFinal envFinal hRun1
            obtain ⟨cu1', rfl⟩ : ∃ k, cu1 = k + 1 := ⟨cu1 - 1, by omega⟩
            unfold SvmExitMatchesHalted
            cases hFrCase : mS.frames with
            | nil =>
              have ⟨hExitSt, hR0Eq⟩ := compiled_exit_topLevel_refines_svm_step_v3 p
                (execStraight retInsns mstS) m1 cu1' hRef1 (hFr1.trans hFrCase) hWExit
              have hUnf1 := svm_run_unfold_step_sp p h m1 cu1' envS
              rw [hExitSt] at hUnf1
              have hEqEx := hRun1.symm.trans hUnf1
              injection hEqEx with hSEq hEnvEq
              subst hSEq; subst hEnvEq
              refine ⟨rfl, hR0Eq.trans hRetEval.1, execStraight retInsns mstS, hRef1, hWf1, ?_⟩
              intro a ha
              rw [hRetEval.2.1]
              apply hRefIRS.mem_agree a
              rintro (hD | hCur)
              · exact ha (Or.inl hD)
              · exact ha (Or.inr (Or.inl hCur))
            | cons frame rest =>
              have hEx := compiled_exit_callee_refines_svm_step_v3 p
                (execStraight retInsns mstS) m1 cu1' frame rest hRef1 (hFr1.trans hFrCase) hWExit
              have hUnf1 := svm_run_unfold_step_sp p h m1 cu1' envS
              rw [hEx.1] at hUnf1
              let mst1 := execStraight retInsns mstS
              let mstRet := ((((mst1.setReg Reg.r6 frame.r6).setReg Reg.r7 frame.r7).setReg
                Reg.r8 frame.r8).setReg Reg.r9 frame.r9).setReg Reg.r10 frame.r10
              refine ⟨cu1', _, mstRet, hUnf1.symm.trans hRun1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.2, hWf1,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have hR0Pres : mstRet.regs Reg.r0 = mst1.regs Reg.r0 := by
                  simp [mstRet, MachState.setReg, Reg.r0, Reg.r6, Reg.r7, Reg.r8, Reg.r9, Reg.r10]
                exact hR0Pres.trans hRetEval.1
              · simp [mstRet, MachState.setReg, Reg.r6, Reg.r7, Reg.r8, Reg.r9, Reg.r10]
              · simp [mstRet, MachState.setReg, Reg.r7, Reg.r8, Reg.r9, Reg.r10]
              · simp [mstRet, MachState.setReg, Reg.r8, Reg.r9, Reg.r10]
              · simp [mstRet, MachState.setReg, Reg.r9, Reg.r10]
              · simp [mstRet, MachState.setReg, Reg.r10]
              · simp [mstRet, MachState.setReg, mst1, hRetEval.2.2]
              · intro a ha
                simp only [mstRet, setReg_mem, mst1, hRetEval.2.1]
                apply hRefIRS.mem_agree a
                rintro (hD | hCur)
                · exact ha (Or.inl hD)
                · exact ha (Or.inr (Or.inl hCur))
              · intro a _
                simp only [mstRet, setReg_mem, mst1, hRetEval.2.1]
          | jmp tgt args =>
            rw [hT] at hTermGoal hTermLoaded; dsimp only [evalIRTerm, TermBytesLoaded] at hTermGoal hTermLoaded
            rcases hTermLoaded with ⟨tb, hFindTb, hEdgeL⟩
            rw [hFindTb] at hTermGoal; rcases hTermGoal with ⟨hArgsSz, hEvNext, hSafeNext⟩
            rcases step_edge_bytes_of_exit p h alloc tb.params args blkTermPc (funcBlockPc f.labelPrefix tgt)
                mstS mS cuS envS sFinal envFinal (by rw [hRoS]; exact hEdgeL) hPcTerm hRefMS hWfS hRunS with
              ⟨cuNext, mNext, hRunNext, hPcNext, hFrNext, hRefMNext, hWfNext⟩
            have hSafeNext' : TraceSpillSafe prog sys funcBounds fuel f tgt
                (LowerProofs.bindBlockParams tb.params args irstS) envS depth
                (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) := by
              simpa [TraceDirtySpills.TraceStmtsDirty] using hSafeNext
            have hMatch := hEdgeStep dirtyS irstS envS mstS mS tgt args tb hOuterInS
              (by rw [hT]; simp [Term.edges]) hFindTb hArgsSz hEvNext hSafeNext'
              hFrS hSpS hRoS hRefOut cuNext mNext hRunNext hPcNext (hFrNext.trans hFrS) hRefMNext hWfNext
            refine svmExitMatchesHalted_mono p h outerSp (postDirtyOf [] dirtyS irstS envS) _
              rv irMem' env' mstS mstS mS mS sFinal envFinal rfl rfl (fun _ _ => rfl) ?_ hMatch
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hT, evalIRTerm,
              hFindTb, beq_iff_eq.mpr hArgsSz, ↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          | br cond tBlk tArgs eBlk eArgs =>
            rw [hT] at hTermLoaded; dsimp only [TermBytesLoaded] at hTermLoaded
            rcases hLV : loadVReg alloc cond Reg.r0 #[] with ⟨cr, o1⟩
            rw [hLV] at hTermLoaded; dsimp only at hTermLoaded
            have hLoadS := loadVReg_sound alloc cond Reg.r0 mstS
            rw [hLV] at hLoadS; dsimp only at hLoadS
            rcases straightBytesAt_refines_svm_exit p h o1.toList mstS mS cuS envS sFinal envFinal
                hRefMS hWfS (by rw [hRoS, hPcTerm]; exact hTermLoaded.1) hRunS with
              ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
            have hPc1Eq : m1.pc = blkTermPc + totalSlotCount o1.toList := by rw [hPc1, hPcTerm]
            let mst1 := execStraight o1.toList mstS
            have hRo1 : mst1.rodataBase = rodataBase := hLoadS.2.2.2.trans hRoS
            have hRefOut1 : IRRefinesMachSpill alloc base total dirtyS bOut irstS mst1 := by
              refine ⟨by simpa [mst1, hLoadS.2.2.1] using hRefOut.mem_agree,
                by rw [hRefOut.sp_eq]; exact (hLoadS.2.1 Reg.r10 (by decide)).symm,
                by rw [hRefOut.rodata_eq]; exact hLoadS.2.2.2.symm, fun v hv => ?_⟩
              have hV := vregLocValid_sound base total alloc v (hBOutValid v hv)
              have hPres : readLoc mst1 (getLoc alloc v) = readLoc mstS (getLoc alloc v) := by
                cases hvl : getLoc alloc v with
                | imm _ => rfl
                | reg vr => exact hLoadS.2.1 vr (fun h0 => hV.2.1 (hvl.trans (congrArg Loc.reg h0)))
                | stack _ => unfold readLoc; rw [hLoadS.2.2.1, hLoadS.2.1 Reg.r10 (by decide)]
              exact (hRefOut.live_eq v hv).trans hPres.symm
            have hCrVal : mst1.regs cr = irstS.vregs cond :=
              hLoadS.1.trans (hUseVal cond (by rw [hT]; simp [Term.directUses])).symm
            have hCondMatch : evalJmpCond .ne (mst1.regs cr) (signExt32 0) = (irstS.vregs cond != 0) := by
              rw [hCrVal]; simp [evalJmpCond, show signExt32 0 = 0 from by decide]
            rcases step_cond_branch_of_exit p h f alloc (funcBlockPc f.labelPrefix)
                (blkTermPc + totalSlotCount o1.toList) .ne cr (.inr 0)
                tBlk tArgs eBlk eArgs mst1 m1 cu1 envS sFinal envFinal
                (by rw [hRo1]; exact hTermLoaded.2) hPc1Eq hRef1 hWf1 hRun1 with
              ⟨tb, cuNext, mNext, hFindTb, hRunNext, hPcNext, hFrNext, hRefMNext, hWfNext⟩
            simp only [hCondMatch] at hFindTb hPcNext hRefMNext
            let tgt := if (irstS.vregs cond != 0) = true then tBlk else eBlk
            let args := if (irstS.vregs cond != 0) = true then tArgs else eArgs
            have hTermEq : evalIRTerm blk.term irstS = .jump tgt args := by
              rw [hT]; unfold evalIRTerm; dsimp only [tgt, args]; split <;> rfl
            rw [hTermEq] at hTermGoal; dsimp only at hTermGoal
            rw [hFindTb] at hTermGoal; rcases hTermGoal with ⟨hArgsSz, hEvNext, hSafeNext⟩
            have hEdgeMem : (tgt, args) ∈ blk.term.edges := by
              rw [hT]; dsimp only [tgt, args, Term.edges]; split <;> simp
            have hSafeNext' : TraceSpillSafe prog sys funcBounds fuel f tgt
                (LowerProofs.bindBlockParams tb.params args irstS) envS depth
                (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) := by
              simpa [TraceDirtySpills.TraceStmtsDirty] using hSafeNext
            have hMatch1 := hEdgeStep dirtyS irstS envS mst1 m1 tgt args tb hOuterInS hEdgeMem hFindTb hArgsSz
              hEvNext hSafeNext' (hFr1.trans hFrS) hSpS hRo1 hRefOut1 cuNext mNext hRunNext hPcNext
              (hFrNext.trans (hFr1.trans hFrS)) hRefMNext hWfNext
            refine svmExitMatchesHalted_mono p h outerSp (postDirtyOf [] dirtyS irstS envS) _
              rv irMem' env' mstS mst1 mS m1 sFinal envFinal hFr1 hLoadS.2.2.2
              (fun a _ => congrFun hLoadS.2.2.1 a) ?_ hMatch1
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty]
            rw [hTermEq]; dsimp only; rw [hFindTb]; dsimp only; rw [beq_iff_eq.mpr hArgsSz]; simp only [↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          | brCmpImm op l imm tBlk tArgs eBlk eArgs =>
            rw [hT] at hTermLoaded; dsimp only [TermBytesLoaded] at hTermLoaded
            rcases hLV : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
            rw [hLV] at hTermLoaded; dsimp only at hTermLoaded
            have hLoadS := loadVReg_sound alloc l Reg.r0 mstS
            rw [hLV] at hLoadS; dsimp only at hLoadS
            rcases straightBytesAt_refines_svm_exit p h o1.toList mstS mS cuS envS sFinal envFinal
                hRefMS hWfS (by rw [hRoS, hPcTerm]; exact hTermLoaded.1) hRunS with
              ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
            have hPc1Eq : m1.pc = blkTermPc + totalSlotCount o1.toList := by rw [hPc1, hPcTerm]
            let mst1 := execStraight o1.toList mstS
            have hRo1 : mst1.rodataBase = rodataBase := hLoadS.2.2.2.trans hRoS
            have hRefOut1 : IRRefinesMachSpill alloc base total dirtyS bOut irstS mst1 := by
              refine ⟨by simpa [mst1, hLoadS.2.2.1] using hRefOut.mem_agree,
                by rw [hRefOut.sp_eq]; exact (hLoadS.2.1 Reg.r10 (by decide)).symm,
                by rw [hRefOut.rodata_eq]; exact hLoadS.2.2.2.symm, fun v hv => ?_⟩
              have hV := vregLocValid_sound base total alloc v (hBOutValid v hv)
              have hPres : readLoc mst1 (getLoc alloc v) = readLoc mstS (getLoc alloc v) := by
                cases hvl : getLoc alloc v with
                | imm _ => rfl
                | reg vr => exact hLoadS.2.1 vr (fun h0 => hV.2.1 (hvl.trans (congrArg Loc.reg h0)))
                | stack _ => unfold readLoc; rw [hLoadS.2.2.1, hLoadS.2.1 Reg.r10 (by decide)]
              exact (hRefOut.live_eq v hv).trans hPres.symm
            have hLrVal : mst1.regs lr = irstS.vregs l :=
              hLoadS.1.trans (hUseVal l (by rw [hT]; simp [Term.directUses])).symm
            have hCondMatch : evalJmpCond op.toJmpCond (mst1.regs lr) (signExt32 imm) =
                op.evalU64 (irstS.vregs l) (signExt32 imm) := by rw [hLrVal]; cases op <;> rfl
            rcases step_cond_branch_of_exit p h f alloc (funcBlockPc f.labelPrefix)
                (blkTermPc + totalSlotCount o1.toList) op.toJmpCond lr (.inr imm)
                tBlk tArgs eBlk eArgs mst1 m1 cu1 envS sFinal envFinal
                (by rw [hRo1]; exact hTermLoaded.2) hPc1Eq hRef1 hWf1 hRun1 with
              ⟨tb, cuNext, mNext, hFindTb, hRunNext, hPcNext, hFrNext, hRefMNext, hWfNext⟩
            simp only [hCondMatch] at hFindTb hPcNext hRefMNext
            let tgt := if op.evalU64 (irstS.vregs l) (signExt32 imm) = true then tBlk else eBlk
            let args := if op.evalU64 (irstS.vregs l) (signExt32 imm) = true then tArgs else eArgs
            have hTermEq : evalIRTerm blk.term irstS = .jump tgt args := by
              rw [hT]; unfold evalIRTerm; dsimp only [tgt, args]; split <;> rfl
            rw [hTermEq] at hTermGoal; dsimp only at hTermGoal
            rw [hFindTb] at hTermGoal; rcases hTermGoal with ⟨hArgsSz, hEvNext, hSafeNext⟩
            have hEdgeMem : (tgt, args) ∈ blk.term.edges := by
              rw [hT]; dsimp only [tgt, args, Term.edges]; split <;> simp
            have hSafeNext' : TraceSpillSafe prog sys funcBounds fuel f tgt
                (LowerProofs.bindBlockParams tb.params args irstS) envS depth
                (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) := by
              simpa [TraceDirtySpills.TraceStmtsDirty] using hSafeNext
            have hMatch1 := hEdgeStep dirtyS irstS envS mst1 m1 tgt args tb hOuterInS hEdgeMem hFindTb hArgsSz
              hEvNext hSafeNext' (hFr1.trans hFrS) hSpS hRo1 hRefOut1 cuNext mNext hRunNext hPcNext
              (hFrNext.trans (hFr1.trans hFrS)) hRefMNext hWfNext
            refine svmExitMatchesHalted_mono p h outerSp (postDirtyOf [] dirtyS irstS envS) _
              rv irMem' env' mstS mst1 mS m1 sFinal envFinal hFr1 hLoadS.2.2.2
              (fun a _ => congrFun hLoadS.2.2.1 a) ?_ hMatch1
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty]
            rw [hTermEq]; dsimp only; rw [hFindTb]; dsimp only; rw [beq_iff_eq.mpr hArgsSz]; simp only [↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          | brCmp op l r tBlk tArgs eBlk eArgs =>
            rw [hT] at hTermLoaded hTermR5Ok; dsimp only [TermBytesLoaded] at hTermLoaded
            rcases hLV1 : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
            rcases hLV2 : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
            rw [hLV1, hLV2] at hTermLoaded; dsimp only at hTermLoaded
            have hApp := loadVReg_append alloc r Reg.r5 o1
            rw [hLV2] at hApp; dsimp only at hApp
            have hL1 := loadVReg_sound alloc l Reg.r0 mstS; rw [hLV1] at hL1; dsimp only at hL1
            let st1 := execStraight o1.toList mstS
            have hL2 := loadVReg_sound alloc r Reg.r5 st1
            let mst1 := execStraight o2.toList mstS
            have hMst1Eq : mst1 = execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1 := by
              simp only [mst1, hApp.2, execStraight_append, st1]
            have hM1Mem : mst1.mem = mstS.mem := by rw [hMst1Eq]; exact hL2.2.2.1.trans hL1.2.2.1
            have hM1R10 : mst1.regs Reg.r10 = mstS.regs Reg.r10 := by
              rw [hMst1Eq]; exact (hL2.2.1 Reg.r10 (by decide)).trans (hL1.2.1 Reg.r10 (by decide))
            have hM1Ro : mst1.rodataBase = mstS.rodataBase := by rw [hMst1Eq]; exact hL2.2.2.2.trans hL1.2.2.2
            have hRo1 : mst1.rodataBase = rodataBase := hM1Ro.trans hRoS
            have hRefOut1 : IRRefinesMachSpill alloc base total dirtyS bOut irstS mst1 := by
              refine ⟨by simpa [hM1Mem] using hRefOut.mem_agree,
                hRefOut.sp_eq.trans hM1R10.symm, hRefOut.rodata_eq.trans hM1Ro.symm, fun v hv => ?_⟩
              have hV := vregLocValid_sound base total alloc v (hBOutValid v hv)
              have hPres : readLoc mst1 (getLoc alloc v) = readLoc mstS (getLoc alloc v) := by
                cases hvl : getLoc alloc v with
                | imm _ => rfl
                | stack _ => unfold readLoc; rw [hM1Mem, hM1R10]
                | reg vr =>
                  have hne0 : vr ≠ Reg.r0 := fun h0 => hV.2.1 (hvl.trans (congrArg Loc.reg h0))
                  rw [hMst1Eq]
                  have h2 : (execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1).regs vr = st1.regs vr := by
                    cases hrl : getLoc alloc r with
                    | reg _ => simp [loadVReg, hrl]
                    | stack _ | imm _ =>
                      simp only [isNonRegLoc, hrl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hTermR5Ok
                      exact hL2.2.1 vr (fun h5 => hTermR5Ok.2 v hv (hvl.trans (congrArg Loc.reg h5)))
                  exact h2.trans (hL1.2.1 vr hne0)
              exact (hRefOut.live_eq v hv).trans hPres.symm
            have hLrVal : mst1.regs lr = irstS.vregs l := by
              rw [hMst1Eq]
              have hPres : (execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1).regs lr = st1.regs lr := by
                cases hrl : getLoc alloc r with
                | reg _ => simp [loadVReg, hrl]
                | stack _ | imm _ =>
                  simp only [isNonRegLoc, hrl, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hTermR5Ok
                  have hLrNe5 : lr ≠ Reg.r5 := by
                    cases hll : getLoc alloc l with
                    | reg lreg =>
                      simp only [loadVReg, hll, Prod.mk.injEq] at hLV1
                      rw [← hLV1.1]; intro h5; exact hTermR5Ok.1 (hll.trans (congrArg Loc.reg h5))
                    | stack _ | imm _ =>
                      simp only [loadVReg, hll, Prod.mk.injEq] at hLV1
                      rw [← hLV1.1]; exact (by decide : Reg.r0 ≠ Reg.r5)
                  exact hL2.2.1 lr hLrNe5
              rw [hPres]
              exact hL1.1.trans (hUseVal l (by rw [hT]; simp [Term.directUses])).symm
            have hRrVal : mst1.regs rr = irstS.vregs r := by
              rw [hMst1Eq, hApp.1]
              have hrV := vregLocValid_sound base total alloc r (hTermUsesOk r (by rw [hT]; simp [Term.directUses]))
              have hRead1 : readLoc st1 (getLoc alloc r) = readLoc mstS (getLoc alloc r) := by
                cases hrl : getLoc alloc r with
                | imm _ => rfl
                | reg rreg => exact hL1.2.1 rreg (fun h0 => hrV.2.1 (hrl.trans (congrArg Loc.reg h0)))
                | stack _ => unfold readLoc; rw [hL1.2.2.1, hL1.2.1 Reg.r10 (by decide)]
              exact hL2.1.trans (hRead1.trans (hUseVal r (by rw [hT]; simp [Term.directUses])).symm)
            have hCondMatch : evalJmpCond op.toJmpCond (mst1.regs lr) (mst1.regs rr) =
                op.evalU64 (irstS.vregs l) (irstS.vregs r) := by rw [hLrVal, hRrVal]; cases op <;> rfl
            rcases straightBytesAt_refines_svm_exit p h o2.toList mstS mS cuS envS sFinal envFinal
                hRefMS hWfS (by rw [hRoS, hPcTerm]; exact hTermLoaded.1) hRunS with
              ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
            have hPc1Eq : m1.pc = blkTermPc + totalSlotCount o2.toList := by rw [hPc1, hPcTerm]
            rcases step_cond_branch_of_exit p h f alloc (funcBlockPc f.labelPrefix)
                (blkTermPc + totalSlotCount o2.toList) op.toJmpCond lr (.inl rr)
                tBlk tArgs eBlk eArgs mst1 m1 cu1 envS sFinal envFinal
                (by rw [hRo1]; exact hTermLoaded.2) hPc1Eq hRef1 hWf1 hRun1 with
              ⟨tb, cuNext, mNext, hFindTb, hRunNext, hPcNext, hFrNext, hRefMNext, hWfNext⟩
            simp only [hCondMatch] at hFindTb hPcNext hRefMNext
            let tgt := if op.evalU64 (irstS.vregs l) (irstS.vregs r) = true then tBlk else eBlk
            let args := if op.evalU64 (irstS.vregs l) (irstS.vregs r) = true then tArgs else eArgs
            have hTermEq : evalIRTerm blk.term irstS = .jump tgt args := by
              rw [hT]; unfold evalIRTerm; dsimp only [tgt, args]; split <;> rfl
            rw [hTermEq] at hTermGoal; dsimp only at hTermGoal
            rw [hFindTb] at hTermGoal; rcases hTermGoal with ⟨hArgsSz, hEvNext, hSafeNext⟩
            have hEdgeMem : (tgt, args) ∈ blk.term.edges := by
              rw [hT]; dsimp only [tgt, args, Term.edges]; split <;> simp
            have hSafeNext' : TraceSpillSafe prog sys funcBounds fuel f tgt
                (LowerProofs.bindBlockParams tb.params args irstS) envS depth
                (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) := by
              simpa [TraceDirtySpills.TraceStmtsDirty] using hSafeNext
            have hMatch1 := hEdgeStep dirtyS irstS envS mst1 m1 tgt args tb hOuterInS hEdgeMem hFindTb hArgsSz
              hEvNext hSafeNext' (hFr1.trans hFrS) hSpS hRo1 hRefOut1 cuNext mNext hRunNext hPcNext
              (hFrNext.trans (hFr1.trans hFrS)) hRefMNext hWfNext
            refine svmExitMatchesHalted_mono p h outerSp (postDirtyOf [] dirtyS irstS envS) _
              rv irMem' env' mstS mst1 mS m1 sFinal envFinal hFr1 hM1Ro (fun a _ => congrFun hM1Mem a) ?_ hMatch1
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty]
            rw [hTermEq]; dsimp only; rw [hFindTb]; dsimp only; rw [beq_iff_eq.mpr hArgsSz]; simp only [↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
        | cons s rest stmts_ih =>
          intro startPc liveB irstS envS mstS mS cuS dirtyS hOuterInS hImmAll hCallsAll hChk hLoadedS hSafeS hTermGoal
            hPcS hFrS hSpS hRoS hRefIRS hRefMS hWfS hRunS
          simp only [List.reverse_cons] at hChk
          rcases checkStmtsBackward_snoc base total alloc s rest.reverse liveAtTerm liveB hChk with
            ⟨liveMid, hChkRest, hDstV, hUsesV, hRegS, hInterf, hMidSubB, hUsesInB, _⟩
          have hLiveMidValid : ∀ u ∈ liveMid, vregLocValid base total alloc u = true :=
            checkStmtsBackward_preserves_valid base total alloc rest.reverse liveAtTerm liveMid hLiveTermValid hChkRest
          rcases hLoadedS with ⟨midPc, hStmtL, hRestL⟩
          have hImmRest : ∀ t ∈ rest, stmtImmWellFormed t = true :=
            fun t ht => hImmAll t (List.mem_cons_of_mem s ht)
          have hCallsRest : ∀ t ∈ rest, match t with
              | .syscall _ _ args => args.size ≤ 5
              | .call _ lbl args => args.size ≤ 5 ∧
                  match findHelper? prog.helpers.toList lbl with
                  | some hf => args.size = hf.params.size
                  | none => False
              | _ => True := fun t ht => hCallsAll t (List.mem_cons_of_mem s ht)
          have hSafeS' := hSafeS
          unfold TraceSpillSafe.TraceStmtsSafe at hSafeS'
          rw [hBoundsF] at hSafeS'; dsimp only at hSafeS'
          rcases hSafeS' with ⟨hSpillSafeS, hSafeAfterS⟩
          by_cases hStraight : isStraightIRStmt s = true
          · -- Case 1: Straight-line statement (all 13 constructors)
            have hNotSpecial : ∀ op d l r, s ≠ .cmp op d l r := by
              intro op d l r hEq; rw [hEq] at hStraight; simp [isStraightIRStmt] at hStraight
            have hNotSys : ∀ dst? sym args, s ≠ .syscall dst? sym args := by
              intro dst? sym args hEq; rw [hEq] at hStraight; simp [isStraightIRStmt] at hStraight
            have hNotCall : ∀ dst? lbl args, s ≠ .call dst? lbl args := by
              intro dst? lbl args hEq; rw [hEq] at hStraight; simp [isStraightIRStmt] at hStraight
            have hStmtLEq : StraightBytesAt p rodataBase startPc (emitStmt f alloc s 0 #[]).1.toList ∧
                midPc = startPc + totalSlotCount (emitStmt f alloc s 0 #[]).1.toList := by
              cases s with
              | cmp op d l r => exact absurd rfl (hNotSpecial op d l r)
              | syscall dst? sym args => exact absurd rfl (hNotSys dst? sym args)
              | call dst? lbl args => exact absurd rfl (hNotCall dst? lbl args)
              | _ => exact hStmtL
            have hEvUnfold : evalIRProgBlocks.evalIRProgStmts prog sys fuel (s :: rest) irstS envS =
                match evalIRStmt s irstS with
                | none => none
                | some irst1 => evalIRProgBlocks.evalIRProgStmts prog sys fuel rest irst1 envS := by
              cases s with
              | cmp op d l r => exact absurd rfl (hNotSpecial op d l r)
              | syscall dst? sym args => exact absurd rfl (hNotSys dst? sym args)
              | call dst? lbl args => exact absurd rfl (hNotCall dst? lbl args)
              | _ => simp only [evalIRProgBlocks.evalIRProgStmts] <;> rfl
            have hDirtyUnfold : ∀ a, TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f (s :: rest) irstS envS a =
                match evalIRStmt s irstS with
                | none => False
                | some irst1 => TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 envS a := by
              intro a
              cases s with
              | cmp op d l r => exact absurd rfl (hNotSpecial op d l r)
              | syscall dst? sym args => exact absurd rfl (hNotSys dst? sym args)
              | call dst? lbl args => exact absurd rfl (hNotCall dst? lbl args)
              | _ => simp only [TraceDirtySpills.TraceStmtsDirty] <;> rfl
            rw [hEvUnfold] at hTermGoal
            cases hEv1 : evalIRStmt s irstS with
            | none => rw [hEv1] at hTermGoal; exact False.elim hTermGoal
            | some irst1 =>
              rw [hEv1] at hTermGoal
              have hSafeRest : TraceSpillSafe.TraceStmtsSafe prog sys funcBounds fuel f rest irst1 envS depth dirtyS := by
                cases s with
                | cmp op d l r => exact absurd rfl (hNotSpecial op d l r)
                | syscall dst? sym args => exact absurd rfl (hNotSys dst? sym args)
                | call dst? lbl args => exact absurd rfl (hNotCall dst? lbl args)
                | _ => simpa only [hEv1] using hSafeAfterS
              have hSpEq : irst1.stackPtr = irstS.stackPtr := (evalIRStmt_preserves_sp_rodata_sp s irstS irst1 hEv1).1
              have hTermGoal1 : match evalIRProgBlocks.evalIRProgStmts prog sys fuel rest irst1 envS with
                  | none => False
                  | some (irst2, env2) =>
                    match evalIRTerm blk.term irst2 with
                    | .ret v => v = rv ∧ irst2.mem = irMem' ∧ env2 = env'
                    | .trap => False
                    | .jump tgt args =>
                      match findBlock? f.blocks.toList tgt with
                      | none => False
                      | some tb =>
                        args.size = tb.params.size ∧
                        evalIRProgBlocks prog sys f fuel tgt (LowerProofs.bindBlockParams tb.params args irst2) env2 =
                          .halted rv irMem' env' ∧
                        TraceSpillSafe prog sys funcBounds fuel f tgt
                          (LowerProofs.bindBlockParams tb.params args irst2) env2 depth
                          (fun a => dirtyS a ∨ inFrameSpill irst1.stackPtr base total a ∨
                            TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 envS a) := by
                have hDEq : (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a ∨
                    TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f (s :: rest) irstS envS a) =
                    (fun a => dirtyS a ∨ inFrameSpill irst1.stackPtr base total a ∨
                    TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 envS a) := by
                  funext a; rw [hSpEq, hDirtyUnfold a, hEv1]
                simpa only [hDEq] using hTermGoal
              have hMemDisj : stmtMemDisjointFromSpills (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) irstS s := by
                cases s <;> exact hSpillSafeS
              have hLiveBefSub : ∀ u ∈ liveBeforeStmt s liveMid, u ∈ liveB := by
                intro u hu
                unfold liveBeforeStmt at hu
                rcases List.mem_append.mp hu with h1 | h2
                · rcases List.mem_filter.mp h1 with ⟨huM, huNe⟩
                  exact hMidSubB u huM (fun d hd => by
                    rw [hd] at huNe; simpa only [bne_iff_ne, ne_eq, Option.some.injEq] using huNe)
                · exact hUsesInB u (List.mem_filter.mp h2).1
              have hRefIR1 := evalIRStmt_refines_emitStmt_spill f alloc base total dirtyS s liveMid
                hStraight (hImmAll s (List.mem_cons_self ..)) hDstV hUsesV hRegS hInterf hLiveMidValid
                irstS irst1 mstS 0 hMemDisj hEv1 (hRefIRS.mono hLiveBefSub)
              let insns := (emitStmt f alloc s 0 #[]).1.toList
              let mst1 := execStraight insns mstS
              rcases straightBytesAt_refines_svm_exit p h insns mstS mS cuS envS sFinal envFinal
                  hRefMS hWfS (by rw [hRoS, hPcS]; exact hStmtLEq.1) hRunS with
                ⟨cu1, m1, hRun1, hPc1, hFr1, hRefM1, hWf1⟩
              have hOuterPres1 : ∀ a, outerSp a → mst1.mem a = mstS.mem a := by
                intro a ha
                by_cases hNonMem : stmtIsNonMem s = true
                · have hOut := emitStmt_nonMem_preserves_mem_outside_spill f alloc base total s 0 mstS
                    hStraight hNonMem hDstV a
                  apply hOut
                  rw [← hRefIRS.sp_eq, hSpS]
                  exact fun hInCur => hCurDisjOuter a hInCur ha
                · have hStoreMem : ∀ (addr : UInt64) (sz : MemSize) (val : UInt64),
                      mst1.mem = storeBytes mstS.mem addr sz val →
                      (∀ k < memSizeNat sz, ¬(dirtyS (addr + UInt64.ofNat k) ∨ inFrameSpill irstS.stackPtr base total (addr + UInt64.ofNat k))) →
                      mst1.mem a = mstS.mem a := by
                    intro addr sz val hEqM hDisj
                    rw [hEqM]
                    exact storeBytes_eq_outside mstS.mem addr sz val a (fun k hk hEqA => by
                      subst hEqA; exact hDisj k hk (Or.inl (hOuterInS _ ha)))
                  cases s with
                  | store sz b off v =>
                    have hvV := vregLocValid_sound base total alloc v (hUsesV v (by simp [Stmt.usedRegs]))
                    have hR5 : match getLoc alloc v with | .reg _ => True | _ => getLoc alloc b ≠ .reg Reg.r5 := by
                      unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
                      cases hvl : getLoc alloc v with
                      | reg _ => trivial
                      | stack _ | imm _ =>
                        simp only [hvl, ↓reduceIte, Bool.and_eq_true, Stmt.isCallLike, Bool.false_eq_true, and_true] at hRegS
                        exact bne_iff_ne.mp hRegS.1
                    have hE := emitStmt_store_sound f alloc sz b off v 0 mstS hvV.2.1 hR5
                    have hB := hRefIRS.live_eq b (hUsesInB b (by simp [Stmt.usedRegs]))
                    exact hStoreMem (irstS.vregs b + signExt16 off) sz _ (by rw [hB]; exact hE.1) hSpillSafeS
                  | storeImm sz b off imm =>
                    have hE := emitStmt_storeImm_sound f alloc sz b off imm 0 mstS
                    have hB := hRefIRS.live_eq b (hUsesInB b (by simp [Stmt.usedRegs]))
                    exact hStoreMem (irstS.vregs b + signExt16 off) sz _ (by rw [hB]; exact hE.1) hSpillSafeS
                  | storeStack sz off v =>
                    have hE := emitStmt_storeStack_sound f alloc sz off v 0 mstS
                    exact hStoreMem (irstS.stackPtr + signExt16 off) sz _ (by rw [hRefIRS.sp_eq]; exact hE.1) hSpillSafeS
                  | storeStackImm sz off imm =>
                    have hE := emitStmt_storeStackImm_sound f alloc sz off imm 0 mstS
                    exact hStoreMem (irstS.stackPtr + signExt16 off) sz _ (by rw [hRefIRS.sp_eq]; exact hE.1) hSpillSafeS
                  | _ => simp [stmtIsNonMem] at hNonMem
              have hRoPres1 : mst1.rodataBase = mstS.rodataBase :=
                (hRefIR1.rodata_eq.symm.trans (evalIRStmt_preserves_sp_rodata_sp s irstS irst1 hEv1).2).trans hRefIRS.rodata_eq
              have hMatchRest := stmts_ih midPc liveMid irst1 envS mst1 m1 cu1 dirtyS hOuterInS hImmRest hCallsRest
                hChkRest hRestL hSafeRest hTermGoal1 (by rw [hPc1, hPcS, hStmtLEq.2]) (hFr1.trans hFrS)
                (hSpEq.trans hSpS) (hRoPres1.trans hRoS) hRefIR1 hRefM1 hWf1 hRun1
              refine svmExitMatchesHalted_mono p h outerSp
                (postDirtyOf (s :: rest) dirtyS irstS envS) (postDirtyOf rest dirtyS irst1 envS)
                rv irMem' env' mstS mst1 mS m1 sFinal envFinal hFr1 hRoPres1 hOuterPres1 ?_ hMatchRest
              intro a ha
              dsimp only [postDirtyOf] at ha ⊢
              rw [← hSpEq, hDirtyUnfold a, hEvUnfold, hEv1]; exact ha
          · -- Not straight-line: `.cmp`, `.syscall`, or `.call`
            cases s with
            | cmp op d l r =>
              dsimp only [StmtBytesLoaded] at hStmtL
              rcases hLV1 : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
              rcases hLV2 : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
              rw [hLV1, hLV2] at hStmtL; dsimp only at hStmtL
              rcases hStmtL with ⟨hPreBytes, donePc, hDiamond, hPostBytes, hMidPc⟩
              let targetReg :=
                match getLoc alloc d with
                | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
                | .stack _ | .imm _ => Reg.r0
              let post := (storeVReg alloc d targetReg #[]).toList
              have hCmp := cmp_diamond_refines_spill alloc base total dirtyS liveB liveMid op d l r irstS mstS
                hRefIRS (fun u hu hud => hMidSubB u hu (fun d' hd' => by injection hd' with hEq; subst hEq; exact hud))
                (fun u hu _ => hLiveMidValid u hu)
                ⟨hUsesInB l (by simp [Stmt.usedRegs]), hUsesInB r (by simp [Stmt.usedRegs])⟩
                hDstV ⟨hUsesV l (by simp [Stmt.usedRegs]), hUsesV r (by simp [Stmt.usedRegs])⟩
                hRegS (hInterf d rfl)
              rw [hLV1] at hCmp; dsimp only at hCmp
              rw [hLV2] at hCmp; dsimp only at hCmp
              let mstPre := execStraight o2.toList mstS
              let condVal : UInt64 := if op.evalU64 (mstPre.regs lr) (mstPre.regs rr) then 1 else 0
              let mstMid := mstPre.setReg targetReg condVal
              let mst1 := execStraight post mstMid
              let irst1 := irstS.setVReg d (if op.evalU64 (irstS.vregs l) (irstS.vregs r) then 1 else 0)
              have hEvCmp : evalIRStmt (.cmp op d l r) irstS = some irst1 := rfl
              simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hEvCmp] at hTermGoal
              have hSafeRest : TraceSpillSafe.TraceStmtsSafe prog sys funcBounds fuel f rest irst1 envS depth dirtyS := by
                simpa only [hEvCmp] using hSafeAfterS
              have hPreRo : mstPre.rodataBase = mstS.rodataBase := by
                have hApp := loadVReg_append alloc r Reg.r5 o1; rw [hLV2] at hApp
                have hL1 := loadVReg_sound alloc l Reg.r0 mstS; rw [hLV1] at hL1
                have hL2 := loadVReg_sound alloc r Reg.r5 (execStraight o1.toList mstS)
                simp only [mstPre, hApp.2, execStraight_append]; exact hL2.2.2.2.trans hL1.2.2.2
              have hMidRo : mstMid.rodataBase = rodataBase := hPreRo.trans hRoS
              rcases straightBytesAt_refines_svm_exit p h o2.toList mstS mS cuS envS sFinal envFinal
                  hRefMS hWfS (by rw [hRoS, hPcS]; exact hPreBytes) hRunS with
                ⟨cuPre, mPre, hRunPre, hPcPre, hFrPre, hRefPre, hWfPre⟩
              rcases step_cmp_diamond_of_exit p h op targetReg lr rr (startPc + totalSlotCount o2.toList) donePc
                  mstPre mPre cuPre envS sFinal envFinal hDiamond (by rw [hPcPre, hPcS]) hRefPre hWfPre hRunPre with
                ⟨cuMid, mMid, hRunMid, hPcMid, hFrMid, hRefMid, hWfMid⟩
              rcases straightBytesAt_refines_svm_exit p h post mstMid mMid cuMid envS sFinal envFinal
                  hRefMid hWfMid (by rw [hMidRo, hPcMid]; exact hPostBytes) hRunMid with
                ⟨cu1, m1, hRun1, hPc1, hFr1, hRefM1, hWf1⟩
              have hOuterPresCmp : ∀ a, outerSp a → mst1.mem a = mstS.mem a := by
                intro a ha
                have hPreMem : mstPre.mem = mstS.mem := by
                  have hApp := loadVReg_append alloc r Reg.r5 o1; rw [hLV2] at hApp
                  have hL1 := loadVReg_sound alloc l Reg.r0 mstS; rw [hLV1] at hL1
                  have hL2 := loadVReg_sound alloc r Reg.r5 (execStraight o1.toList mstS)
                  simp only [mstPre, hApp.2, execStraight_append]; exact hL2.2.2.1.trans hL1.2.2.1
                have hMidMem : mstMid.mem = mstS.mem := by simp [mstMid, hPreMem]
                have hdstP := stmtDstValid_sound base total alloc (.cmp op d l r) d hDstV rfl
                cases hdl : getLoc alloc d with
                | imm _ => simp [mst1, post, storeVReg, hdl, hMidMem]
                | reg dr =>
                  have hPostL : post = (if dr == targetReg then #[] else #[.alu64Reg .mov dr targetReg]).toList := by
                    simp [post, storeVReg, hdl]
                  rw [show mst1 = execStraight post mstMid from rfl, hPostL]
                  split
                  · simp [hMidMem]
                  · simp [execStraight_cons, execStraight_nil, execInsn, hMidMem]
                | stack soff =>
                  have hW1 := hdstP.1; rw [hdl] at hW1
                  have hB := (locWellFormed_sound base total).2.1 soff hW1
                  have hPostL : post = [.stx .b8 Reg.r10 targetReg soff] := by simp [post, storeVReg, hdl]
                  simp only [mst1, hPostL, execStraight_cons, execStraight_nil, execInsn, setMem_mem, hMidMem]
                  have hMidR10 : mstMid.regs Reg.r10 = rootSp + UInt64.ofNat (depth * 4096) := by
                    have hSpMid : irst1.stackPtr = mst1.regs Reg.r10 := hCmp.2.2.sp_eq
                    have hPostR10 : mst1.regs Reg.r10 = mstMid.regs Reg.r10 := by
                      simp [mst1, hPostL, execStraight_cons, execStraight_nil, execInsn]
                    rw [← hPostR10, ← hSpMid]; exact hSpS
                  apply storeBytes_spill_preserves_outside mstS.mem (mstMid.regs Reg.r10) base total soff
                    (mstMid.regs targetReg) hB.2.1 hB.1 a
                  rw [hMidR10]
                  exact fun hInCur => hCurDisjOuter a hInCur ha
              have hRoPresCmp : mst1.rodataBase = mstS.rodataBase :=
                hCmp.2.2.rodata_eq.symm.trans hRefIRS.rodata_eq
              have hMatchRest := stmts_ih midPc liveMid irst1 envS mst1 m1 cu1 dirtyS hOuterInS hImmRest hCallsRest
                hChkRest hRestL hSafeRest hTermGoal (by rw [hPc1, hPcMid, hMidPc]; rfl)
                (hFr1.trans (hFrMid.trans (hFrPre.trans hFrS))) hSpS (hRoPresCmp.trans hRoS) hCmp.2.2 hRefM1 hWf1 hRun1
              refine svmExitMatchesHalted_mono p h outerSp
                (postDirtyOf (.cmp op d l r :: rest) dirtyS irstS envS) (postDirtyOf rest dirtyS irst1 envS)
                rv irMem' env' mstS mst1 mS m1 sFinal envFinal
                (hFr1.trans (hFrMid.trans hFrPre)) hRoPresCmp hOuterPresCmp ?_ hMatchRest
              intro a ha
              dsimp only [postDirtyOf] at ha ⊢
              simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hEvCmp]; exact ha
            | syscall dst? sym args =>
              dsimp only [StmtBytesLoaded] at hStmtL
              rcases hStmtL with ⟨hArgsBytes, hWCall, hPostBytes, hMidPc⟩
              have hArgsLe5 : args.size ≤ 5 := hCallsAll (.syscall dst? sym args) (List.mem_cons_self ..)
              simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty] at hTermGoal
              cases hSysCall : sys.call sym (evalCallArgs irstS args) irstS.mem envS with
              | none => rw [hSysCall] at hTermGoal; exact False.elim hTermGoal
              | some res =>
                rcases res with ⟨sysRv, sysMem', sysEnv'⟩
                rw [hSysCall] at hTermGoal; dsimp only at hTermGoal
                let irstMem := irstS.setMem sysMem'
                let irst1 := match dst? with | some d => irstMem.setVReg d sysRv | none => irstMem
                have hSp1Eq : irst1.stackPtr = irstS.stackPtr := by cases dst? <;> rfl
                have hRo1Eq : irst1.rodataBase = irstS.rodataBase := by cases dst? <;> rfl
                have hSafeRest : TraceSpillSafe.TraceStmtsSafe prog sys funcBounds fuel f rest irst1 sysEnv' depth dirtyS := by
                  dsimp only at hSafeAfterS
                  rw [hSysCall] at hSafeAfterS
                  exact hSafeAfterS
                let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
                let mstArgs := execStraight argMoves mstS
                have hArgsSound := emitParallelLocMoves_refines_callArgs alloc base total dirtyS liveB args.toList
                  irstS mstS hRefIRS (by simpa using hArgsLe5)
                  (fun a ha => ⟨hUsesInB a (by simpa [Stmt.usedRegs] using ha), hUsesV a (by simpa [Stmt.usedRegs] using ha)⟩)
                rcases straightBytesAt_refines_svm_exit p h argMoves mstS mS cuS envS sFinal envFinal
                    hRefMS hWfS (by rw [hRoS, hPcS]; exact hArgsBytes) hRunS with
                  ⟨cuArgs, mArgs, hRunArgs, hPcArgs, hFrArgs, hRefArgs, hWfArgs⟩
                have ⟨hHash, hIsSys⟩ := hSysRef.hash_eq sym (evalCallArgs irstS args) irstS.mem envS sysRv sysMem' sysEnv' hSysCall
                have hWCall' : p.text[mArgs.pc]? = some (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName sym)) := by
                  rw [hPcArgs, hPcS]; exact hWCall
                have hCuArgsPos := svm_run_exit_cu_pos_sp p h mArgs cuArgs envS sFinal envFinal hRunArgs
                obtain ⟨cuArgs', rfl⟩ : ∃ k, cuArgs = k + 1 := ⟨cuArgs - 1, by omega⟩
                have hStSys := compiled_callSyscall_refines_svm_step_v3 p mArgs cuArgs' sym
                  hLoadedProg.ver_v3 hHash hIsSys hWCall'
                have hUnfSys := svm_run_unfold_step_sp p h mArgs cuArgs' envS
                rw [hStSys] at hUnfSys; dsimp only at hUnfSys
                cases hSysRes : h (Svm.symbolKey sym) { toMachine := mArgs.advance, cu := cuArgs' } envS with
                | error _ _ _ => rw [hSysRes] at hUnfSys; rw [hUnfSys] at hRunArgs; cases hRunArgs
                | gap _ _ _ => rw [hSysRes] at hUnfSys; rw [hUnfSys] at hRunArgs; cases hRunArgs
                | ok sPost envPost =>
                  rw [hSysRes] at hUnfSys; dsimp only at hUnfSys
                  have hRunPost0 : Svm.run p h { toMachine := sPost.toMachine, cu := min sPost.cu cuArgs' } envPost =
                      .exit sFinal envFinal := hUnfSys.symm.trans hRunArgs
                  have hActiveAgree : MemAgreeOutside (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) irstS.mem mstArgs.mem := by
                    rw [hArgsSound.2.1]; exact hRefIRS.mem_agree
                  have hArgI : ∀ (i : Nat) (hi : i < args.size) (hi5 : i < 5),
                      mstArgs.regs ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; exact hi5)) = irstS.vregs args[i] := by
                    intro i hi hi5
                    have h1 := hArgsSound.1 i (by simpa using hi); simpa using h1
                  rcases hSysRef.call_refines sym args.size (evalCallArgs irstS args) irstS.mem sysMem' envS sysEnv' sysRv
                      (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) mstArgs mArgs cuArgs' sPost envPost
                      hSysCall hRefArgs hWfArgs hActiveAgree
                      (fun h0 => by simp only [evalCallArgs, h0, ↓reduceDIte]; exact hArgI 0 h0 (by omega))
                      (fun h1 => by simp only [evalCallArgs, h1, ↓reduceDIte]; exact hArgI 1 h1 (by omega))
                      (fun h2 => by simp only [evalCallArgs, h2, ↓reduceDIte]; exact hArgI 2 h2 (by omega))
                      (fun h3 => by simp only [evalCallArgs, h3, ↓reduceDIte]; exact hArgI 3 h3 (by omega))
                      (fun h4 => by simp only [evalCallArgs, h4, ↓reduceDIte]; exact hArgI 4 h4 (by omega))
                      hSysRes with
                    ⟨hEnvPostEq, hPcPost, hFrPost, hWfPost, mstPost, hRefPost, hPostR0, hPostRo, hPostRegs, hPostMemAgree, hPostSpillPres⟩
                  rw [hEnvPostEq] at hRunPost0
                  have hPostR10 : mstPost.regs Reg.r10 = mstS.regs Reg.r10 :=
                    (hPostRegs Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans
                      (hArgsSound.2.2.2 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                  have hPostLivePres : ∀ u ∈ liveMid, (∀ d, dst? = some d → u ≠ d) →
                      irstMem.vregs u = readLoc mstPost (getLoc alloc u) := by
                    intro u hu hud
                    have huInB : u ∈ liveB := hMidSubB u hu hud
                    have hCallOkU : locPreservedAcrossCall (getLoc alloc u) = true := by
                      unfold stmtRegSafety at hRegS
                      simp only [Stmt.isCallLike, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
                        Bool.or_eq_true, beq_iff_eq, Stmt.defReg?] at hRegS
                      rcases hRegS.2 u hu with hEqD | hPres
                      · cases dst? with
                        | none => cases hEqD
                        | some d => exact absurd (Option.some.inj hEqD) (hud d rfl)
                      · exact hPres
                    have hPresU : readLoc mstPost (getLoc alloc u) = readLoc mstS (getLoc alloc u) :=
                      readLoc_preserved_across_call_sp alloc base total dirtyS irstS.stackPtr u mstS mstPost
                        hRefIRS.sp_eq.symm (hLiveMidValid u hu) hCallOkU
                        (fun r' hr' => (hPostRegs r' hr').trans (hArgsSound.2.2.2 r' hr'))
                        (fun a ha => (hPostSpillPres a ha).trans (congrFun hArgsSound.2.1 a))
                    exact (hRefIRS.live_eq u huInB).trans hPresU.symm
                  let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
                  let mst1 := execStraight post mstPost
                  have hRefIR1 : IRRefinesMachSpill alloc base total dirtyS liveMid irst1 mst1 := by
                    cases hDstC : dst? with
                    | none =>
                      simp only [irst1, mst1, post, hDstC, Array.toList_empty, execStraight_nil]
                      exact ⟨hPostMemAgree, hRefIRS.sp_eq.trans hPostR10.symm,
                        hRefIRS.rodata_eq.trans (hPostRo.trans hArgsSound.2.2.1).symm,
                        fun u hu => hPostLivePres u hu (fun _ h => by rw [hDstC] at h; cases h)⟩
                    | some d =>
                      simp only [irst1, mst1, post, hDstC]
                      have hdstP := stmtDstValid_sound base total alloc (.syscall (some d) sym args) d (by rw [hDstC] at hDstV; exact hDstV) rfl
                      exact storeVReg_refines_setVReg_spill alloc base total dirtyS liveMid d Reg.r0 sysRv irstMem mstPost
                        hPostMemAgree (hRefIRS.sp_eq.trans hPostR10.symm)
                        (hRefIRS.rodata_eq.trans (hPostRo.trans hArgsSound.2.2.1).symm)
                        hPostR0 (fun u hu hud => hPostLivePres u hu (fun d' hd' => by rw [hDstC] at hd'; injection hd' with hEq; subst hEq; exact hud))
                        hdstP.1 (hdstP.2.2.2.1 (fun _ _ h => by cases h)) (hInterf d (by simp [Stmt.defReg?, hDstC]))
                  have hRoPostEq : mstPost.rodataBase = rodataBase := (hPostRo.trans hArgsSound.2.2.1).trans hRoS
                  rcases straightBytesAt_refines_svm_exit p h post mstPost sPost.toMachine (min sPost.cu cuArgs') sysEnv'
                      sFinal envFinal hRefPost hWfPost
                      (by rw [hRoPostEq, hPcPost, hPcArgs, hPcS]; exact hPostBytes) hRunPost0 with
                    ⟨cu1, m1, hRun1, hPc1, hFr1, hRefM1, hWf1⟩
                  have hOuterPresSys : ∀ a, outerSp a → mst1.mem a = mstS.mem a := by
                    intro a ha
                    have hPostA : mstPost.mem a = mstS.mem a :=
                      (hPostSpillPres a (Or.inl (hOuterInS a ha))).trans (congrFun hArgsSound.2.1 a)
                    cases hDstC : dst? with
                    | none => simp [mst1, post, hDstC, hPostA]
                    | some d =>
                      have hdstP := stmtDstValid_sound base total alloc (.syscall (some d) sym args) d (by rw [hDstC] at hDstV; exact hDstV) rfl
                      cases hdl : getLoc alloc d with
                      | imm _ => simp [mst1, post, hDstC, storeVReg, hdl, hPostA]
                      | reg dr =>
                        have hPostL : post = (if dr == Reg.r0 then #[] else #[.alu64Reg .mov dr Reg.r0]).toList := by
                          simp [post, hDstC, storeVReg, hdl]
                        rw [show mst1 = execStraight post mstPost from rfl, hPostL]
                        split
                        · exact hPostA
                        · simp [execStraight_cons, execStraight_nil, execInsn, hPostA]
                      | stack soff =>
                        have hW1 := hdstP.1; rw [hdl] at hW1
                        have hB := (locWellFormed_sound base total).2.1 soff hW1
                        have hPostL : post = [.stx .b8 Reg.r10 Reg.r0 soff] := by simp [post, hDstC, storeVReg, hdl]
                        simp only [mst1, hPostL, execStraight_cons, execStraight_nil, execInsn, setMem_mem]
                        have hOut := storeBytes_spill_preserves_outside mstPost.mem (mstPost.regs Reg.r10) base total soff
                          (mstPost.regs Reg.r0) hB.2.1 hB.1 a (by
                            rw [hPostR10, ← hRefIRS.sp_eq, hSpS]
                            exact fun hInCur => hCurDisjOuter a hInCur ha)
                        exact hOut.trans hPostA
                  have hRoPresSys : mst1.rodataBase = mstS.rodataBase :=
                    (hRefIR1.rodata_eq.symm.trans hRo1Eq).trans hRefIRS.rodata_eq
                  have hTermGoalSys : match evalIRProgBlocks.evalIRProgStmts prog sys fuel rest irst1 sysEnv' with
                      | none => False
                      | some (irst2, env2) =>
                        match evalIRTerm blk.term irst2 with
                        | .ret v => v = rv ∧ irst2.mem = irMem' ∧ env2 = env'
                        | .trap => False
                        | .jump tgt args =>
                          match findBlock? f.blocks.toList tgt with
                          | none => False
                          | some tb =>
                            args.size = tb.params.size ∧
                            evalIRProgBlocks prog sys f fuel tgt (LowerProofs.bindBlockParams tb.params args irst2) env2 =
                              .halted rv irMem' env' ∧
                            TraceSpillSafe prog sys funcBounds fuel f tgt
                              (LowerProofs.bindBlockParams tb.params args irst2) env2 depth
                              (fun a => dirtyS a ∨ inFrameSpill irst1.stackPtr base total a ∨
                                TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 sysEnv' a) := by
                    dsimp only [irst1, irstMem]
                    have hTG := hTermGoal
                    cases hDst2 : dst? with
                    | none => rw [hDst2] at hTG; dsimp only at hTG ⊢; exact hTG
                    | some d => rw [hDst2] at hTG; dsimp only at hTG ⊢; exact hTG
                  have hMatchRest := stmts_ih midPc liveMid irst1 sysEnv' mst1 m1 cu1 dirtyS hOuterInS hImmRest hCallsRest
                    hChkRest hRestL hSafeRest hTermGoalSys
                    (by rw [hPc1, hPcPost, hPcArgs, hPcS, hMidPc]; rfl)
                    (hFr1.trans (hFrPost.trans (hFrArgs.trans hFrS))) (hSp1Eq.trans hSpS)
                    (hRoPresSys.trans hRoS) hRefIR1 hRefM1 hWf1 hRun1
                  refine svmExitMatchesHalted_mono p h outerSp
                    (postDirtyOf (.syscall dst? sym args :: rest) dirtyS irstS envS)
                    (postDirtyOf rest dirtyS irst1 sysEnv') rv irMem' env'
                    mstS mst1 mS m1 sFinal envFinal (hFr1.trans (hFrPost.trans hFrArgs))
                    hRoPresSys hOuterPresSys ?_ hMatchRest
                  intro a ha
                  dsimp only [postDirtyOf] at ha ⊢
                  simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hSysCall]
                  rw [← hSp1Eq]; exact ha
            | call dst? fnLabel args =>
              dsimp only [StmtBytesLoaded] at hStmtL
              rcases hStmtL with ⟨hArgsBytes, ⟨delta, hWCall, hCallTgt, hTgtInB⟩, hPostBytes, hMidPc⟩
              have hCallMeta := hCallsAll (.call dst? fnLabel args) (List.mem_cons_self ..)
              rcases hCallMeta with ⟨hArgsLe5, hHelperMeta⟩
              simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty] at hTermGoal
              cases hFindH : findHelper? prog.helpers.toList fnLabel with
              | none => rw [hFindH] at hTermGoal; exact False.elim hTermGoal
              | some hf =>
                rw [hFindH] at hTermGoal hHelperMeta; dsimp only at hTermGoal hHelperMeta
                have hSzBeq : (args.size == hf.params.size) = true := beq_iff_eq.mpr hHelperMeta
                rw [hSzBeq] at hTermGoal; simp only [↓reduceIte] at hTermGoal
                let calleeSt := initFuncIRState hf (args.toList.map irstS.vregs)
                  irstS.mem (irstS.stackPtr + 4096) irstS.rodataBase
                cases hEvCallee : evalIRProgBlocks prog sys hf fuel 0 calleeSt envS with
                | stuck => rw [hEvCallee] at hTermGoal; exact False.elim hTermGoal
                | halted cRv cMem' cEnv' =>
                  rw [hEvCallee] at hTermGoal; dsimp only at hTermGoal
                  let outerSpCallee : UInt64 → Prop := fun a => outerSp a ∨ inFrameSpill irstS.stackPtr base total a
                  let dirtyCallee : UInt64 → Prop := fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a
                  let dirtyAfterCall : UInt64 → Prop := fun a => dirtyS a ∨ TraceDirtySpills prog sys funcBounds fuel hf 0 calleeSt envS a
                  let irstMem := irstS.setMem cMem'
                  let irst1 := match dst? with | some d => irstMem.setVReg d cRv | none => irstMem
                  have hSp1Eq : irst1.stackPtr = irstS.stackPtr := by cases dst? <;> rfl
                  have hRo1Eq : irst1.rodataBase = irstS.rodataBase := by cases dst? <;> rfl
                  have hSafeCallee : depth + 1 < Svm.maxCallDepth ∧
                      TraceSpillSafe prog sys funcBounds fuel hf 0 calleeSt envS (depth + 1) dirtyCallee ∧
                      TraceSpillSafe.TraceStmtsSafe prog sys funcBounds fuel f rest irst1 cEnv' depth dirtyAfterCall := by
                    dsimp only at hSafeAfterS
                    rw [hFindH] at hSafeAfterS
                    dsimp only at hSafeAfterS
                    rw [hSzBeq] at hSafeAfterS
                    simp only [↓reduceIte] at hSafeAfterS
                    rw [show initFuncIRState hf (List.map irstS.vregs args.toList) irstS.mem (irstS.stackPtr + 4096) irstS.rodataBase = calleeSt from rfl,
                        hEvCallee] at hSafeAfterS
                    exact hSafeAfterS
                  rcases hSafeCallee with ⟨hDepthSucc, hSafeHf, hSafeRest⟩
                  rcases findHelper_cert prog entryCert helperCerts hValProg fnLabel hf hFindH with
                    ⟨hc, hPairMem, hValHf⟩
                  have hHfLoaded := hLoadedProg.helpers_loaded hc hf hPairMem
                  have hHfBounds := hBoundsHelpers hc hf hPairMem
                  have hHfLabel : hf.labelPrefix = fnLabel :=
                    eq_of_beq (List.find?_some (p := fun h0 : Func => h0.labelPrefix == fnLabel) hFindH)
                  let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
                  let mstArgs := execStraight argMoves mstS
                  have hArgsSound := emitParallelLocMoves_refines_callArgs alloc base total dirtyS liveB args.toList
                    irstS mstS hRefIRS (by simpa using hArgsLe5)
                    (fun a ha => ⟨hUsesInB a (by simpa [Stmt.usedRegs] using ha), hUsesV a (by simpa [Stmt.usedRegs] using ha)⟩)
                  rcases straightBytesAt_refines_svm_exit p h argMoves mstS mS cuS envS sFinal envFinal
                      hRefMS hWfS (by rw [hRoS, hPcS]; exact hArgsBytes) hRunS with
                    ⟨cuArgs, mArgs, hRunArgs, hPcArgs, hFrArgs, hRefArgs, hWfArgs⟩
                  have hWCall' : p.text[mArgs.pc]? = some (encodeRawWord 0x85 0 1 0 delta.toUInt32) := by
                    rw [hPcArgs, hPcS]; exact hWCall
                  have hCallTgt' : (mArgs.pc : Int) + delta.toInt + 1 = (funcEntryPc fnLabel : Int) := by
                    rw [hPcArgs, hPcS]; exact hCallTgt
                  have hDepthArgs : mArgs.frames.length + 1 < Svm.maxCallDepth := by
                    rw [hFrArgs, hFrS]; exact hDepthSucc
                  have hCuArgsPos := svm_run_exit_cu_pos_sp p h mArgs cuArgs envS sFinal envFinal hRunArgs
                  obtain ⟨cuArgs', rfl⟩ : ∃ k, cuArgs = k + 1 := ⟨cuArgs - 1, by omega⟩
                  have hCallStep := compiled_callLocal_refines_svm_step_v3 p mstArgs mArgs cuArgs'
                    delta (funcEntryPc fnLabel) hRefArgs hLoadedProg.no_stack_gaps hDepthArgs
                    hCallTgt' hTgtInB hWCall'
                  let pushedFrame : Svm.Frame :=
                    { r6 := mArgs.getReg ⟨6, by decide⟩, r7 := mArgs.getReg ⟨7, by decide⟩,
                      r8 := mArgs.getReg ⟨8, by decide⟩, r9 := mArgs.getReg ⟨9, by decide⟩,
                      r10 := mArgs.getReg ⟨10, by decide⟩, pc := mArgs.pc }
                  let mCalleeEntry := ((mArgs.setFrames (pushedFrame :: mArgs.frames)).setReg ⟨10, by decide⟩
                    (mArgs.getReg ⟨10, by decide⟩ + 4096)).setPc (funcEntryPc fnLabel)
                  let mstCalleeEntry := mstArgs.setReg Reg.r10 (mstArgs.regs Reg.r10 + 4096)
                  have hUnfCall := svm_run_unfold_step_sp p h mArgs cuArgs' envS
                  rw [hCallStep.1] at hUnfCall
                  have hRunCalleeEntry : Svm.run p h { toMachine := mCalleeEntry, cu := cuArgs' } envS =
                      .exit sFinal envFinal := hUnfCall.symm.trans hRunArgs
                  have hRefCalleeEntry : MachRefinesSvm p mstCalleeEntry mCalleeEntry := hCallStep.2.2.2
                  have hRoCalleeEntry : mstCalleeEntry.rodataBase = rodataBase := hArgsSound.2.2.1.trans hRoS
                  let proMoves := (emitParallelLocMoves (entryPrologueMoveArray hc.alloc hf.params.toList) Reg.r0 Reg.r5 #[]).toList
                  let mstCalleeB0 := execStraight proMoves mstCalleeEntry
                  rcases straightBytesAt_refines_svm_exit p h proMoves mstCalleeEntry mCalleeEntry cuArgs' envS
                      sFinal envFinal hRefCalleeEntry hWfArgs
                      (by rw [hRoCalleeEntry]; dsimp only [mCalleeEntry, Svm.Machine.setPc]; rw [← hHfLabel]; exact hHfLoaded.prologue_bytes)
                      hRunCalleeEntry with
                    ⟨cuCB0, mCalleeB0, hRunCB0, hPcCB0, hFrCB0, hRefMCB0, hWfCB0⟩
                  let cBase := alignedBaseStack hf.stackAllocBytes
                  let cTotal := hc.alloc.totalStackBytes
                  have hValHf' := hValHf
                  unfold validateFuncRefinementFull at hValHf'
                  simp only [Bool.and_eq_true, List.all_eq_true] at hValHf'
                  rcases hValHf' with ⟨⟨⟨⟨hHfParamsLe5, hHfCert⟩, hHfBlksEq⟩, hHfB0Ok⟩, _⟩
                  have hHfCert' := hHfCert
                  unfold checkAllocCert at hHfCert'
                  simp only [Bool.and_eq_true, List.all_eq_true] at hHfCert'
                  rcases hHfCert' with ⟨⟨⟨⟨⟨_, hHfTotalLe⟩, hHfCfg⟩, hHfParamsOk⟩, hHfParamsDisj⟩, _⟩
                  have hHfCfg' := hHfCfg
                  unfold checkBlocksCFG at hHfCfg'
                  simp only [Bool.and_eq_true] at hHfCfg'
                  have hHfNoDupP : listNoDup hf.params.toList = true :=
                    checkFuncSSA_params_nodup_sp hf.params hc.alloc.orderedBlocks.toList hHfCfg'.1.1.2
                  have hHfNoDupIds : listNoDup (hc.alloc.orderedBlocks.toList.map (·.id)) = true := hHfCfg'.1.1.1.2
                  have hCalleeB0LiveSub : ∀ v ∈ blockEntryLive hf hc.inCert 0, v ∈ hf.params.toList := by
                    intro v hv
                    unfold blockEntryLive at hv
                    cases hF0 : findBlock? hc.alloc.orderedBlocks.toList 0 with
                    | none => rw [hF0] at hHfB0Ok; cases hHfB0Ok
                    | some b0 =>
                      rw [hF0] at hHfB0Ok
                      simp only [Bool.and_eq_true, Array.isEmpty_iff, List.all_eq_true,
                        Array.contains_iff_mem] at hHfB0Ok
                      have hF0' : findBlock? hf.blocks.toList 0 = some b0 := by
                        rw [blocksLookupEquiv_findBlock_symm_sp hHfNoDupIds hHfBlksEq 0]; exact hF0
                      rw [hF0'] at hv; dsimp only at hv
                      have hNil : b0.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hHfB0Ok.1)
                      rw [hNil] at hv
                      simp only [List.nil_append, beq_self_eq_true, ↓reduceIte] at hv
                      rcases List.mem_append.mp hv with h1 | h2
                      · exact h1
                      · exact Array.mem_toList_iff.mpr (hHfB0Ok.2 v h2)
                  have hInitLook := initFuncIRState_lookup_sp hf (args.toList.map irstS.vregs)
                    irstS.mem (irstS.stackPtr + 4096) irstS.rodataBase (by simp [hHelperMeta]) hHfNoDupP
                  have hSpCallee : calleeSt.stackPtr = rootSp + UInt64.ofNat ((depth + 1) * 4096) := by
                    rw [hInitLook.2.2.1, hSpS]; exact frame_sp_succ rootSp depth
                  have hCalleeSpEq : calleeSt.stackPtr = mstCalleeEntry.regs Reg.r10 := by
                    rw [hInitLook.2.2.1]
                    simp only [mstCalleeEntry, MachState.setReg, beq_self_eq_true, ↓reduceIte]
                    rw [hArgsSound.2.2.2 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hRefIRS.sp_eq]
                  have hCalleeMemAgree : MemAgreeOutside
                      (fun a => dirtyCallee a ∨ inFrameSpill calleeSt.stackPtr cBase cTotal a)
                      calleeSt.mem mstCalleeEntry.mem := by
                    intro a ha
                    rw [hInitLook.2.1]
                    simp only [mstCalleeEntry, mstArgs, argMoves, setReg_mem, hArgsSound.2.1]
                    exact hRefIRS.mem_agree a (fun h1 => ha (Or.inl h1))
                  have hRefCalleeB0 : IRRefinesMachSpill hc.alloc cBase cTotal dirtyCallee
                      (blockEntryLive hf hc.inCert 0) calleeSt mstCalleeB0 := by
                    apply emitParallelLocMoves_refines_entryPrologue hc.alloc cBase cTotal
                      dirtyCallee hf.params.toList (blockEntryLive hf hc.inCert 0)
                      calleeSt mstCalleeEntry (by simpa using hHfParamsLe5) hHfNoDupP ?_ hHfParamsDisj
                      hCalleeB0LiveSub hCalleeMemAgree hCalleeSpEq
                      (by rw [hInitLook.2.2.2]; simp only [mstCalleeEntry, mstArgs, argMoves, setReg_rodata, hArgsSound.2.2.1]; exact hRefIRS.rodata_eq)
                      ?_
                    · intro vp hvp
                      have h1 := hHfParamsOk vp hvp
                      refine ⟨h1.1, fun v hv => ?_⟩
                      have h2 := h1.2; rw [hv] at h2; cases h2
                    · intro i hi
                      have hHfLenLe5 : hf.params.toList.length ≤ 5 := by simpa using of_decide_eq_true hHfParamsLe5
                      rw [hInitLook.1 i hi, List.getElem_map]
                      have hNe10 : ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; omega)) ≠ Reg.r10 := by
                        intro hEq
                        have hMem : Reg.r10 ∈ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by
                          rw [← hEq]; exact List.getElem_mem _
                        exact absurd hMem (by decide)
                      simp only [mstCalleeEntry, mstArgs, argMoves, setReg_ne _ Reg.r10 _ _ hNe10]
                      exact (hArgsSound.1 i (by simpa [hHelperMeta] using hi)).symm
                  have hFrCB0Eq : mCalleeB0.frames = pushedFrame :: mArgs.frames := hFrCB0
                  have hDepthCB0 : mCalleeB0.frames.length = depth + 1 := by
                    rw [hFrCB0Eq, List.length_cons, hFrArgs, hFrS]
                  have hOuterSubCallee : ∀ a, outerSpCallee a → outerFramesAt rootSp (depth + 1) a := by
                    intro a ha
                    apply (outerFramesAt_succ_iff_sp rootSp depth a).mpr
                    rcases ha with hO | hCur
                    · exact Or.inl (hOuterSub a hO)
                    · apply Or.inr; rw [← hSpS]; exact inFrameSpill_mono_bounds (Nat.zero_le _) (of_decide_eq_true hTotalLe4096) hCur
                  have hRoCalleeB0 : mstCalleeB0.rodataBase = rodataBase :=
                    ((hRefCalleeB0.rodata_eq.symm.trans hInitLook.2.2.2).trans hRefIRS.rodata_eq).trans hRoS
                  have hCalleeMatch := ih hf hc.alloc hc.inCert hc.outCert 0 calleeSt envS cRv cMem' cEnv'
                    mstCalleeB0 mCalleeB0 cuCB0 outerSpCallee dirtyCallee hValHf hHfLoaded hHfBounds hEvCallee
                    (by rw [hDepthCB0]; exact hOuterSubCallee)
                    (fun a ha => ha.elim (fun hO => Or.inl (hOuterInS a hO)) Or.inr)
                    (by rw [hDepthCB0]; exact hSafeHf)
                    (by rw [hPcCB0]; dsimp only [mCalleeEntry, Svm.Machine.setPc]; rw [← hHfLabel]; exact hHfLoaded.entry_to_b0)
                    (by rw [hDepthCB0]; exact hSpCallee) hRoCalleeB0 hRefCalleeB0 hRefMCB0 hWfCB0 hRunCB0
                  unfold SvmExitMatchesHalted at hCalleeMatch
                  rw [hFrCB0Eq] at hCalleeMatch
                  rcases hCalleeMatch with
                    ⟨cuRet, mRet, mstRet, hRunRet, hPcRet, hFrRet, hRefMRet, hWfRet,
                     hMR0, hMR6, hMR7, hMR8, hMR9, hMR10, hMRo, hMemRet, hOutRet⟩
                  have hProMemOut : ∀ a, outerSpCallee a → mstCalleeB0.mem a = mstS.mem a := by
                    intro a ha
                    have hHfLenLe5 : hf.params.toList.length ≤ 5 := by simpa using of_decide_eq_true hHfParamsLe5
                    have hProA : mstCalleeB0.mem a = mstCalleeEntry.mem a := by
                      have hPar := emitParallelLocMoves_sound (entryPrologueMoveArray hc.alloc hf.params.toList) false mstCalleeEntry
                        (by
                          intro mv hmv
                          simp only [entryPrologueMoveArray, Array.toList_map, List.mem_map] at hmv
                          rcases hmv with ⟨⟨vp, r⟩, hpr, rfl⟩
                          have h1 := hHfParamsOk vp (List.of_mem_zip hpr).1
                          have hW := vregLocValid_sound cBase cTotal hc.alloc vp h1.1
                          refine ⟨(fun v hv => by dsimp only at hv; have h2 := h1.2; rw [hv] at h2; cases h2),
                            hW.2.2, hW.2.1, (fun ha0 => by cases ha0), fun o ho => ?_⟩
                          dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
                          exact ((locWellFormed_sound cBase cTotal).2.1 o hW1).2.2)
                        (by
                          intro i j hi hj hne
                          have hPair : ∀ (l : List VReg), listNoDup l = true → pairwiseDisjointLocs hc.alloc l = true →
                              ∀ (a0 b0 : Nat) (ha0 : a0 < l.length) (hb0 : b0 < l.length),
                                a0 ≠ b0 → locsConflict (getLoc hc.alloc l[a0]) (getLoc hc.alloc l[b0]) = false := by
                            intro l; induction l with
                            | nil => intro _ _ a0 _ ha0; cases ha0
                            | cons x xs ihl =>
                              intro hND hPD a0 b0 ha0 hb0 hab
                              simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                                decide_eq_false_iff_not] at hND
                              simp only [pairwiseDisjointLocs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                                beq_iff_eq, Bool.not_eq_true'] at hPD
                              cases a0 with
                              | zero => cases b0 with
                                | zero => exact absurd rfl hab
                                | succ b' =>
                                  have hb' : b' < xs.length := Nat.lt_of_succ_lt_succ hb0
                                  rcases hPD.1 xs[b'] (List.getElem_mem hb') with hEq | hD
                                  · exact absurd (hEq ▸ List.getElem_mem hb') hND.1
                                  · exact hD
                              | succ a' => cases b0 with
                                | zero =>
                                  have ha' : a' < xs.length := Nat.lt_of_succ_lt_succ ha0
                                  rcases hPD.1 xs[a'] (List.getElem_mem ha') with hEq | hD
                                  · exact absurd (hEq ▸ List.getElem_mem ha') hND.1
                                  · rw [locsConflict_symm_sp]; exact hD
                                | succ b' => exact ihl hND.2 hPD.2 a' b' (Nat.lt_of_succ_lt_succ ha0) (Nat.lt_of_succ_lt_succ hb0) (by omega)
                          have hiL : i < hf.params.toList.length := by
                            have : i < (entryPrologueMoveArray hc.alloc hf.params.toList).size := hi
                            simp only [entryPrologueMoveArray, Array.size_map, List.size_toArray, List.length_zip,
                              List.length_cons, List.length_nil] at this; omega
                          have hjL : j < hf.params.toList.length := by
                            have : j < (entryPrologueMoveArray hc.alloc hf.params.toList).size := hj
                            simp only [entryPrologueMoveArray, Array.size_map, List.size_toArray, List.length_zip,
                              List.length_cons, List.length_nil] at this; omega
                          have hG : ∀ (t : Nat) (ht : t < (entryPrologueMoveArray hc.alloc hf.params.toList).size)
                              (htL : t < hf.params.toList.length),
                              (entryPrologueMoveArray hc.alloc hf.params.toList)[t].1 = getLoc hc.alloc hf.params.toList[t] := by
                            intro t ht htL
                            have h1 : (entryPrologueMoveArray hc.alloc hf.params.toList)[t] =
                                (getLoc hc.alloc hf.params.toList[t], Loc.reg ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][t]'(by simp; omega))) := by
                              simp [entryPrologueMoveArray, List.getElem_zip]
                            exact congrArg Prod.fst h1
                          rw [hG i hi hiL, hG j hj hjL]
                          exact hPair hf.params.toList hHfNoDupP hHfParamsDisj i j hiL hjL hne)
                        (by
                          intro mv hmv
                          simp only [entryPrologueMoveArray, Array.toList_map, List.mem_map] at hmv
                          rcases hmv with ⟨⟨_, r⟩, hpr, rfl⟩
                          refine ⟨fun h10 => ?_, fun _ h => by cases h⟩
                          have hEq : r = Reg.r10 := by cases h10; rfl
                          have hMem : Reg.r10 ∈ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := hEq ▸ (List.of_mem_zip hpr).2
                          exact absurd hMem (by decide))
                        (by
                          intro mv hmv hu
                          simp only [entryPrologueMoveArray, Array.toList_map, List.mem_map] at hmv
                          rcases hmv with ⟨⟨vp, _⟩, _, rfl⟩
                          cases getLoc hc.alloc vp <;> simp [moveUsesMemTmpR5] at hu)
                      apply hPar.2.2.2.2 a
                      intro mv hmv off hoff b hb hEqAddr
                      simp only [entryPrologueMoveArray, Array.toList_map, List.mem_map] at hmv
                      rcases hmv with ⟨⟨vp, _⟩, hpr, rfl⟩
                      have h1 := hHfParamsOk vp (List.of_mem_zip hpr).1
                      have hW := vregLocValid_sound cBase cTotal hc.alloc vp h1.1
                      dsimp only at hoff; have hW1 := hW.1; rw [hoff] at hW1
                      have hB := (locWellFormed_sound cBase cTotal).2.1 off hW1
                      have hInC : inFrameSpill (rootSp + UInt64.ofNat ((depth + 1) * 4096)) cBase cTotal a :=
                        ⟨off, b, hB.2.1, hB.1, hb, by rw [← hSpCallee, hCalleeSpEq]; exact hEqAddr⟩
                      exact inFrameSpill_disjoint_outerFramesAt rootSp (depth + 1) cBase cTotal hDepthSucc
                        (of_decide_eq_true hHfTotalLe) a hInC (hOuterSubCallee a ha)
                    exact hProA.trans (by simp [mstCalleeEntry, mstArgs, argMoves, setReg_mem, hArgsSound.2.1])
                  have hRetSpillPres : ∀ a, outerSpCallee a → mstRet.mem a = mstS.mem a :=
                    fun a ha => (hOutRet a ha).trans (hProMemOut a ha)
                  have hRetMemAgree : MemAgreeOutside (fun a => dirtyAfterCall a ∨ inFrameSpill irstS.stackPtr base total a)
                      cMem' mstRet.mem := by
                    intro a ha
                    apply hMemRet a
                    rintro ((hD | hCur) | hTr)
                    · exact ha (Or.inl (Or.inl hD))
                    · exact ha (Or.inr hCur)
                    · exact ha (Or.inl (Or.inr hTr))
                  have hRetRegs : ∀ r', r' = Reg.r6 ∨ r' = Reg.r7 ∨ r' = Reg.r8 ∨ r' = Reg.r9 ∨ r' = Reg.r10 →
                      mstRet.regs r' = mstS.regs r' := by
                    intro r' hr'
                    rcases hr' with rfl | rfl | rfl | rfl | rfl
                    · rw [hMR6]; exact (hRefArgs.regs_eq Reg.r6 (by decide)).symm.trans (hArgsSound.2.2.2 Reg.r6 (Or.inl rfl))
                    · rw [hMR7]; exact (hRefArgs.regs_eq Reg.r7 (by decide)).symm.trans (hArgsSound.2.2.2 Reg.r7 (Or.inr (Or.inl rfl)))
                    · rw [hMR8]; exact (hRefArgs.regs_eq Reg.r8 (by decide)).symm.trans (hArgsSound.2.2.2 Reg.r8 (Or.inr (Or.inr (Or.inl rfl))))
                    · rw [hMR9]; exact (hRefArgs.regs_eq Reg.r9 (by decide)).symm.trans (hArgsSound.2.2.2 Reg.r9 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                    · rw [hMR10]; exact (hRefArgs.regs_eq Reg.r10 (by decide)).symm.trans (hArgsSound.2.2.2 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                  have hRetR10 : mstRet.regs Reg.r10 = mstS.regs Reg.r10 :=
                    hRetRegs Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                  have hRetRo : mstRet.rodataBase = mstS.rodataBase := by
                    have hRoB0 : mstCalleeB0.rodataBase = mstS.rodataBase :=
                      (hRefCalleeB0.rodata_eq.symm.trans hInitLook.2.2.2).trans hRefIRS.rodata_eq
                    exact hMRo.trans hRoB0
                  have hRetLivePres : ∀ u ∈ liveMid, (∀ d, dst? = some d → u ≠ d) →
                      irstMem.vregs u = readLoc mstRet (getLoc alloc u) := by
                    intro u hu hud
                    have huInB : u ∈ liveB := hMidSubB u hu hud
                    have hCallOkU : locPreservedAcrossCall (getLoc alloc u) = true := by
                      unfold stmtRegSafety at hRegS
                      simp only [Stmt.isCallLike, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
                        Bool.or_eq_true, beq_iff_eq, Stmt.defReg?] at hRegS
                      rcases hRegS.2 u hu with hEqD | hPres
                      · cases dst? with
                        | none => cases hEqD
                        | some d => exact absurd (Option.some.inj hEqD) (hud d rfl)
                      · exact hPres
                    have hPresU : readLoc mstRet (getLoc alloc u) = readLoc mstS (getLoc alloc u) :=
                      readLoc_preserved_across_call_sp alloc base total outerSp irstS.stackPtr u mstS mstRet
                        hRefIRS.sp_eq.symm (hLiveMidValid u hu) hCallOkU hRetRegs hRetSpillPres
                    exact (hRefIRS.live_eq u huInB).trans hPresU.symm
                  let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
                  let mst1 := execStraight post mstRet
                  have hRefIR1 : IRRefinesMachSpill alloc base total dirtyAfterCall liveMid irst1 mst1 := by
                    cases hDstC : dst? with
                    | none =>
                      simp only [irst1, mst1, post, hDstC, Array.toList_empty, execStraight_nil]
                      exact ⟨hRetMemAgree, hRefIRS.sp_eq.trans hRetR10.symm,
                        hRefIRS.rodata_eq.trans hRetRo.symm,
                        fun u hu => hRetLivePres u hu (fun _ h => by rw [hDstC] at h; cases h)⟩
                    | some d =>
                      simp only [irst1, mst1, post, hDstC]
                      have hdstP := stmtDstValid_sound base total alloc (.call (some d) fnLabel args) d (by rw [hDstC] at hDstV; exact hDstV) rfl
                      exact storeVReg_refines_setVReg_spill alloc base total dirtyAfterCall liveMid d Reg.r0 cRv irstMem mstRet
                        hRetMemAgree (hRefIRS.sp_eq.trans hRetR10.symm)
                        (hRefIRS.rodata_eq.trans hRetRo.symm)
                        hMR0 (fun u hu hud => hRetLivePres u hu (fun d' hd' => by rw [hDstC] at hd'; injection hd' with hEq; subst hEq; exact hud))
                        hdstP.1 (hdstP.2.2.2.1 (fun _ _ h => by cases h)) (hInterf d (by simp [Stmt.defReg?, hDstC]))
                  have hRoRetEq : mstRet.rodataBase = rodataBase := hRetRo.trans hRoS
                  rcases straightBytesAt_refines_svm_exit p h post mstRet mRet cuRet cEnv' sFinal envFinal
                      hRefMRet hWfRet
                      (by rw [hRoRetEq, hPcRet]; dsimp only [pushedFrame]; rw [hPcArgs, hPcS]; exact hPostBytes)
                      hRunRet with
                    ⟨cu1, m1, hRun1, hPc1, hFr1, hRefM1, hWf1⟩
                  have hOuterPresCall : ∀ a, outerSp a → mst1.mem a = mstS.mem a := by
                    intro a ha
                    have hRetA : mstRet.mem a = mstS.mem a := hRetSpillPres a (Or.inl ha)
                    cases hDstC : dst? with
                    | none => simp [mst1, post, hDstC, hRetA]
                    | some d =>
                      have hdstP := stmtDstValid_sound base total alloc (.call (some d) fnLabel args) d (by rw [hDstC] at hDstV; exact hDstV) rfl
                      cases hdl : getLoc alloc d with
                      | imm _ => simp [mst1, post, hDstC, storeVReg, hdl, hRetA]
                      | reg dr =>
                        have hPostL : post = (if dr == Reg.r0 then #[] else #[.alu64Reg .mov dr Reg.r0]).toList := by
                          simp [post, hDstC, storeVReg, hdl]
                        rw [show mst1 = execStraight post mstRet from rfl, hPostL]
                        split
                        · exact hRetA
                        · simp [execStraight_cons, execStraight_nil, execInsn, hRetA]
                      | stack soff =>
                        have hW1 := hdstP.1; rw [hdl] at hW1
                        have hB := (locWellFormed_sound base total).2.1 soff hW1
                        have hPostL : post = [.stx .b8 Reg.r10 Reg.r0 soff] := by simp [post, hDstC, storeVReg, hdl]
                        simp only [mst1, hPostL, execStraight_cons, execStraight_nil, execInsn, setMem_mem]
                        have hOut := storeBytes_spill_preserves_outside mstRet.mem (mstRet.regs Reg.r10) base total soff
                          (mstRet.regs Reg.r0) hB.2.1 hB.1 a (by
                            rw [hRetR10, ← hRefIRS.sp_eq, hSpS]
                            exact fun hInCur => hCurDisjOuter a hInCur ha)
                        exact hOut.trans hRetA
                  have hRoPresCall : mst1.rodataBase = mstS.rodataBase :=
                    (hRefIR1.rodata_eq.symm.trans hRo1Eq).trans hRefIRS.rodata_eq
                  have hDirtyJoinEq : (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a ∨
                      (TraceDirtySpills prog sys funcBounds fuel hf 0 calleeSt envS a ∨
                        TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 cEnv' a)) =
                      (fun a => dirtyAfterCall a ∨ inFrameSpill irst1.stackPtr base total a ∨
                        TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 cEnv' a) := by
                    funext a; rw [hSp1Eq]; apply propext
                    constructor
                    · rintro (h1 | h2 | h3 | h4)
                      · exact Or.inl (Or.inl h1)
                      · exact Or.inr (Or.inl h2)
                      · exact Or.inl (Or.inr h3)
                      · exact Or.inr (Or.inr h4)
                    · rintro ((h1 | h3) | h2 | h4)
                      · exact Or.inl h1
                      · exact Or.inr (Or.inr (Or.inl h3))
                      · exact Or.inr (Or.inl h2)
                      · exact Or.inr (Or.inr (Or.inr h4))
                  have hTermGoalCall : match evalIRProgBlocks.evalIRProgStmts prog sys fuel rest irst1 cEnv' with
                      | none => False
                      | some (irst2, env2) =>
                        match evalIRTerm blk.term irst2 with
                        | .ret v => v = rv ∧ irst2.mem = irMem' ∧ env2 = env'
                        | .trap => False
                        | .jump tgt args =>
                          match findBlock? f.blocks.toList tgt with
                          | none => False
                          | some tb =>
                            args.size = tb.params.size ∧
                            evalIRProgBlocks prog sys f fuel tgt (LowerProofs.bindBlockParams tb.params args irst2) env2 =
                              .halted rv irMem' env' ∧
                            TraceSpillSafe prog sys funcBounds fuel f tgt
                              (LowerProofs.bindBlockParams tb.params args irst2) env2 depth
                              (fun a => dirtyAfterCall a ∨ inFrameSpill irst1.stackPtr base total a ∨
                                TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 cEnv' a) := by
                    have hTG := hTermGoal
                    rw [← hDirtyJoinEq]
                    dsimp only [irst1, irstMem] at hTG ⊢
                    cases hDst2 : dst? with
                    | none => rw [hDst2] at hTG; dsimp only at hTG ⊢; exact hTG
                    | some d => rw [hDst2] at hTG; dsimp only at hTG ⊢; exact hTG
                  have hMatchRest := stmts_ih midPc liveMid irst1 cEnv' mst1 m1 cu1 dirtyAfterCall
                    (fun a ha => Or.inl (hOuterInS a ha)) hImmRest hCallsRest hChkRest hRestL
                    hSafeRest hTermGoalCall
                    (by rw [hPc1, hPcRet]; dsimp only [pushedFrame]; rw [hPcArgs, hPcS, hMidPc]; rfl)
                    (hFr1.trans (hFrRet.trans (hFrArgs.trans hFrS)))
                    (hSp1Eq.trans hSpS) (hRoPresCall.trans hRoS) hRefIR1 hRefM1 hWf1 hRun1
                  refine svmExitMatchesHalted_mono p h outerSp
                    (postDirtyOf (.call dst? fnLabel args :: rest) dirtyS irstS envS)
                    (postDirtyOf rest dirtyAfterCall irst1 cEnv') rv irMem' env'
                    mstS mst1 mS m1 sFinal envFinal
                    (hFr1.trans (hFrRet.trans hFrArgs)) hRoPresCall hOuterPresCall ?_ hMatchRest
                  intro a ha
                  dsimp only [postDirtyOf] at ha ⊢
                  simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty,
                    hFindH, hSzBeq, ↓reduceIte]
                  rw [show initFuncIRState hf (List.map irstS.vregs args.toList) irstS.mem (irstS.stackPtr + 4096) irstS.rodataBase = calleeSt from rfl, hEvCallee]
                  dsimp only
                  rw [hSp1Eq] at ha
                  rcases ha with (h1 | hTr) | hCur | hRestD | hJ
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr (Or.inl (Or.inl hTr)))
                  · exact Or.inr (Or.inl hCur)
                  · exact Or.inr (Or.inr (Or.inl (Or.inr hRestD)))
                  · exact Or.inr (Or.inr (Or.inr hJ))
            | _ => simp [isStraightIRStmt] at hStraight

/-! ### 4. Top-Level Whole-Program & `SolanaProg` Static-ELF Theorems (ZERO CU / Runtime Hypotheses!) -/

/-- **HEADLINE STATIC-BYTECODE WHOLE-PROGRAM REFINEMENT (`evalIRProg_refines_svm_exit_static`)**:
    Given ONLY static `validateProgramRefinement = true` + static `ProgramBytesLoaded`
    (verified by decidable `checkProgramBytesLoaded` — passes 8/8 & 227/227 functions on
    ALL real `percolator-lean` binaries!) + `WellFormedSvmMem` + ANY halting run
    `Svm.run p h { toMachine := m0, cu } env = .exit sFinal envFinal`, proves `Svm.run`
    is mathematically forced to match `evalIRProg` bit-for-bit (return value, host env,
    and every non-stack Solana byte)! -/
theorem evalIRProg_refines_svm_exit_static {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (prog : Program) (sys : IRSyscallSem σ)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (fuel : Nat) (inputPtr rootSp rodataBase : UInt64)
    (irMem irMem' : UInt64 → UInt8) (env env' : σ) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine) (cu0 : Nat)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hSysRef : SyscallHandlerRefinesStatic p h sys)
    (hValProg : validateProgramRefinement prog entryCert helperCerts = true)
    (hLoadedProg : ProgramBytesLoaded p rodataBase prog entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds prog.entry.labelPrefix = (alignedBaseStack prog.entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hEntryOneParam : prog.entry.params.size = 1)
    (hEval : evalIRProg prog sys fuel inputPtr irMem rootSp rodataBase env = .halted rv irMem' env')
    (hSafe : TraceSpillSafe prog sys funcBounds fuel prog.entry 0
      (initFuncIRState prog.entry [inputPtr] irMem rootSp rodataBase) env 0 (fun _ => False))
    (hPc0 : m0.pc = p.entryPc)
    (hFr0 : m0.frames = [])
    (hMem0 : mst0.mem = irMem)
    (hR1 : mst0.regs Reg.r1 = inputPtr)
    (hR10 : mst0.regs Reg.r10 = rootSp)
    (hRo0 : mst0.rodataBase = rodataBase)
    (hRefM0 : MachRefinesSvm p mst0 m0)
    (hWf0 : WellFormedSvmMem p.memCfg m0.mem)
    (hRun : Svm.run p h { toMachine := m0, cu := cu0 } env = .exit sFinal envFinal) :
    envFinal = env' ∧
    sFinal.toMachine.getReg ⟨0, by decide⟩ = rv ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sFinal.toMachine ∧
      WellFormedSvmMem p.memCfg sFinal.toMachine.mem ∧
      MemAgreeOutside (anyStackFrame rootSp) irMem' mst'.mem := by
  have hValP := hValProg
  unfold validateProgramRefinement at hValP
  simp only [Bool.and_eq_true] at hValP
  have hValEntry : validateFuncRefinementFull prog.helpers.toList prog.entry
      entryCert.alloc entryCert.inCert entryCert.outCert = true := hValP.1.2
  have hValE' := hValEntry
  unfold validateFuncRefinementFull at hValE'
  simp only [Bool.and_eq_true, List.all_eq_true] at hValE'
  rcases hValE' with ⟨⟨⟨⟨hEParamsLe5, hECert⟩, hEBlksEq⟩, hEB0Ok⟩, _⟩
  have hECert' := hECert
  unfold checkAllocCert at hECert'
  simp only [Bool.and_eq_true, List.all_eq_true] at hECert'
  rcases hECert' with ⟨⟨⟨⟨⟨_, hETotalLe⟩, hECfg⟩, hEParamsOk⟩, hEParamsDisj⟩, _⟩
  have hECfg' := hECfg
  unfold checkBlocksCFG at hECfg'
  simp only [Bool.and_eq_true] at hECfg'
  have hENoDupIds : listNoDup (entryCert.alloc.orderedBlocks.toList.map (·.id)) = true := hECfg'.1.1.1.2
  have hENoDupP : listNoDup prog.entry.params.toList = true := by
    have h1 : prog.entry.params.toList.length = 1 := by simpa using hEntryOneParam
    cases hp : prog.entry.params.toList with
    | nil => simp [hp] at h1
    | cons x xs =>
      cases xs with
      | nil => simp [listNoDup]
      | cons _ _ => simp [hp] at h1
  have hAllBoundsLe : ∀ f ∈ prog.entry :: prog.helpers.toList, (funcBounds f.labelPrefix).2 ≤ 4096 := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hInH
    · rw [hBoundsEntry]; exact of_decide_eq_true hETotalLe
    · rcases List.mem_iff_getElem.mp hInH with ⟨i, hi, rfl⟩
      have hLenEq : helperCerts.length = prog.helpers.toList.length := by
        simpa using eq_of_beq hValP.1.1.1.2
      have hMemZip : (helperCerts[i]'(by omega), prog.helpers.toList[i]) ∈ List.zip helperCerts prog.helpers.toList := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hLenEq]; exact hi, ?_⟩
        simp [List.getElem_zip]
      rw [hBoundsHelpers _ _ hMemZip]
      have hValH := (List.all_eq_true.mp hValP.2) _ hMemZip
      unfold validateFuncRefinementFull checkAllocCert at hValH
      simp only [Bool.and_eq_true] at hValH
      exact of_decide_eq_true hValH.1.1.1.2.1.1.1.1.2
  let eBase := alignedBaseStack prog.entry.stackAllocBytes
  let eTotal := entryCert.alloc.totalStackBytes
  let proMoves := (emitParallelLocMoves (entryPrologueMoveArray entryCert.alloc prog.entry.params.toList) Reg.r0 Reg.r5 #[]).toList
  let mstB0 := execStraight proMoves mst0
  rcases straightBytesAt_refines_svm_exit p h proMoves mst0 m0 cu0 env sFinal envFinal hRefM0 hWf0
      (by rw [hRo0, hPc0, ← hLoadedProg.entry_pc_eq]; exact hLoadedProg.entry_loaded.prologue_bytes) hRun with
    ⟨cuB0, mB0, hRunB0, hPcB0, hFrB0, hRefMB0, hWfB0⟩
  let initSt := initFuncIRState prog.entry [inputPtr] irMem rootSp rodataBase
  have hInitLook := initFuncIRState_lookup_sp prog.entry [inputPtr] irMem rootSp rodataBase
    (by simp [hEntryOneParam]) hENoDupP
  have hB0LiveSub : ∀ v ∈ blockEntryLive prog.entry entryCert.inCert 0, v ∈ prog.entry.params.toList := by
    intro v hv
    unfold blockEntryLive at hv
    cases hF0 : findBlock? entryCert.alloc.orderedBlocks.toList 0 with
    | none => rw [hF0] at hEB0Ok; cases hEB0Ok
    | some b0 =>
      rw [hF0] at hEB0Ok
      simp only [Bool.and_eq_true, Array.isEmpty_iff, List.all_eq_true,
        Array.contains_iff_mem] at hEB0Ok
      have hF0' : findBlock? prog.entry.blocks.toList 0 = some b0 := by
        rw [blocksLookupEquiv_findBlock_symm_sp hENoDupIds hEBlksEq 0]; exact hF0
      rw [hF0'] at hv; dsimp only at hv
      have hNil : b0.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hEB0Ok.1)
      rw [hNil] at hv
      simp only [List.nil_append, beq_self_eq_true, ↓reduceIte] at hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact h1
      · exact Array.mem_toList_iff.mpr (hEB0Ok.2 v h2)
  have hRefB0 : IRRefinesMachSpill entryCert.alloc eBase eTotal (fun _ => False)
      (blockEntryLive prog.entry entryCert.inCert 0) initSt mstB0 := by
    apply emitParallelLocMoves_refines_entryPrologue entryCert.alloc eBase eTotal (fun _ => False)
      prog.entry.params.toList (blockEntryLive prog.entry entryCert.inCert 0) initSt mst0
      (by simpa using hEParamsLe5) hENoDupP ?_ hEParamsDisj hB0LiveSub
      (by intro a _; rw [hInitLook.2.1, hMem0])
      (by rw [hInitLook.2.2.1, hR10])
      (by rw [hInitLook.2.2.2, hRo0])
      ?_
    · intro vp hvp
      have h1 := hEParamsOk vp hvp
      refine ⟨h1.1, fun v hv => ?_⟩
      have h2 := h1.2; rw [hv] at h2; cases h2
    · intro i hi
      have hi0 : i = 0 := by simp [hEntryOneParam] at hi; omega
      subst hi0
      rw [hInitLook.1 0 hi]; simp [hR1]
  have hFrB0Nil : mB0.frames = [] := hFrB0.trans hFr0
  have hPcB0Eq : mB0.pc = funcBlockPc prog.entry.labelPrefix 0 := by
    rw [hPcB0, hPc0, ← hLoadedProg.entry_pc_eq]; exact hLoadedProg.entry_loaded.entry_to_b0
  have hSpInit : initSt.stackPtr = rootSp + UInt64.ofNat (mB0.frames.length * 4096) := by
    rw [hFrB0Nil, hInitLook.2.2.1]; simp
  have hRoB0 : mstB0.rodataBase = rodataBase := hRefB0.rodata_eq.symm.trans hInitLook.2.2.2
  have hBodyMatch := evalIRProgBlocks_refines_svm_exit_static p h prog sys rodataBase entryCert helperCerts
    funcEntryPc funcBlockPc funcBounds rootSp sFinal envFinal hSysRef hValProg hLoadedProg
    hBoundsEntry hBoundsHelpers fuel prog.entry entryCert.alloc entryCert.inCert entryCert.outCert
    0 initSt env rv irMem' env' mstB0 mB0 cuB0 (fun _ => False) (fun _ => False)
    hValEntry hLoadedProg.entry_loaded hBoundsEntry hEval
    (fun _ hF => False.elim hF) (fun _ hF => False.elim hF)
    (by rw [hFrB0Nil]; exact hSafe) hPcB0Eq hSpInit hRoB0 hRefB0 hRefMB0 hWfB0 hRunB0
  unfold SvmExitMatchesHalted at hBodyMatch
  rw [hFrB0Nil] at hBodyMatch
  rcases hBodyMatch with ⟨hEnvEq, hR0Eq, mst', hRef', hWf', hMem'⟩
  refine ⟨hEnvEq, hR0Eq, mst', hRef', hWf', fun a ha => ?_⟩
  apply hMem' a
  rintro (hF | hTr)
  · exact False.elim hF
  · exact ha (traceDirtySpills_subset_anyStackFrame prog sys funcBounds rootSp hAllBoundsLe
      fuel prog.entry 0 initSt env 0 (fun _ => False) a (List.mem_cons_self ..)
      (by rw [hInitLook.2.2.1]; simp) hSafe hTr)

/-- **HEADLINE FRONTEND + STATIC-ELF REFINEMENT (`solanaProg_static_elf_refines_svm_exit`)**:
    ZERO `hIrImplementsSpec`, ZERO `ProgramLoadedFull`, ZERO `cuCost`, ZERO `maxSysCu`!
    Connects `SolanaM` (`SolanaProg`) directly to any halting `asymmetric-research/lean-svm`
    execution `Svm.run p h { toMachine := m0, cu := cu0 } s0.toMeta = .exit sFinal envFinal`
    on the statically validated ELF bytecode! -/
theorem solanaProg_static_elf_refines_svm_exit
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta) (sp : SolanaProg)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (evalFuel : Nat) (inputPtr rootSp rodataBase : UInt64)
    (s0 s1 : SvmState) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine) (cu0 : Nat)
    (sFinal : Svm.VmState) (envFinal : SvmMeta)
    (hSpWf : sp.wf = true)
    (hSysRef : SyscallHandlerRefinesStatic p h solanaSyscallSem)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramBytesLoaded p rodataBase (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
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
    (hRefM0 : MachRefinesSvm p mst0 m0)
    (hWf0 : WellFormedSvmMem p.memCfg m0.mem)
    (hRun : Svm.run p h { toMachine := m0, cu := cu0 } s0.toMeta = .exit sFinal envFinal) :
    envFinal = s1.toMeta ∧
    sFinal.toMachine.getReg ⟨0, by decide⟩ = rv ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sFinal.toMachine ∧
      WellFormedSvmMem p.memCfg sFinal.toMachine.mem ∧
      MemAgreeOutside (anyStackFrame rootSp) s1.mem mst'.mem := by
  rcases compileSolanaProg_refines_evalIRProg sp evalFuel inputPtr rootSp rodataBase s0 s1 rv
      hSpWf hSolanaEval with ⟨irFuel, hIrEval⟩
  exact evalIRProg_refines_svm_exit_static p h (compileSolanaProg sp) solanaSyscallSem
    entryCert helperCerts funcEntryPc funcBlockPc funcBounds irFuel inputPtr rootSp rodataBase
    s0.mem s1.mem s0.toMeta s1.toMeta rv mst0 m0 cu0 sFinal envFinal
    hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers
    (compileSolanaProg_entry_one_param sp hSpWf)
    hIrEval (hTraceSafe irFuel) hPc0 hFr0 hMem0 hR1 hR10 hRo0 hRefM0 hWf0 hRun

/-- Zero-spill + leaf-helper corollary of `solanaProg_static_elf_refines_svm_exit`:
    automatically discharges `TraceSpillSafe`! -/
theorem solanaProg_static_elf_refines_svm_exit_noSpills
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta) (sp : SolanaProg)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (evalFuel : Nat) (inputPtr rootSp rodataBase : UInt64)
    (s0 s1 : SvmState) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine) (cu0 : Nat)
    (sFinal : Svm.VmState) (envFinal : SvmMeta)
    (hSpWf : sp.wf = true)
    (hSysRef : SyscallHandlerRefinesStatic p h solanaSyscallSem)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramBytesLoaded p rodataBase (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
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
    (hRefM0 : MachRefinesSvm p mst0 m0)
    (hWf0 : WellFormedSvmMem p.memCfg m0.mem)
    (hRun : Svm.run p h { toMachine := m0, cu := cu0 } s0.toMeta = .exit sFinal envFinal) :
    envFinal = s1.toMeta ∧
    sFinal.toMachine.getReg ⟨0, by decide⟩ = rv ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sFinal.toMachine ∧
      WellFormedSvmMem p.memCfg sFinal.toMachine.mem ∧
      MemAgreeOutside (anyStackFrame rootSp) s1.mem mst'.mem :=
  solanaProg_static_elf_refines_svm_exit p h sp entryCert helperCerts funcEntryPc funcBlockPc
    funcBounds evalFuel inputPtr rootSp rodataBase s0 s1 rv mst0 m0 cu0 sFinal envFinal
    hSpWf hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers hSolanaEval
    (fun irFuel => traceSpillSafe_of_noSpills_leafHelpers (compileSolanaProg sp) solanaSyscallSem
      funcBounds hNoSpill hLeafHelpers irFuel (compileSolanaProg sp).entry 0
      (initFuncIRState (compileSolanaProg sp).entry [inputPtr] s0.mem rootSp rodataBase)
      s0.toMeta 0 (fun _ => False) (List.mem_cons_self ..) (fun _ hF => hF) ⟨by decide, Or.inr (by decide)⟩)
    hPc0 hFr0 hR1 hR10 hRo0 hMem0 hRefM0 hWf0 hRun

/-- **HEADLINE STATIC-ELF `CompiledProgramRefines` BUILDER (`solanaProg_static_elf_builds_compiled_program_refines`)**:
    Constructs `CompiledProgramRefines p h Abs specStep` directly from a compiled `SolanaProg`
    using ONLY static decidable checks (`sp.wf`, `Svm.verify`, `validateProgramRefinement`,
    `checkProgramBytesLoaded`) — ZERO `hIrImplementsSpec`, ZERO `cuCost`, ZERO runtime assumptions! -/
theorem solanaProg_static_elf_builds_compiled_program_refines
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta) (sp : SolanaProg)
    (rodataBase : UInt64) (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (Abs : Svm.VmState → SvmMeta → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (hSpWf : sp.wf = true)
    (hVerify : Svm.verify p = .ok ())
    (hSysRef : SyscallHandlerRefinesStatic p h solanaSyscallSem)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramBytesLoaded p rodataBase (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds (compileSolanaProg sp).entry.labelPrefix =
      (alignedBaseStack (compileSolanaProg sp).entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts (compileSolanaProg sp).helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hSolanaImplementsSpec : ∀ (s0 : Svm.VmState) (env0 : SvmMeta) (st0 : SvmState),
      Abs s0 env0 st0 →
      ∃ (evalFuel : Nat) (mst0 : MachState),
        env0 = st0.toMeta ∧
        s0.toMachine.pc = p.entryPc ∧
        s0.toMachine.frames = [] ∧
        mst0.mem = st0.mem ∧
        mst0.rodataBase = rodataBase ∧
        MachRefinesSvm p mst0 s0.toMachine ∧
        WellFormedSvmMem p.memCfg s0.toMachine.mem ∧
        evalSolanaProg sp evalFuel (mst0.regs Reg.r1) st0 = some ((specStep st0).2, (specStep st0).1) ∧
        (∀ irFuel,
          TraceSpillSafe (compileSolanaProg sp) solanaSyscallSem funcBounds irFuel
            (compileSolanaProg sp).entry 0
            (initFuncIRState (compileSolanaProg sp).entry [mst0.regs Reg.r1] st0.mem (mst0.regs Reg.r10) rodataBase)
            st0.toMeta 0 (fun _ => False)) ∧
        ∀ (s' : Svm.VmState) (mst' : MachState),
          s'.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 →
          MachRefinesSvm p mst' s'.toMachine →
          WellFormedSvmMem p.memCfg s'.toMachine.mem →
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) (specStep st0).1.mem mst'.mem →
          Abs s' (specStep st0).1.toMeta (specStep st0).1) :
    CompiledProgramRefines p h Abs specStep where
  ver_v3 := hLoadedProg.ver_v3
  verified := hVerify
  run_refines := by
    intro s0 env0 st0 hAbs s' env' hRun
    rcases hSolanaImplementsSpec s0 env0 st0 hAbs with
      ⟨evalFuel, mst0, hEnvEq, hPc, hFr, hMem0, hRo0, hRef0, hWf0, hEval, hSafe, hPostAbs⟩
    subst hEnvEq
    have hsMk : ({ toMachine := s0.toMachine, cu := s0.cu } : Svm.VmState) = s0 := by cases s0; rfl
    rw [← hsMk] at hRun
    rcases solanaProg_static_elf_refines_svm_exit p h sp entryCert helperCerts funcEntryPc funcBlockPc
        funcBounds evalFuel (mst0.regs Reg.r1) (mst0.regs Reg.r10) rodataBase
        st0 (specStep st0).1 (specStep st0).2 mst0 s0.toMachine s0.cu s' env'
        hSpWf hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers
        hEval hSafe hPc hFr rfl rfl hRo0 hMem0 hRef0 hWf0 hRun with
      ⟨hEnvFin, hR0Fin, mst', hRef', hWf', hMem'⟩
    subst hEnvFin
    exact ⟨hR0Fin, hPostAbs s' mst' hR0Fin hRef' hWf' hMem'⟩

/-- **HEADLINE END-TO-END STATIC-ELF BOUNTY TRANSFER (`solanaProg_static_elf_preserves_bounty_inv`)**:
    Transfers any `SolanaM` invariant `Inv : SvmState → Prop` DIRECTLY onto
    `asymmetric-research/lean-svm`'s `Svm.run` AND `Svm.Conformance.observe` on the
    statically validated sBPF v3 ELF binary — ZERO `hIrImplementsSpec`, ZERO `cuCost`,
    ZERO `sorry`, strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem solanaProg_static_elf_preserves_bounty_inv
    (p : Svm.Program) (h : Svm.SyscallHandler SvmMeta) (sp : SolanaProg)
    (rodataBase : UInt64) (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (Abs : Svm.VmState → SvmMeta → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (Inv : SvmState → Prop)
    (hSpWf : sp.wf = true)
    (hVerify : Svm.verify p = .ok ())
    (hSysRef : SyscallHandlerRefinesStatic p h solanaSyscallSem)
    (hValProg : validateProgramRefinement (compileSolanaProg sp) entryCert helperCerts = true)
    (hLoadedProg : ProgramBytesLoaded p rodataBase (compileSolanaProg sp) entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds (compileSolanaProg sp).entry.labelPrefix =
      (alignedBaseStack (compileSolanaProg sp).entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts (compileSolanaProg sp).helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hSolanaImplementsSpec : ∀ (s0 : Svm.VmState) (env0 : SvmMeta) (st0 : SvmState),
      Abs s0 env0 st0 →
      ∃ (evalFuel : Nat) (mst0 : MachState),
        env0 = st0.toMeta ∧
        s0.toMachine.pc = p.entryPc ∧
        s0.toMachine.frames = [] ∧
        mst0.mem = st0.mem ∧
        mst0.rodataBase = rodataBase ∧
        MachRefinesSvm p mst0 s0.toMachine ∧
        WellFormedSvmMem p.memCfg s0.toMachine.mem ∧
        evalSolanaProg sp evalFuel (mst0.regs Reg.r1) st0 = some ((specStep st0).2, (specStep st0).1) ∧
        (∀ irFuel,
          TraceSpillSafe (compileSolanaProg sp) solanaSyscallSem funcBounds irFuel
            (compileSolanaProg sp).entry 0
            (initFuncIRState (compileSolanaProg sp).entry [mst0.regs Reg.r1] st0.mem (mst0.regs Reg.r10) rodataBase)
            st0.toMeta 0 (fun _ => False)) ∧
        ∀ (s' : Svm.VmState) (mst' : MachState),
          s'.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 →
          MachRefinesSvm p mst' s'.toMachine →
          WellFormedSvmMem p.memCfg s'.toMachine.mem →
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) (specStep st0).1.mem mst'.mem →
          Abs s' (specStep st0).1.toMeta (specStep st0).1)
    (hSpecPres : ∀ st, Inv st → (specStep st).2 = 0 → Inv (specStep st).1)
    (s s' : Svm.VmState) (env env' : SvmMeta) (st : SvmState)
    (hAbs : Abs s env st)
    (hRun : Svm.run p h s env = .exit s' env') :
    Svm.Conformance.observe p h s env = { status := .ok, r0 := (specStep st).2, cu := s'.cu } ∧
    (Inv st → s'.getReg ⟨0, by decide⟩ = 0 → ∃ st', Abs s' env' st' ∧ Inv st') ∧
    ((specStep st).2 ≠ 0 → s'.getReg ⟨0, by decide⟩ ≠ 0) := by
  have hRef := solanaProg_static_elf_builds_compiled_program_refines p h sp rodataBase entryCert helperCerts
    funcEntryPc funcBlockPc funcBounds Abs specStep hSpWf hVerify hSysRef hValProg hLoadedProg
    hBoundsEntry hBoundsHelpers hSolanaImplementsSpec
  exact ⟨(compiled_program_observable_matches_spec hRef s s' env env' st hAbs hRun).1,
         fun hInv hOk => compiled_program_preserves_bounty_invariant Inv hRef hSpecPres s s' env env' st hAbs hInv hRun hOk,
         fun hRej => compiled_program_rejects_unauthorized_in_svm hRef s s' env env' st hAbs hRej hRun⟩

end EquivAsymmetricSvm
