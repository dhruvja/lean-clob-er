/-
  EquivAsymmetricSvm.LowerAndCfgEquiv
  End-to-end formal bridge from `LeanSVM.Compiler.LowerProofs` (`IRState`, `evalIRStmt`,
  `evalIRStep`, `evalIRSteps`, `validateIrFunc`, `validateBlockCodegen`, `validateCfgRefinement`,
  `validateCfgRefinement_sound`, `lowerBinScalar_sound`, `lowerSaturatingSub_sound`,
  `lowerDivModScalar_64_sound`, `lowerDivModScalar_32_sound`, `lowerCmpScalar_sound`)
  directly into `asymmetric-research/lean-svm`'s `Svm.step`, `Svm.run`, `Svm.Conformance.observe`,
  and `CompiledProgramRefines`.

  Zero `sorry`, zero custom axioms, zero warnings.
-/
import LeanSVM.Compiler.LowerProofs
import EquivAsymmetricSvm.CompilerSemEquiv
import EquivAsymmetricSvm.BountyEndToEndTransfer

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs

/-! ### 1. Direct Refinement Relations (`IRState` → `MachState` → `Svm.Machine`) -/

/-- Memory refinement directly from `SbfIR`'s flat byte memory `IRState.mem` to
    `asymmetric-research/lean-svm`'s `Svm.Machine.mem` across all four load widths. -/
def IRMemRefinesSvm (p : Svm.Program) (irst : IRState) (m : Svm.Machine) : Prop :=
  ∀ (sz : LeanSVM.SBPF.MemSize) (va : UInt64) (l : Svm.Loc),
    m.mem.translate p.memCfg va (toSvmMemSz sz).bytes false = some l →
    loadBytes irst.mem va sz = m.mem.load l (toSvmMemSz sz).bytes

/-- Full state refinement from `SbfIR` (`IRState`) through `MachState` to `Svm.Machine`. -/
def IRRefinesSvm (p : Svm.Program) (alloc : AllocResult) (live : List VReg)
    (irst : IRState) (m : Svm.Machine) : Prop :=
  ∃ mst : MachState, IRRefinesMach alloc live irst mst ∧ MachRefinesSvm p mst m

/-- Memory refinement follows immediately from `IRRefinesMach` + `MachRefinesSvm`. -/
theorem irMemRefinesSvm_of_mach {p : Svm.Program} {irst : IRState} {mst : MachState}
    {m : Svm.Machine} (hMem : mst.mem = irst.mem) (hMach : MachRefinesSvm p mst m) :
    IRMemRefinesSvm p irst m := by
  intro sz va l hTr
  rw [← hMem]
  exact hMach.loads_eq sz va l hTr

/-! ### 2. Straight-Line Sequence Lift with Exact PC & Call-Frame Preservation -/

/-- Total 8-byte instruction-slot count of a straight-line symbolic `Insn` sequence. -/
def totalSlotCount : List LeanSVM.SBPF.Insn → Nat
  | [] => 0
  | i :: rest => i.slotCount + totalSlotCount rest

private theorem ofWord_enc_off0 (opc dst src : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) (hs : src.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst src 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨src.toNat, hs⟩,
        off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst src 0 imm hd hs

private theorem ofWord_enc_src0 (opc dst : UInt8) (off : Int16) (imm : UInt32)
    (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 off imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩,
        off := off.toUInt16, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 off imm hd (by decide)

private theorem ofWord_enc_src0_off0 (opc dst : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩,
        off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 0 imm hd (by decide)

private theorem svm_step_straight_preserves_frames (p : Svm.Program)
    (mst : MachState) (m m' : Svm.Machine) (cu : Nat) (insn : LeanSVM.SBPF.Insn)
    (hNonLbl : ∀ lbl, insn ≠ .label lbl)
    (hRef : MachRefinesSvm p mst m)
    (hSafe : SafeStraightInsn p mst m insn)
    (hStep : Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu }) :
    m'.frames = m.frames := by
  have hVer := hRef.ver_v3
  unfold Svm.step at hStep; dsimp only at hStep
  cases insn with
  | label lbl => exact absurd rfl (hNonLbl lbl)
  | alu64Reg op d s =>
    rcases hSafe with ⟨hd, hs, hW, _⟩
    have hRaw := ofWord_enc_off0 (alu64RegOpc op) d.idx s.idx 0 hd hs
    have hDec := decode_v3_alu64Reg op ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w64 (toSvmAluOp op) false (m.getReg ⟨d.idx.toNat, hd⟩) (m.getReg ⟨s.idx.toNat, hs⟩) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; rfl
  | alu64Imm op d imm =>
    rcases hSafe with ⟨hd, _, hW, _⟩
    have hRaw := ofWord_enc_src0_off0 (alu64ImmOpc op) d.idx imm.toUInt32 hd
    have hDec := decode_v3_alu64Imm op ⟨d.idx.toNat, hd⟩ imm
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w64 (toSvmAluOp op) true (m.getReg ⟨d.idx.toNat, hd⟩) (Svm.sx32 imm.toUInt32) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; rfl
  | alu32Reg op d s =>
    rcases hSafe with ⟨hd, hs, hW, _⟩
    have hRaw := ofWord_enc_off0 (alu32RegOpc op) d.idx s.idx 0 hd hs
    have hDec := decode_v3_alu32Reg op ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w32 (toSvmAluOp op) false (m.getReg ⟨d.idx.toNat, hd⟩) (m.getReg ⟨s.idx.toNat, hs⟩) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; rfl
  | alu32Imm op d imm =>
    rcases hSafe with ⟨hd, _, hW, _⟩
    have hRaw := ofWord_enc_src0_off0 (alu32ImmOpc op) d.idx imm.toUInt32 hd
    have hDec := decode_v3_alu32Imm op ⟨d.idx.toNat, hd⟩ imm
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w32 (toSvmAluOp op) true (m.getReg ⟨d.idx.toNat, hd⟩) (Svm.sx32 imm.toUInt32) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; rfl
  | neg64 d =>
    rcases hSafe with ⟨hd, hW⟩
    have hRaw := ofWord_enc_src0_off0 neg64Opc d.idx 0 hd
    have hDec := decode_v3_neg64 ⟨d.idx.toNat, hd⟩
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; rfl
  | lddw d imm =>
    rcases hSafe with ⟨hd, hW1, hW2⟩
    have hRaw1 := ofWord_enc_src0_off0 0x18 d.idx imm.toUInt32 hd
    have ⟨hDec, _⟩ := decode_v3_lddw ⟨d.idx.toNat, hd⟩ imm
    rw [hW1] at hStep; dsimp only at hStep
    rw [hVer, hRaw1, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, hW2, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; rfl
  | lddwRodata d roOff =>
    rcases hSafe with ⟨hd, hW1, hW2⟩
    let val := mst.rodataBase + roOff.toUInt64
    have hRaw1 := ofWord_enc_src0_off0 0x18 d.idx val.toUInt32 hd
    have ⟨hDec, _⟩ := decode_v3_lddw ⟨d.idx.toNat, hd⟩ val
    rw [hW1] at hStep; dsimp only at hStep
    rw [hVer, hRaw1, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, hW2, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; rfl
  | ldx sz d s off =>
    rcases hSafe with ⟨hd, hs, l, hW, hTr⟩
    have hRaw := ofWord_encodeRawWord_exact (ldxOpc sz) d.idx s.idx off 0 hd hs
    have hDec := decode_v3_ldx sz ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, hTr, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; rfl
  | stx sz d s off =>
    rcases hSafe with ⟨hd, hs, l, hW, hTr, _⟩
    have hRaw := ofWord_encodeRawWord_exact (stxOpc sz) d.idx s.idx off 0 hd hs
    have hDec := decode_v3_stx sz ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, Svm.Operand.sx, hTr, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; rfl
  | stImm sz d off imm =>
    rcases hSafe with ⟨hd, l, hW, hTr, _⟩
    have hRaw := ofWord_enc_src0 (stImmOpc sz) d.idx off imm.toUInt32 hd
    have hDec := decode_v3_stImm sz ⟨d.idx.toNat, hd⟩ off imm
    rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, Svm.Operand.sx, hTr, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; rfl
  | ja _ | jccReg _ _ _ _ | jccImm _ _ _ _ | callLocal _ | callSyscall _ | exit =>
    exact False.elim hSafe

/-- Inductive straight-line execution refinement tracking exact PC offset and call frames,
    using non-vacuous PC-indexed `SafeStraightSeqLoaded p m.pc insns`. -/
theorem execStraight_refines_svmStepN_pc_frames_v3 (p : Svm.Program) (insns : List LeanSVM.SBPF.Insn) :
    ∀ (mst : MachState) (m : Svm.Machine) (cu : Nat),
      MachRefinesSvm p mst m →
      SafeStraightSeqLoaded p m.pc insns →
      ∃ m',
        svmStepN p (nonLabelCount insns) { toMachine := m, cu := cu + nonLabelCount insns } =
          some { toMachine := m', cu := cu } ∧
        m'.pc = m.pc + totalSlotCount insns ∧
        m'.frames = m.frames ∧
        MachRefinesSvm p (execStraight insns mst) m' := by
  induction insns with
  | nil =>
    intro mst m cu hRef _
    exact ⟨m, rfl, by simp [totalSlotCount], rfl, hRef⟩
  | cons i rest ih =>
    intro mst m cu hRef hSafeAll
    rcases hSafeAll with ⟨hSafeHead, hSafeRest⟩
    by_cases hLbl : ∃ lbl, i = .label lbl
    · rcases hLbl with ⟨lbl, rfl⟩
      simp only [Insn.slotCount, Nat.add_zero] at hSafeRest
      rcases ih mst m cu hRef hSafeRest with
        ⟨m', hSt, hPc, hFr, hRef'⟩
      exact ⟨m', hSt, by simpa [totalSlotCount, Insn.slotCount] using hPc, hFr, hRef'⟩
    · have hNonLbl : ∀ lbl, i ≠ .label lbl := fun lbl h => hLbl ⟨lbl, h⟩
      have hSafeI := hSafeHead mst m rfl hRef
      have hCnt : nonLabelCount (i :: rest) = nonLabelCount rest + 1 := by
        cases i with
        | label lbl => exact absurd rfl (hNonLbl lbl)
        | _ => simp [nonLabelCount]; omega
      rcases compiled_single_insn_refines_svm_exec_v3 p mst m (cu + nonLabelCount rest) i hNonLbl hRef hSafeI with
        ⟨m1, hStep1, hPc1, hRef1⟩
      have hFr1 : m1.frames = m.frames :=
        svm_step_straight_preserves_frames p mst m m1 (cu + nonLabelCount rest) i hNonLbl hRef hSafeI hStep1
      rw [← hPc1] at hSafeRest
      rcases ih (execInsn i mst) m1 cu hRef1 hSafeRest with
        ⟨m2, hStepRest, hPc2, hFr2, hRef2⟩
      refine ⟨m2, ?_, ?_, hFr2.trans hFr1, hRef2⟩
      · rw [hCnt]
        unfold svmStepN
        have hCuEq : cu + (nonLabelCount rest + 1) = (cu + nonLabelCount rest) + 1 := by omega
        rw [hCuEq, hStep1]
        exact hStepRest
      · simp only [totalSlotCount]
        omega

/-- Helper: one `Svm.step` returning `.next s'` preserves `Svm.run`. -/
private theorem svm_step_next_preserves_run {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (s s' : Svm.VmState) (env : σ)
    (hStep : Svm.step p s = .next s') :
    Svm.run p h s env = Svm.run p h s' env := by
  have hN : svmStepN p 1 s = some s' := by simp [svmStepN, hStep]
  exact svmStepN_preserves_svm_run p h 1 s s' env hN

/-- Helper: one `Svm.step` returning `.exit s'` determines `Svm.run p h s env = .exit s' env`. -/
private theorem svm_step_exit_determines_run {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (s s' : Svm.VmState) (env : σ)
    (hStep : Svm.step p s = .exit s') :
    Svm.run p h s env = .exit s' env := by
  unfold Svm.run Svm.runFuel
  rw [hStep]

/-! ### 3. Whole-Program CFG Code Layout Contract in `Svm.Program.text` -/

/-- A fallthrough or unconditional `.ja` edge from `pc` to `targetPc` in `p.text`. -/
def JumpEdgeLoaded (p : Svm.Program) (pc targetPc : Nat) : Prop :=
  pc = targetPc ∨
  ∃ off : Int16,
    p.text[pc]? = some (encodeRawWord 0x05 0 0 off 0) ∧
    Svm.jumpTarget pc off.toUInt16 = targetPc

/-- Per-block compiled sBPF v3 code layout for `blk` at entry PC `blockPc blk.id`. -/
structure LoweredBlockLoaded (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (blk : Block) : Prop where
  /-- Body straight-line instructions emitted by `emitStmtList` are safely loaded at `blockPc blk.id`. -/
  body_safe : SafeStraightSeqLoaded p (blockPc blk.id) (emitStmtList f alloc blk.stmts.toList 0 #[]).1.toList
  /-- Terminator codegen (operand loads + control-flow transfer / exit) is loaded at
      `termPc = blockPc blk.id + totalSlotCount bodyInsns`. -/
  term_loaded :
    let bodyInsns := (emitStmtList f alloc blk.stmts.toList 0 #[]).1.toList
    let termPc := blockPc blk.id + totalSlotCount bodyInsns
    match blk.term with
    | .ret v =>
      let (vr, o1) := loadVReg alloc v Reg.r0 #[]
      let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
      SafeStraightSeqLoaded p termPc retInsns ∧
      p.text[termPc + totalSlotCount retInsns]? = some (encodeRawWord 0x95 0 0 0 0)
    | .jmp tgt _ =>
      JumpEdgeLoaded p termPc (blockPc tgt)
    | .br cond tBlk _ eBlk _ =>
      let (cr, o1) := loadVReg alloc cond Reg.r0 #[]
      let brPc := termPc + totalSlotCount o1.toList
      SafeStraightSeqLoaded p termPc o1.toList ∧
      cr.idx.toNat < 16 ∧
      (∃ off : Int16,
        p.text[brPc]? = some (encodeRawWord (jmpImmOpc .ne) cr.idx 0 off 0) ∧
        Svm.jumpTarget brPc off.toUInt16 = blockPc tBlk) ∧
      JumpEdgeLoaded p (brPc + 1) (blockPc eBlk)
    | .brCmpImm op l imm tBlk _ eBlk _ =>
      let (lr, o1) := loadVReg alloc l Reg.r0 #[]
      let brPc := termPc + totalSlotCount o1.toList
      SafeStraightSeqLoaded p termPc o1.toList ∧
      lr.idx.toNat < 16 ∧
      (∃ off : Int16,
        p.text[brPc]? = some (encodeRawWord (jmpImmOpc op.toJmpCond) lr.idx 0 off imm.toUInt32) ∧
        Svm.jumpTarget brPc off.toUInt16 = blockPc tBlk) ∧
      JumpEdgeLoaded p (brPc + 1) (blockPc eBlk)
    | .brCmp op l r tBlk _ eBlk _ =>
      let (lr, o1) := loadVReg alloc l Reg.r0 #[]
      let (rr, o2) := loadVReg alloc r Reg.r5 o1
      let brPc := termPc + totalSlotCount o2.toList
      SafeStraightSeqLoaded p termPc o2.toList ∧
      lr.idx.toNat < 16 ∧ rr.idx.toNat < 16 ∧
      (∃ off : Int16,
        p.text[brPc]? = some (encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) ∧
        Svm.jumpTarget brPc off.toUInt16 = blockPc tBlk) ∧
      JumpEdgeLoaded p (brPc + 1) (blockPc eBlk)
    | .unreach => True

/-- Whole-function CFG layout: every block in `alloc.orderedBlocks` is loaded in `p.text`. -/
def LoweredCfgLoaded (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) : Prop :=
  ∀ blk ∈ alloc.orderedBlocks.toList, LoweredBlockLoaded p f alloc blockPc blk

/-- Exact upper bound on CUs consumed by one execution of block `blk`. -/
def blockMaxCu (f : Func) (alloc : AllocResult) (blk : Block) : Nat :=
  let bodyCu := nonLabelCount (emitStmtList f alloc blk.stmts.toList 0 #[]).1.toList
  match blk.term with
  | .ret v =>
    let (vr, o1) := loadVReg alloc v Reg.r0 #[]
    let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
    bodyCu + nonLabelCount retInsns + 1
  | .jmp _ _ => bodyCu + 1
  | .br cond _ _ _ _ =>
    let (_, o1) := loadVReg alloc cond Reg.r0 #[]
    bodyCu + nonLabelCount o1.toList + 2
  | .brCmpImm _ l _ _ _ _ _ =>
    let (_, o1) := loadVReg alloc l Reg.r0 #[]
    bodyCu + nonLabelCount o1.toList + 2
  | .brCmp _ l r _ _ _ _ =>
    let (_, o1) := loadVReg alloc l Reg.r0 #[]
    let (_, o2) := loadVReg alloc r Reg.r5 o1
    bodyCu + nonLabelCount o2.toList + 2
  | .unreach => bodyCu

/-- Uniform upper bound on CUs per CFG block across an entire `IR.Func`. -/
def funcMaxBlockCu (f : Func) (alloc : AllocResult) : Nat :=
  alloc.orderedBlocks.toList.foldl (fun acc blk => max acc (blockMaxCu f alloc blk)) 0

private theorem blockMaxCu_le_funcMaxBlockCu (f : Func) (alloc : AllocResult) (blk : Block)
    (hMem : blk ∈ alloc.orderedBlocks.toList) :
    blockMaxCu f alloc blk ≤ funcMaxBlockCu f alloc := by
  have hFold : ∀ (xs : List Block) (init : Nat),
      init ≤ xs.foldl (fun acc b => max acc (blockMaxCu f alloc b)) init ∧
      (∀ b ∈ xs, blockMaxCu f alloc b ≤ xs.foldl (fun acc b => max acc (blockMaxCu f alloc b)) init) := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons x rest ih =>
      intro init
      have ⟨h1, h2⟩ := ih (max init (blockMaxCu f alloc x))
      refine ⟨Nat.le_trans (Nat.le_max_left ..) h1, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact Nat.le_trans (Nat.le_max_right ..) h1
      · exact h2 b hb'
  exact (hFold alloc.orderedBlocks.toList 0).2 blk hMem

/-! ### 4. Single-Block & Multi-Step Refinement Into `asymmetric-research/lean-svm` `Svm.run` -/

/-- **Theorem 1 (`execMachBlock_refines_svm_v3`)**:
    Executing ANY loaded basic block `blk` in `LeanSVM.Compiler.LowerProofs.execMachBlock`
    refines **`asymmetric-research/lean-svm`'s `Svm.run`** (`SbpfVersion.v3`):
    - On `.next tgt mst'`: `Svm.run` reaches `(pc = blockPc tgt, m')` with `MachRefinesSvm p mst' m'`
      and preserved call frames (`m'.frames = m.frames`), consuming at most `blockMaxCu f alloc blk` CU!
    - On `.halted retVal mst'`: at top-level (`m.frames = []`), `Svm.run` exits cleanly with
      `Svm.run p h { toMachine := m, cu := cu } env = .exit s' env`, `s'.getReg 0 = retVal`,
      and `MachRefinesSvm p mst' s'.toMachine`! -/
theorem execMachBlock_refines_svm_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (f : Func) (alloc : AllocResult) (blockPc : BlockId → Nat) (blk : Block)
    (hLoaded : LoweredBlockLoaded p f alloc blockPc blk)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (hPc : m.pc = blockPc blk.id)
    (hTop : m.frames = [])
    (hCu : blockMaxCu f alloc blk ≤ cu)
    (hRef : MachRefinesSvm p mst m) :
    match execMachBlock f alloc blk mst with
    | .next tgt mst' =>
      ∃ (m' : Svm.Machine) (cu' : Nat),
        cu - blockMaxCu f alloc blk ≤ cu' ∧
        Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env ∧
        m'.pc = blockPc tgt ∧ m'.frames = [] ∧ MachRefinesSvm p mst' m'
    | .halted retVal mst' =>
      ∃ s' : Svm.VmState,
        Svm.run p h { toMachine := m, cu := cu } env = .exit s' env ∧
        s'.getReg ⟨0, by decide⟩ = retVal ∧
        MachRefinesSvm p mst' s'.toMachine
    | .stuck => True := by
  let bodyInsns := (emitStmtList f alloc blk.stmts.toList 0 #[]).1.toList
  let bodyCu := nonLabelCount bodyInsns
  let mst1 := execStraight bodyInsns mst
  have hBodyCuLe : bodyCu ≤ blockMaxCu f alloc blk := by
    unfold blockMaxCu
    dsimp only [bodyCu, bodyInsns]
    cases blk.term <;> dsimp only <;> omega
  have hCuRem : cu = (cu - bodyCu) + bodyCu := by omega
  rcases execStraight_refines_svmStepN_pc_frames_v3 p bodyInsns mst m (cu - bodyCu) hRef
      (by rw [hPc]; exact hLoaded.body_safe) with
    ⟨m1, hBodySteps, hPc1, hFr1, hRef1⟩
  have hRunBody : Svm.run p h { toMachine := m, cu := cu } env =
      Svm.run p h { toMachine := m1, cu := cu - bodyCu } env := by
    have hStepEq := svmStepN_preserves_svm_run p h (nonLabelCount bodyInsns) _ _ env hBodySteps
    rwa [← hCuRem] at hStepEq
  have hPc1Eq : m1.pc = blockPc blk.id + totalSlotCount bodyInsns := by rw [hPc1, hPc]
  have hFr1Empty : m1.frames = [] := hFr1.trans hTop
  have hTermLoaded := hLoaded.term_loaded
  unfold execMachBlock execMachTerm
  dsimp only
  cases hT : blk.term with
  | unreach => trivial
  | ret v =>
    dsimp only
    rw [hT] at hTermLoaded
    dsimp only at hTermLoaded
    rcases hload : loadVReg alloc v Reg.r0 #[] with ⟨vr, o1⟩
    rw [hload] at hTermLoaded
    dsimp only at hTermLoaded ⊢
    let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
    have hMaxEq : blockMaxCu f alloc blk = bodyCu + nonLabelCount retInsns + 1 := by
      unfold blockMaxCu; rw [hT]; dsimp only; rw [hload]
    have hRem1 : cu - bodyCu = (cu - bodyCu - nonLabelCount retInsns - 1 + 1) + nonLabelCount retInsns := by omega
    rcases execStraight_refines_svmStepN_pc_frames_v3 p retInsns mst1 m1
        (cu - bodyCu - nonLabelCount retInsns - 1 + 1) hRef1 (by rw [hPc1Eq]; exact hTermLoaded.1) with
      ⟨m2, hRetSteps, hPc2, hFr2, hRef2⟩
    have hRunRet : Svm.run p h { toMachine := m1, cu := cu - bodyCu } env =
        Svm.run p h { toMachine := m2, cu := cu - bodyCu - nonLabelCount retInsns - 1 + 1 } env := by
      have hStepEq := svmStepN_preserves_svm_run p h (nonLabelCount retInsns) _ _ env hRetSteps
      rwa [← hRem1] at hStepEq
    have hWExit : p.text[m2.pc]? = some (encodeRawWord 0x95 0 0 0 0) := by
      rw [hPc2, hPc1Eq]; exact hTermLoaded.2
    have ⟨hExitStep, hR0Eq⟩ := compiled_exit_topLevel_refines_svm_step_v3 p
      (execStraight retInsns mst1) m2 (cu - bodyCu - nonLabelCount retInsns - 1) hRef2
      (hFr2.trans hFr1Empty) hWExit
    have hRunExit : Svm.run p h { toMachine := m, cu := cu } env =
        .exit { toMachine := m2, cu := cu - bodyCu - nonLabelCount retInsns - 1 } env :=
      hRunBody.trans (hRunRet.trans (svm_step_exit_determines_run p h _ _ env hExitStep))
    exact ⟨{ toMachine := m2, cu := cu - bodyCu - nonLabelCount retInsns - 1 }, hRunExit, hR0Eq, hRef2⟩
  | jmp tgt _ =>
    dsimp only
    rw [hT] at hTermLoaded; dsimp only at hTermLoaded
    have hMaxEq : blockMaxCu f alloc blk = bodyCu + 1 := by unfold blockMaxCu; rw [hT]
    have hCuGe1 : cu - bodyCu = (cu - bodyCu - 1) + 1 := by omega
    rcases hTermLoaded with hFall | ⟨off, hW, hTgt⟩
    · exact ⟨m1, cu - bodyCu, by omega, hRunBody, hPc1Eq.trans hFall, hFr1Empty, hRef1⟩
    · have hW' : p.text[m1.pc]? = some (encodeRawWord 0x05 0 0 off 0) := by rw [hPc1Eq]; exact hW
      have ⟨hStepJ, hRefJ⟩ := compiled_ja_refines_svm_step_v3 p mst1 m1 (cu - bodyCu - 1) off hRef1 hW'
      refine ⟨m1.setPc (Svm.jumpTarget m1.pc off.toUInt16), cu - bodyCu - 1, by omega, ?_, ?_, hFr1Empty, hRefJ⟩
      · rw [hRunBody, hCuGe1]
        exact svm_step_next_preserves_run p h _ _ env hStepJ
      · rw [hPc1Eq]; exact hTgt
  | br cond tBlk _ eBlk _ =>
    dsimp only
    rw [hT] at hTermLoaded; dsimp only at hTermLoaded
    rcases hload : loadVReg alloc cond Reg.r0 #[] with ⟨cr, o1⟩
    rw [hload] at hTermLoaded
    dsimp only at hTermLoaded ⊢
    rcases hTermLoaded with ⟨hSafeO1, hCrLt, ⟨offT, hWT, hTgtT⟩, hEdgeE⟩
    have hMaxEq : blockMaxCu f alloc blk = bodyCu + nonLabelCount o1.toList + 2 := by
      unfold blockMaxCu; rw [hT]; dsimp only; rw [hload]
    let cuAfterO1 := cu - bodyCu - nonLabelCount o1.toList
    have hRem1 : cu - bodyCu = cuAfterO1 + nonLabelCount o1.toList := by omega
    rcases execStraight_refines_svmStepN_pc_frames_v3 p o1.toList mst1 m1 cuAfterO1 hRef1
        (by rw [hPc1Eq]; exact hSafeO1) with
      ⟨m2, hO1Steps, hPc2, hFr2, hRef2⟩
    have hRunO1 : Svm.run p h { toMachine := m1, cu := cu - bodyCu } env =
        Svm.run p h { toMachine := m2, cu := cuAfterO1 } env := by
      have hStepEq := svmStepN_preserves_svm_run p h (nonLabelCount o1.toList) _ _ env hO1Steps
      rwa [← hRem1] at hStepEq
    have hPc2Eq : m2.pc = blockPc blk.id + totalSlotCount bodyInsns + totalSlotCount o1.toList := by
      rw [hPc2, hPc1Eq]
    have hFr2Empty : m2.frames = [] := hFr2.trans hFr1Empty
    have hWT' : p.text[m2.pc]? = some (encodeRawWord (jmpImmOpc .ne) cr.idx 0 offT (0 : Int32).toUInt32) := by
      rw [hPc2Eq]; exact hWT
    have hCuGe2 : cuAfterO1 = (cuAfterO1 - 1) + 1 := by omega
    have ⟨hBrStep, hBrRef⟩ := compiled_jccImm_refines_svm_step_v3 p (execStraight o1.toList mst1) m2
      (cuAfterO1 - 1) .ne cr 0 offT hCrLt hRef2 hWT'
    have hSx0 : signExt32 0 = 0 := rfl
    rw [hSx0] at hBrStep hBrRef
    by_cases hTake : evalJmpCond .ne ((execStraight o1.toList mst1).regs cr) 0 = true
    · simp only [hTake, ↓reduceIte] at hBrStep hBrRef
      dsimp only [mst1, bodyInsns] at hTake
      simp only [hTake, ↓reduceIte]
      refine ⟨m2.setPc (Svm.jumpTarget m2.pc offT.toUInt16), cuAfterO1 - 1, by omega, ?_, ?_, hFr2Empty, hBrRef⟩
      · rw [hRunBody, hRunO1, hCuGe2]
        exact svm_step_next_preserves_run p h _ _ env hBrStep
      · rw [hPc2Eq]; exact hTgtT
    · have hF : evalJmpCond .ne ((execStraight o1.toList mst1).regs cr) 0 = false := Bool.eq_false_iff.mpr hTake
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hBrStep hBrRef
      dsimp only [mst1, bodyInsns] at hF
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      have hRunBr : Svm.run p h { toMachine := m, cu := cu } env =
          Svm.run p h { toMachine := m2.advance, cu := cuAfterO1 - 1 } env := by
        rw [hRunBody, hRunO1, hCuGe2]
        exact svm_step_next_preserves_run p h _ _ env hBrStep
      have hPcAdv : m2.advance.pc = blockPc blk.id + totalSlotCount bodyInsns + totalSlotCount o1.toList + 1 := by
        simp [Svm.Machine.advance, Svm.Machine.setPc, hPc2Eq]
      rcases hEdgeE with hFall | ⟨offE, hWE, hTgtE⟩
      · exact ⟨m2.advance, cuAfterO1 - 1, by omega, hRunBr, hPcAdv.trans hFall, hFr2Empty, hBrRef⟩
      · have hWE' : p.text[m2.advance.pc]? = some (encodeRawWord 0x05 0 0 offE 0) := by rw [hPcAdv]; exact hWE
        have hCuGe1 : cuAfterO1 - 1 = (cuAfterO1 - 2) + 1 := by omega
        have ⟨hStepE, hRefE⟩ := compiled_ja_refines_svm_step_v3 p (execStraight o1.toList mst1)
          m2.advance (cuAfterO1 - 2) offE hBrRef hWE'
        refine ⟨m2.advance.setPc (Svm.jumpTarget m2.advance.pc offE.toUInt16), cuAfterO1 - 2, by omega,
          ?_, ?_, hFr2Empty, hRefE⟩
        · rw [hRunBr, hCuGe1]
          exact svm_step_next_preserves_run p h _ _ env hStepE
        · rw [hPcAdv]; exact hTgtE
  | brCmpImm op l imm tBlk _ eBlk _ =>
    dsimp only
    rw [hT] at hTermLoaded; dsimp only at hTermLoaded
    rcases hload : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
    rw [hload] at hTermLoaded
    dsimp only at hTermLoaded ⊢
    rcases hTermLoaded with ⟨hSafeO1, hLrLt, ⟨offT, hWT, hTgtT⟩, hEdgeE⟩
    have hMaxEq : blockMaxCu f alloc blk = bodyCu + nonLabelCount o1.toList + 2 := by
      unfold blockMaxCu; rw [hT]; dsimp only; rw [hload]
    let cuAfterO1 := cu - bodyCu - nonLabelCount o1.toList
    have hRem1 : cu - bodyCu = cuAfterO1 + nonLabelCount o1.toList := by omega
    rcases execStraight_refines_svmStepN_pc_frames_v3 p o1.toList mst1 m1 cuAfterO1 hRef1
        (by rw [hPc1Eq]; exact hSafeO1) with
      ⟨m2, hO1Steps, hPc2, hFr2, hRef2⟩
    have hRunO1 : Svm.run p h { toMachine := m1, cu := cu - bodyCu } env =
        Svm.run p h { toMachine := m2, cu := cuAfterO1 } env := by
      have hStepEq := svmStepN_preserves_svm_run p h (nonLabelCount o1.toList) _ _ env hO1Steps
      rwa [← hRem1] at hStepEq
    have hPc2Eq : m2.pc = blockPc blk.id + totalSlotCount bodyInsns + totalSlotCount o1.toList := by
      rw [hPc2, hPc1Eq]
    have hFr2Empty : m2.frames = [] := hFr2.trans hFr1Empty
    have hWT' : p.text[m2.pc]? = some (encodeRawWord (jmpImmOpc op.toJmpCond) lr.idx 0 offT imm.toUInt32) := by
      rw [hPc2Eq]; exact hWT
    have hCuGe2 : cuAfterO1 = (cuAfterO1 - 1) + 1 := by omega
    have ⟨hBrStep, hBrRef⟩ := compiled_jccImm_refines_svm_step_v3 p (execStraight o1.toList mst1) m2
      (cuAfterO1 - 1) op.toJmpCond lr imm offT hLrLt hRef2 hWT'
    by_cases hTake : evalJmpCond op.toJmpCond ((execStraight o1.toList mst1).regs lr) (signExt32 imm) = true
    · simp only [hTake, ↓reduceIte] at hBrStep hBrRef
      dsimp only [mst1, bodyInsns] at hTake
      simp only [hTake, ↓reduceIte]
      refine ⟨m2.setPc (Svm.jumpTarget m2.pc offT.toUInt16), cuAfterO1 - 1, by omega, ?_, ?_, hFr2Empty, hBrRef⟩
      · rw [hRunBody, hRunO1, hCuGe2]
        exact svm_step_next_preserves_run p h _ _ env hBrStep
      · rw [hPc2Eq]; exact hTgtT
    · have hF : evalJmpCond op.toJmpCond ((execStraight o1.toList mst1).regs lr) (signExt32 imm) = false :=
        Bool.eq_false_iff.mpr hTake
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hBrStep hBrRef
      dsimp only [mst1, bodyInsns] at hF
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      have hRunBr : Svm.run p h { toMachine := m, cu := cu } env =
          Svm.run p h { toMachine := m2.advance, cu := cuAfterO1 - 1 } env := by
        rw [hRunBody, hRunO1, hCuGe2]
        exact svm_step_next_preserves_run p h _ _ env hBrStep
      have hPcAdv : m2.advance.pc = blockPc blk.id + totalSlotCount bodyInsns + totalSlotCount o1.toList + 1 := by
        simp [Svm.Machine.advance, Svm.Machine.setPc, hPc2Eq]
      rcases hEdgeE with hFall | ⟨offE, hWE, hTgtE⟩
      · exact ⟨m2.advance, cuAfterO1 - 1, by omega, hRunBr, hPcAdv.trans hFall, hFr2Empty, hBrRef⟩
      · have hWE' : p.text[m2.advance.pc]? = some (encodeRawWord 0x05 0 0 offE 0) := by rw [hPcAdv]; exact hWE
        have hCuGe1 : cuAfterO1 - 1 = (cuAfterO1 - 2) + 1 := by omega
        have ⟨hStepE, hRefE⟩ := compiled_ja_refines_svm_step_v3 p (execStraight o1.toList mst1)
          m2.advance (cuAfterO1 - 2) offE hBrRef hWE'
        refine ⟨m2.advance.setPc (Svm.jumpTarget m2.advance.pc offE.toUInt16), cuAfterO1 - 2, by omega,
          ?_, ?_, hFr2Empty, hRefE⟩
        · rw [hRunBr, hCuGe1]
          exact svm_step_next_preserves_run p h _ _ env hStepE
        · rw [hPcAdv]; exact hTgtE
  | brCmp op l r tBlk _ eBlk _ =>
    dsimp only
    rw [hT] at hTermLoaded; dsimp only at hTermLoaded
    rcases hloadL : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
    rw [hloadL] at hTermLoaded
    dsimp only at hTermLoaded ⊢
    rcases hloadR : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
    rw [hloadR] at hTermLoaded
    dsimp only at hTermLoaded ⊢
    rcases hTermLoaded with ⟨hSafeO2, hLrLt, hRrLt, ⟨offT, hWT, hTgtT⟩, hEdgeE⟩
    have hMaxEq : blockMaxCu f alloc blk = bodyCu + nonLabelCount o2.toList + 2 := by
      unfold blockMaxCu; rw [hT]; dsimp only; rw [hloadL]; dsimp only; rw [hloadR]
    let cuAfterO2 := cu - bodyCu - nonLabelCount o2.toList
    have hRem1 : cu - bodyCu = cuAfterO2 + nonLabelCount o2.toList := by omega
    rcases execStraight_refines_svmStepN_pc_frames_v3 p o2.toList mst1 m1 cuAfterO2 hRef1
        (by rw [hPc1Eq]; exact hSafeO2) with
      ⟨m2, hO2Steps, hPc2, hFr2, hRef2⟩
    have hRunO2 : Svm.run p h { toMachine := m1, cu := cu - bodyCu } env =
        Svm.run p h { toMachine := m2, cu := cuAfterO2 } env := by
      have hStepEq := svmStepN_preserves_svm_run p h (nonLabelCount o2.toList) _ _ env hO2Steps
      rwa [← hRem1] at hStepEq
    have hPc2Eq : m2.pc = blockPc blk.id + totalSlotCount bodyInsns + totalSlotCount o2.toList := by
      rw [hPc2, hPc1Eq]
    have hFr2Empty : m2.frames = [] := hFr2.trans hFr1Empty
    have hWT' : p.text[m2.pc]? = some (encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx offT 0) := by
      rw [hPc2Eq]; exact hWT
    have hCuGe2 : cuAfterO2 = (cuAfterO2 - 1) + 1 := by omega
    have ⟨hBrStep, hBrRef⟩ := compiled_jccReg_refines_svm_step_v3 p (execStraight o2.toList mst1) m2
      (cuAfterO2 - 1) op.toJmpCond lr rr offT hLrLt hRrLt hRef2 hWT'
    by_cases hTake : evalJmpCond op.toJmpCond ((execStraight o2.toList mst1).regs lr) ((execStraight o2.toList mst1).regs rr) = true
    · simp only [hTake, ↓reduceIte] at hBrStep hBrRef
      dsimp only [mst1, bodyInsns] at hTake
      simp only [hTake, ↓reduceIte]
      refine ⟨m2.setPc (Svm.jumpTarget m2.pc offT.toUInt16), cuAfterO2 - 1, by omega, ?_, ?_, hFr2Empty, hBrRef⟩
      · rw [hRunBody, hRunO2, hCuGe2]
        exact svm_step_next_preserves_run p h _ _ env hBrStep
      · rw [hPc2Eq]; exact hTgtT
    · have hF : evalJmpCond op.toJmpCond ((execStraight o2.toList mst1).regs lr) ((execStraight o2.toList mst1).regs rr) = false :=
        Bool.eq_false_iff.mpr hTake
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hBrStep hBrRef
      dsimp only [mst1, bodyInsns] at hF
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      have hRunBr : Svm.run p h { toMachine := m, cu := cu } env =
          Svm.run p h { toMachine := m2.advance, cu := cuAfterO2 - 1 } env := by
        rw [hRunBody, hRunO2, hCuGe2]
        exact svm_step_next_preserves_run p h _ _ env hBrStep
      have hPcAdv : m2.advance.pc = blockPc blk.id + totalSlotCount bodyInsns + totalSlotCount o2.toList + 1 := by
        simp [Svm.Machine.advance, Svm.Machine.setPc, hPc2Eq]
      rcases hEdgeE with hFall | ⟨offE, hWE, hTgtE⟩
      · exact ⟨m2.advance, cuAfterO2 - 1, by omega, hRunBr, hPcAdv.trans hFall, hFr2Empty, hBrRef⟩
      · have hWE' : p.text[m2.advance.pc]? = some (encodeRawWord 0x05 0 0 offE 0) := by rw [hPcAdv]; exact hWE
        have hCuGe1 : cuAfterO2 - 1 = (cuAfterO2 - 2) + 1 := by omega
        have ⟨hStepE, hRefE⟩ := compiled_ja_refines_svm_step_v3 p (execStraight o2.toList mst1)
          m2.advance (cuAfterO2 - 2) offE hBrRef hWE'
        refine ⟨m2.advance.setPc (Svm.jumpTarget m2.advance.pc offE.toUInt16), cuAfterO2 - 2, by omega,
          ?_, ?_, hFr2Empty, hRefE⟩
        · rw [hRunBr, hCuGe1]
          exact svm_step_next_preserves_run p h _ _ env hStepE
        · rw [hPcAdv]; exact hTgtE

/-- **Theorem 2 (`lowered_ir_block_step_refines_svm_v3`)**:
    Composes `LeanSVM.Compiler.LowerProofs.validateBlockCodegen_sound` with
    `execMachBlock_refines_svm_v3`: a single `evalIRStep` of any validated basic block `blk`
    refines **`asymmetric-research/lean-svm`'s `Svm.run`**! -/
theorem lowered_ir_block_step_refines_svm_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
    (blockPc : BlockId → Nat) (blk : Block)
    (hEqBlks : f.blocks.toList = alloc.orderedBlocks.toList)
    (hVal : validateBlockCodegen f alloc inCert outCert blk = true)
    (hLoaded : LoweredBlockLoaded p f alloc blockPc blk)
    (irst : IRState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (hPc : m.pc = blockPc blk.id)
    (hTop : m.frames = [])
    (hCu : blockMaxCu f alloc blk ≤ cu)
    (hRef : IRRefinesSvm p alloc (lookupLive inCert blk.id ++ blk.params.toList) irst m) :
    match evalIRStep f blk.id irst with
    | .next tgt irst' =>
      ∃ tb m' cu',
        findBlock? alloc.orderedBlocks.toList tgt = some tb ∧
        cu - blockMaxCu f alloc blk ≤ cu' ∧
        Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env ∧
        m'.pc = blockPc tgt ∧ m'.frames = [] ∧
        IRRefinesSvm p alloc (lookupLive inCert tgt ++ tb.params.toList) irst' m'
    | .halted retVal irst' =>
      ∃ s' : Svm.VmState,
        Svm.run p h { toMachine := m, cu := cu } env = .exit s' env ∧
        s'.getReg ⟨0, by decide⟩ = retVal ∧
        IRMemRefinesSvm p irst' s'.toMachine
    | .stuck => True := by
  rcases hRef with ⟨mst, hIrMach, hMachSvm⟩
  have hStepIR := validateBlockCodegen_sound f alloc inCert outCert blk hEqBlks hVal irst mst hIrMach
  have hStepMach := execMachBlock_refines_svm_v3 p h f alloc blockPc blk hLoaded mst m cu env hPc hTop hCu hMachSvm
  cases hEval : evalIRStep f blk.id irst with
  | stuck => trivial
  | next tgt irst' =>
    rw [hEval] at hStepIR; dsimp only at hStepIR
    rcases hStepIR with ⟨tb, mst', hFindTb, hExecNext, hRefNext⟩
    rw [hExecNext] at hStepMach; dsimp only at hStepMach
    rcases hStepMach with ⟨m', cu', hCu', hRunEq, hPc', hFr', hMach'⟩
    exact ⟨tb, m', cu', hFindTb, hCu', hRunEq, hPc', hFr', ⟨mst', hRefNext, hMach'⟩⟩
  | halted retVal irst' =>
    rw [hEval] at hStepIR; dsimp only at hStepIR
    rcases hStepIR with ⟨mst', hExecHalt, _, hMemEq⟩
    rw [hExecHalt] at hStepMach; dsimp only at hStepMach
    rcases hStepMach with ⟨s', hRunExit, hR0, hMach'⟩
    exact ⟨s', hRunExit, hR0, irMemRefinesSvm_of_mach hMemEq hMach'⟩

/-- **HEADLINE THEOREM (`lowered_ir_func_refines_asymmetric_svm_run`)**:
    Whole-program CFG refinement from **`LeanSVM.Compiler.LowerProofs`** (`validateCfgRefinement`,
    `evalIRSteps`) directly into **`asymmetric-research/lean-svm`'s `Svm.run`**!

    For ANY `IR.Func` passing `validateCfgRefinement f alloc inCert outCert = true` and loaded
    in `p.text` (`LoweredCfgLoaded p f alloc blockPc`):
    If `evalIRSteps f n bid0 irst0 = .halted retVal irstN`, then starting from ANY top-level
    `Svm.Machine` state `m0` refining `(irst0, bid0)` with CU budget `cu ≥ n * funcMaxBlockCu f alloc`,
    `Svm.run p h { toMachine := m0, cu := cu } env` **provably exits** with:
    1. `Svm.run p h { toMachine := m0, cu := cu } env = .exit s' env`
    2. Exact return register `s'.getReg ⟨0, by decide⟩ = retVal`
    3. Exact memory refinement `IRMemRefinesSvm p irstN s'.toMachine` across all mapped bytes! -/
theorem lowered_ir_func_refines_asymmetric_svm_run {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
    (blockPc : BlockId → Nat)
    (hVal : validateCfgRefinement f alloc inCert outCert = true)
    (hLoaded : LoweredCfgLoaded p f alloc blockPc) :
    ∀ (n : Nat) (bid0 : BlockId) (blk0 : Block) (irst0 irstN : IRState) (retVal : UInt64)
      (m0 : Svm.Machine) (cu : Nat) (env : σ),
      findBlock? alloc.orderedBlocks.toList bid0 = some blk0 →
      m0.pc = blockPc bid0 →
      m0.frames = [] →
      n * funcMaxBlockCu f alloc ≤ cu →
      IRRefinesSvm p alloc (lookupLive inCert bid0 ++ blk0.params.toList) irst0 m0 →
      evalIRSteps f n bid0 irst0 = .halted retVal irstN →
      ∃ s' : Svm.VmState,
        Svm.run p h { toMachine := m0, cu := cu } env = .exit s' env ∧
        s'.getReg ⟨0, by decide⟩ = retVal ∧
        IRMemRefinesSvm p irstN s'.toMachine := by
  have hValCopy := hVal
  unfold validateCfgRefinement at hValCopy
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hValCopy
  rcases hValCopy with ⟨⟨⟨_, _⟩, hEqBlks⟩, hAllBlks⟩
  intro n
  induction n with
  | zero =>
    intro bid0 blk0 irst0 irstN retVal m0 cu env _ _ _ _ _ hEval
    simp [evalIRSteps] at hEval
  | succ k ih =>
    intro bid0 blk0 irst0 irstN retVal m0 cu env hFind0 hPc0 hTop0 hCu0 hRef0 hEval
    have hBlkMem : blk0 ∈ alloc.orderedBlocks.toList := List.mem_of_find?_eq_some hFind0
    have hValBlk : validateBlockCodegen f alloc inCert outCert blk0 = true := hAllBlks blk0 hBlkMem
    have hBlkId : blk0.id = bid0 := by
      unfold findBlock? at hFind0
      have hSome := @List.find?_some _ (fun b : Block => b.id == bid0) _ _ hFind0
      exact beq_iff_eq.mp hSome
    have hLoadedBlk : LoweredBlockLoaded p f alloc blockPc blk0 := hLoaded blk0 hBlkMem
    have hMaxLe : blockMaxCu f alloc blk0 ≤ funcMaxBlockCu f alloc :=
      blockMaxCu_le_funcMaxBlockCu f alloc blk0 hBlkMem
    have hCuBlk : blockMaxCu f alloc blk0 ≤ cu := by
      have : funcMaxBlockCu f alloc ≤ (k + 1) * funcMaxBlockCu f alloc := by
        rw [Nat.succ_mul]; omega
      omega
    have hPc0' : m0.pc = blockPc blk0.id := by rw [hBlkId]; exact hPc0
    have hRef0' : IRRefinesSvm p alloc (lookupLive inCert blk0.id ++ blk0.params.toList) irst0 m0 := by
      rw [hBlkId]; exact hRef0
    have hStep := lowered_ir_block_step_refines_svm_v3 p h f alloc inCert outCert blockPc blk0
      hEqBlks hValBlk hLoadedBlk irst0 m0 cu env hPc0' hTop0 hCuBlk hRef0'
    rw [hBlkId] at hStep
    unfold evalIRSteps at hEval
    cases hSt1 : evalIRStep f bid0 irst0 with
    | stuck => rw [hSt1] at hEval; cases hEval
    | halted rv irst1 =>
      rw [hSt1] at hEval hStep
      injection hEval with hRv hStEq; subst hRv; subst hStEq
      exact hStep
    | next bid1 irst1 =>
      rw [hSt1] at hEval hStep
      dsimp only at hStep
      rcases hStep with ⟨blk1, m1, cu1, hFind1, hCu1Low, hRunEq1, hPc1, hFr1, hRef1⟩
      have hCu1Ge : k * funcMaxBlockCu f alloc ≤ cu1 := by
        have hMul : (k + 1) * funcMaxBlockCu f alloc = k * funcMaxBlockCu f alloc + funcMaxBlockCu f alloc :=
          Nat.succ_mul k (funcMaxBlockCu f alloc)
        omega
      rcases ih bid1 blk1 irst1 irstN retVal m1 cu1 env hFind1 hPc1 hFr1 hCu1Ge hRef1 hEval with
        ⟨s', hRunRest, hR0, hMemFinal⟩
      exact ⟨s', hRunEq1.trans hRunRest, hR0, hMemFinal⟩

/-! ### 5. End-to-End Construction of `CompiledProgramRefines` & Bounty Invariant Transfer -/

/-- **Theorem 4 (`lowered_ir_builds_compiled_program_refines`)**:
    Directly builds `EquivAsymmetricSvm.CompiledProgramRefines p h Abs specStep` from ANY
    `validateCfgRefinement`-validated `IR.Func` (`f`, `alloc`, `inCert`, `outCert`) loaded
    in `p.text` (`LoweredCfgLoaded`) whose `SbfIR` execution implements `specStep : SvmState → SvmState × UInt64`! -/
theorem lowered_ir_builds_compiled_program_refines {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (Abs : Svm.VmState → σ → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
    (blockPc : BlockId → Nat) (entryBid : BlockId) (entryBlk : Block)
    (hVer : p.version = .v3)
    (hVerified : Svm.verify p = .ok ())
    (hVal : validateCfgRefinement f alloc inCert outCert = true)
    (hLoaded : LoweredCfgLoaded p f alloc blockPc)
    (hEntry : findBlock? alloc.orderedBlocks.toList entryBid = some entryBlk)
    (hIrImplementsSpec : ∀ (s : Svm.VmState) (env : σ) (st : SvmState),
      Abs s env st →
      ∃ (n : Nat) (irst0 irstN : IRState),
        s.pc = blockPc entryBid ∧
        s.frames = [] ∧
        n * funcMaxBlockCu f alloc ≤ s.cu ∧
        IRRefinesSvm p alloc (lookupLive inCert entryBid ++ entryBlk.params.toList) irst0 s.toMachine ∧
        evalIRSteps f n entryBid irst0 = .halted (specStep st).2 irstN ∧
        (∀ s' : Svm.VmState,
          s'.getReg ⟨0, by decide⟩ = (specStep st).2 →
          IRMemRefinesSvm p irstN s'.toMachine →
          Abs s' env (specStep st).1)) :
    CompiledProgramRefines p h Abs specStep where
  ver_v3 := hVer
  verified := hVerified
  run_refines := by
    intro s env st hAbs s' env' hRun
    rcases hIrImplementsSpec s env st hAbs with
      ⟨n, irst0, irstN, hPc, hTop, hCu, hRef0, hEval, hPostAbs⟩
    rcases lowered_ir_func_refines_asymmetric_svm_run p h f alloc inCert outCert blockPc
        hVal hLoaded n entryBid entryBlk irst0 irstN (specStep st).2 s.toMachine s.cu env
        hEntry hPc hTop hCu hRef0 hEval with
      ⟨sDet, hRunDet, hR0Det, hMemDet⟩
    have hEqRes : Svm.Outcome.exit s' env' = Svm.Outcome.exit sDet env := by
      have hsMk : ({ toMachine := s.toMachine, cu := s.cu } : Svm.VmState) = s := by cases s; rfl
      rw [hsMk] at hRunDet
      exact hRun.symm.trans hRunDet
    injection hEqRes with hSEq hEnvEq
    subst hSEq; subst hEnvEq
    exact ⟨hR0Det, hPostAbs s' hR0Det hMemDet⟩

/-- **HEADLINE THEOREM (`lowered_ir_preserves_bounty_inv`)**:
    End-to-end invariant transfer from `LeanSVM.Compiler.LowerProofs` (`validateCfgRefinement`,
    `evalIRSteps`) directly onto **`asymmetric-research/lean-svm`'s `Svm.run` AND
    `Svm.Conformance.observe`**:
    For ANY `LeanSVM` `SvmState` bounty / conservation / safety invariant `Inv : SvmState → Prop`
    preserved by `specStep` on success (`(specStep st).2 = 0`), EVERY halting `Svm.run` execution
    of the compiled, `validateCfgRefinement`-certified sBPF v3 binary:
    1. Matches `Svm.Conformance.observe` with `{ status := .ok, r0 := (specStep st).2, cu := s'.cu }`,
    2. Preserves `Inv` whenever `r0 = 0`, AND
    3. Rejects (`r0 ≠ 0`) whenever `specStep` rejects an unauthorized / invalid operation! -/
theorem lowered_ir_preserves_bounty_inv {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (Abs : Svm.VmState → σ → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (Inv : SvmState → Prop)
    (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
    (blockPc : BlockId → Nat) (entryBid : BlockId) (entryBlk : Block)
    (hVer : p.version = .v3)
    (hVerified : Svm.verify p = .ok ())
    (hVal : validateCfgRefinement f alloc inCert outCert = true)
    (hLoaded : LoweredCfgLoaded p f alloc blockPc)
    (hEntry : findBlock? alloc.orderedBlocks.toList entryBid = some entryBlk)
    (hIrImplementsSpec : ∀ (s : Svm.VmState) (env : σ) (st : SvmState),
      Abs s env st →
      ∃ (n : Nat) (irst0 irstN : IRState),
        s.pc = blockPc entryBid ∧
        s.frames = [] ∧
        n * funcMaxBlockCu f alloc ≤ s.cu ∧
        IRRefinesSvm p alloc (lookupLive inCert entryBid ++ entryBlk.params.toList) irst0 s.toMachine ∧
        evalIRSteps f n entryBid irst0 = .halted (specStep st).2 irstN ∧
        (∀ s' : Svm.VmState,
          s'.getReg ⟨0, by decide⟩ = (specStep st).2 →
          IRMemRefinesSvm p irstN s'.toMachine →
          Abs s' env (specStep st).1))
    (hSpecPres : ∀ st, Inv st → (specStep st).2 = 0 → Inv (specStep st).1)
    (s s' : Svm.VmState) (env env' : σ) (st : SvmState)
    (hAbs : Abs s env st)
    (hRun : Svm.run p h s env = .exit s' env') :
    Svm.Conformance.observe p h s env = { status := .ok, r0 := (specStep st).2, cu := s'.cu } ∧
    (Inv st → s'.getReg ⟨0, by decide⟩ = 0 → ∃ st', Abs s' env' st' ∧ Inv st') ∧
    ((specStep st).2 ≠ 0 → s'.getReg ⟨0, by decide⟩ ≠ 0) := by
  have hRef : CompiledProgramRefines p h Abs specStep :=
    lowered_ir_builds_compiled_program_refines p h Abs specStep f alloc inCert outCert blockPc
      entryBid entryBlk hVer hVerified hVal hLoaded hEntry hIrImplementsSpec
  refine ⟨(compiled_program_observable_matches_spec hRef s s' env env' st hAbs hRun).1,
          fun hInv hOk => compiled_program_preserves_bounty_invariant Inv hRef hSpecPres s s' env env' st hAbs hInv hRun hOk,
          fun hRej => compiled_program_rejects_unauthorized_in_svm hRef s s' env env' st hAbs hRej hRun⟩

end EquivAsymmetricSvm
