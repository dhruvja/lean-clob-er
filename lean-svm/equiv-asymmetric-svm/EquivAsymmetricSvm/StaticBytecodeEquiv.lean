/-
  EquivAsymmetricSvm.StaticBytecodeEquiv
  100% STATIC, `Bool`-decidable bytecode layout contract (`ProgramBytesLoaded` +
  `checkProgramBytesLoaded` + `checkProgramBytesLoaded_sound`) and fault-exclusion
  refinement into `asymmetric-research/lean-svm`'s `Svm.run ... = .exit s' env'`!

  Key upgrade over `ProgramLoadedFull`:
  - **ZERO runtime hypotheses** in `ProgramBytesLoaded`: checks ONLY the static 64-bit
    sBPF v3 words in `p.text` at exact PCs (`funcEntryPc`, `funcBlockPc`, statement PCs,
    jump targets, call targets), making it 100% decidable via `checkProgramBytesLoaded : Bool`
    and concretely verifiable on BOTH our kernel-checked ELF AND all 8 real `percolator-lean`
    programs (227/227 functions)!
  - **ZERO `cuCost` / OOB / div-by-0 hypotheses**: given any halting execution
    `Svm.run p h { toMachine := m0, cu } env = .exit sFinal envFinal` on a standard
    `WellFormedSvmMem` Solana memory map, fault-exclusion automatically forces every
    executed instruction to succeed without faulting and match `evalIRProg` / `SolanaM`
    bit-for-bit!

  Pure kernel Lean: 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import EquivAsymmetricSvm.SolanaMToIrEquiv
import Svm.Proof.Memory

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

/-! ### 1. Purely Static PC-Indexed Bytecode Layout (`ProgramBytesLoaded`) -/

/-- Purely static bytecode presence of a single straight-line `LeanSVM.SBPF.Insn` at PC `pc`
    in `p.text` (ZERO runtime memory/divisor assumptions!). -/
def InsnBytesAt (p : Svm.Program) (rodataBase : UInt64) (pc : Nat) (insn : Insn) : Prop :=
  match insn with
  | .label _ => True
  | .alu64Reg op d s =>
    d.idx.toNat < 16 ∧ s.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord (alu64RegOpc op) d.idx s.idx 0 0)
  | .alu64Imm op d imm =>
    d.idx.toNat < 16 ∧ op ≠ .sub ∧
      p.text[pc]? = some (encodeRawWord (alu64ImmOpc op) d.idx 0 0 imm.toUInt32)
  | .alu32Reg op d s =>
    d.idx.toNat < 16 ∧ s.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord (alu32RegOpc op) d.idx s.idx 0 0)
  | .alu32Imm op d imm =>
    d.idx.toNat < 16 ∧ op ≠ .sub ∧
      p.text[pc]? = some (encodeRawWord (alu32ImmOpc op) d.idx 0 0 imm.toUInt32)
  | .neg64 d =>
    d.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord neg64Opc d.idx 0 0 0)
  | .lddw d imm =>
    d.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord 0x18 d.idx 0 0 imm.toUInt32) ∧
      p.text[pc + 1]? = some (encodeRawWord 0x00 0 0 0 (imm >>> 32).toUInt32)
  | .lddwRodata d off =>
    d.idx.toNat < 16 ∧
      let va := rodataBase + off.toUInt64
      p.text[pc]? = some (encodeRawWord 0x18 d.idx 0 0 va.toUInt32) ∧
      p.text[pc + 1]? = some (encodeRawWord 0x00 0 0 0 (va >>> 32).toUInt32)
  | .ldx sz d s off =>
    d.idx.toNat < 16 ∧ s.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord (ldxOpc sz) d.idx s.idx off 0)
  | .stx sz d s off =>
    d.idx.toNat < 16 ∧ s.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord (stxOpc sz) d.idx s.idx off 0)
  | .stImm sz d off imm =>
    d.idx.toNat < 16 ∧
      p.text[pc]? = some (encodeRawWord (stImmOpc sz) d.idx 0 off imm.toUInt32)
  | _ => False

/-- Purely static PC-indexed straight-line instruction sequence starting at `pc`. -/
def StraightBytesAt (p : Svm.Program) (rodataBase : UInt64) : Nat → List Insn → Prop
  | _, [] => True
  | pc, i :: rest =>
    InsnBytesAt p rodataBase pc i ∧ StraightBytesAt p rodataBase (pc + i.slotCount) rest

/-- Purely static statement layout at `stmtPc .. nextPc` in `p.text`. -/
def StmtBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (stmtPc nextPc : Nat) (s : Stmt) : Prop :=
  match s with
  | .cmp op d l r =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    let targetReg :=
      match getLoc alloc d with
      | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
      | .stack _ | .imm _ => Reg.r0
    let prePc := stmtPc + totalSlotCount o2.toList
    let post := (storeVReg alloc d targetReg #[]).toList
    StraightBytesAt p rodataBase stmtPc o2.toList ∧
    ∃ donePc : Nat,
      CmpDiamondLoaded p op targetReg lr rr prePc donePc ∧
      StraightBytesAt p rodataBase donePc post ∧
      nextPc = donePc + totalSlotCount post
  | .syscall dst? sym args =>
    let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
    let callPc := stmtPc + totalSlotCount argMoves
    let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
    StraightBytesAt p rodataBase stmtPc argMoves ∧
    p.text[callPc]? = some (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName sym)) ∧
    StraightBytesAt p rodataBase (callPc + 1) post ∧
    nextPc = callPc + 1 + totalSlotCount post
  | .call dst? fnLabel args =>
    let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
    let callPc := stmtPc + totalSlotCount argMoves
    let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
    StraightBytesAt p rodataBase stmtPc argMoves ∧
    (∃ delta : Int32,
      p.text[callPc]? = some (encodeRawWord 0x85 0 1 0 delta.toUInt32) ∧
      (callPc : Int) + delta.toInt + 1 = (funcEntryPc fnLabel : Int) ∧
      funcEntryPc fnLabel < p.text.size) ∧
    StraightBytesAt p rodataBase (callPc + 1) post ∧
    nextPc = callPc + 1 + totalSlotCount post
  | _ =>
    let insns := (emitStmt f alloc s 0 #[]).1.toList
    StraightBytesAt p rodataBase stmtPc insns ∧
    nextPc = stmtPc + totalSlotCount insns

def StmtListBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) : Nat → Nat → List Stmt → Prop
  | startPc, endPc, [] => startPc = endPc
  | startPc, endPc, s :: rest =>
    ∃ midPc, StmtBytesLoaded p rodataBase f alloc funcEntryPc startPc midPc s ∧
      StmtListBytesLoaded p rodataBase f alloc funcEntryPc midPc endPc rest

def EdgeBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (alloc : AllocResult)
    (params args : Array VReg) (edgePc targetBlockPc : Nat) : Prop :=
  let moves := (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
  StraightBytesAt p rodataBase edgePc moves ∧
  JumpEdgeLoaded p (edgePc + totalSlotCount moves) targetBlockPc

def CondBranchBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (brPc : Nat)
    (cond : JmpCond) (lhsReg : Reg) (rhs : Sum Reg Int32)
    (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg) : Prop :=
  lhsReg.idx.toNat < 16 ∧
  (match rhs with | .inl r => r.idx.toNat < 16 | .inr _ => True) ∧
  ∃ (tParams eParams : Array VReg),
    (∃ tb, findBlock? f.blocks.toList tBlk = some tb ∧ tb.params = tParams) ∧
    (∃ eb, findBlock? f.blocks.toList eBlk = some eb ∧ eb.params = eParams) ∧
    ( (∃ (off : Int16) (tEdgePc : Nat),
        (match rhs with
         | .inl rr => p.text[brPc]? = some (encodeRawWord (jmpRegOpc cond) lhsReg.idx rr.idx off 0)
         | .inr imm => p.text[brPc]? = some (encodeRawWord (jmpImmOpc cond) lhsReg.idx 0 off imm.toUInt32)) ∧
        Svm.jumpTarget brPc off.toUInt16 = tEdgePc ∧
        EdgeBytesLoaded p rodataBase alloc tParams tArgs tEdgePc (blockPc tBlk) ∧
        EdgeBytesLoaded p rodataBase alloc eParams eArgs (brPc + 1) (blockPc eBlk))
    ∨ (∃ (invCond : JmpCond) (off : Int16) (eEdgePc : Nat),
        cond.invert = some invCond ∧
        (match rhs with
         | .inl rr => p.text[brPc]? = some (encodeRawWord (jmpRegOpc invCond) lhsReg.idx rr.idx off 0)
         | .inr imm => p.text[brPc]? = some (encodeRawWord (jmpImmOpc invCond) lhsReg.idx 0 off imm.toUInt32)) ∧
        Svm.jumpTarget brPc off.toUInt16 = eEdgePc ∧
        EdgeBytesLoaded p rodataBase alloc eParams eArgs eEdgePc (blockPc eBlk) ∧
        EdgeBytesLoaded p rodataBase alloc tParams tArgs (brPc + 1) (blockPc tBlk)) )

def TermBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (termPc : Nat) (term : Term) : Prop :=
  match term with
  | .ret v =>
    let (vr, o1) := loadVReg alloc v Reg.r0 #[]
    let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
    StraightBytesAt p rodataBase termPc retInsns ∧
    p.text[termPc + totalSlotCount retInsns]? = some (encodeRawWord 0x95 0 0 0 0)
  | .jmp tgt args =>
    ∃ tb, findBlock? f.blocks.toList tgt = some tb ∧
      EdgeBytesLoaded p rodataBase alloc tb.params args termPc (blockPc tgt)
  | .br cond tBlk tArgs eBlk eArgs =>
    let (cr, o1) := loadVReg alloc cond Reg.r0 #[]
    StraightBytesAt p rodataBase termPc o1.toList ∧
    CondBranchBytesLoaded p rodataBase f alloc blockPc (termPc + totalSlotCount o1.toList)
      .ne cr (.inr 0) tBlk tArgs eBlk eArgs
  | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    StraightBytesAt p rodataBase termPc o1.toList ∧
    CondBranchBytesLoaded p rodataBase f alloc blockPc (termPc + totalSlotCount o1.toList)
      op.toJmpCond lr (.inr imm) tBlk tArgs eBlk eArgs
  | .brCmp op l r tBlk tArgs eBlk eArgs =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    StraightBytesAt p rodataBase termPc o2.toList ∧
    CondBranchBytesLoaded p rodataBase f alloc blockPc (termPc + totalSlotCount o2.toList)
      op.toJmpCond lr (.inl rr) tBlk tArgs eBlk eArgs
  | .unreach => True

def BlockBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (blockPc : BlockId → Nat) (blk : Block) : Prop :=
  ∃ termPc : Nat,
    StmtListBytesLoaded p rodataBase f alloc funcEntryPc (blockPc blk.id) termPc blk.stmts.toList ∧
    TermBytesLoaded p rodataBase f alloc blockPc termPc blk.term

structure FuncBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (blockPc : BlockId → Nat) : Prop where
  prologue_bytes : StraightBytesAt p rodataBase (funcEntryPc f.labelPrefix)
    (emitParallelLocMoves (entryPrologueMoveArray alloc f.params.toList) Reg.r0 Reg.r5 #[]).toList
  entry_to_b0 : funcEntryPc f.labelPrefix +
    totalSlotCount (emitParallelLocMoves (entryPrologueMoveArray alloc f.params.toList) Reg.r0 Reg.r5 #[]).toList =
    blockPc 0
  blocks_bytes : ∀ blk ∈ alloc.orderedBlocks.toList,
    BlockBytesLoaded p rodataBase f alloc funcEntryPc blockPc blk

/-- Whole-program 100% static compiled sBPF v3 bytecode layout contract. -/
structure ProgramBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (prog : Program)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat) : Prop where
  ver_v3 : p.version = .v3
  no_stack_gaps : p.stackGaps = false
  entry_pc_eq : funcEntryPc prog.entry.labelPrefix = p.entryPc
  entry_loaded : FuncBytesLoaded p rodataBase prog.entry entryCert.alloc funcEntryPc (funcBlockPc prog.entry.labelPrefix)
  helpers_loaded : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
    FuncBytesLoaded p rodataBase hf hc.alloc funcEntryPc (funcBlockPc hf.labelPrefix)

/-! ### 2. O(N) Decidable `Bool` Checker (`checkProgramBytesLoaded`) + Kernel Soundness Proof -/

private def wordAtEq (p : Svm.Program) (pc : Nat) (w : UInt64) : Bool :=
  match p.text[pc]? with
  | some w' => w' == w
  | none => false

private theorem wordAtEq_sound {p : Svm.Program} {pc : Nat} {w : UInt64}
    (h : wordAtEq p pc w = true) : p.text[pc]? = some w := by
  unfold wordAtEq at h
  cases hG : p.text[pc]? with
  | none => rw [hG] at h; cases h
  | some w' =>
    rw [hG] at h
    have hEq : w' = w := eq_of_beq h
    rw [hEq]

private def rawOffInt16 (w : UInt64) : Int16 :=
  Int16.ofBitVec (Svm.RawInstr.ofWord w).off.toBitVec

private def rawImmInt32 (w : UInt64) : Int32 :=
  Int32.ofBitVec (Svm.RawInstr.ofWord w).imm.toBitVec

def checkInsnBytesAt (p : Svm.Program) (rodataBase : UInt64) (pc : Nat) (insn : Insn) : Bool :=
  match insn with
  | .label _ => true
  | .alu64Reg op d s =>
    decide (d.idx.toNat < 16) && decide (s.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord (alu64RegOpc op) d.idx s.idx 0 0)
  | .alu64Imm op d imm =>
    decide (d.idx.toNat < 16) && decide (op ≠ .sub) &&
      wordAtEq p pc (encodeRawWord (alu64ImmOpc op) d.idx 0 0 imm.toUInt32)
  | .alu32Reg op d s =>
    decide (d.idx.toNat < 16) && decide (s.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord (alu32RegOpc op) d.idx s.idx 0 0)
  | .alu32Imm op d imm =>
    decide (d.idx.toNat < 16) && decide (op ≠ .sub) &&
      wordAtEq p pc (encodeRawWord (alu32ImmOpc op) d.idx 0 0 imm.toUInt32)
  | .neg64 d =>
    decide (d.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord neg64Opc d.idx 0 0 0)
  | .lddw d imm =>
    decide (d.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord 0x18 d.idx 0 0 imm.toUInt32) &&
      wordAtEq p (pc + 1) (encodeRawWord 0x00 0 0 0 (imm >>> 32).toUInt32)
  | .lddwRodata d off =>
    let va := rodataBase + off.toUInt64
    decide (d.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord 0x18 d.idx 0 0 va.toUInt32) &&
      wordAtEq p (pc + 1) (encodeRawWord 0x00 0 0 0 (va >>> 32).toUInt32)
  | .ldx sz d s off =>
    decide (d.idx.toNat < 16) && decide (s.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord (ldxOpc sz) d.idx s.idx off 0)
  | .stx sz d s off =>
    decide (d.idx.toNat < 16) && decide (s.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord (stxOpc sz) d.idx s.idx off 0)
  | .stImm sz d off imm =>
    decide (d.idx.toNat < 16) &&
      wordAtEq p pc (encodeRawWord (stImmOpc sz) d.idx 0 off imm.toUInt32)
  | _ => false

theorem checkInsnBytesAt_sound {p : Svm.Program} {rodataBase : UInt64} {pc : Nat} {insn : Insn}
    (h : checkInsnBytesAt p rodataBase pc insn = true) :
    InsnBytesAt p rodataBase pc insn := by
  cases insn with
  | label _ => trivial
  | alu64Reg op d s =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wordAtEq_sound h.2⟩
  | alu64Imm op d imm =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wordAtEq_sound h.2⟩
  | alu32Reg op d s =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wordAtEq_sound h.2⟩
  | alu32Imm op d imm =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wordAtEq_sound h.2⟩
  | neg64 d =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, wordAtEq_sound h.2⟩
  | lddw d imm =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, wordAtEq_sound h.1.2, wordAtEq_sound h.2⟩
  | lddwRodata d off =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, wordAtEq_sound h.1.2, wordAtEq_sound h.2⟩
  | ldx sz d s off =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wordAtEq_sound h.2⟩
  | stx sz d s off =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, wordAtEq_sound h.2⟩
  | stImm sz d off imm =>
    simp only [checkInsnBytesAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, wordAtEq_sound h.2⟩
  | _ => simp [checkInsnBytesAt] at h

def checkStraightBytesAt (p : Svm.Program) (rodataBase : UInt64) : Nat → List Insn → Bool
  | _, [] => true
  | pc, i :: rest =>
    checkInsnBytesAt p rodataBase pc i && checkStraightBytesAt p rodataBase (pc + i.slotCount) rest

theorem checkStraightBytesAt_sound {p : Svm.Program} {rodataBase : UInt64} :
    ∀ (pc : Nat) (insns : List Insn),
      checkStraightBytesAt p rodataBase pc insns = true →
      StraightBytesAt p rodataBase pc insns
  | _, [], _ => trivial
  | pc, i :: rest, h => by
    simp only [checkStraightBytesAt, Bool.and_eq_true] at h
    exact ⟨checkInsnBytesAt_sound h.1, checkStraightBytesAt_sound (pc + i.slotCount) rest h.2⟩

def checkJumpEdgeLoaded (p : Svm.Program) (pc targetPc : Nat) : Bool :=
  if pc == targetPc then true
  else
    match p.text[pc]? with
    | none => false
    | some w =>
      let off := rawOffInt16 w
      (w == encodeRawWord 0x05 0 0 off 0) && (Svm.jumpTarget pc off.toUInt16 == targetPc)

theorem checkJumpEdgeLoaded_sound {p : Svm.Program} {pc targetPc : Nat}
    (h : checkJumpEdgeLoaded p pc targetPc = true) :
    JumpEdgeLoaded p pc targetPc := by
  unfold checkJumpEdgeLoaded at h
  by_cases hEq : (pc == targetPc) = true
  · exact Or.inl (eq_of_beq hEq)
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
    cases hW : p.text[pc]? with
    | none => rw [hW] at h; cases h
    | some w =>
      rw [hW] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr ⟨rawOffInt16 w, by rw [← h.1]; exact hW, h.2⟩

def checkCmpDiamondLoaded (p : Svm.Program) (op : CmpOp) (targetReg lr rr : Reg)
    (diamondPc : Nat) : Option Nat :=
  if !(decide (targetReg.idx.toNat < 16) && decide (lr.idx.toNat < 16) && decide (rr.idx.toNat < 16)) then
    none
  else if targetReg != lr && targetReg != rr then
    match p.text[diamondPc + 1]? with
    | none => none
    | some w1 =>
      let off := rawOffInt16 w1
      let donePc := diamondPc + 3
      if wordAtEq p diamondPc (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 1) &&
         (w1 == encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) &&
         (Svm.jumpTarget (diamondPc + 1) off.toUInt16 == donePc) &&
         wordAtEq p (diamondPc + 2) (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 0) then
        some donePc
      else none
  else
    match p.text[diamondPc]?, p.text[diamondPc + 2]? with
    | some w0, some w2 =>
      let off := rawOffInt16 w0
      let off2 := rawOffInt16 w2
      let donePc := diamondPc + 4
      if (w0 == encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) &&
         (Svm.jumpTarget diamondPc off.toUInt16 == diamondPc + 3) &&
         wordAtEq p (diamondPc + 1) (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 0) &&
         (w2 == encodeRawWord 0x05 0 0 off2 0) &&
         (Svm.jumpTarget (diamondPc + 2) off2.toUInt16 == donePc) &&
         wordAtEq p (diamondPc + 3) (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 1) then
        some donePc
      else none
    | _, _ => none

theorem checkCmpDiamondLoaded_sound {p : Svm.Program} {op : CmpOp} {targetReg lr rr : Reg}
    {diamondPc donePc : Nat}
    (h : checkCmpDiamondLoaded p op targetReg lr rr diamondPc = some donePc) :
    CmpDiamondLoaded p op targetReg lr rr diamondPc donePc := by
  unfold checkCmpDiamondLoaded at h
  by_cases hReg : (decide (targetReg.idx.toNat < 16) && decide (lr.idx.toNat < 16) && decide (rr.idx.toNat < 16)) = true
  · simp only [hReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReg
    refine ⟨hReg.1.1, hReg.1.2, hReg.2, ?_⟩
    by_cases hNe : (targetReg != lr && targetReg != rr) = true
    · simp only [hNe, ↓reduceIte] at h
      simp only [Bool.and_eq_true, bne_iff_ne] at hNe
      cases hW1 : p.text[diamondPc + 1]? with
      | none => rw [hW1] at h; cases h
      | some w1 =>
        rw [hW1] at h; dsimp only at h
        split at h
        · rename_i hCond
          injection h with hDone; subst hDone
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact Or.inl ⟨hNe.1, hNe.2, wordAtEq_sound hCond.1.1.1,
            ⟨rawOffInt16 w1, congrArg some hCond.1.1.2, hCond.1.2⟩,
            wordAtEq_sound hCond.2, rfl⟩
        · cases h
    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
      cases hW0 : p.text[diamondPc]? with
      | none => rw [hW0] at h; cases h
      | some w0 =>
        cases hW2 : p.text[diamondPc + 2]? with
        | none => rw [hW0, hW2] at h; cases h
        | some w2 =>
          rw [hW0, hW2] at h; dsimp only at h
          split at h
          · rename_i hCond
            injection h with hDone; subst hDone
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            exact Or.inr ⟨⟨rawOffInt16 w0, congrArg some hCond.1.1.1.1.1, hCond.1.1.1.1.2⟩,
              wordAtEq_sound hCond.1.1.1.2,
              ⟨rawOffInt16 w2, congrArg some hCond.1.1.2, hCond.1.2⟩,
              wordAtEq_sound hCond.2, rfl⟩
          · cases h
  · have hF : (decide (targetReg.idx.toNat < 16) && decide (lr.idx.toNat < 16) && decide (rr.idx.toNat < 16)) = false :=
      Bool.eq_false_iff.mpr hReg
    simp [hF] at h

def checkStmtBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (stmtPc : Nat) (s : Stmt) : Option Nat :=
  match s with
  | .cmp op d l r =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    let targetReg :=
      match getLoc alloc d with
      | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
      | .stack _ | .imm _ => Reg.r0
    let prePc := stmtPc + totalSlotCount o2.toList
    let post := (storeVReg alloc d targetReg #[]).toList
    if !checkStraightBytesAt p rodataBase stmtPc o2.toList then none
    else
      match checkCmpDiamondLoaded p op targetReg lr rr prePc with
      | none => none
      | some donePc =>
        if checkStraightBytesAt p rodataBase donePc post then some (donePc + totalSlotCount post)
        else none
  | .syscall dst? sym args =>
    let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
    let callPc := stmtPc + totalSlotCount argMoves
    let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
    if checkStraightBytesAt p rodataBase stmtPc argMoves &&
       wordAtEq p callPc (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName sym)) &&
       checkStraightBytesAt p rodataBase (callPc + 1) post then
      some (callPc + 1 + totalSlotCount post)
    else none
  | .call dst? fnLabel args =>
    let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
    let callPc := stmtPc + totalSlotCount argMoves
    let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
    match p.text[callPc]? with
    | none => none
    | some w =>
      let delta := rawImmInt32 w
      if checkStraightBytesAt p rodataBase stmtPc argMoves &&
         (w == encodeRawWord 0x85 0 1 0 delta.toUInt32) &&
         ((callPc : Int) + delta.toInt + 1 == (funcEntryPc fnLabel : Int)) &&
         decide (funcEntryPc fnLabel < p.text.size) &&
         checkStraightBytesAt p rodataBase (callPc + 1) post then
        some (callPc + 1 + totalSlotCount post)
      else none
  | _ =>
    let insns := (emitStmt f alloc s 0 #[]).1.toList
    if checkStraightBytesAt p rodataBase stmtPc insns then
      some (stmtPc + totalSlotCount insns)
    else none

theorem checkStmtBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {f : Func}
    {alloc : AllocResult} {funcEntryPc : String → Nat} {stmtPc nextPc : Nat} {s : Stmt}
    (h : checkStmtBytesLoaded p rodataBase f alloc funcEntryPc stmtPc s = some nextPc) :
    StmtBytesLoaded p rodataBase f alloc funcEntryPc stmtPc nextPc s := by
  cases s with
  | cmp op d l r =>
    unfold checkStmtBytesLoaded at h
    unfold StmtBytesLoaded
    dsimp only at h ⊢
    let targetReg : Reg :=
      match getLoc alloc d with
      | .reg dr => if dr != (loadVReg alloc l Reg.r0 #[]).1 && dr != (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).1 then dr else Reg.r0
      | .stack _ | .imm _ => Reg.r0
    split at h
    · cases h
    · rename_i hPre
      have hPreT : checkStraightBytesAt p rodataBase stmtPc (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2.toList = true := by
        cases hC : checkStraightBytesAt p rodataBase stmtPc (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2.toList
        · simp [hC] at hPre
        · rfl
      cases hDia : checkCmpDiamondLoaded p op targetReg (loadVReg alloc l Reg.r0 #[]).1 (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).1 (stmtPc + totalSlotCount (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2.toList) with
      | none => rw [hDia] at h; cases h
      | some donePc =>
        rw [hDia] at h; dsimp only at h
        change (if checkStraightBytesAt p rodataBase donePc (storeVReg alloc d targetReg #[]).toList = true then
          some (donePc + totalSlotCount (storeVReg alloc d targetReg #[]).toList) else none) = some nextPc at h
        cases hPost : checkStraightBytesAt p rodataBase donePc (storeVReg alloc d targetReg #[]).toList with
        | false => rw [hPost] at h; cases h
        | true =>
          rw [hPost] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨checkStraightBytesAt_sound _ _ hPreT, donePc, checkCmpDiamondLoaded_sound hDia,
            checkStraightBytesAt_sound _ _ hPost, rfl⟩
  | syscall dst? sym args =>
    unfold checkStmtBytesLoaded at h; unfold StmtBytesLoaded; dsimp only at h ⊢
    by_cases hC : (checkStraightBytesAt p rodataBase stmtPc (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList &&
       wordAtEq p (stmtPc + totalSlotCount (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList)
         (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName sym)) &&
       checkStraightBytesAt p rodataBase
         (stmtPc + totalSlotCount (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList + 1)
         (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList) = true
    · simp only [hC, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hC
      exact ⟨checkStraightBytesAt_sound _ _ hC.1.1, wordAtEq_sound hC.1.2,
        checkStraightBytesAt_sound _ _ hC.2, rfl⟩
    · simp [hC] at h
  | call dst? fnLabel args =>
    unfold checkStmtBytesLoaded at h; unfold StmtBytesLoaded; dsimp only at h ⊢
    cases hW : p.text[stmtPc + totalSlotCount (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList]? with
    | none => rw [hW] at h; cases h
    | some w =>
      rw [hW] at h; dsimp only at h
      let cond :=
        checkStraightBytesAt p rodataBase stmtPc (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList &&
        (w == encodeRawWord 0x85 0 1 0 (rawImmInt32 w).toUInt32) &&
        (((stmtPc + totalSlotCount (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList : Int) + (rawImmInt32 w).toInt + 1) == (funcEntryPc fnLabel : Int)) &&
        decide (funcEntryPc fnLabel < p.text.size) &&
        checkStraightBytesAt p rodataBase
          (stmtPc + totalSlotCount (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList + 1)
          (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
      change (if cond = true then
        some (stmtPc + totalSlotCount (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList + 1 +
          totalSlotCount (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList)
        else none) = some nextPc at h
      cases hC : cond with
      | false => rw [hC] at h; cases h
      | true =>
        rw [hC] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [cond, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        exact ⟨checkStraightBytesAt_sound _ _ hC.1.1.1.1,
          ⟨rawImmInt32 w, congrArg some hC.1.1.1.2, hC.1.1.2, hC.1.2⟩,
          checkStraightBytesAt_sound _ _ hC.2, rfl⟩
  | constImm _ _ | constRodata _ _ | mov _ _ | neg64 _ _ | binImm _ _ _ _ | binOp _ _ _ _
  | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
  | storeStackImm _ _ _ | stackAddr _ _ =>
    unfold checkStmtBytesLoaded at h; unfold StmtBytesLoaded; dsimp only at h ⊢
    split at h
    · rename_i hC
      injection h with hEq; subst hEq
      exact ⟨checkStraightBytesAt_sound _ _ hC, rfl⟩
    · cases h

def checkStmtListBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) : Nat → List Stmt → Option Nat
  | pc, [] => some pc
  | pc, s :: rest =>
    match checkStmtBytesLoaded p rodataBase f alloc funcEntryPc pc s with
    | none => none
    | some midPc => checkStmtListBytesLoaded p rodataBase f alloc funcEntryPc midPc rest

theorem checkStmtListBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {f : Func}
    {alloc : AllocResult} {funcEntryPc : String → Nat} :
    ∀ (pc endPc : Nat) (stmts : List Stmt),
      checkStmtListBytesLoaded p rodataBase f alloc funcEntryPc pc stmts = some endPc →
      StmtListBytesLoaded p rodataBase f alloc funcEntryPc pc endPc stmts
  | pc, endPc, [], h => by
    unfold checkStmtListBytesLoaded at h; injection h
  | pc, endPc, s :: rest, h => by
    unfold checkStmtListBytesLoaded at h
    cases h1 : checkStmtBytesLoaded p rodataBase f alloc funcEntryPc pc s with
    | none => rw [h1] at h; cases h
    | some midPc =>
      rw [h1] at h
      exact ⟨midPc, checkStmtBytesLoaded_sound h1, checkStmtListBytesLoaded_sound midPc endPc rest h⟩

def checkEdgeBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (alloc : AllocResult)
    (params args : Array VReg) (edgePc targetBlockPc : Nat) : Bool :=
  let moves := (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
  checkStraightBytesAt p rodataBase edgePc moves &&
  checkJumpEdgeLoaded p (edgePc + totalSlotCount moves) targetBlockPc

theorem checkEdgeBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {alloc : AllocResult}
    {params args : Array VReg} {edgePc targetBlockPc : Nat}
    (h : checkEdgeBytesLoaded p rodataBase alloc params args edgePc targetBlockPc = true) :
    EdgeBytesLoaded p rodataBase alloc params args edgePc targetBlockPc := by
  unfold checkEdgeBytesLoaded at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkStraightBytesAt_sound _ _ h.1, checkJumpEdgeLoaded_sound h.2⟩

def checkCondBranchBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (brPc : Nat)
    (cond : JmpCond) (lhsReg : Reg) (rhs : Sum Reg Int32)
    (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg) : Bool :=
  let rhsOk := match rhs with | .inl r => decide (r.idx.toNat < 16) | .inr _ => true
  if !(decide (lhsReg.idx.toNat < 16) && rhsOk) then false
  else
    match findBlock? f.blocks.toList tBlk, findBlock? f.blocks.toList eBlk, p.text[brPc]? with
    | some tb, some eb, some w =>
      let off := rawOffInt16 w
      let targetPc := Svm.jumpTarget brPc off.toUInt16
      let directWord := match rhs with
        | .inl rr => encodeRawWord (jmpRegOpc cond) lhsReg.idx rr.idx off 0
        | .inr imm => encodeRawWord (jmpImmOpc cond) lhsReg.idx 0 off imm.toUInt32
      let directOk :=
        (w == directWord) &&
        checkEdgeBytesLoaded p rodataBase alloc tb.params tArgs targetPc (blockPc tBlk) &&
        checkEdgeBytesLoaded p rodataBase alloc eb.params eArgs (brPc + 1) (blockPc eBlk)
      let invertOk :=
        match cond.invert with
        | none => false
        | some invCond =>
          let invWord := match rhs with
            | .inl rr => encodeRawWord (jmpRegOpc invCond) lhsReg.idx rr.idx off 0
            | .inr imm => encodeRawWord (jmpImmOpc invCond) lhsReg.idx 0 off imm.toUInt32
          (w == invWord) &&
          checkEdgeBytesLoaded p rodataBase alloc eb.params eArgs targetPc (blockPc eBlk) &&
          checkEdgeBytesLoaded p rodataBase alloc tb.params tArgs (brPc + 1) (blockPc tBlk)
      directOk || invertOk
    | _, _, _ => false

theorem checkCondBranchBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {f : Func}
    {alloc : AllocResult} {blockPc : BlockId → Nat} {brPc : Nat}
    {cond : JmpCond} {lhsReg : Reg} {rhs : Sum Reg Int32}
    {tBlk : BlockId} {tArgs : Array VReg} {eBlk : BlockId} {eArgs : Array VReg}
    (h : checkCondBranchBytesLoaded p rodataBase f alloc blockPc brPc cond lhsReg rhs tBlk tArgs eBlk eArgs = true) :
    CondBranchBytesLoaded p rodataBase f alloc blockPc brPc cond lhsReg rhs tBlk tArgs eBlk eArgs := by
  unfold checkCondBranchBytesLoaded at h
  unfold CondBranchBytesLoaded
  cases rhs with
  | inl rr =>
    dsimp only at h ⊢
    by_cases hOk : (decide (lhsReg.idx.toNat < 16) && decide (rr.idx.toNat < 16)) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      cases hTB : findBlock? f.blocks.toList tBlk with
      | none => rw [hTB] at h; cases h
      | some tb =>
        cases hEB : findBlock? f.blocks.toList eBlk with
        | none => rw [hTB, hEB] at h; cases h
        | some eb =>
          cases hW : p.text[brPc]? with
          | none => rw [hTB, hEB, hW] at h; cases h
          | some w =>
            rw [hTB, hEB, hW] at h; dsimp only at h
            refine ⟨hOk.1, hOk.2, tb.params, eb.params, ⟨tb, rfl, rfl⟩, ⟨eb, rfl, rfl⟩, ?_⟩
            rcases Bool.or_eq_true _ _ |>.mp h with hDir | hInv
            · simp only [Bool.and_eq_true, beq_iff_eq] at hDir
              exact Or.inl ⟨rawOffInt16 w, Svm.jumpTarget brPc (rawOffInt16 w).toUInt16,
                congrArg some hDir.1.1, rfl,
                checkEdgeBytesLoaded_sound hDir.1.2, checkEdgeBytesLoaded_sound hDir.2⟩
            · cases hCI : cond.invert with
              | none => rw [hCI] at hInv; cases hInv
              | some invCond =>
                rw [hCI] at hInv; simp only [Bool.and_eq_true, beq_iff_eq] at hInv
                exact Or.inr ⟨invCond, rawOffInt16 w, Svm.jumpTarget brPc (rawOffInt16 w).toUInt16, rfl,
                  congrArg some hInv.1.1, rfl,
                  checkEdgeBytesLoaded_sound hInv.1.2, checkEdgeBytesLoaded_sound hInv.2⟩
    · have hF : (decide (lhsReg.idx.toNat < 16) && decide (rr.idx.toNat < 16)) = false := Bool.eq_false_iff.mpr hOk
      simp [hF] at h
  | inr imm =>
    dsimp only at h ⊢
    by_cases hOk : decide (lhsReg.idx.toNat < 16) = true
    · simp only [hOk, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hLhsLt : lhsReg.idx.toNat < 16 := of_decide_eq_true hOk
      cases hTB : findBlock? f.blocks.toList tBlk with
      | none => rw [hTB] at h; cases h
      | some tb =>
        cases hEB : findBlock? f.blocks.toList eBlk with
        | none => rw [hTB, hEB] at h; cases h
        | some eb =>
          cases hW : p.text[brPc]? with
          | none => rw [hTB, hEB, hW] at h; cases h
          | some w =>
            rw [hTB, hEB, hW] at h; dsimp only at h
            refine ⟨hLhsLt, trivial, tb.params, eb.params, ⟨tb, rfl, rfl⟩, ⟨eb, rfl, rfl⟩, ?_⟩
            rcases Bool.or_eq_true _ _ |>.mp h with hDir | hInv
            · simp only [Bool.and_eq_true, beq_iff_eq] at hDir
              exact Or.inl ⟨rawOffInt16 w, Svm.jumpTarget brPc (rawOffInt16 w).toUInt16,
                congrArg some hDir.1.1, rfl,
                checkEdgeBytesLoaded_sound hDir.1.2, checkEdgeBytesLoaded_sound hDir.2⟩
            · cases hCI : cond.invert with
              | none => rw [hCI] at hInv; cases hInv
              | some invCond =>
                rw [hCI] at hInv; simp only [Bool.and_eq_true, beq_iff_eq] at hInv
                exact Or.inr ⟨invCond, rawOffInt16 w, Svm.jumpTarget brPc (rawOffInt16 w).toUInt16, rfl,
                  congrArg some hInv.1.1, rfl,
                  checkEdgeBytesLoaded_sound hInv.1.2, checkEdgeBytesLoaded_sound hInv.2⟩
    · have hF : decide (lhsReg.idx.toNat < 16) = false := Bool.eq_false_iff.mpr hOk
      simp [hF] at h

def checkTermBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (termPc : Nat) (term : Term) : Bool :=
  match term with
  | .ret v =>
    let (vr, o1) := loadVReg alloc v Reg.r0 #[]
    let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
    checkStraightBytesAt p rodataBase termPc retInsns &&
    wordAtEq p (termPc + totalSlotCount retInsns) (encodeRawWord 0x95 0 0 0 0)
  | .jmp tgt args =>
    match findBlock? f.blocks.toList tgt with
    | none => false
    | some tb => checkEdgeBytesLoaded p rodataBase alloc tb.params args termPc (blockPc tgt)
  | .br cond tBlk tArgs eBlk eArgs =>
    let (cr, o1) := loadVReg alloc cond Reg.r0 #[]
    checkStraightBytesAt p rodataBase termPc o1.toList &&
    checkCondBranchBytesLoaded p rodataBase f alloc blockPc (termPc + totalSlotCount o1.toList)
      .ne cr (.inr 0) tBlk tArgs eBlk eArgs
  | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    checkStraightBytesAt p rodataBase termPc o1.toList &&
    checkCondBranchBytesLoaded p rodataBase f alloc blockPc (termPc + totalSlotCount o1.toList)
      op.toJmpCond lr (.inr imm) tBlk tArgs eBlk eArgs
  | .brCmp op l r tBlk tArgs eBlk eArgs =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    checkStraightBytesAt p rodataBase termPc o2.toList &&
    checkCondBranchBytesLoaded p rodataBase f alloc blockPc (termPc + totalSlotCount o2.toList)
      op.toJmpCond lr (.inl rr) tBlk tArgs eBlk eArgs
  | .unreach => true

theorem checkTermBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {f : Func}
    {alloc : AllocResult} {blockPc : BlockId → Nat} {termPc : Nat} {term : Term}
    (h : checkTermBytesLoaded p rodataBase f alloc blockPc termPc term = true) :
    TermBytesLoaded p rodataBase f alloc blockPc termPc term := by
  cases term with
  | ret v =>
    unfold checkTermBytesLoaded at h; unfold TermBytesLoaded; dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    exact ⟨checkStraightBytesAt_sound _ _ h.1, wordAtEq_sound h.2⟩
  | jmp tgt args =>
    unfold checkTermBytesLoaded at h; unfold TermBytesLoaded; dsimp only at h ⊢
    cases hTB : findBlock? f.blocks.toList tgt with
    | none => rw [hTB] at h; cases h
    | some tb =>
      rw [hTB] at h; dsimp only at h
      exact ⟨tb, rfl, checkEdgeBytesLoaded_sound h⟩
  | br cond tBlk tArgs eBlk eArgs =>
    unfold checkTermBytesLoaded at h; unfold TermBytesLoaded; dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    exact ⟨checkStraightBytesAt_sound _ _ h.1, checkCondBranchBytesLoaded_sound h.2⟩
  | brCmpImm op l imm tBlk tArgs eBlk eArgs =>
    unfold checkTermBytesLoaded at h; unfold TermBytesLoaded; dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    exact ⟨checkStraightBytesAt_sound _ _ h.1, checkCondBranchBytesLoaded_sound h.2⟩
  | brCmp op l r tBlk tArgs eBlk eArgs =>
    unfold checkTermBytesLoaded at h; unfold TermBytesLoaded; dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    exact ⟨checkStraightBytesAt_sound _ _ h.1, checkCondBranchBytesLoaded_sound h.2⟩
  | unreach => trivial

def checkBlockBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (blockPc : BlockId → Nat) (blk : Block) : Bool :=
  match checkStmtListBytesLoaded p rodataBase f alloc funcEntryPc (blockPc blk.id) blk.stmts.toList with
  | none => false
  | some termPc => checkTermBytesLoaded p rodataBase f alloc blockPc termPc blk.term

theorem checkBlockBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {f : Func}
    {alloc : AllocResult} {funcEntryPc : String → Nat} {blockPc : BlockId → Nat} {blk : Block}
    (h : checkBlockBytesLoaded p rodataBase f alloc funcEntryPc blockPc blk = true) :
    BlockBytesLoaded p rodataBase f alloc funcEntryPc blockPc blk := by
  unfold checkBlockBytesLoaded at h
  cases hSt : checkStmtListBytesLoaded p rodataBase f alloc funcEntryPc (blockPc blk.id) blk.stmts.toList with
  | none => rw [hSt] at h; cases h
  | some termPc =>
    rw [hSt] at h
    exact ⟨termPc, checkStmtListBytesLoaded_sound _ _ _ hSt, checkTermBytesLoaded_sound h⟩

def checkFuncBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (blockPc : BlockId → Nat) : Bool :=
  let proMoves := (emitParallelLocMoves (entryPrologueMoveArray alloc f.params.toList) Reg.r0 Reg.r5 #[]).toList
  checkStraightBytesAt p rodataBase (funcEntryPc f.labelPrefix) proMoves &&
  (funcEntryPc f.labelPrefix + totalSlotCount proMoves == blockPc 0) &&
  alloc.orderedBlocks.toList.all (checkBlockBytesLoaded p rodataBase f alloc funcEntryPc blockPc)

theorem checkFuncBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {f : Func}
    {alloc : AllocResult} {funcEntryPc : String → Nat} {blockPc : BlockId → Nat}
    (h : checkFuncBytesLoaded p rodataBase f alloc funcEntryPc blockPc = true) :
    FuncBytesLoaded p rodataBase f alloc funcEntryPc blockPc := by
  unfold checkFuncBytesLoaded at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact {
    prologue_bytes := checkStraightBytesAt_sound _ _ h.1.1
    entry_to_b0 := h.1.2
    blocks_bytes := fun blk hb => checkBlockBytesLoaded_sound (h.2 blk hb)
  }

/-- **Decidable O(N) whole-program static bytecode layout verifier!** -/
def checkProgramBytesLoaded (p : Svm.Program) (rodataBase : UInt64) (prog : Program)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat) : Bool :=
  (p.version == .v3) &&
  (!p.stackGaps) &&
  (funcEntryPc prog.entry.labelPrefix == p.entryPc) &&
  checkFuncBytesLoaded p rodataBase prog.entry entryCert.alloc funcEntryPc (funcBlockPc prog.entry.labelPrefix) &&
  (List.zip helperCerts prog.helpers.toList).all (fun pair =>
    checkFuncBytesLoaded p rodataBase pair.2 pair.1.alloc funcEntryPc (funcBlockPc pair.2.labelPrefix))

/-- **Kernel Soundness of `checkProgramBytesLoaded`!** -/
theorem checkProgramBytesLoaded_sound {p : Svm.Program} {rodataBase : UInt64} {prog : Program}
    {entryCert : FuncCert} {helperCerts : List FuncCert}
    {funcEntryPc : String → Nat} {funcBlockPc : String → BlockId → Nat}
    (h : checkProgramBytesLoaded p rodataBase prog entryCert helperCerts funcEntryPc funcBlockPc = true) :
    ProgramBytesLoaded p rodataBase prog entryCert helperCerts funcEntryPc funcBlockPc := by
  unfold checkProgramBytesLoaded at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  exact {
    ver_v3 := h.1.1.1.1
    no_stack_gaps := h.1.1.1.2
    entry_pc_eq := h.1.1.2
    entry_loaded := checkFuncBytesLoaded_sound h.1.2
    helpers_loaded := fun hc hf hMem => checkFuncBytesLoaded_sound (h.2 (hc, hf) hMem)
  }

/-- Compute label PC map directly from a pre-peephole `Array Insn` (pure, total, kernel-transparent). -/
def buildLabelPcList (insns : List Insn) (pc : Nat := 0) : List (String × Nat) :=
  match insns with
  | [] => []
  | .label lbl :: rest => (lbl, pc) :: buildLabelPcList rest pc
  | i :: rest => buildLabelPcList rest (pc + i.slotCount)

def lookupLabelPc (lbls : List (String × Nat)) (name : String) : Nat :=
  match lbls.find? (fun p => p.1 == name) with
  | some (_, pc) => pc
  | none => 0

/-- Pre-peephole whole-program `Array Insn` matching `Driver.compileEntrypoint` before peephole. -/
def generateProgramPrePeephole (prog : Program) (entryCert : FuncCert) (helperCerts : List FuncCert) :
    Array Insn :=
  let init := generateFuncCodeWithAlloc prog.entry entryCert.alloc
  (List.zip helperCerts prog.helpers.toList).foldl
    (fun acc pair => acc ++ generateFuncCodeWithAlloc pair.2 pair.1.alloc) init

/-- Extract `(funcEntryPc, funcBlockPc)` directly from the pre-peephole label map! -/
def computeFuncEntryPc (prog : Program) (lbls : List (String × Nat)) (pfx : String) : Nat :=
  if pfx == prog.entry.labelPrefix then
    lookupLabelPc lbls (if prog.entry.isEntry then "entrypoint" else prog.entry.labelPrefix)
  else
    lookupLabelPc lbls pfx

def computeFuncBlockPc (prog : Program) (entryCert : FuncCert) (helperCerts : List FuncCert)
    (lbls : List (String × Nat)) (pfx : String) (bid : BlockId) : Nat :=
  if bid == 0 then
    let proSlots :=
      if pfx == prog.entry.labelPrefix then
        totalSlotCount (emitParallelLocMoves (entryPrologueMoveArray entryCert.alloc prog.entry.params.toList) Reg.r0 Reg.r5 #[]).toList
      else
        match (List.zip helperCerts prog.helpers.toList).find? (fun pair => pair.2.labelPrefix == pfx) with
        | some (hc, hf) =>
          totalSlotCount (emitParallelLocMoves (entryPrologueMoveArray hc.alloc hf.params.toList) Reg.r0 Reg.r5 #[]).toList
        | none => 0
    computeFuncEntryPc prog lbls pfx + proSlots
  else
    lookupLabelPc lbls s!"{pfx}bb{bid}"

/-! ### 3. Standard Solana v3 Memory Consistency (`WellFormedSvmMem`) -/

/-- Standard Solana sBPF v3 memory map invariants (no VAS growth, no stack gaps,
    region sizes fit within their 4 GiB address windows, and at most one contiguous
    input buffer starting at `vaddrOffset = 0`). Preserved by EVERY `Svm.Memory.store`! -/
structure WellFormedSvmMem (cfg : Svm.MemCfg) (m : Svm.Memory) : Prop where
  no_vas : cfg.vasAdjust = false
  no_gaps : cfg.stackGaps = false
  rodata_le : m.rodata.size ≤ 2 ^ 32
  stack_le : m.stack.size ≤ 2 ^ 32
  heap_le : m.heap.size ≤ 2 ^ 32
  input_wf : m.input.size = 0 ∨
    (m.input.size = 1 ∧ ∀ r, m.input[0]? = some r →
      r.vaddrOffset = 0 ∧ r.data.size ≤ r.addressSpaceReserved ∧ r.addressSpaceReserved ≤ 2 ^ 32)

theorem wellFormedSvmMem_growForWrite_eq {cfg : Svm.MemCfg} {m : Svm.Memory}
    (hWf : WellFormedSvmMem cfg m) (vaddr : UInt64) (sz : Nat) :
    m.growForWrite cfg vaddr sz = m := by
  unfold Svm.Memory.growForWrite
  simp [hWf.no_vas]

private theorem byteArray_get!_set! (b : ByteArray) (idx j : Nat) (v : UInt8) (hIdx : idx < b.size) :
    (b.set! idx v).get! j = if j = idx then v else b.get! j := by
  have hSz : (b.set! idx v).size = b.size := ByteArray.size_set! b idx v
  by_cases hEq : j = idx
  · subst hEq
    simp only [↓reduceIte, Svm.getByte_eq]
    rw [getElem!_pos (b.set! j v) j (by rw [hSz]; exact hIdx)]
    show (b.data.set! j v)[j]'(by rw [Array.size_set!]; exact hIdx) = v
    simp [Array.set!]
  · simp only [hEq, ↓reduceIte, Svm.getByte_eq]
    by_cases hj : j < b.size
    · rw [getElem!_pos (b.set! idx v) j (by rw [hSz]; exact hj), getElem!_pos b j hj]
      show (b.data.set! idx v)[j]'(by rw [Array.size_set!]; exact hj) = b.data[j]'hj
      simp only [Array.set!]
      rw [Array.getElem_setIfInBounds]
      · simp [Ne.symm hEq]
      · exact hj
    · rw [getElem!_neg (b.set! idx v) j (by rw [hSz]; exact hj), getElem!_neg b j hj]

private theorem storeLE_get! (b : ByteArray) (off val n j : Nat) (hFit : off + n ≤ b.size) :
    (Svm.storeLE b off val n).get! j =
      if off ≤ j ∧ j < off + n then UInt8.ofNat ((val / 256 ^ (j - off)) % 256) else b.get! j := by
  induction n generalizing b off val with
  | zero =>
    unfold Svm.storeLE
    rw [ite_eq_right]
    intro h; omega
  | succ n ih =>
    unfold Svm.storeLE
    rw [ih (b.set! off (UInt8.ofNat (val % 256))) (off + 1) (val / 256) (by rw [ByteArray.size_set!]; omega)]
    by_cases h1 : off + 1 ≤ j ∧ j < off + 1 + n
    · have h2 : off ≤ j ∧ j < off + (n + 1) := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have hSub : j - off = (j - (off + 1)) + 1 := by omega
      rw [hSub, Nat.pow_succ', Nat.div_div_eq_div_mul]
    · simp only [h1, ↓reduceIte]
      rw [byteArray_get!_set! b off j _ (by omega)]
      by_cases hEq : j = off
      · subst hEq
        have h2 : j ≤ j ∧ j < j + (n + 1) := by omega
        simp [h2]
      · have h2 : ¬(off ≤ j ∧ j < off + (n + 1)) := by omega
        simp [hEq, h2]

private theorem inputIdx_eq_zero_of_size_one (m : Svm.Memory) (h1 : m.input.size = 1) (off : Nat) :
    m.inputIdx off = 0 := by
  unfold Svm.Memory.inputIdx
  cases hA : m.input with
  | mk xs =>
    have hL : xs.length = 1 := by simpa [hA] using h1
    cases xs with
    | nil => simp at hL
    | cons r rs =>
      cases rs with
      | nil =>
        change (Array.findIdx? (fun r => decide (off < r.vaddrOffset + r.addressSpaceReserved)) #[r]).getD 0 = 0
        rw [Array.findIdx?, Array.findIdx?.loop]
        by_cases hC : off < r.vaddrOffset + r.addressSpaceReserved
        · simp [hC]
        · simp [hC]
          rw [Array.findIdx?.loop]
          simp
      | cons _ _ => simp at hL

private theorem ui64_shr_8k_toUInt8 (v : UInt64) (k : Nat) (hk : k < 8) :
    (v >>> UInt64.ofNat (8 * k)).toUInt8 = UInt8.ofNat ((v.toNat / 256 ^ k) % 256) := by
  have hPow : 256 ^ k = 2 ^ (8 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  have hMod : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by
    have : (UInt64.ofNat (8 * k)).toNat = 8 * k := Nat.mod_eq_of_lt (by omega)
    omega
  apply UInt8.toNat_inj.mp
  change ((v >>> UInt64.ofNat (8 * k)).toNat % 256) = ((v.toNat / 256 ^ k) % 256) % 256
  rw [Nat.mod_mod, UInt64.toNat_shiftRight, hMod, hPow]
  simp only [Nat.shiftRight_eq_div_pow]

private theorem writeByte_self (mem : UInt64 → UInt8) (a : UInt64) (b : UInt8) :
    writeByte mem a b a = b := by
  simp [writeByte]

private theorem writeByte_ne (mem : UInt64 → UInt8) (a x : UInt64) (b : UInt8) (h : x ≠ a) :
    writeByte mem a b x = mem x := by
  have hF : (x == a) = false := beq_false_of_ne h
  simp [writeByte, hF]

private theorem storeBytes_at_offset (mem : UInt64 → UInt8) (vaddr : UInt64) (sz : LeanSVM.SBPF.MemSize)
    (v : UInt64) (k : Nat) (hk : k < memSizeNat sz) :
    storeBytes mem vaddr sz v (vaddr + UInt64.ofNat k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  cases sz with
  | b1 =>
    have : k = 0 := by simp [memSizeNat] at hk; omega
    subst this; simp [storeBytes, writeByte]
  | b2 =>
    simp [memSizeNat] at hk
    match k with
    | 0 | 1 => simp [storeBytes, writeByte]
    | _ + 2 => omega
  | b4 =>
    simp [memSizeNat] at hk
    match k with
    | 0 | 1 | 2 | 3 => simp [storeBytes, writeByte]
    | _ + 4 => omega
  | b8 =>
    simp [memSizeNat] at hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [storeBytes, writeByte]
    | _ + 8 => omega

private theorem storeBytes_outside (mem : UInt64 → UInt8) (vaddr : UInt64) (sz : LeanSVM.SBPF.MemSize)
    (v a : UInt64) (hOut : ∀ k < memSizeNat sz, a ≠ vaddr + UInt64.ofNat k) :
    storeBytes mem vaddr sz v a = mem a := by
  have h0 : ∀ h : 0 < memSizeNat sz, a ≠ vaddr := fun h => by
    have := hOut 0 h; simpa using this
  cases sz with
  | b1 => simp [storeBytes, writeByte, beq_false_of_ne (h0 (by decide))]
  | b2 =>
    have h1 : a ≠ vaddr + 1 := hOut 1 (by decide)
    simp [storeBytes, writeByte, beq_false_of_ne h1, beq_false_of_ne (h0 (by decide))]
  | b4 =>
    have h3 : a ≠ vaddr + 3 := hOut 3 (by decide)
    have h2 : a ≠ vaddr + 2 := hOut 2 (by decide)
    have h1 : a ≠ vaddr + 1 := hOut 1 (by decide)
    simp [storeBytes, writeByte, beq_false_of_ne h3, beq_false_of_ne h2, beq_false_of_ne h1,
      beq_false_of_ne (h0 (by decide))]
  | b8 =>
    have h7 : a ≠ vaddr + 7 := hOut 7 (by decide)
    have h6 : a ≠ vaddr + 6 := hOut 6 (by decide)
    have h5 : a ≠ vaddr + 5 := hOut 5 (by decide)
    have h4 : a ≠ vaddr + 4 := hOut 4 (by decide)
    have h3 : a ≠ vaddr + 3 := hOut 3 (by decide)
    have h2 : a ≠ vaddr + 2 := hOut 2 (by decide)
    have h1 : a ≠ vaddr + 1 := hOut 1 (by decide)
    simp [storeBytes, writeByte, beq_false_of_ne h7, beq_false_of_ne h6, beq_false_of_ne h5,
      beq_false_of_ne h4, beq_false_of_ne h3, beq_false_of_ne h2, beq_false_of_ne h1,
      beq_false_of_ne (h0 (by decide))]

private theorem ui64_hi_lo_decomp (x : UInt64) :
    x.toNat = (x >>> 32).toNat * 2 ^ 32 + (x &&& 0xffffffff).toNat := by
  have hShr : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hAnd : (x &&& 0xffffffff).toNat = x.toNat % 2 ^ 32 := by
    have hMask : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod]
  rw [hShr, hAnd]
  exact (Nat.div_add_mod' x.toNat (2 ^ 32)).symm

private theorem ui64_lo_lt (x : UInt64) : (x &&& 0xffffffff).toNat < 2 ^ 32 := by
  have hMask : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem ui64_hi_lt (x : UInt64) : (x >>> 32).toNat < 2 ^ 32 := by
  have hShr : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [hShr]
  have := x.toNat_lt
  omega

private theorem ui64_add_small_hi_lo (x : UInt64) (k : Nat)
    (hNoCarry : (x &&& 0xffffffff).toNat + k < 2 ^ 32) :
    ((x + UInt64.ofNat k) >>> 32).toNat = (x >>> 32).toNat ∧
    ((x + UInt64.ofNat k) &&& 0xffffffff).toNat = (x &&& 0xffffffff).toNat + k := by
  have hDecomp := ui64_hi_lo_decomp x
  have hHi := ui64_hi_lt x
  have hK : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have hAdd : (x + UInt64.ofNat k).toNat = (x >>> 32).toNat * 2 ^ 32 + ((x &&& 0xffffffff).toNat + k) := by
    rw [UInt64.toNat_add, hK, Nat.mod_eq_of_lt (by omega)]
    omega
  have hShr : ((x + UInt64.ofNat k) >>> 32).toNat = (x + UInt64.ofNat k).toNat / 2 ^ 32 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hAnd : ((x + UInt64.ofNat k) &&& 0xffffffff).toNat = (x + UInt64.ofNat k).toNat % 2 ^ 32 := by
    have hMask : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod]
  rw [hShr, hAnd, hAdd]
  constructor
  · omega
  · omega

theorem wellFormedSvmMem_store_preserves {cfg : Svm.MemCfg} {m : Svm.Memory}
    (hWf : WellFormedSvmMem cfg m) (l : Svm.Loc) (n : Nat) (v : UInt64) :
    WellFormedSvmMem cfg (m.store l n v) := by
  unfold Svm.Memory.store Svm.Memory.setBytes Svm.storeLE64
  cases hR : l.region with
  | unmapped => exact hWf
  | rodata => exact hWf
  | stack =>
    exact { hWf with stack_le := by simp [Svm.storeLE_size]; exact hWf.stack_le }
  | heap =>
    exact { hWf with heap_le := by simp [Svm.storeLE_size]; exact hWf.heap_le }
  | input idx =>
    refine { hWf with input_wf := ?_ }
    rcases hWf.input_wf with h0 | ⟨h1, hR0⟩
    · left; simp [Array.size_modify, h0]
    · right
      refine ⟨by simp [Array.size_modify, h1], fun r hr => ?_⟩
      by_cases hIdx : idx = 0
      · subst hIdx
        have hEx : 0 < m.input.size := by omega
        have hGet0 : m.input[0]? = some (m.input[0]'hEx) := getElem?_pos m.input 0 hEx
        have hOld := hR0 (m.input[0]'hEx) hGet0
        simp only [Array.getElem?_modify, ↓reduceIte, hGet0, Option.map_some, Option.some.injEq] at hr
        rw [← hr]
        simp only [Svm.storeLE_size, Svm.Memory.bytes, hGet0, Option.map_some, Option.getD_some]
        exact hOld
      · have hMod : (m.input.modify idx (fun x => { x with data := Svm.storeLE (m.bytes (.input idx)) l.off v.toNat n }))[0]? =
            m.input[0]? := by
          rw [Array.getElem?_modify]
          simp [hIdx]
        rw [hMod] at hr
        exact hR0 r hr

private theorem translate_wf_spec {cfg : Svm.MemCfg} {m : Svm.Memory} (hWf : WellFormedSvmMem cfg m)
    (vaddr : UInt64) (sz : Nat) (hSzPos : 0 < sz) (write : Bool) (l : Svm.Loc)
    (hTr : m.translate cfg vaddr sz write = some l) :
    l.off = (vaddr &&& 0xffffffff).toNat ∧
    l.off + sz ≤ (m.bytes l.region).size ∧
    (m.bytes l.region).size ≤ 2 ^ 32 ∧
    (match l.region with
     | .rodata => (vaddr >>> 32).toNat = (if cfg.lowerRodata then 0 else 1) ∧ write = false
     | .stack => (vaddr >>> 32).toNat = 2
     | .heap => (vaddr >>> 32).toNat = 3
     | .input i => (vaddr >>> 32).toNat = 4 ∧ i = 0
     | .unmapped => False) := by
  unfold Svm.Memory.translate at hTr
  rw [hWf.no_gaps] at hTr
  dsimp only at hTr
  split at hTr
  · rename_i hReg
    by_cases hLR : cfg.lowerRodata = true
    · simp only [hLR, ↓reduceIte] at hTr
      cases write with
      | true =>
        simp only [↓reduceIte] at hTr
        have hN : ¬(sz ≤ 0 - min (vaddr &&& 0xffffffff).toNat 0) := by omega
        simp only [hN, ↓reduceIte] at hTr; cases hTr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hTr
        split at hTr
        · rename_i hLe; injection hTr with hL; subst hL
          exact ⟨rfl, by simp only [Svm.Memory.bytes]; omega, hWf.rodata_le, by simp [hLR, hReg]⟩
        · cases hTr
    · have hLRF : cfg.lowerRodata = false := Bool.eq_false_iff.mpr hLR
      simp only [hLRF, Bool.false_eq_true, ↓reduceIte] at hTr
      have hN : ¬(sz ≤ 0 - min (vaddr &&& 0xffffffff).toNat 0) := by omega
      simp only [hN, ↓reduceIte] at hTr; cases hTr
  · rename_i hReg
    by_cases hLR : cfg.lowerRodata = true
    · simp only [hLR, ↓reduceIte] at hTr
      have hN : ¬(sz ≤ 0 - min (vaddr &&& 0xffffffff).toNat 0) := by omega
      simp only [hN, ↓reduceIte] at hTr; cases hTr
    · have hLRF : cfg.lowerRodata = false := Bool.eq_false_iff.mpr hLR
      simp only [hLRF, Bool.false_eq_true, ↓reduceIte] at hTr
      cases write with
      | true =>
        simp only [↓reduceIte] at hTr
        have hN : ¬(sz ≤ 0 - min (vaddr &&& 0xffffffff).toNat 0) := by omega
        simp only [hN, ↓reduceIte] at hTr; cases hTr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hTr
        split at hTr
        · rename_i hLe; injection hTr with hL; subst hL
          exact ⟨rfl, by simp only [Svm.Memory.bytes]; omega, hWf.rodata_le, by simp [hLRF, hReg]⟩
        · cases hTr
  · rename_i hReg
    simp only [Bool.false_eq_true, ↓reduceIte] at hTr
    split at hTr
    · rename_i hLe; injection hTr with hL; subst hL
      exact ⟨rfl, by simp only [Svm.Memory.bytes]; omega, hWf.stack_le, hReg⟩
    · cases hTr
  · rename_i hReg
    split at hTr
    · rename_i hLe; injection hTr with hL; subst hL
      exact ⟨rfl, by simp only [Svm.Memory.bytes]; omega, hWf.heap_le, hReg⟩
    · cases hTr
  · rename_i hReg
    rcases hWf.input_wf with h0 | ⟨h1, hR0⟩
    · have hNone : m.input[m.inputIdx (vaddr &&& 0xffffffff).toNat]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [hNone] at hTr; cases hTr
    · have hIdx0 : m.inputIdx (vaddr &&& 0xffffffff).toNat = 0 := inputIdx_eq_zero_of_size_one m h1 _
      rw [hIdx0] at hTr
      have hEx : 0 < m.input.size := by omega
      have hGet : m.input[0]? = some (m.input[0]'hEx) := getElem?_pos m.input 0 hEx
      rw [hGet] at hTr; dsimp only at hTr
      have hr := hR0 (m.input[0]'hEx) hGet
      split at hTr
      · cases hTr
      · split at hTr
        · cases hTr
        · injection hTr with hL; subst hL
          refine ⟨by simp [hr.1], ?_, ?_, hReg, rfl⟩
          · simp only [Svm.Memory.bytes, hGet, Option.map_some, Option.getD_some, hr.1, Nat.sub_zero]
            omega
          · simp only [Svm.Memory.bytes, hGet, Option.map_some, Option.getD_some]
            exact Nat.le_trans hr.2.1 hr.2.2
  · have hN : ¬(sz ≤ 0 - min (vaddr &&& 0xffffffff).toNat 0) := by omega
    simp only [hN, ↓reduceIte] at hTr; cases hTr

theorem translate_single_byte {cfg : Svm.MemCfg} {m : Svm.Memory} (hWf : WellFormedSvmMem cfg m)
    (vaddr : UInt64) (sz k : Nat) (hk : k < sz) (l : Svm.Loc)
    (hTr : m.translate cfg vaddr sz false = some l) :
    m.translate cfg (vaddr + UInt64.ofNat k) 1 false = some ⟨l.region, l.off + k⟩ := by
  have hSpec := translate_wf_spec hWf vaddr sz (by omega) false l hTr
  have hNoCarry : (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32 := by omega
  have hHL := ui64_add_small_hi_lo vaddr k hNoCarry
  unfold Svm.Memory.translate
  rw [hWf.no_gaps, hHL.1, hHL.2]
  cases hR : l.region with
  | unmapped => rw [hR] at hSpec; exact False.elim hSpec.2.2.2
  | rodata =>
    rw [hR] at hSpec
    rcases hSpec with ⟨hOff, hFit, _, hReg, _⟩
    simp only [Svm.Memory.bytes] at hFit
    by_cases hLR : cfg.lowerRodata = true
    · simp only [hLR, ↓reduceIte] at hReg
      rw [hReg]; dsimp only
      have hAnd : (vaddr &&& 0xffffffff).toNat = vaddr.toNat &&& 4294967295 := rfl
      simp [hLR, hOff]; omega
    · have hLRF : cfg.lowerRodata = false := Bool.eq_false_iff.mpr hLR
      simp only [hLRF, Bool.false_eq_true, ↓reduceIte] at hReg
      rw [hReg]; dsimp only
      have hAnd : (vaddr &&& 0xffffffff).toNat = vaddr.toNat &&& 4294967295 := rfl
      simp [hLRF, hOff]; omega
  | stack =>
    rw [hR] at hSpec
    rcases hSpec with ⟨hOff, hFit, _, hReg⟩
    simp only [Svm.Memory.bytes] at hFit
    rw [hReg]; dsimp only
    have hAnd : (vaddr &&& 0xffffffff).toNat = vaddr.toNat &&& 4294967295 := rfl
    simp [hOff]; omega
  | heap =>
    rw [hR] at hSpec
    rcases hSpec with ⟨hOff, hFit, _, hReg⟩
    simp only [Svm.Memory.bytes] at hFit
    rw [hReg]; dsimp only
    have hAnd : (vaddr &&& 0xffffffff).toNat = vaddr.toNat &&& 4294967295 := rfl
    simp [hOff]; omega
  | input idx =>
    rw [hR] at hSpec
    rcases hSpec with ⟨hOff, hFit, _, hReg, hIdx0⟩
    subst hIdx0
    rcases hWf.input_wf with h0 | ⟨h1, hR0⟩
    · have hN0 : m.input[0]? = none := Array.getElem?_eq_none (by omega)
      simp only [Svm.Memory.bytes, hN0, Option.map_none, Option.getD_none, ByteArray.size_empty] at hFit
      omega
    · have hEx : 0 < m.input.size := by omega
      have hGet : m.input[0]? = some (m.input[0]'hEx) := getElem?_pos m.input 0 hEx
      have hr := hR0 _ hGet
      simp only [Svm.Memory.bytes, hGet, Option.map_some, Option.getD_some] at hFit
      have hIdxEq : m.inputIdx ((vaddr &&& 0xffffffff).toNat + k) = 0 := inputIdx_eq_zero_of_size_one m h1 _
      rw [hReg]; dsimp only
      rw [hIdxEq, hGet]; dsimp only
      have hAnd : (vaddr &&& 0xffffffff).toNat = vaddr.toNat &&& 4294967295 := rfl
      simp [hr.1, hOff]; omega

private theorem nat_lor_shift_add_st (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  have hsh : b <<< k = b * 2 ^ k := Nat.shiftLeft_eq b k
  rw [hsh]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hik : i < k
  · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hik)]
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    have hdiv1 : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      have hre : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by rw [hpow]; ac_rfl
      rw [hre, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
    have hdiv2 : (b * 2 ^ k) / 2 ^ i = b * 2 ^ (k - i) := by
      have hre : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by rw [hpow]; ac_rfl
      rw [hre, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
    have hmod1 : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    have hmod2 : (b * 2 ^ (k - i)) % 2 = 0 := by
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, hdiv1, hdiv2, hmod1, hmod2]
    simp
  · have hge : k ≤ i := Nat.le_of_not_lt hik
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    have hmul : (b * 2 ^ k).testBit i = b.testBit (i - k) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [hge]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [ha0, hmul, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, hdiv]

theorem loadBytes_from_bytes (mem : UInt64 → UInt8) (b : ByteArray) (va : UInt64)
    (off : Nat) (sz : LeanSVM.SBPF.MemSize)
    (hBytes : ∀ k < memSizeNat sz, mem (va + UInt64.ofNat k) = b.get! (off + k)) :
    loadBytes mem va sz = Svm.loadLE64 b off (toSvmMemSz sz).bytes := by
  have hSh64 : ∀ (x : UInt8) (s : Nat), s ≤ 56 → (x.toUInt64 <<< UInt64.ofNat s).toNat = x.toNat <<< s := by
    intro x s hs
    have hS : (UInt64.ofNat s).toNat % 64 = s := by
      have : (UInt64.ofNat s).toNat = s := Nat.mod_eq_of_lt (by omega)
      omega
    rw [UInt64.toNat_shiftLeft, hS, Nat.shiftLeft_eq]
    have hB : x.toUInt64.toNat = x.toNat := rfl
    rw [hB, Nat.mod_eq_of_lt (by
      have hx := x.toNat_lt
      have hp : 2 ^ s ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hs
      have h1 : x.toNat * 2 ^ s < 256 * 2 ^ s := Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))
      have h2 : 256 * 2 ^ s ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_left 256 hp
      have h3 : 256 * 2 ^ 56 = 2 ^ 64 := by decide
      omega)]
    exact (Nat.shiftLeft_eq x.toNat s).symm
  have hZ0 : va + UInt64.ofNat 0 = va := by simp
  cases sz with
  | b1 =>
    have h0 : mem va = b.get! off := by simpa [hZ0] using hBytes 0 (by decide)
    apply UInt64.toNat_inj.mp
    simp only [loadBytes, toSvmMemSz, Svm.MemSz.bytes, Svm.loadLE64, Svm.loadLE, h0]
    have hB0 : (b.get! off).toUInt64.toNat = (b.get! off).toNat := rfl
    have hO : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
    rw [hB0, hO]; have := (b.get! off).toNat_lt; omega
  | b2 =>
    have h0 : mem va = b.get! off := by simpa [hZ0] using hBytes 0 (by decide)
    have h1 : mem (va + 1) = b.get! (off + 1) := hBytes 1 (by decide)
    apply UInt64.toNat_inj.mp
    simp only [loadBytes, toSvmMemSz, Svm.MemSz.bytes, Svm.loadLE64, Svm.loadLE, h0, h1, UInt64.toNat_or]
    rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hSh64 _ 8 (by decide)]
    have hb0 : (b.get! off).toUInt64.toNat = (b.get! off).toNat := rfl
    rw [hb0, nat_lor_shift_add_st _ _ 8 (b.get! off).toNat_lt]
    have hO : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
    rw [hO]
    have t0 := (b.get! off).toNat_lt; have t1 := (b.get! (off + 1)).toNat_lt
    have : 2 ^ 8 = 256 := by decide
    have : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  | b4 =>
    have h0 : mem va = b.get! off := by simpa [hZ0] using hBytes 0 (by decide)
    have h1 : mem (va + 1) = b.get! (off + 1) := hBytes 1 (by decide)
    have h2 : mem (va + 2) = b.get! (off + 2) := hBytes 2 (by decide)
    have h3 : mem (va + 3) = b.get! (off + 3) := hBytes 3 (by decide)
    apply UInt64.toNat_inj.mp
    simp only [loadBytes, toSvmMemSz, Svm.MemSz.bytes, Svm.loadLE64, Svm.loadLE, h0, h1, h2, h3, UInt64.toNat_or]
    rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, show (16 : UInt64) = UInt64.ofNat 16 from rfl,
        show (24 : UInt64) = UInt64.ofNat 24 from rfl,
        hSh64 _ 8 (by decide), hSh64 _ 16 (by decide), hSh64 _ 24 (by decide)]
    have hb0 : (b.get! off).toUInt64.toNat = (b.get! off).toNat := rfl
    rw [hb0]
    have t0 := (b.get! off).toNat_lt; have t1 := (b.get! (off + 1)).toNat_lt
    have t2 := (b.get! (off + 2)).toNat_lt; have t3 := (b.get! (off + 3)).toNat_lt
    have p8 : 2 ^ 8 = 256 := by decide
    have p16 : 2 ^ 16 = 65536 := by decide
    have p24 : 2 ^ 24 = 16777216 := by decide
    have p64 : 2 ^ 64 = 18446744073709551616 := by decide
    rw [nat_lor_shift_add_st _ _ 8 (by omega), nat_lor_shift_add_st _ _ 16 (by omega),
        nat_lor_shift_add_st _ _ 24 (by omega)]
    have hO : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
    rw [hO]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  | b8 =>
    have h0 : mem va = b.get! off := by simpa [hZ0] using hBytes 0 (by decide)
    have h1 : mem (va + 1) = b.get! (off + 1) := hBytes 1 (by decide)
    have h2 : mem (va + 2) = b.get! (off + 2) := hBytes 2 (by decide)
    have h3 : mem (va + 3) = b.get! (off + 3) := hBytes 3 (by decide)
    have h4 : mem (va + 4) = b.get! (off + 4) := hBytes 4 (by decide)
    have h5 : mem (va + 5) = b.get! (off + 5) := hBytes 5 (by decide)
    have h6 : mem (va + 6) = b.get! (off + 6) := hBytes 6 (by decide)
    have h7 : mem (va + 7) = b.get! (off + 7) := hBytes 7 (by decide)
    apply UInt64.toNat_inj.mp
    simp only [loadBytes, toSvmMemSz, Svm.MemSz.bytes, Svm.loadLE64, Svm.loadLE,
      h0, h1, h2, h3, h4, h5, h6, h7, UInt64.toNat_or]
    rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, show (16 : UInt64) = UInt64.ofNat 16 from rfl,
        show (24 : UInt64) = UInt64.ofNat 24 from rfl, show (32 : UInt64) = UInt64.ofNat 32 from rfl,
        show (40 : UInt64) = UInt64.ofNat 40 from rfl, show (48 : UInt64) = UInt64.ofNat 48 from rfl,
        show (56 : UInt64) = UInt64.ofNat 56 from rfl,
        hSh64 _ 8 (by decide), hSh64 _ 16 (by decide), hSh64 _ 24 (by decide),
        hSh64 _ 32 (by decide), hSh64 _ 40 (by decide), hSh64 _ 48 (by decide), hSh64 _ 56 (by decide)]
    have hb0 : (b.get! off).toUInt64.toNat = (b.get! off).toNat := rfl
    rw [hb0]
    have t0 := (b.get! off).toNat_lt; have t1 := (b.get! (off + 1)).toNat_lt
    have t2 := (b.get! (off + 2)).toNat_lt; have t3 := (b.get! (off + 3)).toNat_lt
    have t4 := (b.get! (off + 4)).toNat_lt; have t5 := (b.get! (off + 5)).toNat_lt
    have t6 := (b.get! (off + 6)).toNat_lt; have t7 := (b.get! (off + 7)).toNat_lt
    have p8 : 2 ^ 8 = 256 := by decide
    have p16 : 2 ^ 16 = 65536 := by decide
    have p24 : 2 ^ 24 = 16777216 := by decide
    have p32 : 2 ^ 32 = 4294967296 := by decide
    have p40 : 2 ^ 40 = 1099511627776 := by decide
    have p48 : 2 ^ 48 = 281474976710656 := by decide
    have p56 : 2 ^ 56 = 72057594037927936 := by decide
    have p64 : 2 ^ 64 = 18446744073709551616 := by decide
    rw [nat_lor_shift_add_st _ _ 8 (by omega), nat_lor_shift_add_st _ _ 16 (by omega),
        nat_lor_shift_add_st _ _ 24 (by omega), nat_lor_shift_add_st _ _ 32 (by omega),
        nat_lor_shift_add_st _ _ 40 (by omega), nat_lor_shift_add_st _ _ 48 (by omega),
        nat_lor_shift_add_st _ _ 56 (by omega)]
    have hO : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
    rw [hO]; simp only [Nat.add_assoc, Nat.reduceAdd]; omega

private theorem mem_bytes_setBytes_eq (m : Svm.Memory) (r1 r2 : Svm.RegionId) (b : ByteArray)
    (hWritable : r1 ≠ .unmapped ∧ r1 ≠ .rodata)
    (hIn : ∀ i, r1 = .input i → i < m.input.size) :
    (m.setBytes r1 b).bytes r2 = if r2 = r1 then b else m.bytes r2 := by
  cases r1 with
  | unmapped => exact False.elim (hWritable.1 rfl)
  | rodata => exact False.elim (hWritable.2 rfl)
  | stack => cases r2 <;> simp [Svm.Memory.setBytes, Svm.Memory.bytes]
  | heap => cases r2 <;> simp [Svm.Memory.setBytes, Svm.Memory.bytes]
  | input i =>
    cases r2 with
    | unmapped | rodata | stack | heap => simp [Svm.Memory.setBytes, Svm.Memory.bytes]
    | input j =>
      simp only [Svm.Memory.setBytes, Svm.Memory.bytes, Svm.RegionId.input.injEq]
      by_cases hij : j = i
      · subst hij
        have hLt := hIn j rfl
        have hGet : m.input[j]? = some (m.input[j]'hLt) := getElem?_pos m.input j hLt
        simp [Array.getElem?_modify, hGet]
      · simp [Array.getElem?_modify, hij, Ne.symm hij]

/-- **Core Load-After-Store Theorem for `WellFormedSvmMem`**:
    Storing `sz` bytes into `Svm.Memory` at translated location `l` updates EVERY valid
    subsequent `Svm.Memory.load` bit-for-bit identically to `LeanSVM`'s `storeBytes`! -/
theorem wellFormedSvmMem_store_loads_eq {p : Svm.Program} {mst : MachState} {m : Svm.Machine}
    (hRef : MachRefinesSvm p mst m) (hWf : WellFormedSvmMem p.memCfg m.mem)
    (vaddr : UInt64) (sz : LeanSVM.SBPF.MemSize) (val : UInt64) (l : Svm.Loc)
    (hTr : m.mem.translate p.memCfg vaddr (toSvmMemSz sz).bytes true = some l) :
    ∀ (sz' : LeanSVM.SBPF.MemSize) (va' : UInt64) (l' : Svm.Loc),
      (m.mem.store l (toSvmMemSz sz).bytes val).translate p.memCfg va' (toSvmMemSz sz').bytes false = some l' →
      loadBytes (storeBytes mst.mem vaddr sz val) va' sz' =
        (m.mem.store l (toSvmMemSz sz).bytes val).load l' (toSvmMemSz sz').bytes := by
  have hSzEq : (toSvmMemSz sz).bytes = memSizeNat sz := by cases sz <;> rfl
  have hSzPos : 0 < (toSvmMemSz sz).bytes := by cases sz <;> decide
  have hSpec := translate_wf_spec hWf vaddr (toSvmMemSz sz).bytes hSzPos true l hTr
  have hWf' := wellFormedSvmMem_store_preserves hWf l (toSvmMemSz sz).bytes val
  have hWr : l.region ≠ .unmapped ∧ l.region ≠ .rodata := by
    cases hR : l.region <;> rw [hR] at hSpec
    · exact False.elim hSpec.2.2.2
    · exact False.elim (by cases hSpec.2.2.2.2)
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  have hInLt : ∀ i, l.region = .input i → i < m.mem.input.size := by
    intro i hR; rw [hR] at hSpec
    rcases hWf.input_wf with h0 | ⟨h1, _⟩
    · have hN : m.mem.input[i]? = none := Array.getElem?_eq_none (by omega)
      simp only [Svm.Memory.bytes, hN, Option.map_none, Option.getD_none, ByteArray.size_empty] at hSpec
      omega
    · omega
  -- Helper: translating in `m.mem.store l ...` implies translating the SAME `l'` in `m.mem` (since store preserves sizes!)
  have hTrBack : ∀ (va1 : UInt64) (n : Nat) (hn : 0 < n) (l1 : Svm.Loc),
      (m.mem.store l (toSvmMemSz sz).bytes val).translate p.memCfg va1 n false = some l1 →
      m.mem.translate p.memCfg va1 n false = some l1 := by
    intro va1 n hn l1 hT1
    have hSzSame : ∀ r, ((m.mem.store l (toSvmMemSz sz).bytes val).bytes r).size = (m.mem.bytes r).size := by
      intro r; unfold Svm.Memory.store
      rw [mem_bytes_setBytes_eq m.mem l.region r _ hWr hInLt]
      by_cases hr : r = l.region
      · subst hr; simp [Svm.storeLE64, Svm.storeLE_size]
      · simp [hr]
    have hSp1 := translate_wf_spec hWf' va1 n hn false l1 hT1
    rw [hSzSame] at hSp1
    unfold Svm.Memory.translate
    rw [hWf.no_gaps]
    have hAnd1 : (va1 &&& 0xffffffff).toNat = va1.toNat &&& 4294967295 := rfl
    cases l1 with
    | mk r1 off1 =>
      dsimp only at hSp1
      cases r1 with
      | unmapped => exact False.elim hSp1.2.2.2
      | rodata =>
        rcases hSp1 with ⟨hOff1, hFit1, _, hReg1, _⟩
        simp only [Svm.Memory.bytes] at hFit1
        by_cases hLR : p.memCfg.lowerRodata = true
        · simp only [hLR, ↓reduceIte] at hReg1
          rw [hReg1]; simp [hLR]; refine ⟨by omega, hOff1.symm⟩
        · have hLRF : p.memCfg.lowerRodata = false := Bool.eq_false_iff.mpr hLR
          simp only [hLRF, Bool.false_eq_true, ↓reduceIte] at hReg1
          rw [hReg1]; simp [hLRF]; refine ⟨by omega, hOff1.symm⟩
      | stack =>
        rcases hSp1 with ⟨hOff1, hFit1, _, hReg1⟩
        simp only [Svm.Memory.bytes] at hFit1; rw [hReg1]
        simp; refine ⟨by omega, hOff1.symm⟩
      | heap =>
        rcases hSp1 with ⟨hOff1, hFit1, _, hReg1⟩
        simp only [Svm.Memory.bytes] at hFit1; rw [hReg1]
        simp; refine ⟨by omega, hOff1.symm⟩
      | input idx =>
        rcases hSp1 with ⟨hOff1, hFit1, _, hReg1, hIdx0⟩; subst hIdx0
        rcases hWf.input_wf with h0 | ⟨h1, hR0⟩
        · have hN : m.mem.input[0]? = none := Array.getElem?_eq_none (by omega)
          simp only [Svm.Memory.bytes, hN, Option.map_none, Option.getD_none, ByteArray.size_empty] at hFit1
          omega
        · have hEx : 0 < m.mem.input.size := by omega
          have hGet : m.mem.input[0]? = some (m.mem.input[0]'hEx) := getElem?_pos m.mem.input 0 hEx
          have hr := hR0 _ hGet
          simp only [Svm.Memory.bytes, hGet, Option.map_some, Option.getD_some] at hFit1
          have hIdxEq : m.mem.inputIdx (va1 &&& 0xffffffff).toNat = 0 :=
            inputIdx_eq_zero_of_size_one m.mem h1 _
          rw [hReg1]; dsimp only; rw [hIdxEq, hGet]; dsimp only
          simp [hr.1]; refine ⟨by omega, hOff1.symm⟩
  intro sz' va' l' hTr'
  have hSz'Eq : (toSvmMemSz sz').bytes = memSizeNat sz' := by cases sz' <;> rfl
  have hSz'Pos : 0 < (toSvmMemSz sz').bytes := by cases sz' <;> decide
  have hSpec' := translate_wf_spec hWf' va' (toSvmMemSz sz').bytes hSz'Pos false l' hTr'
  have hTrOrig := hTrBack va' (toSvmMemSz sz').bytes hSz'Pos l' hTr'
  unfold Svm.Memory.load
  apply loadBytes_from_bytes
  intro k hk
  have hkBytes : k < (toSvmMemSz sz').bytes := by omega
  have hByteTrOrig := translate_single_byte hWf va' (toSvmMemSz sz').bytes k hkBytes l' hTrOrig
  have hByteOrigEq : mst.mem (va' + UInt64.ofNat k) = (m.mem.bytes l'.region).get! (l'.off + k) := by
    have hL1 := hRef.loads_eq .b1 (va' + UInt64.ofNat k) ⟨l'.region, l'.off + k⟩ hByteTrOrig
    simp only [loadBytes, toSvmMemSz, Svm.MemSz.bytes, Svm.Memory.load, Svm.loadLE64, Svm.loadLE] at hL1
    apply UInt8.toNat_inj.mp
    have hT := congrArg UInt64.toNat hL1
    have hLt1 := (mst.mem (va' + UInt64.ofNat k)).toNat_lt
    have hLt2 := ((m.mem.bytes l'.region).get! (l'.off + k)).toNat_lt
    change (mst.mem (va' + UInt64.ofNat k)).toNat = (((m.mem.bytes l'.region).get! (l'.off + k)).toNat + 256 * 0) % 2 ^ 64 at hT
    omega
  -- Now compare `l'.region` vs `l.region`!
  unfold Svm.Memory.store
  rw [mem_bytes_setBytes_eq m.mem l.region l'.region _ hWr hInLt]
  have hNoCarry' : (va' &&& 0xffffffff).toNat + k < 2 ^ 32 := by omega
  have hHL' := ui64_add_small_hi_lo va' k hNoCarry'
  by_cases hRegEq : l'.region = l.region
  · simp only [hRegEq, ↓reduceIte, Svm.storeLE64]
    rw [storeLE_get! (m.mem.bytes l.region) l.off val.toNat (toSvmMemSz sz).bytes (l'.off + k) hSpec.2.1]
    have hHiSame : (va' >>> 32).toNat = (vaddr >>> 32).toNat := by
      rw [hRegEq] at hSpec'
      cases hR : l.region <;> rw [hR] at hSpec hSpec'
      · exact False.elim hSpec.2.2.2
      · exact hSpec'.2.2.2.1.trans hSpec.2.2.2.1.symm
      · exact hSpec'.2.2.2.trans hSpec.2.2.2.symm
      · exact hSpec'.2.2.2.trans hSpec.2.2.2.symm
      · exact hSpec'.2.2.2.1.trans hSpec.2.2.2.1.symm
    by_cases hInRange : l.off ≤ l'.off + k ∧ l'.off + k < l.off + (toSvmMemSz sz).bytes
    · simp only [hInRange, and_self, ↓reduceIte]
      let d := l'.off + k - l.off
      have hdLt : d < memSizeNat sz := by omega
      have hNoCarryD : (vaddr &&& 0xffffffff).toNat + d < 2 ^ 32 := by omega
      have hHLD := ui64_add_small_hi_lo vaddr d hNoCarryD
      have hAddrEq : va' + UInt64.ofNat k = vaddr + UInt64.ofNat d := by
        apply UInt64.toNat_inj.mp
        rw [ui64_hi_lo_decomp (va' + UInt64.ofNat k), ui64_hi_lo_decomp (vaddr + UInt64.ofNat d),
            hHL'.1, hHL'.2, hHLD.1, hHLD.2, hHiSame]
        omega
      rw [hAddrEq, storeBytes_at_offset mst.mem vaddr sz val d hdLt]
      exact ui64_shr_8k_toUInt8 val d (by cases sz <;> simp [memSizeNat] at hdLt <;> omega)
    · simp only [hInRange, ↓reduceIte]
      rw [storeBytes_outside mst.mem vaddr sz val (va' + UInt64.ofNat k)]
      · rw [← hRegEq]; exact hByteOrigEq
      · intro d hd hEq
        have hNoCarryD : (vaddr &&& 0xffffffff).toNat + d < 2 ^ 32 := by omega
        have hHLD := ui64_add_small_hi_lo vaddr d hNoCarryD
        have hLoEq : ((va' + UInt64.ofNat k) &&& 0xffffffff).toNat = ((vaddr + UInt64.ofNat d) &&& 0xffffffff).toNat :=
          congrArg (fun x : UInt64 => (x &&& 0xffffffff).toNat) hEq
        rw [hHL'.2, hHLD.2] at hLoEq
        omega
  · simp only [hRegEq, ↓reduceIte]
    have hHiNe : (va' >>> 32).toNat ≠ (vaddr >>> 32).toNat := by
      cases hR1 : l'.region with
      | unmapped => rw [hR1] at hSpec'; exact False.elim hSpec'.2.2.2
      | rodata =>
        rw [hR1] at hSpec'
        have hRoHi : (va' >>> 32).toNat = 0 ∨ (va' >>> 32).toNat = 1 := by
          have h := hSpec'.2.2.2.1
          by_cases hLR : p.memCfg.lowerRodata = true
          · simp [hLR] at h; exact Or.inl h
          · simp [hLR] at h; exact Or.inr h
        cases hR2 : l.region <;> rw [hR2] at hSpec
        · exact False.elim hSpec.2.2.2
        · exact False.elim (by cases hSpec.2.2.2.2)
        · have := hSpec.2.2.2; rcases hRoHi with h | h <;> omega
        · have := hSpec.2.2.2; rcases hRoHi with h | h <;> omega
        · have := hSpec.2.2.2.1; rcases hRoHi with h | h <;> omega
      | stack =>
        rw [hR1] at hSpec'
        cases hR2 : l.region <;> rw [hR2] at hSpec
        · exact False.elim hSpec.2.2.2
        · exact False.elim (by cases hSpec.2.2.2.2)
        · exact False.elim (hRegEq (by rw [hR1, hR2]))
        · omega
        · have := hSpec.2.2.2.1; omega
      | heap =>
        rw [hR1] at hSpec'
        cases hR2 : l.region <;> rw [hR2] at hSpec
        · exact False.elim hSpec.2.2.2
        · exact False.elim (by cases hSpec.2.2.2.2)
        · omega
        · exact False.elim (hRegEq (by rw [hR1, hR2]))
        · have := hSpec.2.2.2.1; omega
      | input i1 =>
        rw [hR1] at hSpec'
        cases hR2 : l.region <;> rw [hR2] at hSpec
        · exact False.elim hSpec.2.2.2
        · exact False.elim (by cases hSpec.2.2.2.2)
        · have := hSpec'.2.2.2.1; omega
        · have := hSpec'.2.2.2.1; omega
        · exact False.elim (hRegEq (by rw [hR1, hR2, hSpec'.2.2.2.2, hSpec.2.2.2.2]))
    rw [storeBytes_outside mst.mem vaddr sz val (va' + UInt64.ofNat k)]
    · exact hByteOrigEq
    · intro d hd hEq
      have hNoCarryD : (vaddr &&& 0xffffffff).toNat + d < 2 ^ 32 := by omega
      have hHLD := ui64_add_small_hi_lo vaddr d hNoCarryD
      have hShrEq : ((va' + UInt64.ofNat k) >>> 32).toNat = ((vaddr + UInt64.ofNat d) >>> 32).toNat :=
        congrArg (fun x : UInt64 => (x >>> 32).toNat) hEq
      rw [hHL'.1, hHLD.1] at hShrEq
      exact hHiNe hShrEq

/-! ### 4. Fault-Exclusion Straight-Line Step Lemma (`straightBytesAt_refines_svm_exit`) -/

private theorem svm_run_exit_cu_pos {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ) (sFinal : Svm.VmState) (envFinal : σ)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    0 < cu := by
  cases cu with
  | zero => simp [Svm.run, Svm.runFuel, Svm.step] at hRun
  | succ _ => exact Nat.zero_lt_succ _

private theorem svm_run_unfold_step {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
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

/-- **Single-Instruction Fault-Exclusion Step Lemma**:
    Given ONLY the static bytecode presence `InsnBytesAt p mst.rodataBase m.pc insn`,
    `MachRefinesSvm p mst m`, `WellFormedSvmMem p.memCfg m.mem`, AND any halting execution
    `Svm.run p h { toMachine := m, cu } env = .exit sFinal envFinal`:
    fault-exclusion AUTOMATICALLY rules out CU exhaustion, div-by-0, and OOB memory faults,
    forcing `Svm.run` to step `insn` into `m'` with `MachRefinesSvm p (execInsn insn mst) m'`,
    `WellFormedSvmMem p.memCfg m'.mem`, `m'.pc = m.pc + insn.slotCount`, and `m'.frames = m.frames`! -/
private theorem ofWord_enc_off0_st (opc dst src : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) (hs : src.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst src 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨src.toNat, hs⟩, off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst src 0 imm hd hs

private theorem ofWord_enc_src0_off0_st (opc dst : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩, off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 0 imm hd (by decide)

private theorem ofWord_enc_src0_st (opc dst : UInt8) (off : Int16) (imm : UInt32)
    (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 off imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩, off := off.toUInt16, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 off imm hd (by decide)

theorem insnBytesAt_step_of_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ) (insn : Insn)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hBytes : InsnBytesAt p mst.rodataBase m.pc insn)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    ∃ (cu' : Nat) (m' : Svm.Machine),
      Svm.run p h { toMachine := m', cu := cu' } env = .exit sFinal envFinal ∧
      m'.pc = m.pc + insn.slotCount ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execInsn insn mst) m' ∧
      WellFormedSvmMem p.memCfg m'.mem := by
  have hVer := hRef.ver_v3
  have hFromSafe : ∀ (hNonLbl : ∀ lbl, insn ≠ .label lbl) (cu' : Nat) (hCu : cu = cu' + 1)
      (hSafe : SafeStraightInsn p mst m insn)
      (hMemWf : ∀ m', Svm.step p { toMachine := m, cu := cu' + 1 } = .next { toMachine := m', cu := cu' } →
        WellFormedSvmMem p.memCfg m'.mem ∧ m'.frames = m.frames),
      ∃ (cu'' : Nat) (m' : Svm.Machine),
        Svm.run p h { toMachine := m', cu := cu'' } env = .exit sFinal envFinal ∧
        m'.pc = m.pc + insn.slotCount ∧
        m'.frames = m.frames ∧
        MachRefinesSvm p (execInsn insn mst) m' ∧
        WellFormedSvmMem p.memCfg m'.mem := by
    intro hNonLbl cu' hCu hSafe hMemWf
    subst hCu
    rcases compiled_single_insn_refines_svm_exec_v3 p mst m cu' insn hNonLbl hRef hSafe with
      ⟨m', hStep, hPc', hRef'⟩
    have hUnf := svm_run_unfold_step p h m cu' env
    rw [hStep] at hUnf
    have ⟨hWf', hFr'⟩ := hMemWf m' hStep
    exact ⟨cu', m', hUnf.symm.trans hRun, hPc', hFr', hRef', hWf'⟩
  cases insn with
  | label lbl =>
    exact ⟨cu, m, hRun, by simp [Insn.slotCount], rfl, by simpa [execInsn] using hRef, hWf⟩
  | alu64Reg op d s =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hs, hW⟩
    have hRaw := ofWord_enc_off0_st (alu64RegOpc op) d.idx s.idx 0 hd hs
    have hDec := decode_v3_alu64Reg op ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩
    have hNoDiv0 : (op = .div ∨ op = .mod) → mst.regs s ≠ 0 := by
      intro hDM hZero
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hS0 : m.getReg ⟨s.idx.toNat, hs⟩ = 0 := (hRef.regs_eq s hs).symm.trans hZero
      have hErr : ∃ e, Svm.aluEval .v3 .w64 (toSvmAluOp op) false (m.getReg ⟨d.idx.toNat, hd⟩) 0 = .error e := by
        rcases hDM with rfl | rfl <;>
          exact ⟨.divideByZero, by simp only [toSvmAluOp, Svm.aluEval]; rfl⟩
      rcases hErr with ⟨e, hE⟩
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } = .fault e { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hS0, hE, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hs, hW, hNoDiv0⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w64 (toSvmAluOp op) false (m.getReg ⟨d.idx.toNat, hd⟩) (m.getReg ⟨s.idx.toNat, hs⟩) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | alu64Imm op d imm =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hNotSub, hW⟩
    have hRaw := ofWord_enc_src0_off0_st (alu64ImmOpc op) d.idx imm.toUInt32 hd
    have hDec := decode_v3_alu64Imm op ⟨d.idx.toNat, hd⟩ imm
    have hNoDiv0 : (op = .div ∨ op = .mod) → signExt32 imm ≠ 0 := by
      intro hDM hZero
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hSx0 : Svm.sx32 imm.toUInt32 = 0 := (signExt32_eq_svm_sx32 imm).symm.trans hZero
      have hErr : ∃ e, Svm.aluEval .v3 .w64 (toSvmAluOp op) true (m.getReg ⟨d.idx.toNat, hd⟩) 0 = .error e := by
        rcases hDM with rfl | rfl <;>
          exact ⟨.divideByZero, by simp only [toSvmAluOp, Svm.aluEval]; rfl⟩
      rcases hErr with ⟨e, hE⟩
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } = .fault e { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hSx0, hE, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hNotSub, hW, hNoDiv0⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w64 (toSvmAluOp op) true (m.getReg ⟨d.idx.toNat, hd⟩) (Svm.sx32 imm.toUInt32) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | alu32Reg op d s =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hs, hW⟩
    have hRaw := ofWord_enc_off0_st (alu32RegOpc op) d.idx s.idx 0 hd hs
    have hDec := decode_v3_alu32Reg op ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩
    have hNoDiv0 : (op = .div ∨ op = .mod) → (mst.regs s).toUInt32 ≠ 0 := by
      intro hDM hZero
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hS0 : (m.getReg ⟨s.idx.toNat, hs⟩).toUInt32 = 0 := by rw [← hRef.regs_eq s hs]; exact hZero
      have hErr : ∃ e, Svm.aluEval .v3 .w32 (toSvmAluOp op) false (m.getReg ⟨d.idx.toNat, hd⟩) (m.getReg ⟨s.idx.toNat, hs⟩) = .error e := by
        rcases hDM with rfl | rfl <;>
          exact ⟨.divideByZero, by
            simp only [toSvmAluOp, Svm.aluEval, Svm.lo32]
            have : (m.getReg ⟨s.idx.toNat, hs⟩).toUInt32 == 0 := by simp [hS0]
            simp only [this, ↓reduceIte]; rfl⟩
      rcases hErr with ⟨e, hE⟩
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } = .fault e { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hE, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hs, hW, hNoDiv0⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w32 (toSvmAluOp op) false (m.getReg ⟨d.idx.toNat, hd⟩) (m.getReg ⟨s.idx.toNat, hs⟩) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | alu32Imm op d imm =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hNotSub, hW⟩
    have hRaw := ofWord_enc_src0_off0_st (alu32ImmOpc op) d.idx imm.toUInt32 hd
    have hDec := decode_v3_alu32Imm op ⟨d.idx.toNat, hd⟩ imm
    have hNoDiv0 : (op = .div ∨ op = .mod) → imm.toUInt32 ≠ 0 := by
      intro hDM hZero
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hSx0 : Svm.lo32 (Svm.sx32 imm.toUInt32) = 0 := by
        rw [hZero]; rfl
      have hErr : ∃ e, Svm.aluEval .v3 .w32 (toSvmAluOp op) true (m.getReg ⟨d.idx.toNat, hd⟩) (Svm.sx32 imm.toUInt32) = .error e := by
        rcases hDM with rfl | rfl <;>
          exact ⟨.divideByZero, by simp only [toSvmAluOp, Svm.aluEval, hSx0]; rfl⟩
      rcases hErr with ⟨e, hE⟩
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } = .fault e { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hE, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hNotSub, hW, hNoDiv0⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    cases hEv : Svm.aluEval .v3 .w32 (toSvmAluOp op) true (m.getReg ⟨d.idx.toNat, hd⟩) (Svm.sx32 imm.toUInt32) with
    | error _ => simp [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu] at hStep
    | ok res =>
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, hEv, Svm.ExecResult.withCu,
        Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | neg64 d =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hW⟩
    have hRaw := ofWord_enc_src0_off0_st neg64Opc d.idx 0 hd
    have hDec := decode_v3_neg64 ⟨d.idx.toNat, hd⟩
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hW⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | lddw d imm =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hW0, hW1⟩
    have hRaw := ofWord_enc_src0_off0_st 0x18 d.idx imm.toUInt32 hd
    have hDec := (decode_v3_lddw ⟨d.idx.toNat, hd⟩ imm).1
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hW0, hW1⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW0] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, hW1, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | lddwRodata d off =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hW0, hW1⟩
    let va := mst.rodataBase + off.toUInt64
    have hRaw := ofWord_enc_src0_off0_st 0x18 d.idx va.toUInt32 hd
    have hDec := (decode_v3_lddw ⟨d.idx.toNat, hd⟩ va).1
    apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hW0, hW1⟩
    intro m' hStep
    unfold Svm.step at hStep; dsimp only at hStep; rw [hW0] at hStep; dsimp only at hStep
    rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
    simp only [Svm.exec, hW1, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
    rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | ldx sz d s off =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hs, hW⟩
    have hRaw := ofWord_encodeRawWord_exact (ldxOpc sz) d.idx s.idx off 0 hd hs
    have hDec := decode_v3_ldx sz ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
    cases hTr : m.mem.translate p.memCfg (m.getReg ⟨s.idx.toNat, hs⟩ + Svm.sx16 off.toUInt16)
        (toSvmMemSz sz).bytes false with
    | none =>
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } =
          .fault (.accessViolation (m.getReg ⟨s.idx.toNat, hs⟩ + Svm.sx16 off.toUInt16) (toSvmMemSz sz).bytes false)
            { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, hTr, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    | some l =>
      apply hFromSafe (fun _ h => by cases h) cu' rfl ⟨hd, hs, l, hW, hTr⟩
      intro m' hStep
      unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
      rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
      simp only [Svm.exec, hTr, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]; exact ⟨hWf, rfl⟩
  | stx sz d s off =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hs, hW⟩
    have hRaw := ofWord_encodeRawWord_exact (stxOpc sz) d.idx s.idx off 0 hd hs
    have hDec := decode_v3_stx sz ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
    let vaddr := m.getReg ⟨d.idx.toNat, hd⟩ + Svm.sx16 off.toUInt16
    have hGrow : m.mem.growForWrite p.memCfg vaddr (toSvmMemSz sz).bytes = m.mem :=
      wellFormedSvmMem_growForWrite_eq hWf vaddr (toSvmMemSz sz).bytes
    cases hTr : m.mem.translate p.memCfg vaddr (toSvmMemSz sz).bytes true with
    | none =>
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } =
          .fault (.accessViolation vaddr (toSvmMemSz sz).bytes true) { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, vaddr, hGrow, hTr, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    | some l =>
      have hLoadAfter := wellFormedSvmMem_store_loads_eq hRef hWf vaddr sz (mst.regs s) l hTr
      have hRegS : m.getReg ⟨s.idx.toNat, hs⟩ = mst.regs s := (hRef.regs_eq s hs).symm
      have hSafe : SafeStraightInsn p mst m (.stx sz d s off) :=
        ⟨hd, hs, l, hW, by rw [hGrow]; exact hTr, by rw [hGrow, hRegS]; exact hLoadAfter⟩
      apply hFromSafe (fun _ h => by cases h) cu' rfl hSafe
      intro m' hStep
      unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
      rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
      simp only [Svm.exec, vaddr, hGrow, hTr, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]
      exact ⟨wellFormedSvmMem_store_preserves hWf l (toSvmMemSz sz).bytes (m.getReg ⟨s.idx.toNat, hs⟩), rfl⟩
  | stImm sz d off imm =>
    have hCuPos := svm_run_exit_cu_pos p h m cu env sFinal envFinal hRun
    obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases hBytes with ⟨hd, hW⟩
    have hRaw := ofWord_enc_src0_st (stImmOpc sz) d.idx off imm.toUInt32 hd
    have hDec := decode_v3_stImm sz ⟨d.idx.toNat, hd⟩ off imm
    let vaddr := m.getReg ⟨d.idx.toNat, hd⟩ + Svm.sx16 off.toUInt16
    have hGrow : m.mem.growForWrite p.memCfg vaddr (toSvmMemSz sz).bytes = m.mem :=
      wellFormedSvmMem_growForWrite_eq hWf vaddr (toSvmMemSz sz).bytes
    cases hTr : m.mem.translate p.memCfg vaddr (toSvmMemSz sz).bytes true with
    | none =>
      have hUnf := svm_run_unfold_step p h m cu' env
      rw [hRun] at hUnf
      have hStepF : Svm.step p { toMachine := m, cu := cu' + 1 } =
          .fault (.accessViolation vaddr (toSvmMemSz sz).bytes true) { toMachine := m, cu := cu' } := by
        unfold Svm.step; dsimp only; rw [hW]; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
        simp [Svm.exec, vaddr, hGrow, hTr, Svm.ExecResult.withCu]
      rw [hStepF] at hUnf; cases hUnf
    | some l =>
      have hSx : Svm.sx32 imm.toUInt32 = signExt32 imm := (signExt32_eq_svm_sx32 imm).symm
      have hLoadAfter := wellFormedSvmMem_store_loads_eq hRef hWf vaddr sz (signExt32 imm) l hTr
      have hSafe : SafeStraightInsn p mst m (.stImm sz d off imm) :=
        ⟨hd, l, hW, by rw [hGrow]; exact hTr, by rw [hGrow, hSx]; exact hLoadAfter⟩
      apply hFromSafe (fun _ h => by cases h) cu' rfl hSafe
      intro m' hStep
      unfold Svm.step at hStep; dsimp only at hStep; rw [hW] at hStep; dsimp only at hStep
      rw [hVer, hRaw, hDec] at hStep; dsimp only at hStep
      simp only [Svm.exec, vaddr, hGrow, hTr, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
      rw [← hStep.1]
      exact ⟨wellFormedSvmMem_store_preserves hWf l (toSvmMemSz sz).bytes (Svm.sx32 imm.toUInt32), rfl⟩
  | _ => exact False.elim hBytes

/-- **Straight-Line Sequence Fault-Exclusion Lemma (`straightBytesAt_refines_svm_exit`)**:
    Iterates `insnBytesAt_step_of_exit` over any straight-line sequence `insns` starting at `m.pc`! -/
theorem straightBytesAt_refines_svm_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (insns : List Insn) (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hBytes : StraightBytesAt p mst.rodataBase m.pc insns)
    (hRun : Svm.run p h { toMachine := m, cu := cu } env = .exit sFinal envFinal) :
    ∃ (cu' : Nat) (m' : Svm.Machine),
      Svm.run p h { toMachine := m', cu := cu' } env = .exit sFinal envFinal ∧
      m'.pc = m.pc + totalSlotCount insns ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight insns mst) m' ∧
      WellFormedSvmMem p.memCfg m'.mem := by
  induction insns generalizing mst m cu with
  | nil =>
    exact ⟨cu, m, hRun, by simp [totalSlotCount], rfl, hRef, hWf⟩
  | cons i rest ih =>
    rcases hBytes with ⟨hI, hRest⟩
    rcases insnBytesAt_step_of_exit p h mst m cu env sFinal envFinal i hRef hWf hI hRun with
      ⟨cu1, m1, hRun1, hPc1, hFr1, hRef1, hWf1⟩
    have hRo1 : (execInsn i mst).rodataBase = mst.rodataBase := by
      cases i with
      | alu64Imm op _ _ => cases op <;> rfl
      | alu32Imm op _ _ => cases op <;> rfl
      | _ => rfl
    have hRest1 : StraightBytesAt p (execInsn i mst).rodataBase m1.pc rest := by
      rw [hRo1, hPc1]; exact hRest
    rcases ih (execInsn i mst) m1 cu1 hRef1 hWf1 hRest1 hRun1 with
      ⟨cu2, m2, hRun2, hPc2, hFr2, hRef2, hWf2⟩
    refine ⟨cu2, m2, hRun2, ?_, hFr2.trans hFr1, hRef2, hWf2⟩
    simp only [totalSlotCount]; omega

end EquivAsymmetricSvm

