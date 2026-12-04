/-
  EquivAsymmetricSvm.FullProgramEquiv
  Full multi-function, interprocedural, syscall/CPI-aware, spill-aware backend refinement
  connecting `LeanSVM.Compiler.ProgramRefinement` (`evalIRProg`, `validateProgramRefinement`,
  `emitParallelLocMoves_sound`, `evalIRStmt_refines_emitStmt_spill`, `cmp_diamond_refines_spill`)
  **directly** into `asymmetric-research/lean-svm`'s `Svm.run`, `Svm.Conformance.observe`,
  and `CompiledProgramRefines`!

  Covers 100% of real `percolator-lean` compiler features (validated 227/227 functions across
  all 8 programs):
  - All 16 SbfIR statements (all 13 straight-line ops, `.cmp` 3- and 4-insn diamonds, `.syscall`
    with host environment `env → env'`, and `.call` internal sBPF v3 helper calls with 4096-byte
    call frames up to depth 63),
  - All 6 SbfIR terminators (`.ret`, `.jmp`, `.br`, `.brCmpImm`, `.brCmp`, `.unreach`),
    including BOTH direct and inverted conditional branches,
  - Stack spills (`.stack off`) with formal frame-disjointness across nested calls,
  - Arbitrary non-coalesced parallel edge moves, entry prologues, and call/syscall arg marshaling,
  - RPO block reordering (`blocksLookupEquiv`).

  Pure kernel Lean: 0 `sorry`, 0 custom axioms (`[propext, Classical.choice, Quot.sound]` ONLY).
-/
import LeanSVM.Compiler.ProgramRefinement
import EquivAsymmetricSvm.LowerAndCfgEquiv

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

/-! ### 1. Multi-Frame Spill-Region Geometry & Syscall Handler Refinement -/

/-- Any byte belonging to any sBPF v3 stack frame `0 .. maxCallDepth - 1` (`[rootSp - 4096, rootSp + 63*4096)`).
    In Solana sBPF v3, ALL account data (`0x400000000+`), heap (`0x300000000+`), and rodata
    (`0x100000000+`) lie strictly outside `anyStackFrame rootSp`! -/
def anyStackFrame (rootSp : UInt64) (a : UInt64) : Prop :=
  ∃ k < Svm.maxCallDepth, inFrameSpill (rootSp + UInt64.ofNat (k * 4096)) 0 4096 a

/-- Outer caller frames strictly below depth `depth`. -/
def outerFramesAt (rootSp : UInt64) (depth : Nat) (a : UInt64) : Prop :=
  ∃ d < depth, inFrameSpill (rootSp + UInt64.ofNat (d * 4096)) 0 4096 a

/-- Higher callee frames strictly above depth `depth` (`depth < k < 64`). -/
def higherFramesAt (rootSp : UInt64) (depth : Nat) (a : UInt64) : Prop :=
  ∃ k, depth < k ∧ k < Svm.maxCallDepth ∧ inFrameSpill (rootSp + UInt64.ofNat (k * 4096)) 0 4096 a

theorem outerFramesAt_zero (rootSp : UInt64) (a : UInt64) :
    ¬outerFramesAt rootSp 0 a := by
  rintro ⟨d, hd, _⟩; omega

theorem inFrameSpill_mono_bounds {sp : UInt64} {b1 t1 b2 t2 : Nat}
    (hb : b2 ≤ b1) (ht : t1 ≤ t2) {a : UInt64}
    (h : inFrameSpill sp b1 t1 a) : inFrameSpill sp b2 t2 a := by
  rcases h with ⟨off, k, hLo, hHi, hk, rfl⟩
  exact ⟨off, k, by omega, by omega, hk, rfl⟩

/-- Any byte in the current frame's spill region at depth `depth` (`total ≤ 4096`)
    is strictly disjoint from EVERY outer frame (`d < depth`, `depth < 64`)! -/
theorem inFrameSpill_disjoint_outerFramesAt (rootSp : UInt64) (depth base total : Nat)
    (hDepth : depth < 64) (hTotal : total ≤ 4096) (a : UInt64)
    (hCur : inFrameSpill (rootSp + UInt64.ofNat (depth * 4096)) base total a) :
    ¬outerFramesAt rootSp depth a := by
  rintro ⟨d, hd, hOut⟩
  exact inFrameSpill_disjoint_of_distinct_depth rootSp d depth 0 4096 base total
    hd hDepth (Nat.le_refl _) hTotal a hOut hCur

/-- Callee stack pointer at depth `depth + 1` equals `rootSp + (depth + 1) * 4096`. -/
theorem frame_sp_succ (rootSp : UInt64) (depth : Nat) :
    (rootSp + UInt64.ofNat (depth * 4096)) + 4096 =
      rootSp + UInt64.ofNat ((depth + 1) * 4096) := by
  have h4096 : (4096 : UInt64) = UInt64.ofNat 4096 := rfl
  have hOfNat : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  rw [h4096]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, hOfNat, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

/-- Host syscall handler refinement linking `SbfIR`'s `sys : IRSyscallSem σ` directly to
    `asymmetric-research/lean-svm`'s `h : Svm.SyscallHandler σ`!
    For any syscall call site with `nArgs ≤ 5` active arguments `(r1..r_{nArgs})`, whenever
    `sys.call sym args irMem env = some (rv, irMem', env')` succeeds, the SVM syscall handler
    `h (Svm.symbolKey sym)` produces a deterministic post-machine `mPost` (independent of `cu`
    once `cu ≥ maxSysCu`), returns `rv` in `r0`, preserves `pc = m.pc + 1`, `frames = m.frames`,
    and callee-saved `r6..r10`, updates memory faithfully outside `activeSpills`, and leaves
    ALL active spill bytes untouched! -/
structure SyscallHandlerRefines {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (sys : IRSyscallSem σ) (maxSysCu : Nat) : Prop where
  hash_eq : ∀ sym args irMem env rv irMem' env',
    sys.call sym args irMem env = some (rv, irMem', env') →
    LeanSVM.SBPF.hashSyscallName sym = Svm.symbolKey sym ∧
    p.isSyscall (Svm.symbolKey sym) = true
  call_refines : ∀ (sym : String) (nArgs : Nat) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
      (irMem irMem' : UInt64 → UInt8) (env env' : σ) (rv : UInt64)
      (activeSpills : UInt64 → Prop) (mst : MachState) (m : Svm.Machine),
    sys.call sym args irMem env = some (rv, irMem', env') →
    MachRefinesSvm p mst m →
    MemAgreeOutside activeSpills irMem mst.mem →
    (0 < nArgs → mst.regs Reg.r1 = args.1) →
    (1 < nArgs → mst.regs Reg.r2 = args.2.1) →
    (2 < nArgs → mst.regs Reg.r3 = args.2.2.1) →
    (3 < nArgs → mst.regs Reg.r4 = args.2.2.2.1) →
    (4 < nArgs → mst.regs Reg.r5 = args.2.2.2.2) →
    ∃ (mPost : Svm.Machine) (mst' : MachState),
      (∀ cu, maxSysCu ≤ cu →
        ∃ cu'', cu - maxSysCu ≤ min cu'' cu ∧
          h (Svm.symbolKey sym) { toMachine := m.advance, cu := cu } env =
            .ok { toMachine := mPost, cu := cu'' } env') ∧
      mPost.pc = m.pc + 1 ∧
      mPost.frames = m.frames ∧
      MachRefinesSvm p mst' mPost ∧
      mst'.regs Reg.r0 = rv ∧
      mst'.rodataBase = mst.rodataBase ∧
      (∀ r', r' = Reg.r6 ∨ r' = Reg.r7 ∨ r' = Reg.r8 ∨ r' = Reg.r9 ∨ r' = Reg.r10 →
        mst'.regs r' = mst.regs r') ∧
      MemAgreeOutside activeSpills irMem' mst'.mem ∧
      (∀ a, activeSpills a → mst'.mem a = mst.mem a)

/-! ### 2. Full Multi-Function Code Layout Contract in `Svm.Program.text` -/

/-- Exact `.cmp` diamond machine-code layout at `diamondPc` ending at `donePc`:
    supports BOTH the 3-instruction non-aliasing diamond AND the 4-instruction aliasing diamond
    emitted by `CodeGen.emitStmt`! -/
def CmpDiamondLoaded (p : Svm.Program) (op : CmpOp) (targetReg lr rr : Reg)
    (diamondPc donePc : Nat) : Prop :=
  targetReg.idx.toNat < 16 ∧ lr.idx.toNat < 16 ∧ rr.idx.toNat < 16 ∧
  ( -- Form A (non-aliasing, 3 insns): `mov targetReg, 1; jccReg cond lr rr donePc; mov targetReg, 0`
    (targetReg ≠ lr ∧ targetReg ≠ rr ∧
     p.text[diamondPc]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 1) ∧
     (∃ off : Int16,
       p.text[diamondPc + 1]? = some (encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) ∧
       Svm.jumpTarget (diamondPc + 1) off.toUInt16 = donePc) ∧
     p.text[diamondPc + 2]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 0) ∧
     donePc = diamondPc + 3)
  ∨ -- Form B (aliasing, 4 insns): `jccReg cond lr rr +2; mov targetReg, 0; ja +1; mov targetReg, 1`
    ((∃ off : Int16,
       p.text[diamondPc]? = some (encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) ∧
       Svm.jumpTarget diamondPc off.toUInt16 = diamondPc + 3) ∧
     p.text[diamondPc + 1]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 0) ∧
     (∃ off2 : Int16,
       p.text[diamondPc + 2]? = some (encodeRawWord 0x05 0 0 off2 0) ∧
       Svm.jumpTarget (diamondPc + 2) off2.toUInt16 = donePc) ∧
     p.text[diamondPc + 3]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 1) ∧
     donePc = diamondPc + 4) )

/-- Single-statement loaded code layout in `p.text` starting at `stmtPc` and ending at `nextPc`,
    covering ALL 16 `SbfIR.Stmt` constructors! -/
def StmtLoadedFull (p : Svm.Program) (f : Func) (alloc : AllocResult)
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
    SafeStraightSeqLoaded p stmtPc o2.toList ∧
    ∃ donePc : Nat,
      CmpDiamondLoaded p op targetReg lr rr prePc donePc ∧
      SafeStraightSeqLoaded p donePc post ∧
      nextPc = donePc + totalSlotCount post
  | .syscall dst? sym args =>
    let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
    let callPc := stmtPc + totalSlotCount argMoves
    let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
    SafeStraightSeqLoaded p stmtPc argMoves ∧
    p.text[callPc]? = some (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName sym)) ∧
    SafeStraightSeqLoaded p (callPc + 1) post ∧
    nextPc = callPc + 1 + totalSlotCount post
  | .call dst? fnLabel args =>
    let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
    let callPc := stmtPc + totalSlotCount argMoves
    let post := (match dst? with | some d => storeVReg alloc d Reg.r0 #[] | none => #[]).toList
    SafeStraightSeqLoaded p stmtPc argMoves ∧
    (∃ delta : Int32,
      p.text[callPc]? = some (encodeRawWord 0x85 0 1 0 delta.toUInt32) ∧
      (callPc : Int) + delta.toInt + 1 = (funcEntryPc fnLabel : Int) ∧
      funcEntryPc fnLabel < p.text.size) ∧
    SafeStraightSeqLoaded p (callPc + 1) post ∧
    nextPc = callPc + 1 + totalSlotCount post
  | _ =>
    let insns := (emitStmt f alloc s 0 #[]).1.toList
    SafeStraightSeqLoaded p stmtPc insns ∧
    nextPc = stmtPc + totalSlotCount insns

/-- Statement-list layout chained from `startPc` to `endPc`. -/
def StmtListLoadedFull (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) : Nat → Nat → List Stmt → Prop
  | startPc, endPc, [] => startPc = endPc
  | startPc, endPc, s :: rest =>
    ∃ midPc, StmtLoadedFull p f alloc funcEntryPc startPc midPc s ∧
      StmtListLoadedFull p f alloc funcEntryPc midPc endPc rest

/-- Edge-move trampoline (`emitParallelLocMoves` + fallthrough/jump to `targetBlockPc`). -/
def EdgeLoadedFull (p : Svm.Program) (alloc : AllocResult)
    (params args : Array VReg) (edgePc targetBlockPc : Nat) : Prop :=
  let moves := (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
  SafeStraightSeqLoaded p edgePc moves ∧
  JumpEdgeLoaded p (edgePc + totalSlotCount moves) targetBlockPc

/-- Conditional branch dispatch supporting BOTH direct (`cond → tEdgePc, ¬cond → eEdgePc`) and
    inverted (`¬cond → eEdgePc, cond → tEdgePc`, matching `CodeGen`'s fallthrough optimization)! -/
def CondBranchLoaded (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (brPc : Nat)
    (cond : JmpCond) (lhsReg : Reg) (rhs : Sum Reg Int32)
    (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg) : Prop :=
  lhsReg.idx.toNat < 16 ∧
  (match rhs with | .inl r => r.idx.toNat < 16 | .inr _ => True) ∧
  ∃ (tParams eParams : Array VReg),
    (∃ tb, findBlock? f.blocks.toList tBlk = some tb ∧ tb.params = tParams) ∧
    (∃ eb, findBlock? f.blocks.toList eBlk = some eb ∧ eb.params = eParams) ∧
    ( -- Direct branch: jump on `cond` to `tEdgePc`, fallthrough `brPc + 1` to `eEdgePc`
      (∃ (off : Int16) (tEdgePc : Nat),
        (match rhs with
         | .inl rr => p.text[brPc]? = some (encodeRawWord (jmpRegOpc cond) lhsReg.idx rr.idx off 0)
         | .inr imm => p.text[brPc]? = some (encodeRawWord (jmpImmOpc cond) lhsReg.idx 0 off imm.toUInt32)) ∧
        Svm.jumpTarget brPc off.toUInt16 = tEdgePc ∧
        EdgeLoadedFull p alloc tParams tArgs tEdgePc (blockPc tBlk) ∧
        EdgeLoadedFull p alloc eParams eArgs (brPc + 1) (blockPc eBlk))
    ∨ -- Inverted branch: jump on `invCond` (`cond.invert = some invCond`) to `eEdgePc`, fallthrough `brPc + 1` to `tEdgePc`
      (∃ (invCond : JmpCond) (off : Int16) (eEdgePc : Nat),
        cond.invert = some invCond ∧
        (match rhs with
         | .inl rr => p.text[brPc]? = some (encodeRawWord (jmpRegOpc invCond) lhsReg.idx rr.idx off 0)
         | .inr imm => p.text[brPc]? = some (encodeRawWord (jmpImmOpc invCond) lhsReg.idx 0 off imm.toUInt32)) ∧
        Svm.jumpTarget brPc off.toUInt16 = eEdgePc ∧
        EdgeLoadedFull p alloc eParams eArgs eEdgePc (blockPc eBlk) ∧
        EdgeLoadedFull p alloc tParams tArgs (brPc + 1) (blockPc tBlk)) )

/-- Full terminator layout at `termPc` for block `blk`. -/
def TermLoadedFull (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (blockPc : BlockId → Nat) (termPc : Nat) (term : Term) : Prop :=
  match term with
  | .ret v =>
    let (vr, o1) := loadVReg alloc v Reg.r0 #[]
    let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
    SafeStraightSeqLoaded p termPc retInsns ∧
    p.text[termPc + totalSlotCount retInsns]? = some (encodeRawWord 0x95 0 0 0 0)
  | .jmp tgt args =>
    ∃ tb, findBlock? f.blocks.toList tgt = some tb ∧
      EdgeLoadedFull p alloc tb.params args termPc (blockPc tgt)
  | .br cond tBlk tArgs eBlk eArgs =>
    let (cr, o1) := loadVReg alloc cond Reg.r0 #[]
    SafeStraightSeqLoaded p termPc o1.toList ∧
    CondBranchLoaded p f alloc blockPc (termPc + totalSlotCount o1.toList)
      .ne cr (.inr 0) tBlk tArgs eBlk eArgs
  | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    SafeStraightSeqLoaded p termPc o1.toList ∧
    CondBranchLoaded p f alloc blockPc (termPc + totalSlotCount o1.toList)
      op.toJmpCond lr (.inr imm) tBlk tArgs eBlk eArgs
  | .brCmp op l r tBlk tArgs eBlk eArgs =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    SafeStraightSeqLoaded p termPc o2.toList ∧
    CondBranchLoaded p f alloc blockPc (termPc + totalSlotCount o2.toList)
      op.toJmpCond lr (.inl rr) tBlk tArgs eBlk eArgs
  | .unreach => True

/-- Per-block full compiled layout (`∃ termPc`, statements + terminator loaded). -/
def BlockLoadedFull (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (blockPc : BlockId → Nat) (blk : Block) : Prop :=
  ∃ termPc : Nat,
    StmtListLoadedFull p f alloc funcEntryPc (blockPc blk.id) termPc blk.stmts.toList ∧
    TermLoadedFull p f alloc blockPc termPc blk.term

/-- Per-function full compiled layout (entry prologue + all blocks). -/
structure FuncLoadedFull (p : Svm.Program) (f : Func) (alloc : AllocResult)
    (funcEntryPc : String → Nat) (blockPc : BlockId → Nat) : Prop where
  prologue_safe : SafeStraightSeqLoaded p (funcEntryPc f.labelPrefix)
    (emitParallelLocMoves (entryPrologueMoveArray alloc f.params.toList) Reg.r0 Reg.r5 #[]).toList
  entry_to_b0 : funcEntryPc f.labelPrefix +
    totalSlotCount (emitParallelLocMoves (entryPrologueMoveArray alloc f.params.toList) Reg.r0 Reg.r5 #[]).toList =
    blockPc 0
  blocks_loaded : ∀ blk ∈ alloc.orderedBlocks.toList,
    BlockLoadedFull p f alloc funcEntryPc blockPc blk

/-- Whole-program full compiled sBPF v3 layout (`entry` + every helper function). -/
structure ProgramLoadedFull (p : Svm.Program) (prog : Program)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat) : Prop where
  ver_v3 : p.version = .v3
  no_stack_gaps : p.stackGaps = false
  entry_pc_eq : funcEntryPc prog.entry.labelPrefix = p.entryPc
  entry_loaded : FuncLoadedFull p prog.entry entryCert.alloc funcEntryPc (funcBlockPc prog.entry.labelPrefix)
  helpers_loaded : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
    FuncLoadedFull p hf hc.alloc funcEntryPc (funcBlockPc hf.labelPrefix)

/-! ### 3. Step Lemmas for `.cmp` Diamonds, Edge Trampolines, Branches, and Returns -/

/-- `Svm.step` returning `.next` produces a machine state completely independent of the CU counter! -/
private theorem svm_step_next_cu_indep (p : Svm.Program) (m m' : Svm.Machine) (cu1 cu2 : Nat)
    (h1 : Svm.step p { toMachine := m, cu := cu1 + 1 } = .next { toMachine := m', cu := cu1 }) :
    Svm.step p { toMachine := m, cu := cu2 + 1 } = .next { toMachine := m', cu := cu2 } := by
  unfold Svm.step at h1 ⊢; dsimp only at h1 ⊢
  cases hT : p.text[m.pc]? with
  | none => rw [hT] at h1; cases h1
  | some w =>
    rw [hT] at h1; dsimp only at h1 ⊢
    cases hD : Svm.decode p.version (Svm.RawInstr.ofWord w) with
    | none => rw [hD] at h1; cases h1
    | some ins =>
      rw [hD] at h1; dsimp only at h1 ⊢
      cases hE : Svm.exec p m ins with
      | next mOut =>
        rw [hE] at h1
        simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq, and_true] at h1 ⊢
        exact h1
      | syscall _ _ => rw [hE] at h1; cases h1
      | exit _ => rw [hE] at h1; cases h1
      | fault _ => rw [hE] at h1; cases h1

/-- `svmStepN` returning `some` produces a machine state completely independent of remaining CU! -/
private theorem svmStepN_cu_indep (p : Svm.Program) :
    ∀ (n : Nat) (m m' : Svm.Machine) (cu1 cu2 : Nat),
      svmStepN p n { toMachine := m, cu := cu1 + n } = some { toMachine := m', cu := cu1 } →
      svmStepN p n { toMachine := m, cu := cu2 + n } = some { toMachine := m', cu := cu2 }
  | 0, m, m', cu1, cu2, h => by
    simp only [svmStepN, Option.some.injEq, Svm.VmState.mk.injEq] at h ⊢
    exact ⟨h.1, rfl⟩
  | n + 1, m, m', cu1, cu2, h => by
    unfold svmStepN at h ⊢
    have hEq1 : cu1 + (n + 1) = (cu1 + n) + 1 := by omega
    have hEq2 : cu2 + (n + 1) = (cu2 + n) + 1 := by omega
    rw [hEq1] at h; rw [hEq2]
    cases hSt : Svm.step p { toMachine := m, cu := (cu1 + n) + 1 } with
    | next s1 =>
      rw [hSt] at h
      have hCuS1 : s1.cu = cu1 + n := by
        unfold Svm.step at hSt; dsimp only at hSt
        cases hT : p.text[m.pc]? with
        | none => rw [hT] at hSt; cases hSt
        | some w =>
          rw [hT] at hSt; dsimp only at hSt
          cases hD : Svm.decode p.version (Svm.RawInstr.ofWord w) with
          | none => rw [hD] at hSt; cases hSt
          | some ins =>
            rw [hD] at hSt; dsimp only at hSt
            cases hE : Svm.exec p m ins <;> rw [hE] at hSt <;>
              simp [Svm.ExecResult.withCu] at hSt
            rw [← hSt]
      have hSt' : Svm.step p { toMachine := m, cu := (cu1 + n) + 1 } =
          .next { toMachine := s1.toMachine, cu := cu1 + n } := by
        rw [hSt]; cases s1; simp only at hCuS1; subst hCuS1; rfl
      rw [svm_step_next_cu_indep p m s1.toMachine (cu1 + n) (cu2 + n) hSt']
      have h1 : svmStepN p n { toMachine := s1.toMachine, cu := cu1 + n } =
          some { toMachine := m', cu := cu1 } := by
        cases s1; simp only at hCuS1; subst hCuS1; exact h
      exact svmStepN_cu_indep p n s1.toMachine m' cu1 cu2 h1
    | syscall _ _ => rw [hSt] at h; cases h
    | exit _ => rw [hSt] at h; cases h
    | fault _ _ => rw [hSt] at h; cases h

/-- Uniform CU-independent straight-line refinement into `Svm.run`! -/
theorem execStraight_uniform_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (insns : List LeanSVM.SBPF.Insn) (mst : MachState) (m : Svm.Machine) (env : σ)
    (hRef : MachRefinesSvm p mst m)
    (hSafe : SafeStraightSeqLoaded p m.pc insns) :
    ∃ m' : Svm.Machine,
      m'.pc = m.pc + totalSlotCount insns ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight insns mst) m' ∧
      ∀ cu, nonLabelCount insns ≤ cu →
        Svm.run p h { toMachine := m, cu := cu } env =
          Svm.run p h { toMachine := m', cu := cu - nonLabelCount insns } env := by
  rcases execStraight_refines_svmStepN_pc_frames_v3 p insns mst m 0 hRef hSafe with
    ⟨m', hStep0, hPc, hFr, hRef'⟩
  refine ⟨m', hPc, hFr, hRef', fun cu hCu => ?_⟩
  have hSteps := svmStepN_cu_indep p (nonLabelCount insns) m m' 0 (cu - nonLabelCount insns) hStep0
  have hCuEq : cu - nonLabelCount insns + nonLabelCount insns = cu := by omega
  rw [hCuEq] at hSteps
  exact svmStepN_preserves_svm_run p h (nonLabelCount insns) _ _ env hSteps

/-- Pure equivalence: whenever `cond.invert = some invCond`, `evalJmpCond invCond a b = !evalJmpCond cond a b`. -/
theorem evalJmpCond_invert (cond invCond : JmpCond) (a b : UInt64)
    (hInv : cond.invert = some invCond) :
    evalJmpCond invCond a b = !evalJmpCond cond a b := by
  cases cond with
  | eq =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp [evalJmpCond, bne]
  | ne =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp [evalJmpCond, bne]
  | gt =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : a ≤ b
    · have h2 : ¬(b < a) := fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hlt) (UInt64.le_iff_toNat_le.mp h))
      simp [h, h2]
    · have h2 : b < a := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun hle => h (UInt64.le_iff_toNat_le.mpr hle)))
      simp [h, h2]
  | ge =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : a < b
    · have h2 : ¬(b ≤ a) := fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) (UInt64.le_iff_toNat_le.mp hle))
      simp [h, h2]
    · have h2 : b ≤ a := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)))
      simp [h, h2]
  | lt =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : b ≤ a
    · have h2 : ¬(a < b) := fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hlt) (UInt64.le_iff_toNat_le.mp h))
      simp [h, h2]
    · have h2 : a < b := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun hle => h (UInt64.le_iff_toNat_le.mpr hle)))
      simp [h, h2]
  | le =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : b < a
    · have h2 : ¬(a ≤ b) := fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) (UInt64.le_iff_toNat_le.mp hle))
      simp [h, h2]
    · have h2 : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)))
      simp [h, h2]
  | sgt =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : a.toInt64 ≤ b.toInt64
    · have h2 : ¬(b.toInt64 < a.toInt64) := fun hlt => Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int64.lt_iff_toInt_lt.mp hlt) (Int64.le_iff_toInt_le.mp h))
      simp [h, h2]
    · have h2 : b.toInt64 < a.toInt64 := Int64.lt_iff_toInt_lt.mpr (Int.not_le.mp (fun hle => h (Int64.le_iff_toInt_le.mpr hle)))
      simp [h, h2]
  | sge =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : a.toInt64 < b.toInt64
    · have h2 : ¬(b.toInt64 ≤ a.toInt64) := fun hle => Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp hle))
      simp [h, h2]
    · have h2 : b.toInt64 ≤ a.toInt64 := Int64.le_iff_toInt_le.mpr (Int.not_lt.mp (fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)))
      simp [h, h2]
  | slt =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : b.toInt64 ≤ a.toInt64
    · have h2 : ¬(a.toInt64 < b.toInt64) := fun hlt => Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int64.lt_iff_toInt_lt.mp hlt) (Int64.le_iff_toInt_le.mp h))
      simp [h, h2]
    · have h2 : a.toInt64 < b.toInt64 := Int64.lt_iff_toInt_lt.mpr (Int.not_le.mp (fun hle => h (Int64.le_iff_toInt_le.mpr hle)))
      simp [h, h2]
  | sle =>
    simp only [JmpCond.invert, Option.some.injEq] at hInv; subst hInv
    simp only [evalJmpCond]
    by_cases h : b.toInt64 < a.toInt64
    · have h2 : ¬(a.toInt64 ≤ b.toInt64) := fun hle => Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp hle))
      simp [h, h2]
    · have h2 : a.toInt64 ≤ b.toInt64 := Int64.le_iff_toInt_le.mpr (Int.not_lt.mp (fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)))
      simp [h, h2]
  | set => simp [JmpCond.invert] at hInv

/-- Helper: setting a single register and advancing PC preserves `MachRefinesSvm`. -/
private theorem machRefines_setReg_adv (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (hRef : MachRefinesSvm p mst m) (d : Reg) (hd : d.idx.toNat < 16) (v : UInt64) (step : Nat) :
    MachRefinesSvm p (mst.setReg d v) ((m.setReg ⟨d.idx.toNat, hd⟩ v).advance step) := by
  refine ⟨hRef.ver_v3, ?_, hRef.loads_eq⟩
  intro r hr
  by_cases hEq : r = d
  · subst hEq
    simp [MachState.setReg, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, Svm.Machine.getReg]
  · have hIdxNe : r.idx.toNat ≠ d.idx.toNat := by
      intro hNat; apply hEq; cases r; cases d; congr 1; exact UInt8.toNat_inj.mp hNat
    have hBeqF : (r == d) = false := beq_false_of_ne hEq
    simp only [MachState.setReg, hBeqF, Bool.false_eq_true, ↓reduceIte,
               Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, Svm.Machine.getReg]
    rw [Vector.getElem_set_ne (h := hIdxNe.symm)]
    exact hRef.regs_eq r hr

/-- Stepping through a 1-instruction `.alu64Imm .mov dst imm` in `Svm.step`. -/
private theorem step_mov64Imm_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine) (cu : Nat)
    (d : Reg) (imm : Int32) (hd : d.idx.toNat < 16)
    (hRef : MachRefinesSvm p mst m)
    (hW : p.text[m.pc]? = some (encodeRawWord (alu64ImmOpc .mov) d.idx 0 0 imm.toUInt32)) :
    let m' := (m.setReg ⟨d.idx.toNat, hd⟩ (signExt32 imm)).advance
    Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu } ∧
    m'.pc = m.pc + 1 ∧ m'.frames = m.frames ∧
    MachRefinesSvm p (mst.setReg d (signExt32 imm)) m' := by
  have hVer := hRef.ver_v3
  have hRaw := ofWord_encodeRawWord_exact (alu64ImmOpc .mov) d.idx 0 0 imm.toUInt32 hd (by decide)
  have hDec := decode_v3_alu64Imm .mov ⟨d.idx.toNat, hd⟩ imm
  have hAlu := leanSvm_evalAlu64_eq_svm_aluEval_v3 .mov true (mst.regs d) (signExt32 imm)
    (fun h => by rcases h with h | h <;> cases h)
  have hRegD := hRef.regs_eq d hd
  refine ⟨?_, rfl, rfl, machRefines_setReg_adv p mst m hRef d hd (signExt32 imm) 1⟩
  unfold Svm.step; dsimp only
  rw [hW]; dsimp only
  rw [hVer, hRaw]
  have hRawNorm : Svm.RawInstr.mk (alu64ImmOpc .mov) ⟨d.idx.toNat, hd⟩ ⟨(0 : UInt8).toNat, by decide⟩
      (0 : Int16).toUInt16 imm.toUInt32 =
      { opc := alu64ImmOpc .mov, dst := ⟨d.idx.toNat, hd⟩, src := ⟨0, by decide⟩,
        off := 0, imm := imm.toUInt32 } := rfl
  rw [hRawNorm, hDec]; dsimp only
  simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, ← hRegD, ← signExt32_eq_svm_sx32,
    hAlu, LeanSVM.Compiler.Proofs.evalAlu64, Svm.ExecResult.withCu]

/-- Helper: 1-step `Svm.step = .next` transfers directly to `Svm.run` equality! -/
private theorem svm_step_one_preserves_run {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m m' : Svm.Machine) (cu : Nat) (env : σ)
    (hStep : Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu }) :
    Svm.run p h { toMachine := m, cu := cu + 1 } env = Svm.run p h { toMachine := m', cu := cu } env :=
  svmStepN_preserves_svm_run p h 1 { toMachine := m, cu := cu + 1 } { toMachine := m', cu := cu } env
    (by unfold svmStepN; rw [hStep]; rfl)

/-- Stepping through BOTH Form A (3-insn non-aliasing) and Form B (4-insn aliasing) `.cmp`
    diamonds in `asymmetric-research/lean-svm`'s `Svm.run`, returning a single CU-independent
    post-machine `m'` and consuming at most 3 CUs! -/
theorem step_cmp_diamond_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (op : CmpOp) (targetReg lr rr : Reg) (diamondPc donePc : Nat)
    (mst : MachState) (m : Svm.Machine) (env : σ)
    (hDiamond : CmpDiamondLoaded p op targetReg lr rr diamondPc donePc)
    (hPc : m.pc = diamondPc)
    (hRef : MachRefinesSvm p mst m) :
    ∃ m' : Svm.Machine,
      m'.pc = donePc ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (mst.setReg targetReg (if op.evalU64 (mst.regs lr) (mst.regs rr) then 1 else 0)) m' ∧
      ∀ (cu : Nat), 3 ≤ cu →
        ∃ cu', cu - 3 ≤ cu' ∧
          Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env := by
  have h1Val : signExt32 1 = 1 := by decide
  have h0Val : signExt32 0 = 0 := by decide
  have hCondEq : evalJmpCond op.toJmpCond (mst.regs lr) (mst.regs rr) =
      op.evalU64 (mst.regs lr) (mst.regs rr) := by
    cases op <;> rfl
  rcases hDiamond with ⟨hTd, hLr, hRr, hFormA | hFormB⟩
  · -- Form A (3 insns): `mov targetReg, 1; jccReg cond lr rr donePc; mov targetReg, 0`
    rcases hFormA with ⟨hNeL, hNeR, hW0, ⟨off, hW1, hTgt1⟩, hW2, hDone⟩
    have hW0' : p.text[m.pc]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 (1 : Int32).toUInt32) := by
      rw [hPc]; exact hW0
    have hS0 := fun cu0 => step_mov64Imm_v3 p mst m cu0 targetReg 1 hTd hRef hW0'
    let m1 := (m.setReg ⟨targetReg.idx.toNat, hTd⟩ (signExt32 1)).advance
    let mst1 := mst.setReg targetReg 1
    have hRef1 : MachRefinesSvm p mst1 m1 := by
      have h0 := (hS0 0).2.2.2; rw [h1Val] at h0; exact h0
    have hPc1 : m1.pc = diamondPc + 1 := by simp only [m1, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc]
    have hW1' : p.text[m1.pc]? = some (encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) := by
      rw [hPc1]; exact hW1
    have hS1 := fun cu0 => compiled_jccReg_refines_svm_step_v3 p mst1 m1 cu0 op.toJmpCond lr rr off hLr hRr hRef1 hW1'
    have hLrPres : mst1.regs lr = mst.regs lr := setReg_ne mst targetReg lr 1 hNeL.symm
    have hRrPres : mst1.regs rr = mst.regs rr := setReg_ne mst targetReg rr 1 hNeR.symm
    have hTakenEq : evalJmpCond op.toJmpCond (mst1.regs lr) (mst1.regs rr) =
        op.evalU64 (mst.regs lr) (mst.regs rr) := by
      rw [hLrPres, hRrPres, hCondEq]
    cases hCond : op.evalU64 (mst.regs lr) (mst.regs rr) with
    | true =>
      refine ⟨m1.setPc (Svm.jumpTarget m1.pc off.toUInt16), ?_, rfl, ?_, fun cu hCu => ?_⟩
      · rw [Svm.Machine.setPc, hPc1]; exact hTgt1
      · have h1 := (hS1 0).2; rw [hTakenEq, hCond] at h1; simpa only [↓reduceIte] using h1
      · have hRun0 : Svm.run p h { toMachine := m, cu := cu } env =
            Svm.run p h { toMachine := m1, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]
          exact svm_step_one_preserves_run p h m m1 (cu - 1) env (hS0 (cu - 1)).1
        have h1 := (hS1 (cu - 2)).1; rw [hTakenEq, hCond] at h1; simp only [↓reduceIte] at h1
        refine ⟨cu - 2, by omega, ?_⟩
        rw [hRun0, show cu - 1 = (cu - 2) + 1 by omega]
        exact svm_step_one_preserves_run p h m1 _ (cu - 2) env h1
    | false =>
      let m2 := m1.advance
      have hPc2 : m2.pc = diamondPc + 2 := by
        simp only [m2, Svm.Machine.advance, Svm.Machine.setPc, hPc1]
      have hW2' : p.text[m2.pc]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 (0 : Int32).toUInt32) := by
        rw [hPc2]; exact hW2
      have hRef2 : MachRefinesSvm p mst1 m2 := by
        have h1 := (hS1 0).2; rw [hTakenEq, hCond] at h1; simpa only [Bool.false_eq_true, ↓reduceIte] using h1
      have hS2 := fun cu0 => step_mov64Imm_v3 p mst1 m2 cu0 targetReg 0 hTd hRef2 hW2'
      let m3 := (m2.setReg ⟨targetReg.idx.toNat, hTd⟩ (signExt32 0)).advance
      have hSetIdem : mst1.setReg targetReg (signExt32 0) = mst.setReg targetReg 0 := by
        rw [h0Val]; cases mst; simp only [mst1, MachState.setReg]
        congr 1; funext r; by_cases hr : r = targetReg <;> simp [hr]
      refine ⟨m3, ?_, rfl, ?_, fun cu hCu => ?_⟩
      · simp only [m3, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc2, hDone]
      · have h2 := (hS2 0).2.2.2; rw [hSetIdem] at h2; exact h2
      · have hRun0 : Svm.run p h { toMachine := m, cu := cu } env =
            Svm.run p h { toMachine := m1, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]
          exact svm_step_one_preserves_run p h m m1 (cu - 1) env (hS0 (cu - 1)).1
        have h1 := (hS1 (cu - 2)).1; rw [hTakenEq, hCond] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hRun1 : Svm.run p h { toMachine := m1, cu := cu - 1 } env =
            Svm.run p h { toMachine := m2, cu := cu - 2 } env := by
          rw [show cu - 1 = (cu - 2) + 1 by omega]
          exact svm_step_one_preserves_run p h m1 m2 (cu - 2) env h1
        have hRun2 : Svm.run p h { toMachine := m2, cu := cu - 2 } env =
            Svm.run p h { toMachine := m3, cu := cu - 3 } env := by
          rw [show cu - 2 = (cu - 3) + 1 by omega]
          exact svm_step_one_preserves_run p h m2 m3 (cu - 3) env (hS2 (cu - 3)).1
        exact ⟨cu - 3, Nat.le_refl _, hRun0.trans (hRun1.trans hRun2)⟩
  · -- Form B (4 insns): `jccReg cond lr rr +2; mov targetReg, 0; ja +1; mov targetReg, 1`
    rcases hFormB with ⟨⟨off, hW0, hTgt0⟩, hW1, ⟨off2, hW2, hTgt2⟩, hW3, hDone⟩
    have hW0' : p.text[m.pc]? = some (encodeRawWord (jmpRegOpc op.toJmpCond) lr.idx rr.idx off 0) := by
      rw [hPc]; exact hW0
    have hS0 := fun cu0 => compiled_jccReg_refines_svm_step_v3 p mst m cu0 op.toJmpCond lr rr off hLr hRr hRef hW0'
    cases hCond : op.evalU64 (mst.regs lr) (mst.regs rr) with
    | true =>
      let m1 := m.setPc (Svm.jumpTarget m.pc off.toUInt16)
      have hRef1 : MachRefinesSvm p mst m1 := by
        have h1 := (hS0 0).2; rw [hCondEq, hCond] at h1; simpa only [↓reduceIte] using h1
      have hPc1 : m1.pc = diamondPc + 3 := by simp only [m1, Svm.Machine.setPc, hPc]; exact hTgt0
      have hW3' : p.text[m1.pc]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 (1 : Int32).toUInt32) := by
        rw [hPc1]; exact hW3
      have hS1 := fun cu0 => step_mov64Imm_v3 p mst m1 cu0 targetReg 1 hTd hRef1 hW3'
      let m2 := (m1.setReg ⟨targetReg.idx.toNat, hTd⟩ (signExt32 1)).advance
      refine ⟨m2, ?_, rfl, ?_, fun cu hCu => ?_⟩
      · simp only [m2, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc1, hDone]
      · have h2 := (hS1 0).2.2.2; rw [h1Val] at h2; exact h2
      · have h0 := (hS0 (cu - 1)).1; rw [hCondEq, hCond] at h0; simp only [↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env =
            Svm.run p h { toMachine := m1, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]
          exact svm_step_one_preserves_run p h m m1 (cu - 1) env h0
        have hRun1 : Svm.run p h { toMachine := m1, cu := cu - 1 } env =
            Svm.run p h { toMachine := m2, cu := cu - 2 } env := by
          rw [show cu - 1 = (cu - 2) + 1 by omega]
          exact svm_step_one_preserves_run p h m1 m2 (cu - 2) env (hS1 (cu - 2)).1
        exact ⟨cu - 2, by omega, hRun0.trans hRun1⟩
    | false =>
      let m1 := m.advance
      have hRef1 : MachRefinesSvm p mst m1 := by
        have h1 := (hS0 0).2; rw [hCondEq, hCond] at h1; simpa only [Bool.false_eq_true, ↓reduceIte] using h1
      have hPc1 : m1.pc = diamondPc + 1 := by simp only [m1, Svm.Machine.advance, Svm.Machine.setPc, hPc]
      have hW1' : p.text[m1.pc]? = some (encodeRawWord (alu64ImmOpc .mov) targetReg.idx 0 0 (0 : Int32).toUInt32) := by
        rw [hPc1]; exact hW1
      have hS1 := fun cu0 => step_mov64Imm_v3 p mst m1 cu0 targetReg 0 hTd hRef1 hW1'
      let m2 := (m1.setReg ⟨targetReg.idx.toNat, hTd⟩ (signExt32 0)).advance
      have hPc2 : m2.pc = diamondPc + 2 := by simp only [m2, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc1]
      have hW2' : p.text[m2.pc]? = some (encodeRawWord 0x05 0 0 off2 0) := by rw [hPc2]; exact hW2
      have hS2 := fun cu0 => compiled_ja_refines_svm_step_v3 p (mst.setReg targetReg (signExt32 0)) m2 cu0 off2 (hS1 0).2.2.2 hW2'
      let m3 := m2.setPc (Svm.jumpTarget m2.pc off2.toUInt16)
      refine ⟨m3, ?_, rfl, ?_, fun cu hCu => ?_⟩
      · simp only [m3, Svm.Machine.setPc, hPc2]; exact hTgt2
      · have h2 := (hS2 0).2; rw [h0Val] at h2; exact h2
      · have h0 := (hS0 (cu - 1)).1; rw [hCondEq, hCond] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env =
            Svm.run p h { toMachine := m1, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]
          exact svm_step_one_preserves_run p h m m1 (cu - 1) env h0
        have hRun1 : Svm.run p h { toMachine := m1, cu := cu - 1 } env =
            Svm.run p h { toMachine := m2, cu := cu - 2 } env := by
          rw [show cu - 1 = (cu - 2) + 1 by omega]
          exact svm_step_one_preserves_run p h m1 m2 (cu - 2) env (hS1 (cu - 2)).1
        have hRun2 : Svm.run p h { toMachine := m2, cu := cu - 2 } env =
            Svm.run p h { toMachine := m3, cu := cu - 3 } env := by
          rw [show cu - 2 = (cu - 3) + 1 by omega]
          exact svm_step_one_preserves_run p h m2 m3 (cu - 3) env (hS2 (cu - 3)).1
        exact ⟨cu - 3, Nat.le_refl _, hRun0.trans (hRun1.trans hRun2)⟩

/-- Uniform CU-independent stepping through a loaded `EdgeLoadedFull` trampoline! -/
theorem step_edge_moves_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (alloc : AllocResult) (params args : Array VReg) (edgePc targetBlockPc : Nat)
    (mst : MachState) (m : Svm.Machine) (env : σ)
    (hEdge : EdgeLoadedFull p alloc params args edgePc targetBlockPc)
    (hPc : m.pc = edgePc)
    (hRef : MachRefinesSvm p mst m) :
    let moves := (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
    ∃ (m' : Svm.Machine),
      m'.pc = targetBlockPc ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight moves mst) m' ∧
      ∀ (cu : Nat), nonLabelCount moves + 1 ≤ cu →
        ∃ cu', cu - (nonLabelCount moves + 1) ≤ cu' ∧
          Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env := by
  dsimp only
  rcases execStraight_uniform_v3 p h
      (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
      mst m env hRef (by rw [hPc]; exact hEdge.1) with
    ⟨m1, hPc1, hFr1, hRef1, hRun1⟩
  have hPc1Eq : m1.pc = edgePc + totalSlotCount (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList := by
    rw [hPc1, hPc]
  rcases hEdge.2 with hFall | ⟨off, hW, hTgt⟩
  · exact ⟨m1, hPc1Eq.trans hFall, hFr1, hRef1, fun cu hCu =>
      ⟨cu - nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList,
        by omega, hRun1 cu (by omega)⟩⟩
  · have hW' : p.text[m1.pc]? = some (encodeRawWord 0x05 0 0 off 0) := by rw [hPc1Eq]; exact hW
    have hJ := fun cu0 => compiled_ja_refines_svm_step_v3 p
      (execStraight (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mst) m1 cu0 off hRef1 hW'
    refine ⟨m1.setPc (Svm.jumpTarget m1.pc off.toUInt16), ?_, hFr1, (hJ 0).2, fun cu hCu => ?_⟩
    · rw [Svm.Machine.setPc, hPc1Eq]; exact hTgt
    · refine ⟨cu - nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList - 1,
        by omega, ?_⟩
      rw [hRun1 cu (by omega),
        show cu - nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList =
          (cu - nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList - 1) + 1 by omega]
      exact svm_step_one_preserves_run p h m1 _
        (cu - nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc params.toList args.toList) Reg.r0 Reg.r5 #[]).toList - 1)
        env (hJ _).1

/-- Uniform CU-independent stepping through a loaded `CondBranchLoaded` (direct OR inverted!)
    and its edge-move trampoline! -/
theorem step_cond_branch_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (f : Func) (alloc : AllocResult) (blockPc : BlockId → Nat) (brPc : Nat)
    (cond : JmpCond) (lhsReg : Reg) (rhs : Sum Reg Int32)
    (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg)
    (mst : MachState) (m : Svm.Machine) (env : σ)
    (hBr : CondBranchLoaded p f alloc blockPc brPc cond lhsReg rhs tBlk tArgs eBlk eArgs)
    (hPc : m.pc = brPc)
    (hRef : MachRefinesSvm p mst m) :
    let rhsVal : UInt64 := match rhs with | .inl rr => mst.regs rr | .inr imm => signExt32 imm
    let taken := evalJmpCond cond (mst.regs lhsReg) rhsVal
    let tgt := if taken then tBlk else eBlk
    let args := if taken then tArgs else eArgs
    ∃ (tb : Block) (m' : Svm.Machine) (cuCost : Nat),
      findBlock? f.blocks.toList tgt = some tb ∧
      m'.pc = blockPc tgt ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mst) m' ∧
      ∀ (cu : Nat), cuCost ≤ cu →
        ∃ cu', cu - cuCost ≤ cu' ∧
          Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env := by
  cases rhs with
  | inl rr =>
    dsimp only
    rcases hBr with ⟨hLhs, hRhs, tParams, eParams, ⟨tb, hTb, hTp⟩, ⟨eb, hEb, hEp⟩, hDir | hInv⟩
    · rcases hDir with ⟨off, tEdgePc, hW, hTgt, hTEdge, hEEdge⟩
      have hStepBr : ∀ cu0,
          let mNext := if evalJmpCond cond (mst.regs lhsReg) (mst.regs rr) then m.setPc tEdgePc else m.advance
          Svm.step p { toMachine := m, cu := cu0 + 1 } = .next { toMachine := mNext, cu := cu0 } ∧
          MachRefinesSvm p mst mNext := by
        intro cu0
        have hW' : p.text[m.pc]? = some (encodeRawWord (jmpRegOpc cond) lhsReg.idx rr.idx off 0) := by rw [hPc]; exact hW
        simpa only [hPc, hTgt] using compiled_jccReg_refines_svm_step_v3 p mst m cu0 cond lhsReg rr off hLhs hRhs hRef hW'
      cases hC : evalJmpCond cond (mst.regs lhsReg) (mst.regs rr) with
      | true =>
        simp only [↓reduceIte]
        have hRef1 : MachRefinesSvm p mst (m.setPc tEdgePc) := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [↓reduceIte] using h1
        rw [← hTp] at hTEdge
        rcases step_edge_moves_v3 p h alloc tb.params tArgs tEdgePc (blockPc tBlk)
            mst (m.setPc tEdgePc) env hTEdge rfl hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨tb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList tArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hTb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.setPc tEdgePc, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRef1 : MachRefinesSvm p mst m.advance := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [Bool.false_eq_true, ↓reduceIte] using h1
        rw [← hEp] at hEEdge
        rcases step_edge_moves_v3 p h alloc eb.params eArgs (brPc + 1) (blockPc eBlk)
            mst m.advance env hEEdge (by simp [Svm.Machine.advance, Svm.Machine.setPc, hPc]) hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨eb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc eb.params.toList eArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hEb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.advance, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
    · rcases hInv with ⟨invCond, off, eEdgePc, hInvEq, hW, hTgt, hEEdge, hTEdge⟩
      have hStepBr : ∀ cu0,
          let mNext := if !evalJmpCond cond (mst.regs lhsReg) (mst.regs rr) then m.setPc eEdgePc else m.advance
          Svm.step p { toMachine := m, cu := cu0 + 1 } = .next { toMachine := mNext, cu := cu0 } ∧
          MachRefinesSvm p mst mNext := by
        intro cu0
        have hW' : p.text[m.pc]? = some (encodeRawWord (jmpRegOpc invCond) lhsReg.idx rr.idx off 0) := by rw [hPc]; exact hW
        have hS := compiled_jccReg_refines_svm_step_v3 p mst m cu0 invCond lhsReg rr off hLhs hRhs hRef hW'
        rw [evalJmpCond_invert cond invCond _ _ hInvEq] at hS
        simpa only [hPc, hTgt] using hS
      cases hC : evalJmpCond cond (mst.regs lhsReg) (mst.regs rr) with
      | true =>
        simp only [↓reduceIte]
        have hRef1 : MachRefinesSvm p mst m.advance := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h1
        rw [← hTp] at hTEdge
        rcases step_edge_moves_v3 p h alloc tb.params tArgs (brPc + 1) (blockPc tBlk)
            mst m.advance env hTEdge (by simp [Svm.Machine.advance, Svm.Machine.setPc, hPc]) hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨tb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList tArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hTb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.advance, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRef1 : MachRefinesSvm p mst (m.setPc eEdgePc) := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [Bool.not_false, ↓reduceIte] using h1
        rw [← hEp] at hEEdge
        rcases step_edge_moves_v3 p h alloc eb.params eArgs eEdgePc (blockPc eBlk)
            mst (m.setPc eEdgePc) env hEEdge rfl hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨eb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc eb.params.toList eArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hEb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [Bool.not_false, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.setPc eEdgePc, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
  | inr imm =>
    dsimp only
    rcases hBr with ⟨hLhs, _, tParams, eParams, ⟨tb, hTb, hTp⟩, ⟨eb, hEb, hEp⟩, hDir | hInv⟩
    · rcases hDir with ⟨off, tEdgePc, hW, hTgt, hTEdge, hEEdge⟩
      have hStepBr : ∀ cu0,
          let mNext := if evalJmpCond cond (mst.regs lhsReg) (signExt32 imm) then m.setPc tEdgePc else m.advance
          Svm.step p { toMachine := m, cu := cu0 + 1 } = .next { toMachine := mNext, cu := cu0 } ∧
          MachRefinesSvm p mst mNext := by
        intro cu0
        have hW' : p.text[m.pc]? = some (encodeRawWord (jmpImmOpc cond) lhsReg.idx 0 off imm.toUInt32) := by rw [hPc]; exact hW
        simpa only [hPc, hTgt] using compiled_jccImm_refines_svm_step_v3 p mst m cu0 cond lhsReg imm off hLhs hRef hW'
      cases hC : evalJmpCond cond (mst.regs lhsReg) (signExt32 imm) with
      | true =>
        simp only [↓reduceIte]
        have hRef1 : MachRefinesSvm p mst (m.setPc tEdgePc) := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [↓reduceIte] using h1
        rw [← hTp] at hTEdge
        rcases step_edge_moves_v3 p h alloc tb.params tArgs tEdgePc (blockPc tBlk)
            mst (m.setPc tEdgePc) env hTEdge rfl hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨tb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList tArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hTb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.setPc tEdgePc, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRef1 : MachRefinesSvm p mst m.advance := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [Bool.false_eq_true, ↓reduceIte] using h1
        rw [← hEp] at hEEdge
        rcases step_edge_moves_v3 p h alloc eb.params eArgs (brPc + 1) (blockPc eBlk)
            mst m.advance env hEEdge (by simp [Svm.Machine.advance, Svm.Machine.setPc, hPc]) hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨eb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc eb.params.toList eArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hEb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.advance, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
    · rcases hInv with ⟨invCond, off, eEdgePc, hInvEq, hW, hTgt, hEEdge, hTEdge⟩
      have hStepBr : ∀ cu0,
          let mNext := if !evalJmpCond cond (mst.regs lhsReg) (signExt32 imm) then m.setPc eEdgePc else m.advance
          Svm.step p { toMachine := m, cu := cu0 + 1 } = .next { toMachine := mNext, cu := cu0 } ∧
          MachRefinesSvm p mst mNext := by
        intro cu0
        have hW' : p.text[m.pc]? = some (encodeRawWord (jmpImmOpc invCond) lhsReg.idx 0 off imm.toUInt32) := by rw [hPc]; exact hW
        have hS := compiled_jccImm_refines_svm_step_v3 p mst m cu0 invCond lhsReg imm off hLhs hRef hW'
        rw [evalJmpCond_invert cond invCond _ _ hInvEq] at hS
        simpa only [hPc, hTgt] using hS
      cases hC : evalJmpCond cond (mst.regs lhsReg) (signExt32 imm) with
      | true =>
        simp only [↓reduceIte]
        have hRef1 : MachRefinesSvm p mst m.advance := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h1
        rw [← hTp] at hTEdge
        rcases step_edge_moves_v3 p h alloc tb.params tArgs (brPc + 1) (blockPc tBlk)
            mst m.advance env hTEdge (by simp [Svm.Machine.advance, Svm.Machine.setPc, hPc]) hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨tb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList tArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hTb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.advance, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRef1 : MachRefinesSvm p mst (m.setPc eEdgePc) := by
          have h1 := (hStepBr 0).2; rw [hC] at h1; simpa only [Bool.not_false, ↓reduceIte] using h1
        rw [← hEp] at hEEdge
        rcases step_edge_moves_v3 p h alloc eb.params eArgs eEdgePc (blockPc eBlk)
            mst (m.setPc eEdgePc) env hEEdge rfl hRef1 with ⟨m', hPc', hFr', hRef', hRunE⟩
        refine ⟨eb, m', nonLabelCount (emitParallelLocMoves (edgeMoveArray alloc eb.params.toList eArgs.toList) Reg.r0 Reg.r5 #[]).toList + 2,
          hEb, hPc', hFr', hRef', fun cu hCu => ?_⟩
        have h0 := (hStepBr (cu - 1)).1; rw [hC] at h0; simp only [Bool.not_false, ↓reduceIte] at h0
        have hRun0 : Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m.setPc eEdgePc, cu := cu - 1 } env := by
          rw [show cu = (cu - 1) + 1 by omega]; exact svm_step_one_preserves_run p h m _ (cu - 1) env h0
        rcases hRunE (cu - 1) (by omega) with ⟨cu', hCu', hRun2⟩
        exact ⟨cu', by omega, hRun0.trans hRun2⟩

/-! ### 4. Extraction Lemmas for `checkStmtsBackward` & `validateFuncRefinementFull` -/

/-- Helper: one-step unfolding of `checkStmtsBackward` on `s :: rest`. -/
private theorem checkStmtsBackward_cons_some (base total : Nat) (alloc : AllocResult)
    (s : Stmt) (rest : List Stmt) (liveAfter liveBefore : List VReg)
    (hCheck : checkStmtsBackward base total alloc (s :: rest) liveAfter = some liveBefore) :
    stmtDstValid base total alloc s = true ∧
    (∀ u ∈ s.usedRegs.toList, vregLocValid base total alloc u = true) ∧
    stmtRegSafety alloc s liveAfter = true ∧
    (∀ d, s.defReg? = some d → ∀ u ∈ liveAfter, u ≠ d →
      locsConflict (getLoc alloc d) (getLoc alloc u) = false) ∧
    checkStmtsBackward base total alloc rest
      ((liveAfter.filter (fun u => some u != s.defReg?)) ++
       (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || some u == s.defReg?))) = some liveBefore := by
  have hStep : checkStmtsBackward base total alloc (s :: rest) liveAfter =
      if (stmtDstValid base total alloc s &&
          s.usedRegs.toList.all (vregLocValid base total alloc) &&
          stmtRegSafety alloc s liveAfter &&
          match s.defReg? with
          | none => true
          | some d => liveAfter.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))) = true
      then checkStmtsBackward base total alloc rest
        ((liveAfter.filter (fun u => some u != s.defReg?)) ++
         (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || some u == s.defReg?)))
      else none := rfl
  rw [hStep] at hCheck
  by_cases hC : (stmtDstValid base total alloc s &&
      s.usedRegs.toList.all (vregLocValid base total alloc) &&
      stmtRegSafety alloc s liveAfter &&
      match s.defReg? with
      | none => true
      | some d => liveAfter.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))) = true
  · simp only [hC, ↓reduceIte] at hCheck
    have hRest := hCheck
    simp only [Bool.and_eq_true, List.all_eq_true] at hC
    rcases hC with ⟨⟨⟨hDst, hUses⟩, hReg⟩, hInterf⟩
    refine ⟨hDst, hUses, hReg, ?_, hRest⟩
    intro d hd u hu hud
    rw [hd] at hInterf
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hInterf
    rcases hInterf u hu with hEqU | hDisj
    · exact absurd hEqU hud
    · exact hDisj
  · simp only [hC] at hCheck; cases hCheck

/-- Reverse-list decomposition helper for `checkStmtsBackward`:
    peeling the FIRST statement `s` off a forward list `s :: rest`! -/
theorem checkStmtsBackward_snoc (base total : Nat) (alloc : AllocResult)
    (s : Stmt) (revRest : List Stmt) (liveAfter : List VReg) (liveBefore : List VReg)
    (hCheck : checkStmtsBackward base total alloc (revRest ++ [s]) liveAfter = some liveBefore) :
    ∃ liveMid : List VReg,
      checkStmtsBackward base total alloc revRest liveAfter = some liveMid ∧
      stmtDstValid base total alloc s = true ∧
      (∀ u ∈ s.usedRegs.toList, vregLocValid base total alloc u = true) ∧
      stmtRegSafety alloc s liveMid = true ∧
      (∀ d, s.defReg? = some d → ∀ u ∈ liveMid, u ≠ d →
        locsConflict (getLoc alloc d) (getLoc alloc u) = false) ∧
      (∀ u ∈ liveMid, (∀ d, s.defReg? = some d → u ≠ d) → u ∈ liveBefore) ∧
      (∀ u ∈ s.usedRegs.toList, u ∈ liveBefore) ∧
      (∀ u ∈ liveBefore, u ∈ liveMid ∨ u ∈ s.usedRegs.toList) := by
  induction revRest generalizing liveAfter with
  | nil =>
    simp only [List.nil_append] at hCheck
    rcases checkStmtsBackward_cons_some base total alloc s [] liveAfter liveBefore hCheck with
      ⟨hDst, hUses, hReg, hInterf, hRest⟩
    simp only [checkStmtsBackward, Option.some.injEq] at hRest
    refine ⟨liveAfter, rfl, hDst, hUses, hReg, hInterf, ?_, ?_, ?_⟩
    · intro u hu hNeDef
      rw [← hRest]
      apply List.mem_append_left
      apply List.mem_filter.mpr
      refine ⟨hu, ?_⟩
      cases hD : s.defReg? with
      | none => rfl
      | some d =>
        simp only [bne_iff_ne, ne_eq, Option.some.injEq]
        exact hNeDef d hD
    · intro u hu
      rw [← hRest]
      by_cases hDef : some u = s.defReg?
      · apply List.mem_append_right
        apply List.mem_filter.mpr
        exact ⟨hu, by simp [hDef]⟩
      · by_cases hIn : u ∈ liveAfter
        · apply List.mem_append_left
          apply List.mem_filter.mpr
          exact ⟨hIn, by simp [hDef]⟩
        · apply List.mem_append_right
          apply List.mem_filter.mpr
          exact ⟨hu, by simp [hIn]⟩
    · intro u hu
      rw [← hRest] at hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact Or.inl (List.mem_filter.mp h1).1
      · exact Or.inr (List.mem_filter.mp h2).1
  | cons s2 tail ih =>
    simp only [List.cons_append] at hCheck
    rcases checkStmtsBackward_cons_some base total alloc s2 (tail ++ [s]) liveAfter liveBefore hCheck with
      ⟨hDst2, hUses2, hReg2, hInterf2, hRest2⟩
    rcases ih _ hRest2 with ⟨liveMid, hMidEq, hRestProps⟩
    refine ⟨liveMid, ?_, hRestProps⟩
    have hStep2 : checkStmtsBackward base total alloc (s2 :: tail) liveAfter =
        if (stmtDstValid base total alloc s2 &&
            s2.usedRegs.toList.all (vregLocValid base total alloc) &&
            stmtRegSafety alloc s2 liveAfter &&
            match s2.defReg? with
            | none => true
            | some d => liveAfter.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))) = true
        then checkStmtsBackward base total alloc tail
          ((liveAfter.filter (fun u => some u != s2.defReg?)) ++
           (s2.usedRegs.toList.filter (fun u => !liveAfter.contains u || some u == s2.defReg?)))
        else none := rfl
    have hCond2 : (stmtDstValid base total alloc s2 &&
        s2.usedRegs.toList.all (vregLocValid base total alloc) &&
        stmtRegSafety alloc s2 liveAfter &&
        match s2.defReg? with
        | none => true
        | some d => liveAfter.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨⟨hDst2, hUses2⟩, hReg2⟩, ?_⟩
      cases hD : s2.defReg? with
      | none => rfl
      | some d =>
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
        intro u hu
        by_cases hEq : u = d
        · exact Or.inl hEq
        · exact Or.inr (hInterf2 d hD u hu hEq)
    rw [hStep2]; simp only [hCond2, ↓reduceIte]; exact hMidEq

/-- Every `u ∈ liveMid` from `checkStmtsBackward` starting from valid `liveAfter` is `vregLocValid`! -/
theorem checkStmtsBackward_preserves_valid (base total : Nat) (alloc : AllocResult)
    (revStmts : List Stmt) (liveAfter liveBefore : List VReg)
    (hValid : ∀ u ∈ liveAfter, vregLocValid base total alloc u = true)
    (hCheck : checkStmtsBackward base total alloc revStmts liveAfter = some liveBefore) :
    ∀ u ∈ liveBefore, vregLocValid base total alloc u = true := by
  induction revStmts generalizing liveAfter with
  | nil =>
    simp only [checkStmtsBackward, Option.some.injEq] at hCheck
    subst hCheck; exact hValid
  | cons s rest ih =>
    rcases checkStmtsBackward_cons_some base total alloc s rest liveAfter liveBefore hCheck with
      ⟨_, hUses, _, _, hRest⟩
    apply ih _ _ hRest
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hValid u (List.mem_filter.mp h1).1
    · exact hUses u (List.mem_filter.mp h2).1

/-- Extracting `FuncCert` for a helper function found via `findHelper? prog.helpers.toList lbl`. -/
theorem findHelper_cert (prog : Program) (entryCert : FuncCert) (helperCerts : List FuncCert)
    (hVal : validateProgramRefinement prog entryCert helperCerts = true)
    (lbl : String) (hf : Func)
    (hFind : findHelper? prog.helpers.toList lbl = some hf) :
    ∃ hc : FuncCert,
      (hc, hf) ∈ List.zip helperCerts prog.helpers.toList ∧
      validateFuncRefinementFull prog.helpers.toList hf hc.alloc hc.inCert hc.outCert = true := by
  unfold validateProgramRefinement at hVal
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hVal
  have hLen : helperCerts.length = prog.helpers.size := hVal.1.1.1.2
  have hAllVal := hVal.2
  have hMemHf : hf ∈ prog.helpers.toList := List.mem_of_find?_eq_some hFind
  rcases List.mem_iff_getElem.mp hMemHf with ⟨i, hi, rfl⟩
  have hiH : i < helperCerts.length := by simpa [hLen] using hi
  have hPairMem : (helperCerts[i], prog.helpers.toList[i]) ∈ List.zip helperCerts prog.helpers.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip]; omega, by simp [List.getElem_zip]⟩
  exact ⟨helperCerts[i], hPairMem, hAllVal (helperCerts[i], prog.helpers.toList[i]) hPairMem⟩

/-! ### 5. Full Interprocedural & Syscall/CPI Refinement Into `asymmetric-research/lean-svm`'s `Svm.run` -/

/-- Memory-safety / non-spill-aliasing condition for IR statements along a concrete execution:
    every user `.load`/`.loadStack`/`.store`/`.storeImm`/`.storeStack`/`.storeStackImm` accesses
    only addresses outside the active VM private spill regions (`outerSpills ∪ currentSpill`)! -/
def StmtSpillSafe (base total : Nat) (outerSpills : UInt64 → Prop) (irst : IRState) (s : Stmt) : Prop :=
  let active := fun a => outerSpills a ∨ inFrameSpill irst.stackPtr base total a
  match s with
  | .load sz _ b off =>
    ∀ k < memSizeNat sz, ¬active (irst.vregs b + signExt16 off + UInt64.ofNat k)
  | .loadStack sz _ off =>
    ∀ k < memSizeNat sz, ¬active (irst.stackPtr + signExt16 off + UInt64.ofNat k)
  | .store sz b off _ =>
    ∀ k < memSizeNat sz, ¬active (irst.vregs b + signExt16 off + UInt64.ofNat k)
  | .storeImm sz b off _ =>
    ∀ k < memSizeNat sz, ¬active (irst.vregs b + signExt16 off + UInt64.ofNat k)
  | .storeStack sz off _ =>
    ∀ k < memSizeNat sz, ¬active (irst.stackPtr + signExt16 off + UInt64.ofNat k)
  | .storeStackImm sz off _ =>
    ∀ k < memSizeNat sz, ¬active (irst.stackPtr + signExt16 off + UInt64.ofNat k)
  | _ => True

/-- Exact set of VM private spill bytes that may be written during an `evalIRProgBlocks` execution
    (the current frame's spill region `[sp - total, sp - base)` plus the spill regions of any
    callees actually invoked along the trace). Strictly contained in `anyStackFrame rootSp`! -/
def TraceDirtySpills {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (funcBounds : String → Nat × Nat) :
    Nat → Func → BlockId → IRState → σ → UInt64 → Prop
  | 0, _, _, _, _, _ => False
  | fuel + 1, f, bid, irst, env, a =>
    let (base, total) := funcBounds f.labelPrefix
    inFrameSpill irst.stackPtr base total a ∨
    match findBlock? f.blocks.toList bid with
    | none => False
    | some blk =>
      TraceStmtsDirty prog sys funcBounds fuel f blk.stmts.toList irst env a ∨
      match evalIRProgBlocks.evalIRProgStmts prog sys fuel blk.stmts.toList irst env with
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
where
  TraceStmtsDirty {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
      (funcBounds : String → Nat × Nat) (fuel : Nat) (f : Func) :
      List Stmt → IRState → σ → UInt64 → Prop
    | [], _, _, _ => False
    | s :: rest, irst, env, a =>
      match s with
      | .syscall dst? sym args =>
        match sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => False
        | some (rv, mem', env') =>
          let irst1 := irst.setMem mem'
          let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
          TraceStmtsDirty prog sys funcBounds fuel f rest irst2 env' a
      | .call dst? fnLabel args =>
        match findHelper? prog.helpers.toList fnLabel with
        | none => False
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase
            TraceDirtySpills prog sys funcBounds fuel hf 0 calleeSt env a ∨
            match evalIRProgBlocks prog sys hf fuel 0 calleeSt env with
            | .stuck => False
            | .halted rv mem' env' =>
              let irst1 := irst.setMem mem'
              let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
              TraceStmtsDirty prog sys funcBounds fuel f rest irst2 env' a
          else False
      | _ =>
        match evalIRStmt s irst with
        | none => False
        | some irst1 => TraceStmtsDirty prog sys funcBounds fuel f rest irst1 env a

/-- Recursive execution-trace safety predicate:
    Along the actual execution trace of `evalIRProgBlocks`:
    - call depth stays `< Svm.maxCallDepth` (64),
    - every user load/store in frame `f` at depth `depth` accesses ONLY addresses outside
      `dirty ∨ inFrameSpill sp base total` (where `dirty` tracks active caller spill slots
      plus any previously returned child frames' spill slots)! -/
def TraceSpillSafe {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (funcBounds : String → Nat × Nat) :
    Nat → Func → BlockId → IRState → σ → Nat → (UInt64 → Prop) → Prop
  | 0, _, _, _, _, _, _ => True
  | fuel + 1, f, bid, irst, env, depth, dirty =>
    depth < Svm.maxCallDepth ∧
    match findBlock? f.blocks.toList bid with
    | none => True
    | some blk =>
      TraceStmtsSafe prog sys funcBounds fuel f blk.stmts.toList irst env depth dirty ∧
      match evalIRProgBlocks.evalIRProgStmts prog sys fuel blk.stmts.toList irst env with
      | none => True
      | some (irst1, env1) =>
        let (base, total) := funcBounds f.labelPrefix
        let dirtyAfter := fun a => dirty a ∨ inFrameSpill irst.stackPtr base total a ∨
          TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f blk.stmts.toList irst env a
        match evalIRTerm blk.term irst1 with
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => True
          | some tb =>
            if args.size == tb.params.size then
              TraceSpillSafe prog sys funcBounds fuel f tgt
                (LowerProofs.bindBlockParams tb.params args irst1) env1 depth dirtyAfter
            else True
        | _ => True
where
  TraceStmtsSafe {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
      (funcBounds : String → Nat × Nat) (fuel : Nat) (f : Func) :
      List Stmt → IRState → σ → Nat → (UInt64 → Prop) → Prop
    | [], _, _, _, _ => True
    | s :: rest, irst, env, depth, dirty =>
      let (base, total) := funcBounds f.labelPrefix
      StmtSpillSafe base total dirty irst s ∧
      match s with
      | .syscall dst? sym args =>
        match sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => True
        | some (rv, mem', env') =>
          let irst1 := irst.setMem mem'
          let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
          TraceStmtsSafe prog sys funcBounds fuel f rest irst2 env' depth dirty
      | .call dst? fnLabel args =>
        depth + 1 < Svm.maxCallDepth ∧
        match findHelper? prog.helpers.toList fnLabel with
        | none => True
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase
            let dirtyCallee := fun a => dirty a ∨ inFrameSpill irst.stackPtr base total a
            TraceSpillSafe prog sys funcBounds fuel hf 0 calleeSt env (depth + 1) dirtyCallee ∧
            match evalIRProgBlocks prog sys hf fuel 0 calleeSt env with
            | .stuck => True
            | .halted rv mem' env' =>
              let irst1 := irst.setMem mem'
              let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
              let dirtyAfterCall := fun a => dirty a ∨ TraceDirtySpills prog sys funcBounds fuel hf 0 calleeSt env a
              TraceStmtsSafe prog sys funcBounds fuel f rest irst2 env' depth dirtyAfterCall
          else True
      | _ =>
        match evalIRStmt s irst with
        | none => True
        | some irst1 => TraceStmtsSafe prog sys funcBounds fuel f rest irst1 env depth dirty

/-- Helper: `evalIRStmt` always preserves `stackPtr` and `rodataBase`. -/
private theorem evalIRStmt_preserves_sp_rodata (s : Stmt) (st st' : IRState)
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

/-- Every byte in `TraceDirtySpills` belongs to `anyStackFrame rootSp` (assuming valid call depth
    and `total ≤ 4096` for all functions in `prog`)! -/
theorem traceDirtySpills_subset_anyStackFrame {σ : Type}
    (prog : Program) (sys : IRSyscallSem σ) (funcBounds : String → Nat × Nat) (rootSp : UInt64)
    (hAllLe : ∀ f ∈ prog.entry :: prog.helpers.toList, (funcBounds f.labelPrefix).2 ≤ 4096) :
    ∀ (fuel : Nat) (f : Func) (bid : BlockId) (irst : IRState) (env : σ) (depth : Nat)
      (dirty : UInt64 → Prop) (a : UInt64),
      f ∈ prog.entry :: prog.helpers.toList →
      irst.stackPtr = rootSp + UInt64.ofNat (depth * 4096) →
      TraceSpillSafe prog sys funcBounds fuel f bid irst env depth dirty →
      TraceDirtySpills prog sys funcBounds fuel f bid irst env a →
      anyStackFrame rootSp a := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hD; simp [TraceDirtySpills] at hD
  | succ fuel ih =>
    intro f bid irst env depth dirty a hfMem hSp hSafe hD
    unfold TraceSpillSafe at hSafe; dsimp only at hSafe
    unfold TraceDirtySpills at hD; dsimp only at hD
    rcases hSafe with ⟨hDepthLt, hSafeB⟩
    rcases hD with hCur | hRest
    · exact ⟨depth, hDepthLt, by rw [← hSp]; exact inFrameSpill_mono_bounds (Nat.zero_le _) (hAllLe f hfMem) hCur⟩
    · cases hF : findBlock? f.blocks.toList bid with
      | none => rw [hF] at hRest; cases hRest
      | some blk =>
        rw [hF] at hSafeB hRest; dsimp only at hSafeB hRest
        rcases hRest with hStmtsD | hJumpD
        · -- Induction over `blk.stmts`
          have hAux : ∀ (stmts : List Stmt) (irstS : IRState) (envS : σ) (dS : UInt64 → Prop),
              irstS.stackPtr = rootSp + UInt64.ofNat (depth * 4096) →
              TraceSpillSafe.TraceStmtsSafe prog sys funcBounds fuel f stmts irstS envS depth dS →
              TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f stmts irstS envS a →
              anyStackFrame rootSp a := by
            intro stmts
            induction stmts with
            | nil => intro _ _ _ _ _ h; simp [TraceDirtySpills.TraceStmtsDirty] at h
            | cons s rest ihs =>
              intro irstS envS dS hSpS hSS hSD
              unfold TraceSpillSafe.TraceStmtsSafe at hSS
              unfold TraceDirtySpills.TraceStmtsDirty at hSD
              cases s with
              | syscall dst? sym args =>
                dsimp only at hSS hSD
                cases hC : sys.call sym (evalCallArgs irstS args) irstS.mem envS with
                | none => rw [hC] at hSD; cases hSD
                | some res =>
                  rw [hC] at hSS hSD; dsimp only at hSS hSD
                  exact ihs _ res.2.2 dS (by cases dst? <;> exact hSpS) hSS.2 hSD
              | call dst? lbl args =>
                dsimp only at hSS hSD
                cases hH : findHelper? prog.helpers.toList lbl with
                | none => rw [hH] at hSD; cases hSD
                | some hf =>
                  rw [hH] at hSS hSD; dsimp only at hSS hSD
                  cases hSz : (args.size == hf.params.size) with
                  | false => rw [hSz] at hSD; cases hSD
                  | true =>
                    rw [hSz] at hSS hSD; simp only [↓reduceIte] at hSS hSD
                    rcases hSD with hCalleeD | hAfterD
                    · have hHfMem : hf ∈ prog.entry :: prog.helpers.toList :=
                        List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hH)
                      have hSpC : (initFuncIRState hf (args.toList.map irstS.vregs) irstS.mem (irstS.stackPtr + 4096) irstS.rodataBase).stackPtr =
                          rootSp + UInt64.ofNat ((depth + 1) * 4096) := by
                        have hBP : ∀ (ps : List (VReg × UInt64)) (s0 : IRState), (bindParallelVals s0 ps).stackPtr = s0.stackPtr := by
                          intro ps; induction ps with
                          | nil => intro _; rfl
                          | cons x xs ihp => intro s0; exact ihp (s0.setVReg x.1 x.2)
                        simp only [initFuncIRState, hBP, hSpS]; exact frame_sp_succ rootSp depth
                      exact ih hf 0 _ envS (depth + 1) _ a hHfMem hSpC hSS.2.2.1 hCalleeD
                    · cases hEvC : evalIRProgBlocks prog sys hf fuel 0 _ envS with
                      | stuck => rw [hEvC] at hAfterD; cases hAfterD
                      | halted cRv cMem' cEnv' =>
                        rw [hEvC] at hSS hAfterD; dsimp only at hSS hAfterD
                        exact ihs _ cEnv' _ (by cases dst? <;> exact hSpS) hSS.2.2.2 hAfterD
              | _ =>
                dsimp only at hSS hSD
                cases hEv1 : evalIRStmt _ irstS with
                | none => rw [hEv1] at hSD; cases hSD
                | some irst1 =>
                  rw [hEv1] at hSS hSD; dsimp only at hSS hSD
                  have hSp1 : irst1.stackPtr = irstS.stackPtr :=
                    (evalIRStmt_preserves_sp_rodata _ irstS irst1 hEv1).1
                  exact ihs irst1 envS dS (hSp1.trans hSpS) hSS.2 hSD
          exact hAux blk.stmts.toList irst env dirty hSp hSafeB.1 hStmtsD
        · cases hEvS : evalIRProgBlocks.evalIRProgStmts prog sys fuel blk.stmts.toList irst env with
          | none => rw [hEvS] at hJumpD; cases hJumpD
          | some p1 =>
            rcases p1 with ⟨irst1, env1⟩
            rw [hEvS] at hSafeB hJumpD; dsimp only at hSafeB hJumpD
            cases hEvT : evalIRTerm blk.term irst1 with
            | ret _ => rw [hEvT] at hJumpD; cases hJumpD
            | trap => rw [hEvT] at hJumpD; cases hJumpD
            | jump tgt args =>
              rw [hEvT] at hSafeB hJumpD; dsimp only at hSafeB hJumpD
              cases hFT : findBlock? f.blocks.toList tgt with
              | none => rw [hFT] at hJumpD; cases hJumpD
              | some tb =>
                rw [hFT] at hSafeB hJumpD; dsimp only at hSafeB hJumpD
                cases hSz : (args.size == tb.params.size) with
                | false => rw [hSz] at hJumpD; cases hJumpD
                | true =>
                  rw [hSz] at hSafeB hJumpD; simp only [↓reduceIte] at hSafeB hJumpD
                  have hSpStmts : ∀ (stmts : List Stmt) (s0 s1 : IRState) (e0 e1 : σ),
                      evalIRProgBlocks.evalIRProgStmts prog sys fuel stmts s0 e0 = some (s1, e1) →
                      s1.stackPtr = s0.stackPtr := by
                    intro stmts; induction stmts with
                    | nil => intro s0 s1 _ _ hE; simp only [evalIRProgBlocks.evalIRProgStmts, Option.some.injEq, Prod.mk.injEq] at hE; exact hE.1.symm ▸ rfl
                    | cons s rest ihp =>
                      intro s0 s1 e0 e1 hE
                      unfold evalIRProgBlocks.evalIRProgStmts at hE
                      cases s with
                      | syscall dst? sym args =>
                        dsimp only at hE
                        cases hC : sys.call sym (evalCallArgs s0 args) s0.mem e0 with
                        | none => rw [hC] at hE; cases hE
                        | some res =>
                          rw [hC] at hE; dsimp only at hE
                          exact (ihp _ s1 res.2.2 e1 hE).trans (by cases dst? <;> rfl)
                      | call dst? lbl args =>
                        dsimp only at hE
                        cases hH : findHelper? prog.helpers.toList lbl with
                        | none => rw [hH] at hE; cases hE
                        | some hf =>
                          rw [hH] at hE; dsimp only at hE
                          cases hSz2 : (args.size == hf.params.size) with
                          | false => rw [hSz2] at hE; cases hE
                          | true =>
                            rw [hSz2] at hE; simp only [↓reduceIte] at hE
                            cases hEvC : evalIRProgBlocks prog sys hf fuel 0 _ e0 with
                            | stuck => rw [hEvC] at hE; cases hE
                            | halted cRv cMem' cEnv' =>
                              rw [hEvC] at hE; dsimp only at hE
                              exact (ihp _ s1 cEnv' e1 hE).trans (by cases dst? <;> rfl)
                      | _ =>
                        dsimp only at hE
                        cases hEv1 : evalIRStmt _ s0 with
                        | none => rw [hEv1] at hE; cases hE
                        | some sMid =>
                          rw [hEv1] at hE
                          have hSpM : sMid.stackPtr = s0.stackPtr :=
                            (evalIRStmt_preserves_sp_rodata _ s0 sMid hEv1).1
                          exact (ihp sMid s1 e0 e1 hE).trans hSpM
                  have hSpBind : (LowerProofs.bindBlockParams tb.params args irst1).stackPtr = irst1.stackPtr := by
                    have hBP : ∀ (ps : List (VReg × UInt64)) (s0 : IRState), (bindParallelVals s0 ps).stackPtr = s0.stackPtr := by
                      intro ps; induction ps with
                      | nil => intro _; rfl
                      | cons x xs ihp => intro s0; exact ihp (s0.setVReg x.1 x.2)
                    exact hBP _ irst1
                  exact ih f tgt _ env1 depth _ a hfMem (hSpBind.trans ((hSpStmts _ irst irst1 env env1 hEvS).trans hSp))
                    hSafeB.2 hJumpD

/-- Uniform statement-return postcondition for both top-level (`frames = []`) and callee
    (`frames = frame :: rest`) executions of `evalIRProgBlocks` in `Svm.run`!
    - Preserves ALL active outer caller spill slots `outerSp` byte-for-byte.
    - Guarantees memory agreement between `irMem'` and `mstRet.mem` on EVERY byte outside
      `postDirty` (`dirty ∨ traceDirty`)! -/
def SvmRunMatchesHalted {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (outerSp postDirty : UInt64 → Prop)
    (rv : UInt64) (irMem' : UInt64 → UInt8) (env' : σ)
    (mst0 : MachState) (m : Svm.Machine) (env : σ) (cuCost : Nat) : Prop :=
  match m.frames with
  | [] =>
    ∀ cu, cuCost ≤ cu →
      ∃ (s' : Svm.VmState) (mst' : MachState),
        Svm.run p h { toMachine := m, cu := cu } env = .exit s' env' ∧
        s'.toMachine.getReg ⟨0, by decide⟩ = rv ∧
        MachRefinesSvm p mst' s'.toMachine ∧
        MemAgreeOutside postDirty irMem' mst'.mem
  | frame :: rest =>
    ∃ (mRet : Svm.Machine) (mstRet : MachState),
      mRet.pc = frame.pc + 1 ∧
      mRet.frames = rest ∧
      mRet.getReg ⟨0, by decide⟩ = rv ∧
      MachRefinesSvm p mstRet mRet ∧
      mstRet.regs Reg.r0 = rv ∧
      mstRet.regs Reg.r6 = frame.r6 ∧
      mstRet.regs Reg.r7 = frame.r7 ∧
      mstRet.regs Reg.r8 = frame.r8 ∧
      mstRet.regs Reg.r9 = frame.r9 ∧
      mstRet.regs Reg.r10 = frame.r10 ∧
      mstRet.rodataBase = mst0.rodataBase ∧
      MemAgreeOutside postDirty irMem' mstRet.mem ∧
      (∀ a, outerSp a → mstRet.mem a = mst0.mem a) ∧
      ∀ cu, cuCost ≤ cu →
        ∃ cuRet : Nat,
          cu - cuCost ≤ cuRet ∧
          Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := mRet, cu := cuRet } env'

/-- Helper: `Svm.run` equality transfers `SvmRunMatchesHalted` backward across any prefix of steps
    preserving `frames`, `rodataBase`, and `outerSp` bytes, while weakening `postDirty` monotonically! -/
private theorem svmRunMatchesHalted_prepend {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (outerSp postDirty0 postDirty1 : UInt64 → Prop)
    (rv : UInt64) (irMem' : UInt64 → UInt8) (env' : σ)
    (mst0 mst1 : MachState) (m0 m1 : Svm.Machine) (env0 env1 : σ)
    (cuPre cuPost : Nat)
    (hFrames : m1.frames = m0.frames)
    (hRo : mst1.rodataBase = mst0.rodataBase)
    (hOuterPres : ∀ a, outerSp a → mst1.mem a = mst0.mem a)
    (hDirtyMono : ∀ a, postDirty1 a → postDirty0 a)
    (hPre : ∀ cu, cuPre + cuPost ≤ cu →
      ∃ cu1, cu - cuPre ≤ cu1 ∧
        Svm.run p h { toMachine := m0, cu := cu } env0 = Svm.run p h { toMachine := m1, cu := cu1 } env1)
    (hPost : SvmRunMatchesHalted p h outerSp postDirty1 rv irMem' env' mst1 m1 env1 cuPost) :
    SvmRunMatchesHalted p h outerSp postDirty0 rv irMem' env' mst0 m0 env0 (cuPre + cuPost) := by
  unfold SvmRunMatchesHalted at hPost ⊢
  cases hF0 : m0.frames with
  | nil =>
    have hF1 : m1.frames = [] := hFrames.trans hF0
    rw [hF1] at hPost
    intro cu hCu
    rcases hPre cu hCu with ⟨cu1, hCu1, hRunPre⟩
    rcases hPost cu1 (by omega) with ⟨s', mst', hRunPost, hR0, hRef', hMem'⟩
    exact ⟨s', mst', hRunPre.trans hRunPost, hR0, hRef', fun a ha => hMem' a (fun h1 => ha (hDirtyMono a h1))⟩
  | cons frame rest =>
    have hF1 : m1.frames = frame :: rest := hFrames.trans hF0
    rw [hF1] at hPost
    rcases hPost with
      ⟨mRet, mstRet, hPcRet, hFrRet, hR0, hRefRet,
       hMR0, hMR6, hMR7, hMR8, hMR9, hMR10, hMRo, hMemRet, hOutRet, hRunPost⟩
    refine ⟨mRet, mstRet, hPcRet, hFrRet, hR0, hRefRet,
      hMR0, hMR6, hMR7, hMR8, hMR9, hMR10, hMRo.trans hRo,
      fun a ha => hMemRet a (fun h1 => ha (hDirtyMono a h1)),
      fun a ha => (hOutRet a ha).trans (hOuterPres a ha), fun cu hCu => ?_⟩
    rcases hPre cu hCu with ⟨cu1, hCu1, hRunPre⟩
    rcases hRunPost cu1 (by omega) with ⟨cuRet, hCuRet, hRun2⟩
    exact ⟨cuRet, by omega, hRunPre.trans hRun2⟩

/-- Canonical live-in set at entry to block `bid` in function `f`:
    block parameters (empty for block 0), function parameters (for block 0), plus `lookupLive inCert bid`. -/
def blockEntryLive (f : Func) (inCert : List (BlockId × List VReg)) (bid : BlockId) : List VReg :=
  (match findBlock? f.blocks.toList bid with | some b => b.params.toList | none => []) ++
  (if bid == 0 then f.params.toList else []) ++
  lookupLive inCert bid

/-- Helper: `evalCallArgs` matches the first `min args.size 5` elements of `args` and defaults to `0`
    (Wait: `evalCallArgs` returns `0` for unused arg slots `i ≥ args.size` — so for syscalls with
    `< 5` args, `SyscallHandlerRefines` only requires matching the `args.size` active argument registers!). -/
def argsMatchRegs (mst : MachState) (irst : IRState) (args : Array VReg) : Prop :=
  ∀ (i : Nat) (hi : i < args.size) (hi5 : i < 5),
    mst.regs ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; exact hi5)) = irst.vregs args[i]

/-- Helper: extract `locPreservedAcrossCall` preservation across a call/syscall that preserves
    `r6..r10`, `rodataBase`, and all `activeSpills` bytes! -/
private theorem readLoc_preserved_across_call (alloc : AllocResult) (base total : Nat)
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

/-- Helper: `initFuncIRState` initializes every `p ∈ f.params` to the corresponding argument value
    (when `f.params` has no duplicates and `args.length = f.params.size`). -/
private theorem initFuncIRState_lookup (f : Func) (argVals : List UInt64)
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

/-- Helper: outer caller frames at `depth + 1` equal `outerFramesAt depth ∨ full frame depth`. -/
private theorem outerFramesAt_succ_iff (rootSp : UInt64) (depth : Nat) (a : UInt64) :
    outerFramesAt rootSp (depth + 1) a ↔
      outerFramesAt rootSp depth a ∨ inFrameSpill (rootSp + UInt64.ofNat (depth * 4096)) 0 4096 a := by
  constructor
  · rintro ⟨d, hd, hSp⟩
    by_cases hLt : d < depth
    · exact Or.inl ⟨d, hLt, hSp⟩
    · have hEq : d = depth := by omega
      subst hEq; exact Or.inr hSp
  · rintro (⟨d, hd, hSp⟩ | hSp)
    · exact ⟨d, by omega, hSp⟩
    · exact ⟨depth, Nat.lt_succ_self depth, hSp⟩

/-- Helper: `blocksLookupEquiv` is symmetric, so `findBlock?` agrees even when `listNoDup` is on the RHS! -/
private theorem blocksLookupEquiv_findBlock_symm {bs1 bs2 : List Block}
    (hNoDup2 : listNoDup (bs2.map (·.id)) = true)
    (hEq : blocksLookupEquiv bs1 bs2 = true) (bid : BlockId) :
    findBlock? bs1 bid = findBlock? bs2 bid := by
  have hSymm : blocksLookupEquiv bs2 bs1 = true := by
    unfold blocksLookupEquiv at hEq ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq ⊢
    exact ⟨⟨hEq.1.1.symm, hEq.2⟩, hEq.1.2⟩
  exact (blocksLookupEquiv_findBlock hNoDup2 hSymm bid).symm

/-- Helper: `locsConflict` is symmetric. -/
private theorem locsConflict_symm' (l1 l2 : Loc) : locsConflict l1 l2 = locsConflict l2 l1 := by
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

/-- Helper: `listNoDup` is preserved by taking a prefix of an append. -/
private theorem listNoDup_append_left {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List α), listNoDup (xs ++ ys) = true → listNoDup xs = true
  | [], _, _ => rfl
  | x :: xs, ys, h => by
    simp only [List.cons_append, listNoDup, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h ⊢
    exact ⟨h.1.1, listNoDup_append_left xs ys h.2⟩

/-- Helper: `checkFuncSSA params blocks = true` implies `listNoDup params.toList = true`. -/
private theorem checkFuncSSA_params_nodup (params : Array VReg) (blocks : List Block)
    (h : checkFuncSSA params blocks = true) : listNoDup params.toList = true := by
  unfold checkFuncSSA collectAllDefVRegs at h
  exact listNoDup_append_left params.toList _ h

/-- Helper: `IRRefinesMachSpill` is monotone in `outerSpills` (`dirty1 ⊆ dirty2`). -/
private theorem irRefinesMachSpill_mono_dirty {alloc : AllocResult} {base total : Nat}
    {dirty1 dirty2 : UInt64 → Prop} {live : List VReg} {irst : IRState} {mst : MachState}
    (hSub : ∀ a, dirty1 a → dirty2 a)
    (hRef : IRRefinesMachSpill alloc base total dirty1 live irst mst) :
    IRRefinesMachSpill alloc base total dirty2 live irst mst :=
  ⟨fun a ha => hRef.mem_agree a (fun h1 => ha (h1.elim (fun d => Or.inl (hSub a d)) Or.inr)),
   hRef.sp_eq, hRef.rodata_eq, hRef.live_eq⟩

/-- **Core Interprocedural, Syscall-Aware, Spill-Aware Refinement Theorem (`evalIRProgBlocks` → `Svm.run`)**:
    For ANY validated program (`validateProgramRefinement = true`) loaded into an sBPF v3
    `Svm.Program` (`ProgramLoadedFull`) with a refining syscall handler (`SyscallHandlerRefines`),
    any terminating execution `evalIRProgBlocks prog sys f fuel bid irst env = .halted rv irMem' env'`
    satisfying `TraceSpillSafe` refines `Svm.run`:
    - preserves all active outer caller spill slots `outerSp` byte-for-byte,
    - agrees with `irMem'` on EVERY byte outside `dirty ∨ TraceDirtySpills`,
    - handles arbitrary nested `callLocal` helper calls, `.syscall` host transitions `env → env'`,
      stack spills, `.cmp` diamonds, parallel edge moves, and direct/inverted branches! -/
theorem evalIRProgBlocks_refines_svm_run_v3 {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (prog : Program) (sys : IRSyscallSem σ) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (rootSp : UInt64)
    (hSysRef : SyscallHandlerRefines p h sys maxSysCu)
    (hValProg : validateProgramRefinement prog entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p prog entryCert helperCerts funcEntryPc funcBlockPc)
    (_hBoundsEntry : funcBounds prog.entry.labelPrefix = (alignedBaseStack prog.entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes)) :
    ∀ (fuel : Nat) (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
      (bid : BlockId) (irst : IRState) (env : σ) (rv : UInt64) (irMem' : UInt64 → UInt8) (env' : σ)
      (mst : MachState) (m : Svm.Machine) (outerSp dirty : UInt64 → Prop),
      validateFuncRefinementFull prog.helpers.toList f alloc inCert outCert = true →
      FuncLoadedFull p f alloc funcEntryPc (funcBlockPc f.labelPrefix) →
      funcBounds f.labelPrefix = (alignedBaseStack f.stackAllocBytes, alloc.totalStackBytes) →
      evalIRProgBlocks prog sys f fuel bid irst env = .halted rv irMem' env' →
      (∀ a, outerSp a → outerFramesAt rootSp m.frames.length a) →
      (∀ a, outerSp a → dirty a) →
      TraceSpillSafe prog sys funcBounds fuel f bid irst env m.frames.length dirty →
      m.pc = funcBlockPc f.labelPrefix bid →
      irst.stackPtr = rootSp + UInt64.ofNat (m.frames.length * 4096) →
      IRRefinesMachSpill alloc (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes
        dirty (blockEntryLive f inCert bid) irst mst →
      MachRefinesSvm p mst m →
      ∃ cuCost : Nat,
        SvmRunMatchesHalted p h outerSp
          (fun a => dirty a ∨ TraceDirtySpills prog sys funcBounds fuel f bid irst env a)
          rv irMem' env' mst m env cuCost := by
  intro fuel
  induction fuel with
  | zero =>
    intro f alloc inCert outCert bid irst env rv irMem' env' mst m outerSp dirty _ _ _ hEval
    simp [evalIRProgBlocks] at hEval
  | succ fuel ih =>
    intro f alloc inCert outCert bid irst env rv irMem' env' mst m outerSp dirty
      hValF hFuncLoaded hBoundsF hEval hOuterSub hOuterInDirty hSafe hPc hSpDepth hRefIR hRefM
    let base := alignedBaseStack f.stackAllocBytes
    let total := alloc.totalStackBytes
    let depth := m.frames.length
    -- Unpack `validateFuncRefinementFull`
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
    -- Unfold `evalIRProgBlocks` & `TraceSpillSafe`
    unfold evalIRProgBlocks at hEval
    unfold TraceSpillSafe at hSafe; dsimp only at hSafe
    rcases hSafe with ⟨hDepthLt, hSafeBlk⟩
    cases hFindBlk : findBlock? f.blocks.toList bid with
    | none => rw [hFindBlk] at hEval; cases hEval
    | some blk =>
      rw [hFindBlk] at hEval hSafeBlk; dsimp only at hEval hSafeBlk
      rcases hSafeBlk with ⟨hSafeStmts, hSafeAfter⟩
      have hFindOrd : findBlock? alloc.orderedBlocks.toList bid = some blk := by
        rw [← blocksLookupEquiv_findBlock_symm hNoDupIds hBlksEq bid]; exact hFindBlk
      have hBlkInOrd : blk ∈ alloc.orderedBlocks.toList := List.mem_of_find?_eq_some hFindOrd
      have hBlkId : blk.id = bid := eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid) hFindBlk)
      rcases hFuncLoaded.blocks_loaded blk hBlkInOrd with ⟨blkTermPc, hBlkStmtsLoaded, hBlkTermLoaded⟩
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
        -- Helper: `outerSp` is disjoint from `inFrameSpill` at current `depth`!
        have hCurDisjOuter : ∀ a, inFrameSpill (rootSp + UInt64.ofNat (depth * 4096)) base total a → ¬outerSp a :=
          fun a hIn hOut => inFrameSpill_disjoint_outerFramesAt rootSp depth base total hDepthLt
            (of_decide_eq_true hTotalLe4096) a hIn (hOuterSub a hOut)
        -- Helper to transition across any validated outgoing edge `(tgt, args)` once we have `IRRefinesMachSpill` on `bOut`!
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
            IRRefinesMachSpill alloc base total dirtyE bOut irstE mstE →
            MachRefinesSvm p mstE mE →
            ∀ (mNext : Svm.Machine) (cuEdge : Nat),
              mNext.pc = funcBlockPc f.labelPrefix tgt →
              mNext.frames = m.frames →
              MachRefinesSvm p (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mstE) mNext →
              (∀ cu, cuEdge ≤ cu →
                ∃ cu1, cu - cuEdge ≤ cu1 ∧
                  Svm.run p h { toMachine := mE, cu := cu } envE =
                    Svm.run p h { toMachine := mNext, cu := cu1 } envE) →
              ∃ cuCost : Nat,
                SvmRunMatchesHalted p h outerSp
                  (fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a ∨
                    TraceDirtySpills prog sys funcBounds fuel f tgt
                      (LowerProofs.bindBlockParams tb.params args irstE) envE a)
                  rv irMem' env' mstE mE envE cuCost := by
          intro dirtyE irstE envE mstE mE tgt args tb hOuterInE hEdgeMem hFindTb hArgsSz hEvalNext hSafeNext
            hFrE hSpE hRefE hRefME mNext cuEdge hPcNext hFrNext hRefMNext hRunEdge
          have hTgtNe0 : tgt ≠ 0 := bne_iff_ne.mp (hNoEdgeTo0 (tgt, args) hEdgeMem)
          have hFindTbOrd : findBlock? alloc.orderedBlocks.toList tgt = some tb := by
            rw [← blocksLookupEquiv_findBlock_symm hNoDupIds hBlksEq tgt]; exact hFindTb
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
          have hTbParamsValid : ∀ p ∈ tb.params.toList,
              vregLocValid base total alloc p = true ∧ ∀ v, getLoc alloc p ≠ .imm v := by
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
            · intro a ha
              exact hArgsOk a ha
            · intro hAny
              simp only [hAny, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hMemTmpChk
              exact hMemTmpChk
            · exact hTInValid
          let dirtyNext : UInt64 → Prop := fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a
          have hRefNextIR : IRRefinesMachSpill alloc base total dirtyNext
              (tb.params.toList ++ lookupLive inCert tgt)
              (LowerProofs.bindBlockParams tb.params args irstE)
              (execStraight (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList mstE) :=
            irRefinesMachSpill_mono_dirty (fun _ ha => Or.inl ha) hRefNextIR0
          have hEntryLiveEq : blockEntryLive f inCert tgt = tb.params.toList ++ lookupLive inCert tgt := by
            unfold blockEntryLive
            rw [hFindTb, beq_false_of_ne hTgtNe0]
            simp
          have hSpBind : (LowerProofs.bindBlockParams tb.params args irstE).stackPtr =
              rootSp + UInt64.ofNat (mNext.frames.length * 4096) := by
            rw [hFrNext, (bindBlockParams_lookup irstE tb.params args hArgsSz.symm hTbNoDup).2.2.2.1]
            exact hSpE
          rcases ih f alloc inCert outCert tgt (LowerProofs.bindBlockParams tb.params args irstE) envE
              rv irMem' env' _ mNext outerSp dirtyNext hValF hFuncLoaded hBoundsF hEvalNext
              (by simpa [hFrNext] using hOuterSub)
              (fun a ha => Or.inl (hOuterInE a ha))
              (by simpa [hFrNext] using hSafeNext)
              hPcNext hSpBind (by rw [hEntryLiveEq]; exact hRefNextIR) hRefMNext with
            ⟨cuRest, hRestMatch⟩
          -- Prove `emitParallelLocMoves` preserves `rodataBase` and `outerSp` bytes!
          let moves := edgeMoveArray alloc tb.params.toList args.toList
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
                        · rw [locsConflict_symm']; exact hD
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
          have hRoPres : (execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mstE).rodataBase = mstE.rodataBase :=
            (hRefNextIR.rodata_eq.symm.trans (bindBlockParams_lookup irstE tb.params args hArgsSz.symm hTbNoDup).2.2.2.2).trans hRefE.rodata_eq
          refine ⟨cuEdge + cuRest, svmRunMatchesHalted_prepend p h outerSp
            (fun a => dirtyE a ∨ inFrameSpill irstE.stackPtr base total a ∨
              TraceDirtySpills prog sys funcBounds fuel f tgt (LowerProofs.bindBlockParams tb.params args irstE) envE a)
            (fun a => dirtyNext a ∨ TraceDirtySpills prog sys funcBounds fuel f tgt (LowerProofs.bindBlockParams tb.params args irstE) envE a)
            rv irMem' env' mstE _ mE mNext envE envE cuEdge cuRest (hFrNext.trans hFrE.symm) hRoPres hOuterPres ?_
            (fun cu hCu => hRunEdge cu (by omega)) hRestMatch⟩
          intro a ha
          rcases ha with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        -- Inner induction over the remaining statements `stmts` of `blk`!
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
              (irstS : IRState) (envS : σ) (mstS : MachState) (mS : Svm.Machine)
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
              StmtListLoadedFull p f alloc funcEntryPc startPc blkTermPc stmts →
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
              IRRefinesMachSpill alloc base total dirtyS liveB irstS mstS →
              MachRefinesSvm p mstS mS →
              ∃ cuCost : Nat,
                SvmRunMatchesHalted p h outerSp (postDirtyOf stmts dirtyS irstS envS)
                  rv irMem' env' mstS mS envS cuCost by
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
              | ret v =>
                rw [hEvT] at hEval; injection hEval with h1 h2 h3; exact ⟨h1, h2, h3⟩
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
          rcases hStmtsLoop blk.stmts.toList (funcBlockPc f.labelPrefix bid) liveBefore0 irst env mst m dirty
              hOuterInDirty hStmtsImmWf hCallsInit hChkStmts (by rw [← hBlkId]; exact hBlkStmtsLoaded)
              hSafeStmts hTermGoalInit hPc rfl hSpDepth hRefBefore0 hRefM with ⟨cuCost, hBlkMatch⟩
          refine ⟨0 + cuCost, ?_⟩
          have hDirtySub : ∀ a, postDirtyOf blk.stmts.toList dirty irst env a →
              dirty a ∨ TraceDirtySpills prog sys funcBounds (fuel + 1) f bid irst env a := by
            intro a ha
            unfold TraceDirtySpills; rw [hBoundsF, hFindBlk]; dsimp only
            rcases ha with hD | hCur | hSt | hJ
            · exact Or.inl hD
            · exact Or.inr (Or.inl hCur)
            · exact Or.inr (Or.inr (Or.inl hSt))
            · exact Or.inr (Or.inr (Or.inr hJ))
          exact svmRunMatchesHalted_prepend p h outerSp
            (fun a => dirty a ∨ TraceDirtySpills prog sys funcBounds (fuel + 1) f bid irst env a)
            (postDirtyOf blk.stmts.toList dirty irst env)
            rv irMem' env' mst mst m m env env 0 cuCost rfl rfl (fun _ _ => rfl) hDirtySub
            (fun cu _ => ⟨cu, by omega, rfl⟩) hBlkMatch
        -- Proof of `hStmtsLoop` by induction on `stmts`!
        intro stmts
        induction stmts with
        | nil =>
          intro startPc liveB irstS envS mstS mS dirtyS hOuterInS _ _ hChk hLoadedS _ hTermGoal hPcS hFrS hSpS hRefIRS hRefMS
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
          | unreach =>
            rw [hT] at hTermGoal; simp [evalIRTerm] at hTermGoal
          | ret v =>
            rw [hT] at hTermGoal hTermLoaded; dsimp only [evalIRTerm, TermLoadedFull] at hTermGoal hTermLoaded
            rcases hTermGoal with ⟨rfl, rfl, rfl⟩
            rcases hLV : loadVReg alloc v Reg.r0 #[] with ⟨vr, o1⟩
            rw [hLV] at hTermLoaded; dsimp only at hTermLoaded
            let retInsns := (if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)).toList
            let retCu := nonLabelCount retInsns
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
            refine ⟨retCu + 1, ?_⟩
            unfold SvmRunMatchesHalted
            cases hFrCase : mS.frames with
            | nil =>
              intro cu hCu
              have hCuRem : cu = (cu - retCu) + retCu := by omega
              rcases execStraight_refines_svmStepN_pc_frames_v3 p retInsns mstS mS (cu - retCu)
                  hRefMS (by rw [hPcTerm]; exact hTermLoaded.1) with ⟨m1, hSteps1, hPc1, hFr1, hRef1⟩
              have hRun1 : Svm.run p h { toMachine := mS, cu := cu } envS =
                  Svm.run p h { toMachine := m1, cu := cu - retCu } envS := by
                have hE := svmStepN_preserves_svm_run p h retCu _ _ envS hSteps1
                rwa [← hCuRem] at hE
              have hWExit : p.text[m1.pc]? = some (encodeRawWord 0x95 0 0 0 0) := by
                rw [hPc1, hPcTerm]; exact hTermLoaded.2
              have hCu1 : cu - retCu = (cu - retCu - 1) + 1 := by omega
              have ⟨hExitSt, hR0Eq⟩ := compiled_exit_topLevel_refines_svm_step_v3 p
                (execStraight retInsns mstS) m1 (cu - retCu - 1) hRef1 (hFr1.trans hFrCase) hWExit
              have hRunExit : Svm.run p h { toMachine := mS, cu := cu } envS =
                  .exit { toMachine := m1, cu := cu - retCu - 1 } envS := by
                rw [hRun1, hCu1]
                simp only [Svm.run, Svm.runFuel, hExitSt, Nat.add_sub_cancel]
              refine ⟨{ toMachine := m1, cu := cu - retCu - 1 }, execStraight retInsns mstS,
                hRunExit, hR0Eq.trans hRetEval.1, hRef1, ?_⟩
              intro a ha
              rw [hRetEval.2.1]
              apply hRefIRS.mem_agree a
              rintro (hD | hCur)
              · exact ha (Or.inl hD)
              · exact ha (Or.inr (Or.inl hCur))
            | cons frame rest =>
              rcases execStraight_uniform_v3 p h retInsns mstS mS envS hRefMS (by rw [hPcTerm]; exact hTermLoaded.1) with
                ⟨m1, hPc1, hFr1, hRef1, hRun1⟩
              have hWExit : p.text[m1.pc]? = some (encodeRawWord 0x95 0 0 0 0) := by
                rw [hPc1, hPcTerm]; exact hTermLoaded.2
              have hEx := fun cu0 => compiled_exit_callee_refines_svm_step_v3 p
                (execStraight retInsns mstS) m1 cu0 frame rest hRef1 (hFr1.trans hFrCase) hWExit
              let mst1 := execStraight retInsns mstS
              let mstRet := ((((mst1.setReg Reg.r6 frame.r6).setReg Reg.r7 frame.r7).setReg
                Reg.r8 frame.r8).setReg Reg.r9 frame.r9).setReg Reg.r10 frame.r10
              refine ⟨_, mstRet, (hEx 0).2.1, (hEx 0).2.2.1,
                (hEx 0).2.2.2.1.trans hRetEval.1, (hEx 0).2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun cu hCu => ?_⟩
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
              · refine ⟨cu - retCu - 1, by omega, ?_⟩
                rw [hRun1 cu (by omega), show cu - retCu = (cu - retCu - 1) + 1 by omega]
                exact svmStepN_preserves_svm_run p h 1 _ _ envS (by simp [svmStepN, (hEx (cu - retCu - 1)).1])
          | jmp tgt args =>
            rw [hT] at hTermGoal hTermLoaded; dsimp only [evalIRTerm, TermLoadedFull] at hTermGoal hTermLoaded
            rcases hTermLoaded with ⟨tb, hFindTb, hEdgeL⟩
            rw [hFindTb] at hTermGoal; rcases hTermGoal with ⟨hArgsSz, hEvNext, hSafeNext⟩
            let moves := (emitParallelLocMoves (edgeMoveArray alloc tb.params.toList args.toList) Reg.r0 Reg.r5 #[]).toList
            let cuEdge := nonLabelCount moves + 1
            rcases step_edge_moves_v3 p h alloc tb.params args blkTermPc (funcBlockPc f.labelPrefix tgt)
                mstS mS envS hEdgeL hPcTerm hRefMS with
              ⟨mNext, hPcNext, hFrNext, hRefMNext, hRunE⟩
            have hSafeNext' : TraceSpillSafe prog sys funcBounds fuel f tgt
                (LowerProofs.bindBlockParams tb.params args irstS) envS depth
                (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) := by
              simpa [TraceDirtySpills.TraceStmtsDirty] using hSafeNext
            rcases hEdgeStep dirtyS irstS envS mstS mS tgt args tb hOuterInS
                (by rw [hT]; simp [Term.edges]) hFindTb hArgsSz hEvNext hSafeNext'
                hFrS hSpS hRefOut hRefMS mNext cuEdge hPcNext (hFrNext.trans hFrS) hRefMNext hRunE with
              ⟨cuCost, hMatch⟩
            refine ⟨0 + cuCost, svmRunMatchesHalted_prepend p h outerSp (postDirtyOf [] dirtyS irstS envS) _
              rv irMem' env' mstS mstS mS mS envS envS 0 cuCost rfl rfl (fun _ _ => rfl) ?_
              (fun cu _ => ⟨cu, by omega, rfl⟩) hMatch⟩
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hT, evalIRTerm,
              hFindTb, beq_iff_eq.mpr hArgsSz, ↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          | br cond tBlk tArgs eBlk eArgs =>
            rw [hT] at hTermLoaded; dsimp only [TermLoadedFull] at hTermLoaded
            rcases hLV : loadVReg alloc cond Reg.r0 #[] with ⟨cr, o1⟩
            rw [hLV] at hTermLoaded; dsimp only at hTermLoaded
            have hLoadS := loadVReg_sound alloc cond Reg.r0 mstS
            rw [hLV] at hLoadS; dsimp only at hLoadS
            rcases execStraight_uniform_v3 p h o1.toList mstS mS envS hRefMS (by rw [hPcTerm]; exact hTermLoaded.1) with
              ⟨m1, hPc1, hFr1, hRef1, hRun1⟩
            have hPc1Eq : m1.pc = blkTermPc + totalSlotCount o1.toList := by rw [hPc1, hPcTerm]
            let mst1 := execStraight o1.toList mstS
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
            rcases step_cond_branch_v3 p h f alloc (funcBlockPc f.labelPrefix)
                (blkTermPc + totalSlotCount o1.toList) .ne cr (.inr 0)
                tBlk tArgs eBlk eArgs mst1 m1 envS hTermLoaded.2 hPc1Eq hRef1 with
              ⟨tb, mNext, cuBr, hFindTb, hPcNext, hFrNext, hRefMNext, hRunBr⟩
            simp only [hCondMatch] at hFindTb hPcNext hRefMNext hRunBr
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
            rcases hEdgeStep dirtyS irstS envS mst1 m1 tgt args tb hOuterInS hEdgeMem hFindTb hArgsSz hEvNext hSafeNext'
                (hFr1.trans hFrS) hSpS hRefOut1 hRef1 mNext cuBr hPcNext (hFrNext.trans (hFr1.trans hFrS))
                hRefMNext hRunBr with ⟨cuPost, hMatch1⟩
            refine ⟨nonLabelCount o1.toList + cuPost,
              svmRunMatchesHalted_prepend p h outerSp (postDirtyOf [] dirtyS irstS envS) _
                rv irMem' env' mstS mst1 mS m1 envS envS
                (nonLabelCount o1.toList) cuPost hFr1 hLoadS.2.2.2
                (fun a _ => congrFun hLoadS.2.2.1 a) ?_
                (fun cu hCu => ⟨cu - nonLabelCount o1.toList, Nat.le_refl _, hRun1 cu (by omega)⟩) hMatch1⟩
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty]
            rw [hTermEq]; dsimp only; rw [hFindTb]; dsimp only; rw [beq_iff_eq.mpr hArgsSz]; simp only [↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          | brCmpImm op l imm tBlk tArgs eBlk eArgs =>
            rw [hT] at hTermLoaded; dsimp only [TermLoadedFull] at hTermLoaded
            rcases hLV : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
            rw [hLV] at hTermLoaded; dsimp only at hTermLoaded
            have hLoadS := loadVReg_sound alloc l Reg.r0 mstS
            rw [hLV] at hLoadS; dsimp only at hLoadS
            rcases execStraight_uniform_v3 p h o1.toList mstS mS envS hRefMS (by rw [hPcTerm]; exact hTermLoaded.1) with
              ⟨m1, hPc1, hFr1, hRef1, hRun1⟩
            have hPc1Eq : m1.pc = blkTermPc + totalSlotCount o1.toList := by rw [hPc1, hPcTerm]
            let mst1 := execStraight o1.toList mstS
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
                op.evalU64 (irstS.vregs l) (signExt32 imm) := by
              rw [hLrVal]; cases op <;> rfl
            rcases step_cond_branch_v3 p h f alloc (funcBlockPc f.labelPrefix)
                (blkTermPc + totalSlotCount o1.toList) op.toJmpCond lr (.inr imm)
                tBlk tArgs eBlk eArgs mst1 m1 envS hTermLoaded.2 hPc1Eq hRef1 with
              ⟨tb, mNext, cuBr, hFindTb, hPcNext, hFrNext, hRefMNext, hRunBr⟩
            simp only [hCondMatch] at hFindTb hPcNext hRefMNext hRunBr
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
            rcases hEdgeStep dirtyS irstS envS mst1 m1 tgt args tb hOuterInS hEdgeMem hFindTb hArgsSz hEvNext hSafeNext'
                (hFr1.trans hFrS) hSpS hRefOut1 hRef1 mNext cuBr hPcNext (hFrNext.trans (hFr1.trans hFrS))
                hRefMNext hRunBr with ⟨cuPost, hMatch1⟩
            refine ⟨nonLabelCount o1.toList + cuPost,
              svmRunMatchesHalted_prepend p h outerSp (postDirtyOf [] dirtyS irstS envS) _
                rv irMem' env' mstS mst1 mS m1 envS envS
                (nonLabelCount o1.toList) cuPost hFr1 hLoadS.2.2.2
                (fun a _ => congrFun hLoadS.2.2.1 a) ?_
                (fun cu hCu => ⟨cu - nonLabelCount o1.toList, Nat.le_refl _, hRun1 cu (by omega)⟩) hMatch1⟩
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty]
            rw [hTermEq]; dsimp only; rw [hFindTb]; dsimp only; rw [beq_iff_eq.mpr hArgsSz]; simp only [↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
          | brCmp op l r tBlk tArgs eBlk eArgs =>
            rw [hT] at hTermLoaded hTermR5Ok
            dsimp only [TermLoadedFull] at hTermLoaded
            rcases hLV1 : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
            rcases hLV2 : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
            rw [hLV1, hLV2] at hTermLoaded; dsimp only at hTermLoaded
            have hApp := loadVReg_append alloc r Reg.r5 o1
            rw [hLV2] at hApp; dsimp only at hApp
            have hL1 := loadVReg_sound alloc l Reg.r0 mstS
            rw [hLV1] at hL1; dsimp only at hL1
            let st1 := execStraight o1.toList mstS
            have hL2 := loadVReg_sound alloc r Reg.r5 st1
            let mst1 := execStraight o2.toList mstS
            have hMst1Eq : mst1 = execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1 := by
              simp only [mst1, hApp.2, execStraight_append, st1]
            have hM1Mem : mst1.mem = mstS.mem := by rw [hMst1Eq]; exact hL2.2.2.1.trans hL1.2.2.1
            have hM1R10 : mst1.regs Reg.r10 = mstS.regs Reg.r10 := by
              rw [hMst1Eq]; exact (hL2.2.1 Reg.r10 (by decide)).trans (hL1.2.1 Reg.r10 (by decide))
            have hM1Ro : mst1.rodataBase = mstS.rodataBase := by rw [hMst1Eq]; exact hL2.2.2.2.trans hL1.2.2.2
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
                op.evalU64 (irstS.vregs l) (irstS.vregs r) := by
              rw [hLrVal, hRrVal]; cases op <;> rfl
            rcases execStraight_uniform_v3 p h o2.toList mstS mS envS hRefMS (by rw [hPcTerm]; exact hTermLoaded.1) with
              ⟨m1, hPc1, hFr1, hRef1, hRun1⟩
            have hPc1Eq : m1.pc = blkTermPc + totalSlotCount o2.toList := by rw [hPc1, hPcTerm]
            rcases step_cond_branch_v3 p h f alloc (funcBlockPc f.labelPrefix)
                (blkTermPc + totalSlotCount o2.toList) op.toJmpCond lr (.inl rr)
                tBlk tArgs eBlk eArgs mst1 m1 envS hTermLoaded.2 hPc1Eq hRef1 with
              ⟨tb, mNext, cuBr, hFindTb, hPcNext, hFrNext, hRefMNext, hRunBr⟩
            simp only [hCondMatch] at hFindTb hPcNext hRefMNext hRunBr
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
            rcases hEdgeStep dirtyS irstS envS mst1 m1 tgt args tb hOuterInS hEdgeMem hFindTb hArgsSz hEvNext hSafeNext'
                (hFr1.trans hFrS) hSpS hRefOut1 hRef1 mNext cuBr hPcNext (hFrNext.trans (hFr1.trans hFrS))
                hRefMNext hRunBr with ⟨cuPost, hMatch1⟩
            refine ⟨nonLabelCount o2.toList + cuPost,
              svmRunMatchesHalted_prepend p h outerSp (postDirtyOf [] dirtyS irstS envS) _
                rv irMem' env' mstS mst1 mS m1 envS envS
                (nonLabelCount o2.toList) cuPost hFr1 hM1Ro (fun a _ => congrFun hM1Mem a) ?_
                (fun cu hCu => ⟨cu - nonLabelCount o2.toList, Nat.le_refl _, hRun1 cu (by omega)⟩) hMatch1⟩
            intro a ha
            dsimp only [postDirtyOf]
            simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty]
            rw [hTermEq]; dsimp only; rw [hFindTb]; dsimp only; rw [beq_iff_eq.mpr hArgsSz]; simp only [↓reduceIte]
            rcases ha with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr h3))
        | cons s rest stmts_ih =>
          intro startPc liveB irstS envS mstS mS dirtyS hOuterInS hImmAll hCallsAll hChk hLoadedS hSafeS hTermGoal
            hPcS hFrS hSpS hRefIRS hRefMS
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
          -- Split on `s`: `.cmp`, `.syscall`, `.call`, or one of the 13 straight-line stmts!
          by_cases hStraight : isStraightIRStmt s = true
          · -- Case 1: Straight-line statement (all 13 constructors!)
            have hNotSpecial : ∀ op d l r, s ≠ .cmp op d l r := by
              intro op d l r hEq; rw [hEq] at hStraight; simp [isStraightIRStmt] at hStraight
            have hNotSys : ∀ dst? sym args, s ≠ .syscall dst? sym args := by
              intro dst? sym args hEq; rw [hEq] at hStraight; simp [isStraightIRStmt] at hStraight
            have hNotCall : ∀ dst? lbl args, s ≠ .call dst? lbl args := by
              intro dst? lbl args hEq; rw [hEq] at hStraight; simp [isStraightIRStmt] at hStraight
            have hStmtLEq : SafeStraightSeqLoaded p startPc (emitStmt f alloc s 0 #[]).1.toList ∧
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
              | _ => simp only [evalIRProgBlocks.evalIRProgStmts]
                <;> rfl
            have hDirtyUnfold : ∀ a, TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f (s :: rest) irstS envS a =
                match evalIRStmt s irstS with
                | none => False
                | some irst1 => TraceDirtySpills.TraceStmtsDirty prog sys funcBounds fuel f rest irst1 envS a := by
              intro a
              cases s with
              | cmp op d l r => exact absurd rfl (hNotSpecial op d l r)
              | syscall dst? sym args => exact absurd rfl (hNotSys dst? sym args)
              | call dst? lbl args => exact absurd rfl (hNotCall dst? lbl args)
              | _ => simp only [TraceDirtySpills.TraceStmtsDirty]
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
              have hSpEq : irst1.stackPtr = irstS.stackPtr :=
                (evalIRStmt_preserves_sp_rodata s irstS irst1 hEv1).1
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
              rcases execStraight_uniform_v3 p h insns mstS mS envS hRefMS (by rw [hPcS]; exact hStmtLEq.1) with
                ⟨m1, hPc1, hFr1, hRefM1, hRun1⟩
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
                  | _ =>
                    simp [stmtIsNonMem] at hNonMem
              have hRoPres1 : mst1.rodataBase = mstS.rodataBase :=
                (hRefIR1.rodata_eq.symm.trans (evalIRStmt_preserves_sp_rodata s irstS irst1 hEv1).2).trans hRefIRS.rodata_eq
              rcases stmts_ih midPc liveMid irst1 envS mst1 m1 dirtyS hOuterInS hImmRest hCallsRest hChkRest hRestL
                  hSafeRest hTermGoal1 (by rw [hPc1, hPcS, hStmtLEq.2]) (hFr1.trans hFrS) (hSpEq.trans hSpS) hRefIR1 hRefM1 with
                ⟨cuPost, hMatchRest⟩
              refine ⟨nonLabelCount insns + cuPost,
                svmRunMatchesHalted_prepend p h outerSp (postDirtyOf (s :: rest) dirtyS irstS envS)
                  (postDirtyOf rest dirtyS irst1 envS) rv irMem' env' mstS mst1 mS m1 envS envS
                  (nonLabelCount insns) cuPost hFr1 hRoPres1 hOuterPres1 ?_
                  (fun cu hCu => ⟨cu - nonLabelCount insns, Nat.le_refl _, hRun1 cu (by omega)⟩) hMatchRest⟩
              intro a ha
              dsimp only [postDirtyOf] at ha ⊢
              rw [← hSpEq, hDirtyUnfold a, hEvUnfold, hEv1]
              exact ha
          · -- Not straight-line: `.cmp`, `.syscall`, or `.call`!
            cases s with
            | cmp op d l r =>
              dsimp only [StmtLoadedFull] at hStmtL
              rcases hLV1 : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
              rcases hLV2 : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
              rw [hLV1, hLV2] at hStmtL; dsimp only at hStmtL
              rcases hStmtL with ⟨hPreSafe, donePc, hDiamond, hPostSafe, hMidPc⟩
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
              rcases execStraight_uniform_v3 p h o2.toList mstS mS envS hRefMS (by rw [hPcS]; exact hPreSafe) with
                ⟨mPre, hPcPre, hFrPre, hRefPre, hRunPre⟩
              rcases step_cmp_diamond_v3 p h op targetReg lr rr (startPc + totalSlotCount o2.toList) donePc
                  mstPre mPre envS hDiamond (by rw [hPcPre, hPcS]) hRefPre with
                ⟨mMid, hPcMid, hFrMid, hRefMid, hRunDiam⟩
              rcases execStraight_uniform_v3 p h post mstMid mMid envS hRefMid (by rw [hPcMid]; exact hPostSafe) with
                ⟨m1, hPc1, hFr1, hRefM1, hRunPost⟩
              have hOuterPresCmp : ∀ a, outerSp a → mst1.mem a = mstS.mem a := by
                intro a ha
                have hPreMem : mstPre.mem = mstS.mem := by
                  have hApp := loadVReg_append alloc r Reg.r5 o1
                  rw [hLV2] at hApp
                  have hL1 := loadVReg_sound alloc l Reg.r0 mstS; rw [hLV1] at hL1
                  have hL2 := loadVReg_sound alloc r Reg.r5 (execStraight o1.toList mstS)
                  simp only [mstPre, hApp.2, execStraight_append]
                  exact hL2.2.2.1.trans hL1.2.2.1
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
                  have hPostL : post = [.stx .b8 Reg.r10 targetReg soff] := by
                    simp [post, storeVReg, hdl]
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
              rcases stmts_ih midPc liveMid irst1 envS mst1 m1 dirtyS hOuterInS hImmRest hCallsRest hChkRest hRestL
                  hSafeRest hTermGoal (by rw [hPc1, hPcMid, hMidPc]) (hFr1.trans (hFrMid.trans (hFrPre.trans hFrS)))
                  hSpS hCmp.2.2 hRefM1 with ⟨cuPost, hMatchRest⟩
              let cuCmp := nonLabelCount o2.toList + 3 + nonLabelCount post
              refine ⟨cuCmp + cuPost, svmRunMatchesHalted_prepend p h outerSp
                (postDirtyOf (.cmp op d l r :: rest) dirtyS irstS envS)
                (postDirtyOf rest dirtyS irst1 envS) rv irMem' env'
                mstS mst1 mS m1 envS envS cuCmp cuPost (hFr1.trans (hFrMid.trans hFrPre)) hRoPresCmp hOuterPresCmp ?_ ?_ hMatchRest⟩
              · intro a ha
                dsimp only [postDirtyOf] at ha ⊢
                simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hEvCmp]
                exact ha
              · intro cu hCu
                have h1 := hRunPre cu (by omega)
                rcases hRunDiam (cu - nonLabelCount o2.toList) (by omega) with ⟨cu2, hCu2, h2⟩
                have h3 := hRunPost cu2 (by omega)
                exact ⟨cu2 - nonLabelCount post, by omega, h1.trans (h2.trans h3)⟩
            | syscall dst? sym args =>
              dsimp only [StmtLoadedFull] at hStmtL
              rcases hStmtL with ⟨hArgsSafe, hWCall, hPostSafe, hMidPc⟩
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
                  simpa only [hSysCall] using hSafeAfterS
                let argMoves := (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList
                let mstArgs := execStraight argMoves mstS
                have hArgsSound := emitParallelLocMoves_refines_callArgs alloc base total dirtyS liveB args.toList
                  irstS mstS hRefIRS (by simpa using hArgsLe5)
                  (fun a ha => ⟨hUsesInB a (by simpa [Stmt.usedRegs] using ha), hUsesV a (by simpa [Stmt.usedRegs] using ha)⟩)
                rcases execStraight_uniform_v3 p h argMoves mstS mS envS hRefMS (by rw [hPcS]; exact hArgsSafe) with
                  ⟨mArgs, hPcArgs, hFrArgs, hRefArgs, hRunArgs⟩
                have ⟨hHash, hIsSys⟩ := hSysRef.hash_eq sym (evalCallArgs irstS args) irstS.mem envS sysRv sysMem' sysEnv' hSysCall
                have hActiveAgree : MemAgreeOutside (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) irstS.mem mstArgs.mem := by
                  rw [hArgsSound.2.1]; exact hRefIRS.mem_agree
                have hArgI : ∀ (i : Nat) (hi : i < args.size) (hi5 : i < 5),
                    mstArgs.regs ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; exact hi5)) = irstS.vregs args[i] := by
                  intro i hi hi5
                  have h1 := hArgsSound.1 i (by simpa using hi)
                  simpa using h1
                rcases hSysRef.call_refines sym args.size (evalCallArgs irstS args) irstS.mem sysMem' envS sysEnv' sysRv
                    (fun a => dirtyS a ∨ inFrameSpill irstS.stackPtr base total a) mstArgs mArgs
                    hSysCall hRefArgs hActiveAgree
                    (fun h0 => by simp only [evalCallArgs, h0, ↓reduceDIte]; exact hArgI 0 h0 (by omega))
                    (fun h1 => by simp only [evalCallArgs, h1, ↓reduceDIte]; exact hArgI 1 h1 (by omega))
                    (fun h2 => by simp only [evalCallArgs, h2, ↓reduceDIte]; exact hArgI 2 h2 (by omega))
                    (fun h3 => by simp only [evalCallArgs, h3, ↓reduceDIte]; exact hArgI 3 h3 (by omega))
                    (fun h4 => by simp only [evalCallArgs, h4, ↓reduceDIte]; exact hArgI 4 h4 (by omega)) with
                  ⟨mPost, mstPost, hCallOk, hPcPost, hFrPost, hRefPost, hPostR0, hPostRo, hPostRegs, hPostMemAgree, hPostSpillPres⟩
                have hWCall' : p.text[mArgs.pc]? = some (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName sym)) := by
                  rw [hPcArgs, hPcS]; exact hWCall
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
                    readLoc_preserved_across_call alloc base total dirtyS irstS.stackPtr u mstS mstPost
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
                rcases execStraight_uniform_v3 p h post mstPost mPost sysEnv' hRefPost
                    (by rw [hPcPost, hPcArgs, hPcS]; exact hPostSafe) with
                  ⟨m1, hPc1, hFr1, hRefM1, hRunPost⟩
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
                  | none =>
                    rw [hDst2] at hTG; dsimp only at hTG ⊢
                    exact hTG
                  | some d =>
                    rw [hDst2] at hTG; dsimp only at hTG ⊢
                    exact hTG
                rcases stmts_ih midPc liveMid irst1 sysEnv' mst1 m1 dirtyS hOuterInS hImmRest hCallsRest hChkRest hRestL
                    hSafeRest hTermGoalSys
                    (by rw [hPc1, hPcPost, hPcArgs, hPcS, hMidPc])
                    (hFr1.trans (hFrPost.trans (hFrArgs.trans hFrS))) (hSp1Eq.trans hSpS) hRefIR1 hRefM1 with
                  ⟨cuPost, hMatchRest⟩
                let cuSys := nonLabelCount argMoves + 1 + maxSysCu + nonLabelCount post
                refine ⟨cuSys + cuPost, svmRunMatchesHalted_prepend p h outerSp
                  (postDirtyOf (.syscall dst? sym args :: rest) dirtyS irstS envS)
                  (postDirtyOf rest dirtyS irst1 sysEnv') rv irMem' env'
                  mstS mst1 mS m1 envS sysEnv' cuSys cuPost (hFr1.trans (hFrPost.trans hFrArgs))
                  hRoPresSys hOuterPresSys ?_ ?_ hMatchRest⟩
                · intro a ha
                  dsimp only [postDirtyOf] at ha ⊢
                  simp only [evalIRProgBlocks.evalIRProgStmts, TraceDirtySpills.TraceStmtsDirty, hSysCall]
                  rw [← hSp1Eq]; exact ha
                · intro cu hCu
                  have h1 := hRunArgs cu (by omega)
                  let cu1 := cu - nonLabelCount argMoves
                  have hStSys := compiled_callSyscall_refines_svm_step_v3 p mArgs (cu1 - 1) sym
                    hLoadedProg.ver_v3 hHash hIsSys hWCall'
                  rcases hCallOk (cu1 - 1) (by omega) with ⟨cu2, hCu2, hCallEq⟩
                  have hRunSys : Svm.run p h { toMachine := mArgs, cu := cu1 } envS =
                      Svm.run p h { toMachine := mPost, cu := min cu2 (cu1 - 1) } sysEnv' := by
                    rw [show cu1 = (cu1 - 1) + 1 by omega]
                    exact svm_step_syscall_preserves_run p h mArgs (cu1 - 1) (Svm.symbolKey sym)
                      { toMachine := mPost, cu := cu2 } envS sysEnv' hStSys hCallEq
                  have h3 := hRunPost (min cu2 (cu1 - 1)) (by omega)
                  exact ⟨min cu2 (cu1 - 1) - nonLabelCount post, by omega, h1.trans (hRunSys.trans h3)⟩
            | call dst? fnLabel args =>
              dsimp only [StmtLoadedFull] at hStmtL
              rcases hStmtL with ⟨hArgsSafe, ⟨delta, hWCall, hCallTgt, hTgtInB⟩, hPostSafe, hMidPc⟩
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
                    simpa only [hFindH, hSzBeq, ↓reduceIte, hEvCallee, calleeSt, dirtyCallee, dirtyAfterCall, irst1, irstMem] using hSafeAfterS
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
                  rcases execStraight_uniform_v3 p h argMoves mstS mS envS hRefMS (by rw [hPcS]; exact hArgsSafe) with
                    ⟨mArgs, hPcArgs, hFrArgs, hRefArgs, hRunArgs⟩
                  -- Step `callLocal` pushing `frame` and bumping `r10 += 4096`!
                  have hWCall' : p.text[mArgs.pc]? = some (encodeRawWord 0x85 0 1 0 delta.toUInt32) := by
                    rw [hPcArgs, hPcS]; exact hWCall
                  have hCallTgt' : (mArgs.pc : Int) + delta.toInt + 1 = (funcEntryPc fnLabel : Int) := by
                    rw [hPcArgs, hPcS]; exact hCallTgt
                  have hDepthArgs : mArgs.frames.length + 1 < Svm.maxCallDepth := by
                    rw [hFrArgs, hFrS]; exact hDepthSucc
                  have hCallStep := fun cu0 => compiled_callLocal_refines_svm_step_v3 p mstArgs mArgs cu0
                    delta (funcEntryPc fnLabel) hRefArgs hLoadedProg.no_stack_gaps hDepthArgs
                    hCallTgt' hTgtInB hWCall'
                  let pushedFrame : Svm.Frame :=
                    { r6 := mArgs.getReg ⟨6, by decide⟩, r7 := mArgs.getReg ⟨7, by decide⟩,
                      r8 := mArgs.getReg ⟨8, by decide⟩, r9 := mArgs.getReg ⟨9, by decide⟩,
                      r10 := mArgs.getReg ⟨10, by decide⟩, pc := mArgs.pc }
                  let mCalleeEntry := ((mArgs.setFrames (pushedFrame :: mArgs.frames)).setReg ⟨10, by decide⟩
                    (mArgs.getReg ⟨10, by decide⟩ + 4096)).setPc (funcEntryPc fnLabel)
                  let mstCalleeEntry := mstArgs.setReg Reg.r10 (mstArgs.regs Reg.r10 + 4096)
                  have hRefCalleeEntry : MachRefinesSvm p mstCalleeEntry mCalleeEntry := (hCallStep 0).2.2.2
                  -- Step callee entry prologue (`r1..r5 → hf.params`)!
                  let proMoves := (emitParallelLocMoves (entryPrologueMoveArray hc.alloc hf.params.toList) Reg.r0 Reg.r5 #[]).toList
                  let mstCalleeB0 := execStraight proMoves mstCalleeEntry
                  rcases execStraight_uniform_v3 p h proMoves mstCalleeEntry mCalleeEntry envS
                      hRefCalleeEntry (by dsimp only [mCalleeEntry, Svm.Machine.setPc]; rw [← hHfLabel]; exact hHfLoaded.prologue_safe) with
                    ⟨mCalleeB0, hPcCB0, hFrCB0, hRefMCB0, hRunPro⟩
                  -- Establish `IRRefinesMachSpill` at callee block 0!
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
                    checkFuncSSA_params_nodup hf.params hc.alloc.orderedBlocks.toList hHfCfg'.1.1.2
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
                        rw [blocksLookupEquiv_findBlock_symm hHfNoDupIds hHfBlksEq 0]; exact hF0
                      rw [hF0'] at hv; dsimp only at hv
                      have hNil : b0.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hHfB0Ok.1)
                      rw [hNil] at hv
                      simp only [List.nil_append, beq_self_eq_true, ↓reduceIte] at hv
                      rcases List.mem_append.mp hv with h1 | h2
                      · exact h1
                      · exact Array.mem_toList_iff.mpr (hHfB0Ok.2 v h2)
                  have hInitLook := initFuncIRState_lookup hf (args.toList.map irstS.vregs)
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
                  -- Apply outer `ih` to the callee at `fuel` (depth `depth + 1`)!
                  have hFrCB0Eq : mCalleeB0.frames = pushedFrame :: mArgs.frames := hFrCB0
                  have hDepthCB0 : mCalleeB0.frames.length = depth + 1 := by
                    rw [hFrCB0Eq, List.length_cons, hFrArgs, hFrS]
                  have hOuterSubCallee : ∀ a, outerSpCallee a → outerFramesAt rootSp (depth + 1) a := by
                    intro a ha
                    apply (outerFramesAt_succ_iff rootSp depth a).mpr
                    rcases ha with hO | hCur
                    · exact Or.inl (hOuterSub a hO)
                    · apply Or.inr; rw [← hSpS]; exact inFrameSpill_mono_bounds (Nat.zero_le _) (of_decide_eq_true hTotalLe4096) hCur
                  rcases ih hf hc.alloc hc.inCert hc.outCert 0 calleeSt envS cRv cMem' cEnv'
                      mstCalleeB0 mCalleeB0 outerSpCallee dirtyCallee hValHf hHfLoaded hHfBounds hEvCallee
                      (by rw [hDepthCB0]; exact hOuterSubCallee)
                      (fun a ha => ha.elim (fun hO => Or.inl (hOuterInS a hO)) Or.inr)
                      (by rw [hDepthCB0]; exact hSafeHf)
                      (by rw [hPcCB0]; dsimp only [mCalleeEntry, Svm.Machine.setPc]; rw [← hHfLabel]; exact hHfLoaded.entry_to_b0)
                      (by rw [hDepthCB0]; exact hSpCallee)
                      hRefCalleeB0 hRefMCB0 with
                    ⟨cuCallee, hCalleeMatch⟩
                  -- Extract callee's deterministic return state (`mCalleeB0.frames = pushedFrame :: mArgs.frames`!)
                  unfold SvmRunMatchesHalted at hCalleeMatch
                  rw [hFrCB0Eq] at hCalleeMatch
                  rcases hCalleeMatch with
                    ⟨mRet, mstRet, hPcRet, hFrRet, hRetR0, hRefMRet,
                     hMR0, hMR6, hMR7, hMR8, hMR9, hMR10, hMRo, hMemRet, hOutRet, hRunCallee⟩
                  -- Prove callee's entry prologue preserved `outerSpCallee` bytes!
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
                                  · rw [locsConflict_symm']; exact hD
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
                  -- Callee preserved ALL `outerSpCallee = outerSp ∨ inFrameSpill sp base total` bytes!
                  have hRetSpillPres : ∀ a, outerSpCallee a → mstRet.mem a = mstS.mem a :=
                    fun a ha => (hOutRet a ha).trans (hProMemOut a ha)
                  -- Callee returned with `MemAgreeOutside (dirtyAfterCall ∨ inFrameSpill sp base total)`!
                  have hRetMemAgree : MemAgreeOutside (fun a => dirtyAfterCall a ∨ inFrameSpill irstS.stackPtr base total a)
                      cMem' mstRet.mem := by
                    intro a ha
                    apply hMemRet a
                    rintro ((hD | hCur) | hTr)
                    · exact ha (Or.inl (Or.inl hD))
                    · exact ha (Or.inr hCur)
                    · exact ha (Or.inl (Or.inr hTr))
                  -- Relate callee-saved registers `r6..r10` and `rodataBase` back to `mstS`!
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
                  -- All caller vregs in `liveMid \ dst?` are preserved across the call!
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
                      readLoc_preserved_across_call alloc base total outerSp irstS.stackPtr u mstS mstRet
                        hRefIRS.sp_eq.symm (hLiveMidValid u hu) hCallOkU hRetRegs hRetSpillPres
                    exact (hRefIRS.live_eq u huInB).trans hPresU.symm
                  -- Store return value `r0 → dst?` (if present) and step `post`!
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
                  rcases execStraight_uniform_v3 p h post mstRet mRet cEnv' hRefMRet
                      (by rw [hPcRet]; dsimp only [pushedFrame]; rw [hPcArgs, hPcS]; exact hPostSafe) with
                    ⟨m1, hPc1, hFr1, hRefM1, hRunPost⟩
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
                  -- Rewrite `hTermGoal` to match `dirtyAfterCall`!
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
                    | none =>
                      rw [hDst2] at hTG; dsimp only at hTG ⊢
                      exact hTG
                    | some d =>
                      rw [hDst2] at hTG; dsimp only at hTG ⊢
                      exact hTG
                  rcases stmts_ih midPc liveMid irst1 cEnv' mst1 m1 dirtyAfterCall
                      (fun a ha => Or.inl (hOuterInS a ha)) hImmRest hCallsRest hChkRest hRestL
                      hSafeRest hTermGoalCall
                      (by rw [hPc1, hPcRet]; dsimp only [pushedFrame]; rw [hPcArgs, hPcS, hMidPc])
                      (hFr1.trans (hFrRet.trans (hFrArgs.trans hFrS)))
                      (hSp1Eq.trans hSpS) hRefIR1 hRefM1 with
                    ⟨cuPost, hMatchRest⟩
                  let cuCall := nonLabelCount argMoves + 1 + nonLabelCount proMoves + cuCallee + nonLabelCount post
                  refine ⟨cuCall + cuPost, svmRunMatchesHalted_prepend p h outerSp
                    (postDirtyOf (.call dst? fnLabel args :: rest) dirtyS irstS envS)
                    (postDirtyOf rest dirtyAfterCall irst1 cEnv') rv irMem' env'
                    mstS mst1 mS m1 envS cEnv' cuCall cuPost
                    (hFr1.trans (hFrRet.trans hFrArgs)) hRoPresCall hOuterPresCall ?_ ?_ hMatchRest⟩
                  · intro a ha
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
                  · intro cu hCu
                    have h1 := hRunArgs cu (by omega)
                    let cu1 := cu - nonLabelCount argMoves
                    have h2 : Svm.run p h { toMachine := mArgs, cu := cu1 } envS =
                        Svm.run p h { toMachine := mCalleeEntry, cu := cu1 - 1 } envS := by
                      rw [show cu1 = (cu1 - 1) + 1 by omega]
                      exact svm_step_one_preserves_run p h mArgs mCalleeEntry (cu1 - 1) envS (hCallStep (cu1 - 1)).1
                    have h3 := hRunPro (cu1 - 1) (by omega)
                    rcases hRunCallee (cu1 - 1 - nonLabelCount proMoves) (by omega) with ⟨cuRet, hCuRet, h4⟩
                    have h5 := hRunPost cuRet (by omega)
                    exact ⟨cuRet - nonLabelCount post, by omega, h1.trans (h2.trans (h3.trans (h4.trans h5)))⟩
            | _ => simp [isStraightIRStmt] at hStraight

/-! ### 6. Top-Level Whole-Program End-to-End Theorems (`SbfIR` → `Svm.run` & Bounty Transfer) -/

/-- **Headline Whole-Program Backend Refinement Theorem (`evalIRProg` → `asymmetric-research/lean-svm`'s `Svm.run`)**:
    Given ANY compiled multi-function `SbfIR.Program` (`entry` + arbitrary `helpers`):
    1. `validateProgramRefinement prog entryCert helperCerts = true` (pure boolean checker, verified 8/8 & 227/227 on real `percolator-lean`),
    2. `ProgramLoadedFull p prog entryCert helperCerts funcEntryPc funcBlockPc` (all emitted instructions loaded in `p.text`),
    3. `SyscallHandlerRefines p h sys maxSysCu` (host syscalls/CPIs match `Svm.SyscallHandler`),
    4. `evalIRProg prog sys fuel inputPtr irMem rootSp rodataBase env = .halted rv irMem' env'` with `TraceSpillSafe` (user memory accesses stay outside active/returned private spill slots and call depth `< 64`),
    5. Initial sBPF v3 machine `m0` at `p.entryPc = funcEntryPc prog.entry.labelPrefix` with `m0.frames = []`, `m0.getReg 1 = inputPtr`, `m0.getReg 10 = rootSp`, and exact initial memory `irMem = mst0.mem`,

    Then there exists a finite CU budget `cuCost` such that for EVERY `cu ≥ cuCost`, executing
    `Svm.run p h { toMachine := m0, cu } env` halts cleanly with `.exit s' env'`:
    - exact same host environment `env'` (including all CPI / log / sysvar effects),
    - exact same return code `s'.toMachine.getReg 0 = rv`,
    - `MachRefinesSvm p mst' s'.toMachine`,
    - **BIT-EXACT memory equality `MemAgreeOutside (anyStackFrame rootSp) irMem' mst'.mem`** on
      EVERY non-stack Solana byte (100% of accounts `0x400000000+`, heap `0x300000000+`, rodata `0x100000000+`)! -/
theorem lowered_program_refines_asymmetric_svm_run {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (prog : Program) (sys : IRSyscallSem σ) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (fuel : Nat) (inputPtr rootSp rodataBase : UInt64)
    (irMem irMem' : UInt64 → UInt8) (env env' : σ) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine)
    (hSysRef : SyscallHandlerRefines p h sys maxSysCu)
    (hValProg : validateProgramRefinement prog entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p prog entryCert helperCerts funcEntryPc funcBlockPc)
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
    (hRefM0 : MachRefinesSvm p mst0 m0) :
    ∃ cuCost : Nat,
      ∀ cu, cuCost ≤ cu →
        ∃ (s' : Svm.VmState) (mst' : MachState),
          Svm.run p h { toMachine := m0, cu := cu } env = .exit s' env' ∧
          s'.toMachine.getReg ⟨0, by decide⟩ = rv ∧
          MachRefinesSvm p mst' s'.toMachine ∧
          MemAgreeOutside (anyStackFrame rootSp) irMem' mst'.mem := by
  -- Extract entry validation facts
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
  -- Prove all functions in `prog` have `(funcBounds f).2 ≤ 4096` for `traceDirtySpills_subset_anyStackFrame`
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
  -- Step entry prologue `r1 → prog.entry.params[0]`
  let eBase := alignedBaseStack prog.entry.stackAllocBytes
  let eTotal := entryCert.alloc.totalStackBytes
  let proMoves := (emitParallelLocMoves (entryPrologueMoveArray entryCert.alloc prog.entry.params.toList) Reg.r0 Reg.r5 #[]).toList
  let mstB0 := execStraight proMoves mst0
  rcases execStraight_uniform_v3 p h proMoves mst0 m0 env hRefM0
      (by rw [hPc0, ← hLoadedProg.entry_pc_eq]; exact hLoadedProg.entry_loaded.prologue_safe) with
    ⟨mB0, hPcB0, hFrB0, hRefMB0, hRunPro⟩
  let initSt := initFuncIRState prog.entry [inputPtr] irMem rootSp rodataBase
  have hInitLook := initFuncIRState_lookup prog.entry [inputPtr] irMem rootSp rodataBase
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
        rw [blocksLookupEquiv_findBlock_symm hENoDupIds hEBlksEq 0]; exact hF0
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
  rcases evalIRProgBlocks_refines_svm_run_v3 p h prog sys maxSysCu entryCert helperCerts
      funcEntryPc funcBlockPc funcBounds rootSp hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers
      fuel prog.entry entryCert.alloc entryCert.inCert entryCert.outCert 0 initSt env rv irMem' env'
      mstB0 mB0 (fun _ => False) (fun _ => False) hValEntry hLoadedProg.entry_loaded hBoundsEntry
      hEval (fun _ hF => False.elim hF) (fun _ hF => False.elim hF)
      (by rw [hFrB0Nil]; exact hSafe) hPcB0Eq hSpInit hRefB0 hRefMB0 with
    ⟨cuBody, hBodyMatch⟩
  unfold SvmRunMatchesHalted at hBodyMatch
  rw [hFrB0Nil] at hBodyMatch
  refine ⟨nonLabelCount proMoves + cuBody, fun cu hCu => ?_⟩
  have h1 := hRunPro cu (by omega)
  rcases hBodyMatch (cu - nonLabelCount proMoves) (by omega) with ⟨s', mst', hRunBody, hR0, hRef', hMem'⟩
  refine ⟨s', mst', h1.trans hRunBody, hR0, hRef', fun a ha => ?_⟩
  apply hMem' a
  rintro (hF | hTr)
  · exact False.elim hF
  · exact ha (traceDirtySpills_subset_anyStackFrame prog sys funcBounds rootSp hAllBoundsLe
      fuel prog.entry 0 initSt env 0 (fun _ => False) a (List.mem_cons_self ..)
      (by rw [hInitLook.2.2.1]; simp) hSafe hTr)

/-- **Whole-Program End-to-End `CompiledProgramRefines` Builder (`SbfIR` + `Svm.verify` → `CompiledProgramRefines`)**:
    Constructs `CompiledProgramRefines p h Abs specStep` directly from:
    - `Svm.verify p = .ok ()`,
    - `validateProgramRefinement prog entryCert helperCerts = true`,
    - `ProgramLoadedFull` + `SyscallHandlerRefines`,
    - `hIrImplementsSpec` (discharged in `SolanaMToIrEquiv.lean` from `SolanaM` frontend proofs!). -/
theorem lowered_program_builds_compiled_program_refines {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (prog : Program) (sys : IRSyscallSem σ) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (Abs : Svm.VmState → σ → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (hVerify : Svm.verify p = .ok ())
    (hSysRef : SyscallHandlerRefines p h sys maxSysCu)
    (hValProg : validateProgramRefinement prog entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p prog entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds prog.entry.labelPrefix = (alignedBaseStack prog.entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hEntryOneParam : prog.entry.params.size = 1)
    (hIrImplementsSpec : ∀ (s0 : Svm.VmState) (env0 : σ) (st0 : SvmState),
      Abs s0 env0 st0 →
      ∃ (fuel : Nat) (mst0 : MachState) (irMem' : UInt64 → UInt8) (env' : σ),
        s0.toMachine.pc = p.entryPc ∧
        s0.toMachine.frames = [] ∧
        MachRefinesSvm p mst0 s0.toMachine ∧
        evalIRProg prog sys fuel (mst0.regs Reg.r1) mst0.mem (mst0.regs Reg.r10) mst0.rodataBase env0 =
          .halted (specStep st0).2 irMem' env' ∧
        TraceSpillSafe prog sys funcBounds fuel prog.entry 0
          (initFuncIRState prog.entry [mst0.regs Reg.r1] mst0.mem (mst0.regs Reg.r10) mst0.rodataBase)
          env0 0 (fun _ => False) ∧
        (∀ cuCost, (∀ cu, cuCost ≤ cu →
          ∃ sDet mstDet,
            Svm.run p h { toMachine := s0.toMachine, cu } env0 = .exit sDet env' ∧
            sDet.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 ∧
            MachRefinesSvm p mstDet sDet.toMachine ∧
            MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) irMem' mstDet.mem) →
          cuCost ≤ s0.cu) ∧
        ∀ (s' : Svm.VmState) (mst' : MachState),
          s'.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 →
          MachRefinesSvm p mst' s'.toMachine →
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) irMem' mst'.mem →
          Abs s' env' (specStep st0).1) :
    CompiledProgramRefines p h Abs specStep where
  ver_v3 := hLoadedProg.ver_v3
  verified := hVerify
  run_refines := by
    intro s0 env0 st0 hAbs s' env' hRun
    rcases hIrImplementsSpec s0 env0 st0 hAbs with
      ⟨fuel, mst0, irMem', envDet, hPc, hFr, hRef0, hEval, hSafe, hCuOk, hPostAbs⟩
    rcases lowered_program_refines_asymmetric_svm_run p h prog sys maxSysCu entryCert helperCerts
        funcEntryPc funcBlockPc funcBounds fuel (mst0.regs Reg.r1) (mst0.regs Reg.r10) mst0.rodataBase
        mst0.mem irMem' env0 envDet (specStep st0).2 mst0 s0.toMachine hSysRef hValProg hLoadedProg
        hBoundsEntry hBoundsHelpers hEntryOneParam hEval hSafe hPc hFr rfl rfl rfl rfl hRef0 with
      ⟨cuCost, hRunDet⟩
    rcases hRunDet s0.cu (hCuOk cuCost hRunDet) with ⟨sDet, mstDet, hRunEq, hR0Det, hRefDet, hMemDet⟩
    have hsMk : ({ toMachine := s0.toMachine, cu := s0.cu } : Svm.VmState) = s0 := by cases s0; rfl
    rw [hsMk] at hRunEq
    have hEqRes : Svm.Outcome.exit s' env' = Svm.Outcome.exit sDet envDet := hRun.symm.trans hRunEq
    injection hEqRes with hSEq hEnvEq
    subst hSEq; subst hEnvEq
    exact ⟨hR0Det, hPostAbs s' mstDet hR0Det hRefDet hMemDet⟩

/-- **HEADLINE WHOLE-PROGRAM BOUNTY TRANSFER THEOREM (`lowered_program_preserves_bounty_inv`)**:
    End-to-end invariant transfer from a full multi-function, syscall/CPI-aware, spill-aware
    `SbfIR.Program` directly onto **`asymmetric-research/lean-svm`'s `Svm.run` AND
    `Svm.Conformance.observe`**! -/
theorem lowered_program_preserves_bounty_inv {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (prog : Program) (sys : IRSyscallSem σ) (maxSysCu : Nat)
    (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (Abs : Svm.VmState → σ → SvmState → Prop)
    (specStep : SvmState → SvmState × UInt64)
    (Inv : SvmState → Prop)
    (hVerify : Svm.verify p = .ok ())
    (hSysRef : SyscallHandlerRefines p h sys maxSysCu)
    (hValProg : validateProgramRefinement prog entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p prog entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds prog.entry.labelPrefix = (alignedBaseStack prog.entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts prog.helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (hEntryOneParam : prog.entry.params.size = 1)
    (hIrImplementsSpec : ∀ (s0 : Svm.VmState) (env0 : σ) (st0 : SvmState),
      Abs s0 env0 st0 →
      ∃ (fuel : Nat) (mst0 : MachState) (irMem' : UInt64 → UInt8) (env' : σ),
        s0.toMachine.pc = p.entryPc ∧
        s0.toMachine.frames = [] ∧
        MachRefinesSvm p mst0 s0.toMachine ∧
        evalIRProg prog sys fuel (mst0.regs Reg.r1) mst0.mem (mst0.regs Reg.r10) mst0.rodataBase env0 =
          .halted (specStep st0).2 irMem' env' ∧
        TraceSpillSafe prog sys funcBounds fuel prog.entry 0
          (initFuncIRState prog.entry [mst0.regs Reg.r1] mst0.mem (mst0.regs Reg.r10) mst0.rodataBase)
          env0 0 (fun _ => False) ∧
        (∀ cuCost, (∀ cu, cuCost ≤ cu →
          ∃ sDet mstDet,
            Svm.run p h { toMachine := s0.toMachine, cu } env0 = .exit sDet env' ∧
            sDet.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 ∧
            MachRefinesSvm p mstDet sDet.toMachine ∧
            MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) irMem' mstDet.mem) →
          cuCost ≤ s0.cu) ∧
        ∀ (s' : Svm.VmState) (mst' : MachState),
          s'.toMachine.getReg ⟨0, by decide⟩ = (specStep st0).2 →
          MachRefinesSvm p mst' s'.toMachine →
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) irMem' mst'.mem →
          Abs s' env' (specStep st0).1)
    (hSpecPres : ∀ st, Inv st → (specStep st).2 = 0 → Inv (specStep st).1)
    (s s' : Svm.VmState) (env env' : σ) (st : SvmState)
    (hAbs : Abs s env st)
    (hRun : Svm.run p h s env = .exit s' env') :
    Svm.Conformance.observe p h s env = { status := .ok, r0 := (specStep st).2, cu := s'.cu } ∧
    (Inv st → s'.getReg ⟨0, by decide⟩ = 0 → ∃ st', Abs s' env' st' ∧ Inv st') ∧
    ((specStep st).2 ≠ 0 → s'.getReg ⟨0, by decide⟩ ≠ 0) := by
  have hRef := lowered_program_builds_compiled_program_refines p h prog sys maxSysCu entryCert helperCerts
    funcEntryPc funcBlockPc funcBounds Abs specStep hVerify hSysRef hValProg hLoadedProg
    hBoundsEntry hBoundsHelpers hEntryOneParam hIrImplementsSpec
  exact ⟨(compiled_program_observable_matches_spec hRef s s' env env' st hAbs hRun).1,
         fun hInv hOk => compiled_program_preserves_bounty_invariant Inv hRef hSpecPres s s' env env' st hAbs hInv hRun hOk,
         fun hRej => compiled_program_rejects_unauthorized_in_svm hRef s s' env env' st hAbs hRej hRun⟩

/-- **Non-Vacuity Witness (`lowered_program_refines_nonvacuous`)**:
    Concretely exhibits a real compiled sBPF v3 `Program` (`entry(r1) { v1 := 0; ret v1 }`),
    `FuncCert`, `Svm.Program`, `MachState`, and `Svm.Machine` satisfying BOTH
    `validateProgramRefinement = true`, `ProgramLoadedFull`, AND `MachRefinesSvm`,
    proving mechanically that the PC-indexed `ProgramLoadedFull` refinement contract
    cannot be vacuously `False`! -/
theorem lowered_program_refines_nonvacuous :
    ∃ (p : Svm.Program) (prog : Program) (entryCert : FuncCert)
      (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
      (mst0 : MachState) (m0 : Svm.Machine),
      validateProgramRefinement prog entryCert [] = true ∧
      ProgramLoadedFull p prog entryCert [] funcEntryPc funcBlockPc ∧
      m0.pc = p.entryPc ∧
      m0.frames = [] ∧
      MachRefinesSvm p mst0 m0 := by
  let blk0 : Block := { id := 0, params := #[], stmts := #[.constImm 1 0], term := .ret 1 }
  let entryFn : Func := {
    name := "noop_entry", labelPrefix := "noop_", isEntry := true,
    params := #[0], blocks := #[blk0], stackAllocBytes := 0, nextVReg := 2
  }
  let prog : Program := { entry := entryFn, helpers := #[], rodata := {} }
  let locs : Std.HashMap VReg Loc := (∅ : Std.HashMap VReg Loc)
    |>.insert 0 (.reg Reg.r1)
    |>.insert 1 (.reg Reg.r2)
  let alloc : AllocResult := {
    locs := locs, totalStackBytes := 0, spillCount := 0, usesScratch := false, orderedBlocks := #[blk0]
  }
  let entryCert : FuncCert := {
    func := entryFn, alloc := alloc, inCert := [(0, [])], outCert := [(0, [])]
  }
  let p : Svm.Program := {
    version := .v3
    text := #[
      encodeRawWord (alu64ImmOpc .mov) Reg.r2.idx 0 0 (0 : Int32).toUInt32,
      encodeRawWord (alu64RegOpc .mov) Reg.r0.idx Reg.r2.idx 0 0,
      encodeRawWord 0x95 0 0 0 0
    ]
    entryPc := 0, textOff := 0, isCalldest := fun _ => false, isSyscall := fun _ => false, vasAdjust := false
  }
  let mst0 : MachState := { regs := fun _ => 0, mem := fun _ => 0, rodataBase := 0 }
  let emptyMem : Svm.Memory := { rodata := .empty, stack := .empty, heap := .empty, input := #[] }
  let m0 : Svm.Machine := { reg := Vector.replicate 16 0, pc := 0, frames := [], mem := emptyMem }
  have hLoc0 : getLoc alloc 0 = .reg Reg.r1 := by
    simp [getLoc, alloc, locs, Std.HashMap.getD_insert]
  have hLoc1 : getLoc alloc 1 = .reg Reg.r2 := by
    simp [getLoc, alloc, locs]
  have hPro : (emitParallelLocMoves (entryPrologueMoveArray alloc entryFn.params.toList) Reg.r0 Reg.r5 #[]).toList = [] := by
    simp [entryPrologueMoveArray, entryFn, hLoc0, emitParallelLocMoves, emitParallelLocMovesLoop]
  refine ⟨p, prog, entryCert, (fun _ => 0), (fun _ _ => 0), mst0, m0, ?_, ?_, rfl, rfl, ?_⟩
  · simp [validateProgramRefinement, validateFuncRefinementFull, checkAllocCert, checkStmtsBackward,
      stmtDstValid, vregLocValid, stmtRegSafety, stmtUsesScratchR5, pairwiseDisjointLocs,
      checkBlocksCFG, checkFuncSSA, collectAllDefVRegs, checkProgramCFG, getLoc,
      prog, entryCert, entryFn, blk0, alloc, locs,
      Std.HashMap.getD_insert, Std.HashMap.getElem?_insert,
      locWellFormed, isAllocatableReg, alignedBaseStack, locsConflict, listNoDup, findBlock?, lookupLive,
      stmtImmWellFormed, Stmt.defReg?, Stmt.usedRegs, Stmt.isCallLike, Term.edges, Term.directUses,
      blocksLookupEquiv, Reg.r1, Reg.r2, Reg.r5]
  · refine ⟨rfl, rfl, rfl, ?_, fun _ _ h => by cases h⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hPro]; trivial
    · rw [hPro]; rfl
    · intro blk hBlk
      have hEq : blk = blk0 := by simpa [entryCert, alloc] using hBlk
      subst hEq
      refine ⟨1, ?_, ?_⟩
      · refine ⟨1, ?_, rfl⟩
        have hEm : (emitStmt entryFn alloc (.constImm 1 0) 0 #[]).1.toList = [.alu64Imm .mov Reg.r2 0] := by
          simp [emitStmt, hLoc1, emitConst64, fitsInt32]
        refine ⟨?_, ?_⟩
        · rw [hEm]
          refine ⟨?_, trivial⟩
          intro _ m_ hPc _
          refine ⟨by decide, by decide, ?_, fun h => by rcases h with h | h <;> cases h⟩
          rw [hPc]; rfl
        · rw [hEm]; rfl
      · dsimp only [TermLoadedFull, blk0]
        have hLv : loadVReg alloc 1 Reg.r0 #[] = (Reg.r2, #[]) := by
          simp [loadVReg, hLoc1]
        rw [hLv]; dsimp only
        refine ⟨?_, rfl⟩
        refine ⟨?_, trivial⟩
        intro _ m_ hPc _
        refine ⟨by decide, by decide, ?_, fun h => by rcases h with h | h <;> cases h⟩
        rw [hPc]; rfl
  · refine ⟨rfl, fun r hr => by simp [mst0, m0, Svm.Machine.getReg], ?_⟩
    intro sz vaddr l hTr
    have hPos : 0 < (toSvmMemSz sz).bytes := by cases sz <;> decide
    have hNone := emptyMem_translate_none p.memCfg vaddr (toSvmMemSz sz).bytes hPos false
    rw [hNone] at hTr; cases hTr

end EquivAsymmetricSvm





