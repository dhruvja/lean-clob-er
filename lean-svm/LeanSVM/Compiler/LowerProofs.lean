/-
  LeanSVM.Compiler.LowerProofs
  Formal SbfIR Operational Semantics, `LeanSVM.Compiler.Lower` Soundness (`ValLayout` / SROA /
  `packValToLayout` / `unpackValFromRegs` / `stripRedArg` / hardware intrinsic arity /
  primitive & arithmetic lowering semantic equivalence), and Whole-Program CFG Translation
  Validation & Refinement (`validateIrFunc`, `validateBlockCodegen`, `validateCfgRefinement`,
  `validateCfgRefinement_sound`).

  Zero external dependencies, 0 `sorry`, 0 custom axioms.
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.Lower
import LeanSVM.Compiler.Validate
import LeanSVM.Compiler.CodeGen
import LeanSVM.Compiler.Proofs

namespace LeanSVM.Compiler.LowerProofs

open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs

deriving instance DecidableEq for Stmt, Term, Block

instance : BEq Block := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq Block where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

private theorem reg_eq_of_beq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Reg.mk (eq_of_beq h)

private theorem reg_beq_refl (a : Reg) : (a == a) = true := by
  cases a; exact beq_self_eq_true _

instance : LawfulBEq Loc where
  eq_of_beq {a b} h := by
    cases a with
    | reg r1 =>
      cases b with
      | reg r2 => exact congrArg Loc.reg (reg_eq_of_beq h)
      | stack _ | imm _ => cases h
    | stack o1 =>
      cases b with
      | stack o2 => exact congrArg Loc.stack (eq_of_beq h)
      | reg _ | imm _ => cases h
    | imm v1 =>
      cases b with
      | imm v2 => exact congrArg Loc.imm (eq_of_beq h)
      | reg _ | stack _ => cases h
  rfl {a} := by
    cases a with
    | reg r => exact reg_beq_refl r
    | stack o => exact beq_self_eq_true o
    | imm v => exact beq_self_eq_true v

/-! ## 1. Formal SbfIR Operational Semantics -/

/-- Runtime state of an `SbfIR` execution: SSA virtual registers, byte-addressable flat memory,
    stack frame pointer (`r10`), and `.rodata` base virtual address. -/
structure IRState where
  vregs      : VReg → UInt64
  mem        : UInt64 → UInt8
  stackPtr   : UInt64
  rodataBase : UInt64

def IRState.setVReg (st : IRState) (r : VReg) (v : UInt64) : IRState :=
  { st with vregs := fun r' => if r' == r then v else st.vregs r' }

def IRState.setMem (st : IRState) (m : UInt64 → UInt8) : IRState :=
  { st with mem := m }

@[simp] theorem IRState.setVReg_same (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).vregs r = v := by
  simp [IRState.setVReg]

@[simp] theorem IRState.setVReg_ne (st : IRState) (r r' : VReg) (v : UInt64) (h : r' ≠ r) :
    (st.setVReg r v).vregs r' = st.vregs r' := by
  simp [IRState.setVReg, h]

@[simp] theorem IRState.setVReg_mem (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).mem = st.mem := rfl

@[simp] theorem IRState.setVReg_stackPtr (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).stackPtr = st.stackPtr := rfl

@[simp] theorem IRState.setVReg_rodata (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).rodataBase = st.rodataBase := rfl

@[simp] theorem IRState.setMem_vregs (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).vregs = st.vregs := rfl

@[simp] theorem IRState.setMem_mem (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).mem = m := rfl

@[simp] theorem IRState.setMem_stackPtr (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).stackPtr = st.stackPtr := rfl

@[simp] theorem IRState.setMem_rodata (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).rodataBase = st.rodataBase := rfl

/-- Apply a list of `(param, value)` bindings to `st` (used for parallel SSA block-parameter transfer). -/
def bindParallelVals (st : IRState) : List (VReg × UInt64) → IRState
  | [] => st
  | (p, v) :: rest => bindParallelVals (st.setVReg p v) rest

/-- Parallel SSA block-parameter binding: evaluates ALL `args` in the pre-state `st` before
    updating `params`, matching `CodeGen.emitParallelLocMoves`. -/
def bindBlockParams (params args : Array VReg) (st : IRState) : IRState :=
  bindParallelVals st (params.toList.zip (args.toList.map st.vregs))

@[simp] theorem bindParallelVals_mem (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).mem = st.mem := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

@[simp] theorem bindParallelVals_stackPtr (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).stackPtr = st.stackPtr := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

@[simp] theorem bindParallelVals_rodata (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).rodataBase = st.rodataBase := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

theorem bindParallelVals_vregs_not_mem (st : IRState) (bs : List (VReg × UInt64)) (v : VReg)
    (hNot : ∀ p u, (p, u) ∈ bs → p ≠ v) :
    (bindParallelVals st bs).vregs v = st.vregs v := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, u⟩
    have hpv : v ≠ p := (hNot p u (List.mem_cons_self ..)).symm
    have hRest : ∀ p' u', (p', u') ∈ rest → p' ≠ v :=
      fun p' u' hm => hNot p' u' (List.mem_cons_of_mem _ hm)
    rw [bindParallelVals, ih (st.setVReg p u) hRest, IRState.setVReg_ne st p v u hpv]

theorem bindParallelVals_vregs_mem_nodup (st : IRState) (ps : List VReg) (vs : List UInt64)
    (hLen : ps.length = vs.length) (hNoDup : listNoDup ps = true)
    (i : Nat) (hi : i < ps.length) :
    (bindParallelVals st (ps.zip vs)).vregs ps[i] = vs[i]'(by omega) := by
  induction ps generalizing st vs i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons p rest ih =>
    cases vs with
    | nil => simp at hLen
    | cons u us =>
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
      rcases hNoDup with ⟨hNotIn, hNoDupRest⟩
      simp only [List.zip_cons_cons, bindParallelVals]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hNotMem : ∀ p' u', (p', u') ∈ rest.zip us → p' ≠ p := by
          intro p' u' hmem hEq
          subst hEq
          have hc : rest.contains p' = true := List.contains_iff_mem.mpr (List.of_mem_zip hmem).1
          rw [hNotIn] at hc; cases hc
        rw [bindParallelVals_vregs_not_mem _ _ _ hNotMem, IRState.setVReg_same]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
        exact ih (st.setVReg p u) us (by simp at hLen; exact hLen) hNoDupRest j hj

@[simp] theorem bindBlockParams_empty (st : IRState) :
    bindBlockParams #[] #[] st = st := rfl

@[simp] theorem bindBlockParams_singleton (p a : VReg) (st : IRState) :
    bindBlockParams #[p] #[a] st = st.setVReg p (st.vregs a) := rfl

/-- Small-step operational semantics of a single `SbfIR` statement.
    Returns `none` on hardware-trapping division/modulo by zero or external calls/syscalls. -/
def evalIRStmt (s : Stmt) (st : IRState) : Option IRState :=
  match s with
  | .constImm d val => some (st.setVReg d val)
  | .constRodata d off => some (st.setVReg d (st.rodataBase + off.toUInt64))
  | .mov d src => some (st.setVReg d (st.vregs src))
  | .binOp op d l r =>
    if (op == .div64 || op == .mod64) && st.vregs r == 0 then none
    else if (op == .div32 || op == .mod32) && (st.vregs r).toUInt32 == 0 then none
    else some (st.setVReg d (evalBinOp op (st.vregs l) (st.vregs r)))
  | .binImm op d l imm =>
    if (op == .div64 || op == .mod64) && signExt32 imm == 0 then none
    else if (op == .div32 || op == .mod32) && imm.toUInt32 == 0 then none
    else some (st.setVReg d (evalBinImm op (st.vregs l) imm))
  | .neg64 d src => some (st.setVReg d (0 - st.vregs src))
  | .cmp op d l r =>
    some (st.setVReg d (if op.evalU64 (st.vregs l) (st.vregs r) then 1 else 0))
  | .load sz d base off =>
    some (st.setVReg d (loadBytes st.mem (st.vregs base + signExt16 off) sz))
  | .store sz base off val =>
    some (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz (st.vregs val)))
  | .storeImm sz base off imm =>
    some (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz (signExt32 imm)))
  | .loadStack sz d off =>
    some (st.setVReg d (loadBytes st.mem (st.stackPtr + signExt16 off) sz))
  | .storeStack sz off val =>
    some (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (st.vregs val)))
  | .storeStackImm sz off imm =>
    some (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (signExt32 imm)))
  | .stackAddr d off =>
    some (st.setVReg d (st.stackPtr + signExt16 off))
  | .syscall .. | .call .. => none

/-- Sequential evaluation of a list of `SbfIR` statements. -/
def evalIRStmts : List Stmt → IRState → Option IRState
  | [], st => some st
  | s :: rest, st =>
    match evalIRStmt s st with
    | some st' => evalIRStmts rest st'
    | none => none

@[simp] theorem evalIRStmts_nil (st : IRState) : evalIRStmts [] st = some st := rfl

@[simp] theorem evalIRStmts_cons (s : Stmt) (rest : List Stmt) (st : IRState) :
    evalIRStmts (s :: rest) st =
      match evalIRStmt s st with
      | some st' => evalIRStmts rest st'
      | none => none := rfl

theorem evalIRStmts_append (xs ys : List Stmt) (st : IRState) :
    evalIRStmts (xs ++ ys) st =
      match evalIRStmts xs st with
      | some st' => evalIRStmts ys st'
      | none => none := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalIRStmts_cons]
    cases h : evalIRStmt x st with
    | none => rfl
    | some st1 => exact ih st1

/-- Outcome of evaluating a basic block terminator. -/
inductive IRTermResult where
  | jump (target : BlockId) (args : Array VReg)
  | ret (val : UInt64)
  | trap
  deriving Repr, BEq, DecidableEq

/-- Operational semantics of a block terminator `Term`. -/
def evalIRTerm (t : Term) (st : IRState) : IRTermResult :=
  match t with
  | .jmp tgt args => .jump tgt args
  | .br cond tBlk tArgs eBlk eArgs =>
    if st.vregs cond != 0 then .jump tBlk tArgs else .jump eBlk eArgs
  | .brCmp op l r tBlk tArgs eBlk eArgs =>
    if op.evalU64 (st.vregs l) (st.vregs r) then .jump tBlk tArgs else .jump eBlk eArgs
  | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
    if op.evalU64 (st.vregs l) (signExt32 imm) then .jump tBlk tArgs else .jump eBlk eArgs
  | .ret v => .ret (st.vregs v)
  | .unreach => .trap

/-- Evaluate one complete basic block (statements followed by terminator). -/
def evalIRBlock (blk : Block) (st : IRState) : Option (IRTermResult × IRState) :=
  match evalIRStmts blk.stmts.toList st with
  | some st' => some (evalIRTerm blk.term st', st')
  | none => none

/-- Outcome of one or more whole-function CFG block steps. -/
inductive IRStepResult where
  | next (bid : BlockId) (st : IRState)
  | halted (retVal : UInt64) (st : IRState)
  | stuck

/-- Single-block CFG transition over an `IR.Func`. -/
def evalIRStep (f : Func) (bid : BlockId) (st : IRState) : IRStepResult :=
  match findBlock? f.blocks.toList bid with
  | none => .stuck
  | some blk =>
    match evalIRBlock blk st with
    | none => .stuck
    | some (.ret v, st') => .halted v st'
    | some (.trap, _) => .stuck
    | some (.jump tgt args, st') =>
      match findBlock? f.blocks.toList tgt with
      | none => .stuck
      | some tgtBlk =>
        if args.size == tgtBlk.params.size then
          .next tgt (bindBlockParams tgtBlk.params args st')
        else .stuck

/-- Multi-step bounded CFG execution over an `IR.Func`. -/
def evalIRSteps (f : Func) : Nat → BlockId → IRState → IRStepResult
  | 0, bid, st => .next bid st
  | n + 1, bid, st =>
    match evalIRStep f bid st with
    | .next bid' st' => evalIRSteps f n bid' st'
    | .halted v st' => .halted v st'
    | .stuck => .stuck

theorem evalIRSteps_add (f : Func) (n m : Nat) (b0 b1 : BlockId) (s0 s1 : IRState)
    (h : evalIRSteps f n b0 s0 = .next b1 s1) :
    evalIRSteps f (n + m) b0 s0 = evalIRSteps f m b1 s1 := by
  induction n generalizing b0 s0 with
  | zero =>
    simp [evalIRSteps] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ k ih =>
    have hEq : k + 1 + m = (k + m) + 1 := by omega
    rw [hEq]
    simp only [evalIRSteps] at h
    change (match evalIRStep f b0 s0 with
      | .next bid' st' => evalIRSteps f (k + m) bid' st'
      | .halted v st' => .halted v st'
      | .stuck => .stuck) = evalIRSteps f m b1 s1
    cases hStep : evalIRStep f b0 s0 with
    | next b' s' =>
      rw [hStep] at h
      exact ih b' s' h
    | halted _ _ => rw [hStep] at h; cases h
    | stuck => rw [hStep] at h; cases h

theorem evalIRSteps_halted_mono (f : Func) (n m : Nat) (b0 : BlockId) (s0 s1 : IRState)
    (retVal : UInt64) (h : evalIRSteps f n b0 s0 = .halted retVal s1) :
    evalIRSteps f (n + m) b0 s0 = .halted retVal s1 := by
  induction n generalizing b0 s0 with
  | zero => simp [evalIRSteps] at h
  | succ k ih =>
    have hEq : k + 1 + m = (k + m) + 1 := by omega
    rw [hEq]
    simp only [evalIRSteps] at h
    change (match evalIRStep f b0 s0 with
      | .next bid' st' => evalIRSteps f (k + m) bid' st'
      | .halted v st' => .halted v st'
      | .stuck => .stuck) = .halted retVal s1
    cases hStep : evalIRStep f b0 s0 with
    | next b' s' =>
      rw [hStep] at h
      exact ih b' s' h
    | halted _ _ =>
      rw [hStep] at h
      exact h
    | stuck => rw [hStep] at h; cases h

/-! ## 2. `ValLayout`, SROA & Hardware Intrinsic Arity Soundness -/

@[simp] theorem valLayout_width_erased : ValLayout.erased.width = 0 := rfl
@[simp] theorem valLayout_width_scalar : ValLayout.scalar.width = 1 := rfl
@[simp] theorem valLayout_width_enumTag : ValLayout.enumTag.width = 1 := rfl
@[simp] theorem valLayout_width_struct (fields : Array ValLayout) :
    (ValLayout.struct fields).width = ValLayout.widths fields.toList := rfl
@[simp] theorem valLayout_width_taggedSum (ctors : Array (Array ValLayout)) (maxPay : Nat) :
    (ValLayout.taggedSum ctors maxPay).width = 1 + maxPay := rfl

theorem valLayout_widths_append (xs ys : List ValLayout) :
    ValLayout.widths (xs ++ ys) = ValLayout.widths xs + ValLayout.widths ys := by
  induction xs with
  | nil => simp [ValLayout.widths]
  | cons x rest ih =>
    simp only [List.cons_append, ValLayout.widths, ih]
    omega

/-- **THEOREM (`unpackValFromRegs_succeeds` & `unpackListFromRegs_succeeds`)**:
    Directly on production `Lower.unpackValFromRegs` / `Lower.unpackListFromRegs`:
    whenever `pos + l.width ≤ regs.size`, unpacking ALWAYS succeeds, consumes EXACTLY `l.width`
    registers, and preserves exact field counts without dropping or aliasing fields! -/
theorem unpackValFromRegs_succeeds (l : ValLayout) (regs : Array VReg) (pos : Nat)
    (h : pos + l.width ≤ regs.size) :
    ∃ v, unpackValFromRegs l regs pos = .ok (v, pos + l.width) :=
  unpackValFromRegs_ok_of_le l regs pos h

theorem unpackListFromRegs_succeeds (ls : List ValLayout) (regs : Array VReg) (pos : Nat)
    (h : pos + ValLayout.widths ls ≤ regs.size) :
    ∃ vs, unpackListFromRegs ls regs pos = .ok (vs, pos + ValLayout.widths ls) ∧
      vs.length = ls.length := by
  induction ls generalizing pos with
  | nil =>
    exact ⟨[], by simp [unpackListFromRegs, ValLayout.widths], rfl⟩
  | cons l rest ih =>
    simp only [ValLayout.widths] at h
    rcases unpackValFromRegs_ok_of_le l regs pos (by omega) with ⟨v, hv⟩
    rcases ih (pos + l.width) (by omega) with ⟨vs, hvs, hlen⟩
    refine ⟨v :: vs, ?_, by simp [hlen]⟩
    simp only [unpackListFromRegs, ValLayout.widths, hv, Bind.bind, Except.bind, hvs,
      Pure.pure, Except.pure]
    have hEq : pos + l.width + ValLayout.widths rest = pos + (l.width + ValLayout.widths rest) := by omega
    rw [hEq]

mutual
/-- Exact consumed-position theorem for `unpackValFromRegs`. -/
theorem unpackValFromRegs_pos_eq (l : ValLayout) (regs : Array VReg) (pos : Nat)
    (v : Val) (endPos : Nat)
    (h : unpackValFromRegs l regs pos = .ok (v, endPos)) :
    endPos = pos + l.width := by
  match l with
  | .erased =>
    simp [unpackValFromRegs] at h
    exact h.2.symm
  | .scalar =>
    simp only [unpackValFromRegs] at h
    split at h
    · injection h with hpr; exact (Prod.mk.inj hpr).2.symm
    · cases h
  | .enumTag =>
    simp only [unpackValFromRegs] at h
    split at h
    · injection h with hpr; exact (Prod.mk.inj hpr).2.symm
    · cases h
  | .struct fields =>
    simp only [unpackValFromRegs] at h
    cases hfs : unpackListFromRegs fields.toList regs pos with
    | error _ => simp [hfs, Bind.bind, Except.bind] at h
    | ok pr =>
      simp only [hfs, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact (unpackListFromRegs_pos_eq fields.toList regs pos pr.1 pr.2 hfs).1
  | .taggedSum ctors maxPay =>
    simp only [unpackValFromRegs] at h
    split at h
    · injection h with hpr
      have h2 := (Prod.mk.inj hpr).2
      simp only [ValLayout.width]
      omega
    · cases h
termination_by sizeOf l
decreasing_by
  simp_wf
  cases fields; simp; omega

/-- Exact consumed-position & length preservation theorem for `unpackListFromRegs`. -/
theorem unpackListFromRegs_pos_eq (ls : List ValLayout) (regs : Array VReg) (pos : Nat)
    (vs : List Val) (endPos : Nat)
    (h : unpackListFromRegs ls regs pos = .ok (vs, endPos)) :
    endPos = pos + ValLayout.widths ls ∧ vs.length = ls.length := by
  match ls with
  | [] =>
    simp [unpackListFromRegs] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | l :: rest =>
    unfold unpackListFromRegs at h
    cases hv : unpackValFromRegs l regs pos with
    | error _ => simp [hv, Bind.bind, Except.bind] at h
    | ok pr1 =>
      simp only [hv, Bind.bind, Except.bind] at h
      cases hvs : unpackListFromRegs rest regs pr1.2 with
      | error _ => simp [hvs] at h
      | ok pr2 =>
        simp only [hvs, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hp1 := unpackValFromRegs_pos_eq l regs pos pr1.1 pr1.2 hv
        have ⟨hp2, hlen⟩ := unpackListFromRegs_pos_eq rest regs pr1.2 pr2.1 pr2.2 hvs
        simp only [ValLayout.widths, List.length_cons]
        omega
termination_by sizeOf ls
end

/-- **THEOREM (`unpackListFromRegs_field_disjoint_slices`)**:
    Every field `i` unpacked by `unpackListFromRegs ls regs pos` is unpacked from the EXACT
    non-overlapping slice `[pos + prefixWidth i, pos + prefixWidth i + ls[i].width)`, so distinct
    struct fields NEVER alias registers! -/
theorem unpackListFromRegs_field_disjoint_slices (ls : List ValLayout) (regs : Array VReg)
    (pos : Nat) (vs : List Val) (endPos : Nat)
    (hUnpack : unpackListFromRegs ls regs pos = .ok (vs, endPos)) :
    ∃ (hlen : vs.length = ls.length),
      endPos = pos + ValLayout.widths ls ∧
      ∀ (i : Nat) (hi : i < ls.length),
        let start_i := pos + ValLayout.widths (ls.take i)
        unpackValFromRegs ls[i] regs start_i =
          .ok (vs[i]'(hlen ▸ hi), start_i + ls[i].width) := by
  induction ls generalizing pos vs endPos with
  | nil =>
    simp [unpackListFromRegs] at hUnpack
    rcases hUnpack with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons l rest ih =>
    unfold unpackListFromRegs at hUnpack
    cases hv : unpackValFromRegs l regs pos with
    | error _ => simp [hv, Bind.bind, Except.bind] at hUnpack
    | ok pair1 =>
      rcases pair1 with ⟨v, p1⟩
      simp only [hv, Bind.bind, Except.bind] at hUnpack
      cases hvs : unpackListFromRegs rest regs p1 with
      | error _ => simp [hvs] at hUnpack
      | ok pair2 =>
        rcases pair2 with ⟨vsRest, p2⟩
        simp only [hvs, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hUnpack
        rcases hUnpack with ⟨rfl, rfl⟩
        have hp1 : p1 = pos + l.width := unpackValFromRegs_pos_eq l regs pos v p1 hv
        subst hp1
        rcases ih (pos + l.width) vsRest p2 hvs with ⟨hlen, hp2, hfields⟩
        refine ⟨by simp [hlen], ?_, ?_⟩
        · simp only [ValLayout.widths]; omega
        · intro i hi
          cases i with
          | zero =>
            simp only [List.take_zero, ValLayout.widths, Nat.add_zero, List.getElem_cons_zero]
            exact hv
          | succ j =>
            simp only [List.take_succ_cons, ValLayout.widths, List.getElem_cons_succ]
            have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
            have hEq : pos + (l.width + ValLayout.widths (rest.take j)) =
                (pos + l.width) + ValLayout.widths (rest.take j) := by omega
            rw [hEq]
            exact hfields j hj

private theorem lowerM_throw_eq {α : Type} (msg : String) (st : LowerState) :
    (throw msg : LowerM α) st = .error msg := rfl

private theorem lowerM_bind_throw {α β : Type} (msg : String) (k : α → LowerM β) (st : LowerState) :
    ((throw msg : LowerM α) >>= k) st = .error msg := rfl

/-- **THEOREM (`padRegsTo_size_and_prefix`)**:
    Directly on production `Lower.padRegsTo`: whenever `padRegsTo rs n st = .ok (out, st')`,
    `rs.size ≤ n` and `out.size = n` (zero dropped registers!). -/
theorem padRegsTo_size_and_prefix (rs : Array VReg) (n : Nat) (st st' : LowerState)
    (out : Array VReg) (h : padRegsTo rs n st = .ok (out, st')) :
    rs.size ≤ n ∧ out.size = n := by
  unfold padRegsTo at h
  split at h
  · rw [lowerM_throw_eq] at h; cases h
  · rename_i hNotGt
    have hle : rs.size ≤ n := Nat.le_of_not_lt hNotGt
    have hgo : ∀ (k : Nat) (acc : Array VReg) (s0 s1 : LowerState) (res : Array VReg),
        padRegsTo.go k acc s0 = .ok (res, s1) → res.size = acc.size + k := by
      intro k
      induction k with
      | zero =>
        intro acc s0 s1 res hg
        simp [padRegsTo.go, pure, StateT.pure] at hg
        rcases hg with ⟨rfl, rfl⟩
        omega
      | succ m ihm =>
        intro acc s0 s1 res hg
        unfold padRegsTo.go at hg
        simp only [bind, StateT.bind, emitConst, freshVReg, emit, get, getThe, MonadStateOf.get,
          set, MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, pure, StateT.pure,
          Except.bind, Except.pure] at hg
        have hSz := ihm (acc.push s0.nextVReg) _ s1 res hg
        simp only [Array.size_push] at hSz
        omega
    have hRes := hgo (n - rs.size) rs st st' out h
    exact ⟨hle, by omega⟩

mutual
/-- **THEOREM (`packValToLayout_width_exact`)**:
    Directly on production `Lower.packValToLayout` / `Lower.packFieldsToLayouts`:
    whenever packing succeeds (`packValToLayout v layout st = .ok (regs, st')`), the emitted
    register array has **EXACT length `layout.width`** — NEVER truncating or dropping fields! -/
theorem packValToLayout_width_exact : ∀ (v : Val) (layout : ValLayout) (st st' : LowerState)
    (regs : Array VReg) (_h : packValToLayout v layout st = .ok (regs, st')),
    regs.size = layout.width
  | v, .erased, st, st', regs, h => by
    unfold packValToLayout at h
    split at h
    · simp [pure, StateT.pure] at h; rcases h with ⟨rfl, _⟩; rfl
    · rw [lowerM_throw_eq] at h; cases h
  | v, .scalar, st, st', regs, h => by
    unfold packValToLayout at h; dsimp only [bind, StateT.bind, pure, StateT.pure] at h
    cases hv : valToReg v st with
    | error _ => rw [hv] at h; cases h
    | ok pr =>
      rw [hv] at h
      simp only [Except.bind] at h
      injection h with h; injection h with h _; subst h
      rfl
  | v, .enumTag, st, st', regs, h => by
    unfold packValToLayout at h
    cases v with
    | reg r =>
      simp [pure, StateT.pure] at h; rcases h with ⟨rfl, _⟩; rfl
    | natLit n =>
      simp only [bind, StateT.bind, pure, StateT.pure] at h
      cases hc : emitCheckedNatLit n st with
      | error _ => rw [hc] at h; cases h
      | ok pr =>
        rw [hc] at h; simp [Except.bind] at h; rcases h with ⟨rfl, _⟩; rfl
    | ctorVal tag fields =>
      dsimp only at h
      split at h
      · simp only [bind, StateT.bind, pure, StateT.pure] at h
        cases hc : emitConst tag.toUInt64 st with
        | error _ => rw [hc] at h; cases h
        | ok pr =>
          rw [hc] at h; simp [Except.bind] at h; rcases h with ⟨rfl, _⟩; rfl
      · rw [lowerM_throw_eq] at h; cases h
    | dynCtor tag payloads _ =>
      dsimp only at h
      split at h
      · simp [pure, StateT.pure] at h; rcases h with ⟨rfl, _⟩; rfl
      · rw [lowerM_throw_eq] at h; cases h
    | erased => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | strLit _ _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | structVal _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | fnRef _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
  | v, .struct fieldLayouts, st, st', regs, h => by
    unfold packValToLayout at h; dsimp only at h
    cases v with
    | structVal fields =>
      dsimp only at h
      split at h
      · rw [lowerM_bind_throw] at h; cases h
      · exact packFieldsToLayouts_width_exact fields 0 fieldLayouts.toList st st' regs h
    | ctorVal tag fields =>
      cases tag with
      | zero =>
        simp only at h
        split at h
        · rw [lowerM_bind_throw] at h; cases h
        · exact packFieldsToLayouts_width_exact fields 0 fieldLayouts.toList st st' regs h
      | succ n =>
        simp only at h
        rw [lowerM_throw_eq] at h; cases h
    | erased =>
      dsimp only at h
      split at h
      · rename_i hw0
        simp [pure, StateT.pure] at h; rcases h with ⟨rfl, _⟩
        have : (ValLayout.struct fieldLayouts).width = 0 := by simpa using hw0
        simpa using this.symm
      · rw [lowerM_throw_eq] at h; cases h
    | reg r =>
      dsimp only at h
      split at h
      · rename_i hw1
        simp [pure, StateT.pure] at h; rcases h with ⟨rfl, _⟩
        have : (ValLayout.struct fieldLayouts).width = 1 := by simpa using hw1
        simpa using this.symm
      · rw [lowerM_throw_eq] at h; cases h
    | natLit n =>
      dsimp only at h
      split at h
      · rename_i hw1
        simp only [bind, StateT.bind, pure, StateT.pure] at h
        cases hc : emitCheckedNatLit n st with
        | error _ => rw [hc] at h; cases h
        | ok pr =>
          rw [hc] at h; simp [Except.bind] at h; rcases h with ⟨rfl, _⟩
          have : (ValLayout.struct fieldLayouts).width = 1 := by simpa using hw1
          simpa using this.symm
      · rw [lowerM_throw_eq] at h; cases h
    | strLit _ _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | dynCtor _ _ _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | fnRef _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
  | v, .taggedSum ctorLayouts maxPay, st, st', regs, h => by
    unfold packValToLayout at h; dsimp only at h
    cases v with
    | ctorVal tag fields =>
      dsimp only at h
      split at h
      · rename_i hlt
        split at h
        · rw [lowerM_bind_throw] at h; cases h
        · simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at h
          cases hp : packFieldsToLayouts fields 0 ctorLayouts[tag].toList st with
          | error _ => rw [hp] at h; cases h
          | ok pr1 =>
            rw [hp] at h; dsimp only at h
            cases hpad : padRegsTo pr1.1 maxPay pr1.2 with
            | error _ => rw [hpad] at h; cases h
            | ok pr2 =>
              rw [hpad] at h; dsimp only at h
              cases htag : emitConst tag.toUInt64 pr2.2 with
              | error _ => rw [htag] at h; cases h
              | ok pr3 =>
                rw [htag] at h
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                have hPadSz := (padRegsTo_size_and_prefix pr1.1 maxPay pr1.2 pr2.2 pr2.1 hpad).2
                simp [Array.size_append, ValLayout.width, hPadSz]
      · rw [lowerM_throw_eq] at h; cases h
    | dynCtor tagReg payloads _ =>
      simp only [bind, StateT.bind, pure, StateT.pure, Except.bind] at h
      cases hpad : padRegsTo payloads maxPay st with
      | error _ => rw [hpad] at h; cases h
      | ok pr =>
        rw [hpad] at h
        injection h with h; injection h with h _; subst h
        have hPadSz := (padRegsTo_size_and_prefix payloads maxPay st pr.2 pr.1 hpad).2
        simp [Array.size_append, ValLayout.width, hPadSz]
    | reg tagReg =>
      dsimp only at h
      split at h
      · rename_i hm0
        simp [pure, StateT.pure] at h; rcases h with ⟨rfl, _⟩
        have hm : maxPay = 0 := by simpa using hm0
        simp [ValLayout.width, hm]
      · rw [lowerM_throw_eq] at h; cases h
    | erased => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | natLit _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | strLit _ _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | structVal _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
    | fnRef _ => dsimp only at h; rw [lowerM_throw_eq] at h; cases h
termination_by _ layout _ _ _ _ => sizeOf layout
decreasing_by
  all_goals simp_wf
  · cases fieldLayouts; simp; omega
  · cases fieldLayouts; simp; omega

theorem packFieldsToLayouts_width_exact (fields : Array Val) (idx : Nat)
    (ls : List ValLayout) (st st' : LowerState) (regs : Array VReg)
    (h : packFieldsToLayouts fields idx ls st = .ok (regs, st')) :
    regs.size = ValLayout.widths ls := by
  match ls with
  | [] =>
    simp [packFieldsToLayouts, pure, StateT.pure] at h
    rcases h with ⟨rfl, _⟩
    rfl
  | fl :: fls =>
    unfold packFieldsToLayouts at h
    simp only [bind, StateT.bind, pure, StateT.pure, Except.bind] at h
    cases h1 : packValToLayout (fields.getD idx .erased) fl st with
    | error _ => rw [h1] at h; cases h
    | ok pr1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : packFieldsToLayouts fields (idx + 1) fls pr1.2 with
      | error _ => rw [h2] at h; cases h
      | ok pr2 =>
        rw [h2] at h
        injection h with h; injection h with h _; subst h
        have hs1 := packValToLayout_width_exact _ fl st pr1.2 pr1.1 h1
        have hs2 := packFieldsToLayouts_width_exact fields (idx + 1) fls pr1.2 pr2.2 pr2.1 h2
        simp [Array.size_append, ValLayout.widths, hs1, hs2]
termination_by sizeOf ls
end

/-- **THEOREM (`packValToLayout_erased_rejects_live`)**:
    `packValToLayout` NEVER silently drops a live value when expecting `.erased`. -/
theorem packValToLayout_erased_rejects_live (v : Val) (st : LowerState)
    (hLive : valIsAllErased v = false) :
    ∃ msg, packValToLayout v .erased st = .error msg := by
  unfold packValToLayout
  simp only [hLive, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, lowerM_throw_eq _ st⟩

/-- **THEOREM (`valToReg_rejects_tagged_payload`)**:
    `valToReg` NEVER silently drops payload registers from a dynamic tagged sum or nonzero-tag
    constructor with live fields. -/
theorem valToReg_rejects_tagged_payload (st : LowerState) :
    (∀ tag payloads cl, payloads.isEmpty = false →
      ∃ msg, valToReg (.dynCtor tag payloads cl) st = .error msg) ∧
    (∀ tag fields, tag ≠ 0 → valListIsAllErased fields.toList = false →
      ∃ msg, valToReg (.ctorVal tag fields) st = .error msg) := by
  constructor
  · intro tag payloads cl hne
    unfold valToReg
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, lowerM_throw_eq _ st⟩
  · intro tag fields hnz hne
    unfold valToReg
    have ht : (tag == 0) = false := beq_false_of_ne hnz
    simp only [hne, ht, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, lowerM_throw_eq _ st⟩

/-- **THEOREM (`hardwareIntrinsicRuntimeArity_complete`)**:
    Exact arity certification covering ALL 21 `LeanSVM` `@[noinline]` hardware intrinsics
    (memory loads/stores, stack allocation, logging, memcpy/memset/memcmp, sha256, clock, rent,
    return data, CPI, PDA derivation). -/
theorem hardwareIntrinsicRuntimeArity_complete :
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawLoadU8 = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawLoadU16 = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawLoadU32 = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawLoadU64 = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawStoreU8 = some 2 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawStoreU16 = some 2 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawStoreU32 = some 2 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawStoreU64 = some 2 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.rawStackAlloc = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysLog = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysLog64 = some 5 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysLogComputeUnits = some 0 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysMemcpy = some 3 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysMemset = some 3 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysMemcmp = some 4 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysSha256 = some 3 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysGetClock = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysGetRent = some 1 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysSetReturnData = some 2 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysInvokeSignedC = some 5 ∧
    hardwareIntrinsicRuntimeArity? ``LeanSVM.sysTryFindProgramAddress = some 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **THEOREM (`stripRedArg_sound`)**:
    Exact characterization of `Lower.stripRedArg` on both `._redArg` and non-`_redArg` names. -/
theorem stripRedArg_sound (n : Lean.Name) :
    (∀ base, n = .str base "_redArg" → stripRedArg n = (base, true)) ∧
    ((∀ base, n ≠ .str base "_redArg") → stripRedArg n = (n, false)) :=
  ⟨fun base h => by subst h; exact stripRedArg_redArg base, stripRedArg_plain n⟩

/-- **THEOREM (`tryLowerPrimitive_redArg_rejects_dropped_param`)**:
    Directly on production `Lower.tryLowerPrimitive`: if Lean LCNF arity-reduces ANY hardware
    intrinsic `baseName` to `baseName._redArg` and drops any runtime parameter
    (`nonErased.size < expectedArity`), `tryLowerPrimitive` ALWAYS fails loudly with `.error`
    instead of silently lowering with missing arguments! -/
theorem tryLowerPrimitive_redArg_rejects_dropped_param
    (baseName : Lean.Name) (expected : Nat) (vals : Array Val) (st : LowerState)
    (hArity : hardwareIntrinsicRuntimeArity? baseName = some expected)
    (hShort : (vals.filter (fun v => match v with | .erased => false | _ => true)).size < expected) :
    ∃ msg, tryLowerPrimitive (.str baseName "_redArg") vals st = .error msg := by
  have hS : stripRedArg (.str baseName "_redArg") = (baseName, true) := rfl
  unfold tryLowerPrimitive
  rw [hS]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hArity]
  dsimp only
  split
  · exact ⟨_, lowerM_bind_throw _ _ st⟩
  · rename_i hge; exact absurd hShort hge

/-! ## 3. Primitive & Arithmetic Lowering Semantic Equivalence (`Lower.lean` ≡ Lean 4 Scalars) -/

/-- Well-formedness invariant on a `LowerState` builder before lowering a primitive:
    `curBlock` is in bounds and every block `i < blocks.size` has `blocks[i].id = i`. -/
structure LowerStateWF (lst : LowerState) : Prop where
  cur_lt : lst.curBlock < lst.blocks.size
  ids_eq : ∀ i (hi : i < lst.blocks.size), lst.blocks[i].id = i

/-- Helper: looking up block `i` in an array where `blocks[j].id = j` returns `some blocks[i]`. -/
private theorem findBlock_of_ids_eq (blocks : Array Block)
    (hIds : ∀ j (hj : j < blocks.size), blocks[j].id = j)
    (i : Nat) (hi : i < blocks.size) :
    findBlock? blocks.toList i = some blocks[i] := by
  have hAux : ∀ (k : Nat) (hk : k ≤ blocks.size),
      i ≥ k → findBlock? (blocks.toList.drop k) i = some blocks[i] := by
    intro k
    induction hrem : blocks.size - k generalizing k with
    | zero => intro hk hik; omega
    | succ m ih =>
      intro hk hik
      have hklt : k < blocks.size := by omega
      have hDrop : blocks.toList.drop k = blocks[k] :: blocks.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hklt)]
        rfl
      rw [hDrop]
      unfold findBlock?
      rw [List.find?_cons]
      have hkid : blocks[k].id = k := hIds k hklt
      by_cases hki : k = i
      · subst hki; simp [hkid]
      · have hne : (blocks[k].id == i) = false := by
          rw [hkid]; exact beq_false_of_ne hki
        simp only [hne]
        exact ih (k + 1) (by omega) (by omega) (by omega)
  simpa using hAux 0 (Nat.zero_le _) (Nat.zero_le _)

private theorem u64_and63_eq_mod64_lp (b : UInt64) : (b &&& 63) = b % 64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_mod]
  change b.toNat &&& (2 ^ 6 - 1) = b.toNat % 2 ^ 6
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

private theorem u32_and31_eq_mod32_lp (b : UInt32) : (b &&& 31) = b % 32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_mod]
  change b.toNat &&& (2 ^ 5 - 1) = b.toNat % 2 ^ 5
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5

private theorem evalBinOp_u64_exact (a b : UInt64) :
    evalBinOp .add64 a b = a + b ∧
    evalBinOp .sub64 a b = a - b ∧
    evalBinOp .mul64 a b = a * b ∧
    evalBinOp .and64 a b = a &&& b ∧
    evalBinOp .or64  a b = a ||| b ∧
    evalBinOp .xor64 a b = a ^^^ b ∧
    evalBinOp .lsh64 a b = a <<< b ∧
    evalBinOp .rsh64 a b = a >>> b := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte, u64_and63_eq_mod64_lp]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_mod]
    simp only [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by decide), Nat.mod_mod]
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte, u64_and63_eq_mod64_lp]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_mod]
    simp only [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by decide), Nat.mod_mod]

private theorem evalBinOp_u32_exact (a b : UInt32) :
    evalBinOp .add32 a.toUInt64 b.toUInt64 = (a + b).toUInt64 ∧
    evalBinOp .sub32 a.toUInt64 b.toUInt64 = (a - b).toUInt64 ∧
    evalBinOp .mul32 a.toUInt64 b.toUInt64 = (a * b).toUInt64 ∧
    evalBinOp .and32 a.toUInt64 b.toUInt64 = (a &&& b).toUInt64 ∧
    evalBinOp .or32  a.toUInt64 b.toUInt64 = (a ||| b).toUInt64 ∧
    evalBinOp .xor32 a.toUInt64 b.toUInt64 = (a ^^^ b).toUInt64 ∧
    evalBinOp .lsh32 a.toUInt64 b.toUInt64 = (a <<< b).toUInt64 ∧
    evalBinOp .rsh32 a.toUInt64 b.toUInt64 = (a >>> b).toUInt64 := by
  have hId : ∀ x : UInt32, x.toUInt64.toUInt32 = x := fun x => by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt x.toNat_lt
  refine ⟨by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hId],
          by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hId],
          by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hId],
          by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hId],
          by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hId],
          by simp [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, hId], ?_, ?_⟩
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte, hId, u32_and31_eq_mod32_lp]
    congr 1; apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_mod]
    simp only [UInt32.toNat_ofNat, Nat.mod_eq_of_lt (show 32 < 2 ^ 32 by decide), Nat.mod_mod]
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte, hId, u32_and31_eq_mod32_lp]
    congr 1; apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_mod]
    simp only [UInt32.toNat_ofNat, Nat.mod_eq_of_lt (show 32 < 2 ^ 32 by decide), Nat.mod_mod]

private theorem masked_u16_ops_exact (a b : UInt16) :
    (evalBinOp .add64 a.toUInt64 b.toUInt64 &&& 0xFFFF) = (a + b).toUInt64 ∧
    (evalBinOp .sub64 a.toUInt64 b.toUInt64 &&& 0xFFFF) = (a - b).toUInt64 ∧
    (evalBinOp .mul64 a.toUInt64 b.toUInt64 &&& 0xFFFF) = (a * b).toUInt64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hMask : ∀ x : UInt64, (x &&& 0xFFFF).toNat = x.toNat % 65536 := fun x => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 16
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [hMask, UInt64.toNat_add, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64,
        UInt16.toNat_toUInt64, UInt16.toNat_add]
    change (a.toNat + b.toNat) % 2 ^ 64 % 65536 = (a.toNat + b.toNat) % 65536
    omega
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [hMask, UInt64.toNat_sub, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64,
        UInt16.toNat_toUInt64, UInt16.toNat_sub]
    change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 % 65536 = (65536 - b.toNat + a.toNat) % 65536
    omega
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [hMask, UInt64.toNat_mul, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64,
        UInt16.toNat_toUInt64, UInt16.toNat_mul]
    have hlt : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)
    change (a.toNat * b.toNat) % 2 ^ 64 % 65536 = (a.toNat * b.toNat) % 65536
    rw [Nat.mod_eq_of_lt hlt]

private theorem masked_u8_ops_exact (a b : UInt8) :
    (evalBinOp .add64 a.toUInt64 b.toUInt64 &&& 0xFF) = (a + b).toUInt64 ∧
    (evalBinOp .sub64 a.toUInt64 b.toUInt64 &&& 0xFF) = (a - b).toUInt64 ∧
    (evalBinOp .mul64 a.toUInt64 b.toUInt64 &&& 0xFF) = (a * b).toUInt64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hMask : ∀ x : UInt64, (x &&& 0xFF).toNat = x.toNat % 256 := fun x => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [hMask, UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
        UInt8.toNat_toUInt64, UInt8.toNat_add]
    change (a.toNat + b.toNat) % 2 ^ 64 % 256 = (a.toNat + b.toNat) % 256
    omega
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [hMask, UInt64.toNat_sub, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
        UInt8.toNat_toUInt64, UInt8.toNat_sub]
    change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 % 256 = (256 - b.toNat + a.toNat) % 256
    omega
  · simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [hMask, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
        UInt8.toNat_toUInt64, UInt8.toNat_mul]
    have hlt : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)
    change (a.toNat * b.toNat) % 2 ^ 64 % 256 = (a.toNat * b.toNat) % 256
    rw [Nat.mod_eq_of_lt hlt]

/-- **THEOREM (`lowerBinScalar_sound`)**:
    Directly on production `Lower.lowerBinScalar`:
    For ANY `op : BinOp`, optional mask `mask? : Option UInt64`, and registers `ra rb`,
    `lowerBinScalar op mask? (.reg ra) (.reg rb) lst` emits a sequence of `SbfIR` statements whose
    execution under `evalIRStmts` computes the EXACT masked/unmasked `evalBinOp` result,
    preserves every prior `v < lst.nextVReg`, and preserves ALL memory! -/
theorem lowerBinScalar_sound (op : BinOp) (mask? : Option UInt64) (ra rb : VReg)
    (lst : LowerState) (hWF : LowerStateWF lst)
    (st : IRState)
    (hNoTrap : ((op = .div64 ∨ op = .mod64) → st.vregs rb ≠ 0) ∧
               ((op = .div32 ∨ op = .mod32) → (st.vregs rb).toUInt32 ≠ 0)) :
    ∃ (resReg : VReg) (lst' : LowerState) (emitted : List Stmt) (st' : IRState),
      lowerBinScalar op mask? (.reg ra) (.reg rb) lst = .ok (.reg resReg, lst') ∧
      lst'.blocks[lst.curBlock]!.stmts.toList = lst.blocks[lst.curBlock]!.stmts.toList ++ emitted ∧
      evalIRStmts emitted st = some st' ∧
      st'.vregs resReg =
        (match mask? with
         | some m => evalBinOp op (st.vregs ra) (st.vregs rb) &&& m
         | none   => evalBinOp op (st.vregs ra) (st.vregs rb)) ∧
      (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
      st'.mem = st.mem := by
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  have hTrap64 : ((op == .div64 || op == .mod64) && st.vregs rb == 0) = false := by
    cases op <;> (try rfl)
    · have hne := beq_false_of_ne (hNoTrap.1 (Or.inl rfl)); simp [hne]
    · have hne := beq_false_of_ne (hNoTrap.1 (Or.inr rfl)); simp [hne]
  have hTrap32 : ((op == .div32 || op == .mod32) && (st.vregs rb).toUInt32 == 0) = false := by
    cases op <;> (try rfl)
    · have hne := beq_false_of_ne (hNoTrap.2 (Or.inl rfl)); simp [hne]
    · have hne := beq_false_of_ne (hNoTrap.2 (Or.inr rfl)); simp [hne]
  cases mask? with
  | none =>
    let dst := lst.nextVReg
    let lst' : LowerState :=
      { lst with
        nextVReg := dst + 1,
        blocks := lst.blocks.set! lst.curBlock
          { lst.blocks[lst.curBlock]! with stmts := lst.blocks[lst.curBlock]!.stmts.push (.binOp op dst ra rb) } }
    refine ⟨dst, lst', [.binOp op dst ra rb],
      st.setVReg dst (evalBinOp op (st.vregs ra) (st.vregs rb)), ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rfl
    · simp [lst', Array.set!, hCurLt, Array.toList_push]
    · simp [evalIRStmts, evalIRStmt, hTrap64, hTrap32]
    · simp
    · intro v hv; exact IRState.setVReg_ne st dst v _ (Nat.ne_of_lt hv)
  | some mask =>
    let dst := lst.nextVReg
    let mReg := lst.nextVReg + 1
    let masked := lst.nextVReg + 2
    let b0 := lst.blocks[lst.curBlock]!
    let blks1 := lst.blocks.set! lst.curBlock { b0 with stmts := b0.stmts.push (.binOp op dst ra rb) }
    let blks2 := blks1.set! lst.curBlock { blks1[lst.curBlock]! with stmts := blks1[lst.curBlock]!.stmts.push (.constImm mReg mask) }
    let blks3 := blks2.set! lst.curBlock { blks2[lst.curBlock]! with stmts := blks2[lst.curBlock]!.stmts.push (.binOp .and64 masked dst mReg) }
    let lst' : LowerState := { lst with nextVReg := lst.nextVReg + 3, blocks := blks3 }
    let st1 := st.setVReg dst (evalBinOp op (st.vregs ra) (st.vregs rb))
    let st2 := st1.setVReg mReg mask
    let st3 := st2.setVReg masked (evalBinOp .and64 (st2.vregs dst) (st2.vregs mReg))
    refine ⟨masked, lst', [.binOp op dst ra rb, .constImm mReg mask, .binOp .and64 masked dst mReg],
      st3, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rfl
    · have hGet1 : blks1[lst.curBlock]! = { b0 with stmts := b0.stmts.push (.binOp op dst ra rb) } := by
        simp [blks1, hCurLt]
      have hSz1 : lst.curBlock < blks1.size := by simp [blks1, hCurLt]
      have hGet2 : blks2[lst.curBlock]! =
          { b0 with stmts := (b0.stmts.push (.binOp op dst ra rb)).push (.constImm mReg mask) } := by
        have hSet2 : (blks1.set! lst.curBlock { blks1[lst.curBlock]! with stmts := blks1[lst.curBlock]!.stmts.push (.constImm mReg mask) })[lst.curBlock]! =
            { blks1[lst.curBlock]! with stmts := blks1[lst.curBlock]!.stmts.push (.constImm mReg mask) } := by
          simp [hSz1]
        change (blks1.set! lst.curBlock _)[lst.curBlock]! = _
        rw [hSet2, hGet1]
      have hSz2 : lst.curBlock < blks2.size := by simp [blks2, hSz1]
      have hGet3 : blks3[lst.curBlock]! =
          { b0 with stmts := ((b0.stmts.push (.binOp op dst ra rb)).push (.constImm mReg mask)).push (.binOp .and64 masked dst mReg) } := by
        have hSet3 : (blks2.set! lst.curBlock { blks2[lst.curBlock]! with stmts := blks2[lst.curBlock]!.stmts.push (.binOp .and64 masked dst mReg) })[lst.curBlock]! =
            { blks2[lst.curBlock]! with stmts := blks2[lst.curBlock]!.stmts.push (.binOp .and64 masked dst mReg) } := by
          simp [hSz2]
        change (blks2.set! lst.curBlock _)[lst.curBlock]! = _
        rw [hSet3, hGet2]
      simp [lst', hGet3, b0, Array.toList_push, List.append_assoc]
    · simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt, hTrap64, hTrap32,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hdstNe : dst ≠ mReg := by dsimp [dst, mReg]; omega
      simp only [st3, st2, st1, IRState.setVReg_same, IRState.setVReg_ne _ mReg dst _ hdstNe]
      rfl
    · intro v hv
      have h1 : v ≠ masked := by dsimp [masked]; omega
      have h2 : v ≠ mReg := by dsimp [mReg]; omega
      have h3 : v ≠ dst := Nat.ne_of_lt hv
      simp [st3, st2, st1, h1, h2, h3]

/-- **COROLLARY (`lowerBinScalar_lean_widths_exact`)**:
    Covers exact Lean 4 semantics for `UInt64`, `UInt32`, `UInt16` (`mask = 0xFFFF`), and
    `UInt8` (`mask = 0xFF`) arithmetic & bitwise operations lowered by `tryLowerPrimitive`! -/
theorem lowerBinScalar_lean_widths_exact :
    (∀ a b : UInt64,
      evalBinOp .add64 a b = a + b ∧ evalBinOp .sub64 a b = a - b ∧
      evalBinOp .mul64 a b = a * b ∧ evalBinOp .and64 a b = a &&& b ∧
      evalBinOp .or64 a b = a ||| b ∧ evalBinOp .xor64 a b = a ^^^ b ∧
      evalBinOp .lsh64 a b = a <<< b ∧ evalBinOp .rsh64 a b = a >>> b) ∧
    (∀ a b : UInt32,
      evalBinOp .add32 a.toUInt64 b.toUInt64 = (a + b).toUInt64 ∧
      evalBinOp .sub32 a.toUInt64 b.toUInt64 = (a - b).toUInt64 ∧
      evalBinOp .mul32 a.toUInt64 b.toUInt64 = (a * b).toUInt64 ∧
      evalBinOp .and32 a.toUInt64 b.toUInt64 = (a &&& b).toUInt64 ∧
      evalBinOp .or32 a.toUInt64 b.toUInt64 = (a ||| b).toUInt64 ∧
      evalBinOp .xor32 a.toUInt64 b.toUInt64 = (a ^^^ b).toUInt64 ∧
      evalBinOp .lsh32 a.toUInt64 b.toUInt64 = (a <<< b).toUInt64 ∧
      evalBinOp .rsh32 a.toUInt64 b.toUInt64 = (a >>> b).toUInt64) ∧
    (∀ a b : UInt16,
      (evalBinOp .add64 a.toUInt64 b.toUInt64 &&& 0xFFFF) = (a + b).toUInt64 ∧
      (evalBinOp .sub64 a.toUInt64 b.toUInt64 &&& 0xFFFF) = (a - b).toUInt64 ∧
      (evalBinOp .mul64 a.toUInt64 b.toUInt64 &&& 0xFFFF) = (a * b).toUInt64) ∧
    (∀ a b : UInt8,
      (evalBinOp .add64 a.toUInt64 b.toUInt64 &&& 0xFF) = (a + b).toUInt64 ∧
      (evalBinOp .sub64 a.toUInt64 b.toUInt64 &&& 0xFF) = (a - b).toUInt64 ∧
      (evalBinOp .mul64 a.toUInt64 b.toUInt64 &&& 0xFF) = (a * b).toUInt64) :=
  ⟨evalBinOp_u64_exact, evalBinOp_u32_exact, masked_u16_ops_exact, masked_u8_ops_exact⟩

/-- **THEOREM (`lowerCmpScalar_sound`)**:
    Directly on production `Lower.lowerCmpScalar`:
    Across ALL 10 comparison operators (`eq`, `ne`, `ult`, `ule`, `ugt`, `uge`, `slt`, `sle`,
    `sgt`, `sge`), `lowerCmpScalar op (.reg ra) (.reg rb)` emits `.cmp op dst ra rb`, which under
    `evalIRStmts` writes `1` if `op.evalU64 (st.vregs ra) (st.vregs rb)` else `0` (exact Lean `Bool`!),
    preserving all prior `VReg`s and all memory! -/
theorem lowerCmpScalar_sound (op : CmpOp) (ra rb : VReg)
    (lst : LowerState) (hWF : LowerStateWF lst) (st : IRState) :
    ∃ (dst : VReg) (lst' : LowerState) (st' : IRState),
      lowerCmpScalar op (.reg ra) (.reg rb) lst = .ok (.reg dst, lst') ∧
      lst'.blocks[lst.curBlock]!.stmts.toList =
        lst.blocks[lst.curBlock]!.stmts.toList ++ [.cmp op dst ra rb] ∧
      evalIRStmts [.cmp op dst ra rb] st = some st' ∧
      st'.vregs dst = (if op.evalU64 (st.vregs ra) (st.vregs rb) then 1 else 0) ∧
      (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
      st'.mem = st.mem := by
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  let lst' : LowerState :=
    { lst with
      nextVReg := lst.nextVReg + 1,
      blocks := lst.blocks.set! lst.curBlock
        { lst.blocks[lst.curBlock]! with
          stmts := lst.blocks[lst.curBlock]!.stmts.push (.cmp op lst.nextVReg ra rb) } }
  refine ⟨lst.nextVReg, lst',
    st.setVReg lst.nextVReg (if op.evalU64 (st.vregs ra) (st.vregs rb) then 1 else 0),
    rfl, ?_, rfl, by simp, fun v hv => IRState.setVReg_ne st lst.nextVReg v _ (Nat.ne_of_lt hv), rfl⟩
  simp [lst', Array.set!, hCurLt, Array.toList_push]

/-- Exact Nat-to-UInt64 saturating subtraction arithmetic identity. -/
theorem nat_sub_u64_exact (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (a - b).toUInt64 =
      if a.toUInt64 < b.toUInt64 then 0 else a.toUInt64 - b.toUInt64 := by
  have haNat : a.toUInt64.toNat = a := Nat.mod_eq_of_lt ha
  have hbNat : b.toUInt64.toNat = b := Nat.mod_eq_of_lt hb
  by_cases hlt : a < b
  · have hltU : a.toUInt64 < b.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, haNat, hbNat]; exact hlt
    have hsub0 : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    simp [hltU, hsub0]
  · have hgeU : ¬ (a.toUInt64 < b.toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, haNat, hbNat]; exact hlt
    simp only [hgeU, ↓reduceIte]
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change (a - b) % 2 ^ 64 = (a.toUInt64 - b.toUInt64).toNat
    have hleU : b.toUInt64 ≤ a.toUInt64 := by rw [UInt64.le_iff_toNat_le, haNat, hbNat]; omega
    rw [Nat.mod_eq_of_lt (by omega), UInt64.toNat_sub_of_le _ _ hleU, haNat, hbNat]

private theorem array_toList_singleton (x : α) : (#[x]).toList = [x] := rfl

private theorem lowerM_bind_ok {α β : Type} (m : LowerM α) (k : α → LowerM β)
    (s0 s1 : LowerState) (a : α) (hm : m s0 = .ok (a, s1)) :
    (m >>= k) s0 = k a s1 := by
  change (m s0).bind (fun p => k p.1 p.2) = k a s1
  rw [hm]; rfl

private theorem lowerM_valToReg_reg (r : VReg) (s : LowerState) :
    valToReg (.reg r) s = .ok (r, s) := rfl

private theorem lowerM_freshVReg (s : LowerState) :
    freshVReg s = .ok (s.nextVReg, { s with nextVReg := s.nextVReg + 1 }) := rfl

private theorem lowerM_newBlock (ps : Array VReg) (s : LowerState) :
    newBlock ps s = .ok (s.blocks.size, { s with blocks := s.blocks.push { id := s.blocks.size, params := ps } }) := rfl

private theorem lowerM_switchBlock (id : BlockId) (s : LowerState) :
    switchBlock id s = .ok ((), { s with curBlock := id }) := rfl

private theorem lowerM_emit (stmt : Stmt) (s : LowerState) :
    emit stmt s = .ok ((),
      { s with blocks := s.blocks.set! s.curBlock
                 { s.blocks[s.curBlock]! with stmts := s.blocks[s.curBlock]!.stmts.push stmt } }) := rfl

private theorem lowerM_setTerm (t : Term) (s : LowerState) :
    setTerm t s = .ok ((),
      { s with blocks := s.blocks.set! s.curBlock
                 { s.blocks[s.curBlock]! with term := t } }) := rfl

private theorem lowerM_emitConst (v : UInt64) (s : LowerState) :
    emitConst v s = .ok (s.nextVReg,
      { s with nextVReg := s.nextVReg + 1,
               blocks := s.blocks.set! s.curBlock
                 { s.blocks[s.curBlock]! with stmts := s.blocks[s.curBlock]!.stmts.push (.constImm s.nextVReg v) } }) := rfl

private theorem array_getBang_push_lt [Inhabited α] (a : Array α) (x : α) (i : Nat) (hi : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  simp only [Array.getElem!_eq_getD, Array.getD, Array.size_push, hi, ↓reduceDIte]
  have h1 : i < a.size + 1 := by omega
  simp [h1, Array.getElem_push_lt hi]

private theorem array_getBang_push_eq [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  simp

private theorem array_getBang_setBang_self [Inhabited α] (a : Array α) (i : Nat) (x : α) (hi : i < a.size) :
    (a.set! i x)[i]! = x := by
  simp [Array.set!, hi]

private theorem array_setBang_push_lt (a : Array α) (i : Nat) (x y : α) (hi : i < a.size) :
    (a.push y).set! i x = (a.set! i x).push y := by
  simp only [Array.set!]
  apply Array.ext
  · simp
  · intro j hj1 hj2
    have hSzSet : (a.setIfInBounds i x).size = a.size := Array.size_setIfInBounds
    by_cases hj : j < a.size
    · rw [Array.getElem_push_lt (by rw [hSzSet]; exact hj)]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        have hjp : j < (a.push y).size := by simp; omega
        rw [Array.getElem_setIfInBounds (hj := hjp), Array.getElem_setIfInBounds (hj := hj)]
        simp only [hij, ↓reduceIte, Array.getElem_push_lt hj]
    · have hjeq : j = a.size := by simp at hj1; omega
      subst hjeq
      have hne : i ≠ a.size := by omega
      have hjp : a.size < (a.push y).size := by simp
      have hPush : ((a.setIfInBounds i x).push y)[a.size]'(by rw [Array.size_push, hSzSet]; omega) = y := by
        simpa [hSzSet] using Array.getElem_push_eq (xs := a.setIfInBounds i x) (x := y)
      rw [Array.getElem_setIfInBounds (hj := hjp)]
      simp only [hne, ↓reduceIte, Array.getElem_push_eq, hPush]

private theorem array_setBang_push_eq (a : Array α) (x y : α) :
    (a.push y).set! a.size x = a.push x := by
  simp only [Array.set!]
  apply Array.ext
  · simp
  · intro j hj1 hj2
    by_cases hj : j < a.size
    · have hne : a.size ≠ j := by omega
      have hjp : j < (a.push y).size := by simp; omega
      rw [Array.getElem_setIfInBounds (hj := hjp)]
      simp only [hne, ↓reduceIte, Array.getElem_push_lt hj]
    · have hjeq : j = a.size := by simp at hj1; omega
      subst hjeq; simp

private theorem array_setBang_setBang_self (a : Array α) (i : Nat) (x y : α) (hi : i < a.size) :
    (a.set! i x).set! i y = a.set! i y := by
  simp only [Array.set!]
  apply Array.ext
  · simp
  · intro j hj1 hj2
    by_cases hji : j = i
    · subst hji; simp
    · simp

private theorem blocks3_update_cur (blks : Array Block) (b0 b1 b2 : Block) (cur : Nat)
    (hCurLt : cur < blks.size) (fn : Block → Block) :
    (((blks.push b0).push b1).push b2).set! cur (fn ((((blks.push b0).push b1).push b2)[cur]!)) =
      (((blks.set! cur (fn blks[cur]!)).push b0).push b1).push b2 := by
  have h1 : cur < (blks.push b0).size := by simp; omega
  have h2 : cur < ((blks.push b0).push b1).size := by simp; omega
  rw [array_getBang_push_lt _ _ _ h2, array_getBang_push_lt _ _ _ h1, array_getBang_push_lt _ _ _ hCurLt,
      array_setBang_push_lt _ _ _ _ h2, array_setBang_push_lt _ _ _ _ h1, array_setBang_push_lt _ _ _ _ hCurLt]

private theorem blocks3_update_slot0 (a : Array Block) (b0 b1 b2 : Block) (idx : Nat) (hIdx : idx = a.size) (fn : Block → Block) :
    (((a.push b0).push b1).push b2).set! idx (fn ((((a.push b0).push b1).push b2)[idx]!)) =
      (((a.push (fn b0)).push b1).push b2) := by
  subst hIdx
  have h1 : a.size < (a.push b0).size := by simp
  have h2 : a.size < ((a.push b0).push b1).size := by simp; omega
  rw [array_getBang_push_lt _ _ _ h2, array_getBang_push_lt _ _ _ h1, array_getBang_push_eq,
      array_setBang_push_lt _ _ _ _ h2, array_setBang_push_lt _ _ _ _ h1, array_setBang_push_eq]

private theorem blocks3_update_slot1 (a : Array Block) (b0 b1 b2 : Block) (idx : Nat) (hIdx : idx = a.size + 1) (fn : Block → Block) :
    (((a.push b0).push b1).push b2).set! idx (fn ((((a.push b0).push b1).push b2)[idx]!)) =
      (((a.push b0).push (fn b1)).push b2) := by
  subst hIdx
  have hSz : (a.push b0).size = a.size + 1 := Array.size_push ..
  have h2 : a.size + 1 < ((a.push b0).push b1).size := by simp
  rw [array_getBang_push_lt _ _ _ h2, ← hSz, array_getBang_push_eq,
      hSz, array_setBang_push_lt _ _ _ _ h2, ← hSz, array_setBang_push_eq]

private theorem blocks1_update_cur (a : Array Block) (cur : Nat) (b : Block)
    (hCurLt : cur < a.size) (fn : Block → Block) :
    (a.set! cur b).set! cur (fn ((a.set! cur b)[cur]!)) = a.set! cur (fn b) := by
  rw [array_getBang_setBang_self _ _ _ hCurLt, array_setBang_setBang_self _ _ _ _ hCurLt]

private theorem lowerM_emit_eq (stmt : Stmt) (s : LowerState) (blks' : Array Block)
    (hB : s.blocks.set! s.curBlock ({ s.blocks[s.curBlock]! with stmts := s.blocks[s.curBlock]!.stmts.push stmt }) = blks') :
    emit stmt s = .ok ((), { s with blocks := blks' }) := by
  rw [← hB]; rfl

private theorem lowerM_setTerm_eq (t : Term) (s : LowerState) (blks' : Array Block)
    (hB : s.blocks.set! s.curBlock ({ s.blocks[s.curBlock]! with term := t }) = blks') :
    setTerm t s = .ok ((), { s with blocks := blks' }) := by
  rw [← hB]; rfl

private theorem lowerM_emitConst_eq (v : UInt64) (s : LowerState) (blks' : Array Block)
    (hB : s.blocks.set! s.curBlock ({ s.blocks[s.curBlock]! with stmts := s.blocks[s.curBlock]!.stmts.push (.constImm s.nextVReg v) }) = blks') :
    emitConst v s = .ok (s.nextVReg, { s with nextVReg := s.nextVReg + 1, blocks := blks' }) := by
  rw [← hB]; rfl

private theorem blocks_3_ids (blocks : Array Block) (cur : Nat) (bCur b0 b1 b2 : Block)
    (hCurLt : cur < blocks.size)
    (hIds : ∀ j (hj : j < blocks.size), blocks[j].id = j)
    (hIdCur : bCur.id = cur)
    (hId0 : b0.id = blocks.size) (hId1 : b1.id = blocks.size + 1) (hId2 : b2.id = blocks.size + 2) :
    let blks' := (((blocks.set! cur bCur).push b0).push b1).push b2
    (∀ j (hj : j < blks'.size), blks'[j].id = j) ∧
    findBlock? blks'.toList cur = some bCur ∧
    findBlock? blks'.toList blocks.size = some b0 ∧
    findBlock? blks'.toList (blocks.size + 1) = some b1 ∧
    findBlock? blks'.toList (blocks.size + 2) = some b2 := by
  intro blks'
  let a0 := blocks.set! cur bCur
  let a1 := a0.push b0
  let a2 := a1.push b1
  have hSz0 : a0.size = blocks.size := by simp [a0]
  have hSz1 : a1.size = blocks.size + 1 := by simp [a1, hSz0]
  have hSz2 : a2.size = blocks.size + 2 := by simp [a2, hSz1]
  have hSz3 : (a2.push b2).size = blocks.size + 3 := by simp [hSz2]
  have hSz' : blks'.size = blocks.size + 3 := hSz3
  have hGetCur : blks'[cur]'(by omega) = bCur := by
    have hlt2 : cur < a2.size := by omega
    have hlt1 : cur < a1.size := by omega
    have hlt0 : cur < a0.size := by omega
    change (a2.push b2)[cur]'(by omega) = bCur
    rw [Array.getElem_push_lt hlt2, Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt0]
    simp [a0]
  have hGet0 : blks'[blocks.size]'(by omega) = b0 := by
    have hlt2 : blocks.size < a2.size := by omega
    have hlt1 : blocks.size < a1.size := by omega
    change (a2.push b2)[blocks.size]'(by omega) = b0
    rw [Array.getElem_push_lt hlt2, Array.getElem_push_lt hlt1]
    have : blocks.size = a0.size := hSz0.symm
    simp [a1, this]
  have hGet1 : blks'[blocks.size + 1]'(by omega) = b1 := by
    have hlt2 : blocks.size + 1 < a2.size := by omega
    change (a2.push b2)[blocks.size + 1]'(by omega) = b1
    rw [Array.getElem_push_lt hlt2]
    have : blocks.size + 1 = a1.size := hSz1.symm
    simp [a2, this]
  have hGet2 : blks'[blocks.size + 2]'(by omega) = b2 := by
    change (a2.push b2)[blocks.size + 2]'(by omega) = b2
    have : blocks.size + 2 = a2.size := hSz2.symm
    simp [this]
  have hIds' : ∀ j (hj : j < blks'.size), blks'[j].id = j := by
    intro j hj
    by_cases h1 : j < blocks.size
    · by_cases h2 : j = cur
      · subst h2; rw [hGetCur]; exact hIdCur
      · have hlt2 : j < a2.size := by omega
        have hlt1 : j < a1.size := by omega
        have hlt0 : j < a0.size := by omega
        change ((a2.push b2)[j]'(by omega)).id = j
        rw [Array.getElem_push_lt hlt2, Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt0]
        have hne : cur ≠ j := Ne.symm h2
        have hGetA0 : a0[j]'(by omega) = blocks[j]'h1 := by
          change (blocks.setIfInBounds cur bCur)[j]'(by simp; omega) = blocks[j]'h1
          rw [Array.getElem_setIfInBounds (hj := h1)]
          simp only [hne, ↓reduceIte]
        rw [hGetA0]; exact hIds j h1
    · by_cases h2 : j = blocks.size
      · subst h2; rw [hGet0]; exact hId0
      · by_cases h3 : j = blocks.size + 1
        · subst h3; rw [hGet1]; exact hId1
        · have h4 : j = blocks.size + 2 := by omega
          subst h4; rw [hGet2]; exact hId2
  refine ⟨hIds', ?_, ?_, ?_, ?_⟩
  · rw [findBlock_of_ids_eq blks' hIds' cur (by omega), hGetCur]
  · rw [findBlock_of_ids_eq blks' hIds' blocks.size (by omega), hGet0]
  · rw [findBlock_of_ids_eq blks' hIds' (blocks.size + 1) (by omega), hGet1]
  · rw [findBlock_of_ids_eq blks' hIds' (blocks.size + 2) (by omega), hGet2]

/-- **THEOREM (`lowerSaturatingSub_sound`)**:
    Directly on production `Lower.lowerSaturatingSub`:
    1. Constant path: `lowerSaturatingSub (.natLit x) (.natLit y)` returns `.natLit (x - y)`.
    2. Dynamic CFG diamond path: starting from an empty current block `lst.curBlock` in any
       well-formed `LowerState` `lst`, `lowerSaturatingSub (.reg ra) (.reg rb) lst` produces
       `(.reg jp, lst')` whose emitted CFG executes in **2 steps** under `evalIRSteps` to
       `joinBlk = lst'.curBlock` with exact saturating subtraction (zero underflow wrap!),
       preserving all prior `VReg`s and memory! -/
theorem lowerSaturatingSub_sound :
    (∀ x y lst, lowerSaturatingSub (.natLit x) (.natLit y) lst = .ok (.natLit (x - y), lst)) ∧
    (∀ (ra rb : VReg) (lst : LowerState), LowerStateWF lst →
      lst.blocks[lst.curBlock]!.stmts = #[] →
      ∀ (st : IRState),
      ∃ (jp : VReg) (lst' : LowerState) (st' : IRState),
        lowerSaturatingSub (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') ∧
        let f : Func := { name := "satSub", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st' ∧
        st'.vregs jp = (if st.vregs ra < st.vregs rb then 0 else st.vregs ra - st.vregs rb) ∧
        (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
        st'.mem = st.mem) := by
  refine ⟨fun x y lst => rfl, ?_⟩
  intro ra rb lst hWF hEmpty st
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  let n := lst.blocks.size
  let jp := lst.nextVReg
  let zeroReg := lst.nextVReg + 1
  let diffReg := lst.nextVReg + 2
  let underBlkId := n
  let okBlkId := n + 1
  let joinBlkId := n + 2
  let blkCur' : Block :=
    { lst.blocks[lst.curBlock]! with term := .brCmp .ult ra rb underBlkId #[] okBlkId #[] }
  let blkUnder : Block :=
    { id := underBlkId, params := #[], stmts := #[.constImm zeroReg 0], term := .jmp joinBlkId #[zeroReg] }
  let blkOk : Block :=
    { id := okBlkId, params := #[], stmts := #[.binOp .sub64 diffReg ra rb], term := .jmp joinBlkId #[diffReg] }
  let blkJoin : Block := { id := joinBlkId, params := #[jp], stmts := #[], term := .unreach }
  let blks' : Array Block :=
    (((lst.blocks.set! lst.curBlock blkCur').push blkUnder).push blkOk).push blkJoin
  let lst' : LowerState :=
    { lst with blocks := blks', curBlock := joinBlkId, nextVReg := lst.nextVReg + 3 }
  have hLowerEq : lowerSaturatingSub (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') := by
    let b0 : Block := { id := underBlkId }
    let b1 : Block := { id := okBlkId }
    let aCur := lst.blocks.set! lst.curBlock blkCur'
    have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
    let b0s : Block := { b0 with stmts := #[.constImm zeroReg 0] }
    let b1s : Block := { b1 with stmts := #[.binOp .sub64 diffReg ra rb] }
    unfold lowerSaturatingSub
    dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    simp only [Array.size_push]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push b0).push b1).push blkJoin)
          (blocks3_update_cur lst.blocks b0 b1 blkJoin lst.curBlock hCurLt (fun b => { b with term := .brCmp .ult ra rb underBlkId #[] okBlkId #[] })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ (((aCur.push b0s).push b1).push blkJoin)
          (blocks3_update_slot0 aCur b0 b1 blkJoin n hSzCur.symm (fun b => { b with stmts := b.stmts.push (.constImm zeroReg 0) })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkUnder).push b1).push blkJoin)
          (blocks3_update_slot0 aCur b0s b1 blkJoin n hSzCur.symm (fun b => { b with term := .jmp joinBlkId #[zeroReg] })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push blkUnder).push b1s).push blkJoin)
          (blocks3_update_slot1 aCur blkUnder b1 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with stmts := b.stmts.push (.binOp .sub64 diffReg ra rb) })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkUnder).push blkOk).push blkJoin)
          (blocks3_update_slot1 aCur blkUnder b1s blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with term := .jmp joinBlkId #[diffReg] })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rfl
  have hIdCur : blkCur'.id = lst.curBlock := by
    change lst.blocks[lst.curBlock]!.id = lst.curBlock
    simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
  have ⟨_, hFindCur, hFindUnder, hFindOk, hFindJoin⟩ :=
    blocks_3_ids lst.blocks lst.curBlock blkCur' blkUnder blkOk blkJoin hCurLt hWF.ids_eq hIdCur rfl rfl rfl
  have hCurEmpty : blkCur'.stmts = #[] := hEmpty
  by_cases hlt : st.vregs ra < st.vregs rb
  · let st1 := st.setVReg zeroReg 0
    let st2 := st1.setVReg jp 0
    refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
    · let f : Func := { name := "satSub", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
      have hStep1 : evalIRStep f lst.curBlock st = .next underBlkId st := by
        have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
        have hF2 : findBlock? f.blocks.toList underBlkId = some blkUnder := hFindUnder
        unfold evalIRStep; rw [hF1]; dsimp only
        unfold evalIRBlock; rw [hCurEmpty]
        simp only [blkCur', evalIRStmts_nil, evalIRTerm, CmpOp.evalU64, hlt, decide_true,
          ↓reduceIte, hF2, blkUnder, Array.size_empty, beq_self_eq_true, bindBlockParams_empty]
      have hStep2 : evalIRStep f underBlkId st = .next joinBlkId st2 := by
        have hF2 : findBlock? f.blocks.toList underBlkId = some blkUnder := hFindUnder
        have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
        unfold evalIRStep; rw [hF2]; dsimp only
        unfold evalIRBlock
        simp only [blkUnder, evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
          evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true, ↓reduceIte,
          bindBlockParams_singleton, st1, st2, IRState.setVReg_same]
      change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
      simp only [evalIRSteps, hStep1, hStep2, lst']
    · simp [st2, hlt]
    · intro v hv
      have h1 : v ≠ jp := Nat.ne_of_lt hv
      have h2 : v ≠ zeroReg := by dsimp [zeroReg]; omega
      simp [st2, st1, h1, h2]
  · let st1 := st.setVReg diffReg (st.vregs ra - st.vregs rb)
    let st2 := st1.setVReg jp (st.vregs ra - st.vregs rb)
    refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
    · let f : Func := { name := "satSub", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
      have hStep1 : evalIRStep f lst.curBlock st = .next okBlkId st := by
        have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
        have hF2 : findBlock? f.blocks.toList okBlkId = some blkOk := hFindOk
        unfold evalIRStep; rw [hF1]; dsimp only
        unfold evalIRBlock; rw [hCurEmpty]
        simp only [blkCur', evalIRStmts_nil, evalIRTerm, CmpOp.evalU64, hlt, decide_false,
          Bool.false_eq_true, ↓reduceIte, hF2, blkOk, Array.size_empty, beq_self_eq_true, bindBlockParams_empty]
      have hStep2 : evalIRStep f okBlkId st = .next joinBlkId st2 := by
        have hF2 : findBlock? f.blocks.toList okBlkId = some blkOk := hFindOk
        have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
        unfold evalIRStep; rw [hF2]; dsimp only
        unfold evalIRBlock
        have hNoDiv64 : ((BinOp.sub64 == .div64 || BinOp.sub64 == .mod64) && st.vregs rb == 0) = false := rfl
        have hNoDiv32 : ((BinOp.sub64 == .div32 || BinOp.sub64 == .mod32) && (st.vregs rb).toUInt32 == 0) = false := rfl
        simp only [blkOk, evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
          hNoDiv64, hNoDiv32, Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp,
          evalAlu64, evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true,
          bindBlockParams_singleton, st1, st2, IRState.setVReg_same]
      change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
      simp only [evalIRSteps, hStep1, hStep2, lst']
    · simp [st2, hlt]
    · intro v hv
      have h1 : v ≠ jp := Nat.ne_of_lt hv
      have h2 : v ≠ diffReg := by dsimp [diffReg]; omega
      simp [st2, st1, h1, h2]

private theorem blocks2_update_cur (blks : Array Block) (b0 b1 : Block) (cur : Nat)
    (hCurLt : cur < blks.size) (fn : Block → Block) :
    ((blks.push b0).push b1).set! cur (fn (((blks.push b0).push b1)[cur]!)) =
      ((blks.set! cur (fn blks[cur]!)).push b0).push b1 := by
  have h1 : cur < (blks.push b0).size := by simp; omega
  rw [array_getBang_push_lt _ _ _ h1, array_getBang_push_lt _ _ _ hCurLt,
      array_setBang_push_lt _ _ _ _ h1, array_setBang_push_lt _ _ _ _ hCurLt]

private theorem blocks2_update_slot0 (a : Array Block) (b0 b1 : Block) (idx : Nat) (hIdx : idx = a.size) (fn : Block → Block) :
    ((a.push b0).push b1).set! idx (fn (((a.push b0).push b1)[idx]!)) =
      (a.push (fn b0)).push b1 := by
  subst hIdx
  have h1 : a.size < (a.push b0).size := by simp
  rw [array_getBang_push_lt _ _ _ h1, array_getBang_push_eq,
      array_setBang_push_lt _ _ _ _ h1, array_setBang_push_eq]

private theorem blocks_2_ids (blocks : Array Block) (cur : Nat) (bCur b0 b1 : Block)
    (hCurLt : cur < blocks.size)
    (hIds : ∀ j (hj : j < blocks.size), blocks[j].id = j)
    (hIdCur : bCur.id = cur)
    (hId0 : b0.id = blocks.size) (hId1 : b1.id = blocks.size + 1) :
    let blks' := ((blocks.set! cur bCur).push b0).push b1
    (∀ j (hj : j < blks'.size), blks'[j].id = j) ∧
    findBlock? blks'.toList cur = some bCur ∧
    findBlock? blks'.toList blocks.size = some b0 ∧
    findBlock? blks'.toList (blocks.size + 1) = some b1 := by
  intro blks'
  let a0 := blocks.set! cur bCur
  let a1 := a0.push b0
  have hSz0 : a0.size = blocks.size := by simp [a0]
  have hSz1 : a1.size = blocks.size + 1 := by simp [a1, hSz0]
  have hSz2 : (a1.push b1).size = blocks.size + 2 := by simp [hSz1]
  have hSz' : blks'.size = blocks.size + 2 := hSz2
  have hGetCur : blks'[cur]'(by omega) = bCur := by
    have hlt1 : cur < a1.size := by omega
    have hlt0 : cur < a0.size := by omega
    change (a1.push b1)[cur]'(by omega) = bCur
    rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt0]
    simp [a0]
  have hGet0 : blks'[blocks.size]'(by omega) = b0 := by
    have hlt1 : blocks.size < a1.size := by omega
    change (a1.push b1)[blocks.size]'(by omega) = b0
    rw [Array.getElem_push_lt hlt1]
    have : blocks.size = a0.size := hSz0.symm
    simp [a1, this]
  have hGet1 : blks'[blocks.size + 1]'(by omega) = b1 := by
    change (a1.push b1)[blocks.size + 1]'(by omega) = b1
    have : blocks.size + 1 = a1.size := hSz1.symm
    simp [this]
  have hIds' : ∀ j (hj : j < blks'.size), blks'[j].id = j := by
    intro j hj
    by_cases h1 : j < blocks.size
    · by_cases h2 : j = cur
      · subst h2; rw [hGetCur]; exact hIdCur
      · have hlt1 : j < a1.size := by omega
        have hlt0 : j < a0.size := by omega
        change ((a1.push b1)[j]'(by omega)).id = j
        rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt0]
        have hne : cur ≠ j := Ne.symm h2
        have hGetA0 : a0[j]'(by omega) = blocks[j]'h1 := by
          change (blocks.setIfInBounds cur bCur)[j]'(by simp; omega) = blocks[j]'h1
          rw [Array.getElem_setIfInBounds (hj := h1)]
          simp only [hne, ↓reduceIte]
        rw [hGetA0]; exact hIds j h1
    · by_cases h2 : j = blocks.size
      · subst h2; rw [hGet0]; exact hId0
      · have h3 : j = blocks.size + 1 := by omega
        subst h3; rw [hGet1]; exact hId1
  refine ⟨hIds', ?_, ?_, ?_⟩
  · rw [findBlock_of_ids_eq blks' hIds' cur (by omega), hGetCur]
  · rw [findBlock_of_ids_eq blks' hIds' blocks.size (by omega), hGet0]
  · rw [findBlock_of_ids_eq blks' hIds' (blocks.size + 1) (by omega), hGet1]

/-- Pure arithmetic lemma: unsigned 64-bit addition `a + b` wraps iff `a + b < a`
    (equivalently `a.toNat + b.toNat ≥ 2^64`). -/
theorem ui64_add_lt_iff_overflow (a b : UInt64) :
    (a + b < a) ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hP64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  change (a + b).toNat < a.toNat ↔ 2 ^ 64 ≤ a.toNat + b.toNat
  rw [UInt64.toNat_add, hP64]
  omega

/-- Pure arithmetic lemma: for `a ≠ 0`, unsigned 64-bit multiplication `a * b` does NOT overflow
    (`a.toNat * b.toNat < 2^64`) iff `(a * b) / a = b`. -/
theorem ui64_mul_div_eq_iff_no_overflow (a b : UInt64) (ha : a ≠ 0) :
    ((a * b) / a = b) ↔ a.toNat * b.toNat < 2 ^ 64 := by
  have hPos : 0 < a.toNat := Nat.pos_of_ne_zero (fun hZ => ha (UInt64.toNat_inj.mp hZ))
  constructor
  · intro hEq
    by_cases hLt : a.toNat * b.toNat < 2 ^ 64
    · exact hLt
    · exfalso
      have hDivEq : (a * b).toNat / a.toNat = b.toNat := by
        have h1 := congrArg UInt64.toNat hEq
        simpa [UInt64.toNat_div] using h1
      have hMulLe : a.toNat * ((a * b).toNat / a.toNat) ≤ (a * b).toNat :=
        Nat.mul_div_le (a * b).toNat a.toNat
      rw [hDivEq] at hMulLe
      have hLtP := (a * b).toNat_lt
      omega
  · intro hLt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hLt, Nat.mul_div_cancel_left b.toNat hPos]

/-- **THEOREM (`lowerNatAdd_sound`)**:
    Directly on production `Lower.lowerNatAdd`:
    1. Constant path (`x + y < 2^64`): returns `.natLit (x + y)` with zero instructions.
    2. Dynamic checked-overflow path: starting from an empty current block `lst.curBlock` in any
       well-formed `LowerState` `lst`, `lowerNatAdd (.reg ra) (.reg rb) lst` produces `(.reg sum, lst')`
       whose emitted CFG satisfies:
       - If `a.toNat + b.toNat < 2^64`: reaches `lst'.curBlock` in **1 step** with exact unbounded
         Lean `Nat` sum `(st'.vregs sum).toNat = a.toNat + b.toNat`, preserving all prior `VReg`s and memory!
       - If `a.toNat + b.toNat ≥ 2^64`: traps in **2 steps** with `.halted Err.arithmeticOverflow st.mem`
         (NEVER silently wraps modulo `2^64`!). -/
theorem lowerNatAdd_sound :
    (∀ x y lst, x + y < 18446744073709551616 →
      lowerNatAdd (.natLit x) (.natLit y) lst = .ok (.natLit (x + y), lst)) ∧
    (∀ (ra rb : VReg) (lst : LowerState), LowerStateWF lst →
      lst.blocks[lst.curBlock]!.stmts = #[] →
      ra < lst.nextVReg →
      ∀ (st : IRState),
      ∃ (sum : VReg) (lst' : LowerState),
        lowerNatAdd (.reg ra) (.reg rb) lst = .ok (.reg sum, lst') ∧
        let f : Func := { name := "natAdd", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        let a := st.vregs ra
        let b := st.vregs rb
        if a.toNat + b.toNat < 2 ^ 64 then
          ∃ st', evalIRSteps f 1 lst.curBlock st = .next lst'.curBlock st' ∧
            (st'.vregs sum).toNat = a.toNat + b.toNat ∧
            (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
            st'.mem = st.mem
        else
          ∃ st', evalIRSteps f 2 lst.curBlock st = .halted Err.arithmeticOverflow st' ∧
            st'.mem = st.mem) := by
  refine ⟨fun x y lst hlt => by simp [lowerNatAdd, hlt, pure, StateT.pure, Except.pure], ?_⟩
  intro ra rb lst hWF hEmpty hRaLt st
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  let n := lst.blocks.size
  let sum := lst.nextVReg
  let errReg := lst.nextVReg + 1
  let ovfBlkId := n
  let okBlkId := n + 1
  let blkCur0 : Block := { lst.blocks[lst.curBlock]! with stmts := lst.blocks[lst.curBlock]!.stmts.push (.binOp .add64 sum ra rb) }
  let blkCur' : Block := { blkCur0 with term := .brCmp .ult sum ra ovfBlkId #[] okBlkId #[] }
  let blkOvf : Block := { id := ovfBlkId, params := #[], stmts := #[.constImm errReg Err.arithmeticOverflow], term := .ret errReg }
  let blkOk : Block := { id := okBlkId, params := #[], stmts := #[], term := .unreach }
  let blks' : Array Block := ((lst.blocks.set! lst.curBlock blkCur').push blkOvf).push blkOk
  let lst' : LowerState := { lst with blocks := blks', curBlock := okBlkId, nextVReg := lst.nextVReg + 2 }
  have hLowerEq : lowerNatAdd (.reg ra) (.reg rb) lst = .ok (.reg sum, lst') := by
    let b0 : Block := { id := ovfBlkId }
    let a0 := lst.blocks.set! lst.curBlock blkCur0
    let aCur := lst.blocks.set! lst.curBlock blkCur'
    have hSz0 : a0.size = lst.blocks.size := Array.size_setIfInBounds
    have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
    have hSetCur : a0.set! lst.curBlock ({ a0[lst.curBlock]! with term := .brCmp .ult sum ra ovfBlkId #[] okBlkId #[] }) = aCur := by
      exact blocks1_update_cur lst.blocks lst.curBlock blkCur0 hCurLt
        (fun b => { b with term := .brCmp .ult sum ra ovfBlkId #[] okBlkId #[] })
    let b0s : Block := { b0 with stmts := #[.constImm errReg Err.arithmeticOverflow] }
    unfold lowerNatAdd; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq (.binOp .add64 sum ra rb) { lst with nextVReg := lst.nextVReg + 1 } a0 rfl)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    simp only [Array.size_push, hSz0]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ ((aCur.push b0).push blkOk) (by
          rw [blocks2_update_cur a0 b0 blkOk lst.curBlock (by rw [hSz0]; exact hCurLt)
            (fun b => { b with term := .brCmp .ult sum ra ovfBlkId #[] okBlkId #[] }), hSetCur]))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ ((aCur.push b0s).push blkOk)
          (blocks2_update_slot0 aCur b0 blkOk n hSzCur.symm
            (fun b => { b with stmts := b.stmts.push (.constImm errReg Err.arithmeticOverflow) })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ ((aCur.push blkOvf).push blkOk)
          (blocks2_update_slot0 aCur b0s blkOk n hSzCur.symm
            (fun b => { b with term := .ret errReg })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rfl
  have hIdCur : blkCur'.id = lst.curBlock := by
    change lst.blocks[lst.curBlock]!.id = lst.curBlock
    simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
  have ⟨_, hFindCur, hFindOvf, hFindOk⟩ :=
    blocks_2_ids lst.blocks lst.curBlock blkCur' blkOvf blkOk hCurLt hWF.ids_eq hIdCur rfl rfl
  have hCurStmts : blkCur'.stmts = #[.binOp .add64 sum ra rb] := by
    change lst.blocks[lst.curBlock]!.stmts.push (.binOp .add64 sum ra rb) = _
    rw [hEmpty]; rfl
  refine ⟨sum, lst', hLowerEq, ?_⟩
  let f : Func := { name := "natAdd", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
  let st1 := st.setVReg sum (st.vregs ra + st.vregs rb)
  have hRaNeSum : ra ≠ sum := Nat.ne_of_lt hRaLt
  have hNoDiv64 : ((BinOp.add64 == .div64 || BinOp.add64 == .mod64) && st.vregs rb == 0) = false := rfl
  have hNoDiv32 : ((BinOp.add64 == .div32 || BinOp.add64 == .mod32) && (st.vregs rb).toUInt32 == 0) = false := rfl
  have hCurEval : evalIRStmts blkCur'.stmts.toList st = some st1 := by
    rw [hCurStmts]
    simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
      hNoDiv64, hNoDiv32, Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, st1]
  by_cases hOk : (st.vregs ra).toNat + (st.vregs rb).toNat < 2 ^ 64
  · simp only [hOk, ↓reduceIte]
    have hNotLt : ¬(st.vregs ra + st.vregs rb < st.vregs ra) := by
      rw [ui64_add_lt_iff_overflow]; omega
    have hStep1 : evalIRStep f lst.curBlock st = .next okBlkId st1 := by
      have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
      have hF2 : findBlock? f.blocks.toList okBlkId = some blkOk := hFindOk
      unfold evalIRStep; rw [hF1]; dsimp only
      unfold evalIRBlock; rw [hCurEval]; dsimp only [blkCur']
      simp only [evalIRTerm, CmpOp.evalU64, st1, IRState.setVReg_same, IRState.setVReg_ne _ sum ra _ hRaNeSum,
        hNotLt, decide_false, Bool.false_eq_true, ↓reduceIte, hF2, blkOk, Array.size_empty,
        beq_self_eq_true, bindBlockParams_empty]
    refine ⟨st1, ?_, ?_, ?_, rfl⟩
    · change evalIRSteps f 1 lst.curBlock st = .next lst'.curBlock st1
      simp only [evalIRSteps, hStep1, lst']
    · simp only [st1, IRState.setVReg_same, UInt64.toNat_add, Nat.mod_eq_of_lt hOk]
    · intro v hv; exact IRState.setVReg_ne st sum v _ (Nat.ne_of_lt hv)
  · simp only [hOk, ↓reduceIte]
    have hLt : st.vregs ra + st.vregs rb < st.vregs ra := by
      rw [ui64_add_lt_iff_overflow]; omega
    have hStep1 : evalIRStep f lst.curBlock st = .next ovfBlkId st1 := by
      have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
      have hF2 : findBlock? f.blocks.toList ovfBlkId = some blkOvf := hFindOvf
      unfold evalIRStep; rw [hF1]; dsimp only
      unfold evalIRBlock; rw [hCurEval]; dsimp only [blkCur']
      simp only [evalIRTerm, CmpOp.evalU64, st1, IRState.setVReg_same, IRState.setVReg_ne _ sum ra _ hRaNeSum,
        hLt, decide_true, ↓reduceIte, hF2, blkOvf, Array.size_empty,
        beq_self_eq_true, bindBlockParams_empty]
    let st2 := st1.setVReg errReg Err.arithmeticOverflow
    have hStep2 : evalIRStep f ovfBlkId st1 = .halted Err.arithmeticOverflow st2 := by
      have hF2 : findBlock? f.blocks.toList ovfBlkId = some blkOvf := hFindOvf
      unfold evalIRStep; rw [hF2]; dsimp only
      unfold evalIRBlock
      simp only [blkOvf, evalIRStmts_cons, evalIRStmts_nil, evalIRStmt, evalIRTerm,
        IRState.setVReg_same, st2]
    refine ⟨st2, ?_, rfl⟩
    change evalIRSteps f 2 lst.curBlock st = .halted Err.arithmeticOverflow st2
    simp only [evalIRSteps, hStep1, hStep2]

/-- **THEOREM (`lowerNatMul_sound`)**:
    Directly on production `Lower.lowerNatMul`:
    1. Constant path (`x * y < 2^64`): returns `.natLit (x * y)` with zero instructions.
    2. Dynamic checked-overflow path: starting from an empty current block `lst.curBlock` in any
       well-formed `LowerState` `lst`, `lowerNatMul (.reg ra) (.reg rb) lst` produces `(.reg prod, lst')`
       whose emitted CFG satisfies:
       - If `a.toNat * b.toNat < 2^64`: reaches `lst'.curBlock` in 1 step (`a = 0`) or 2 steps (`a ≠ 0`)
         with exact unbounded Lean `Nat` product `(st'.vregs prod).toNat = a.toNat * b.toNat`,
         preserving all prior `VReg`s and memory (never dividing by 0!).
       - If `a.toNat * b.toNat ≥ 2^64`: traps in **3 steps** with `.halted Err.arithmeticOverflow st'`
         and `st'.mem = st.mem` (NEVER silently wraps modulo `2^64`!). -/
theorem lowerNatMul_sound :
    (∀ x y lst, x * y < 18446744073709551616 →
      lowerNatMul (.natLit x) (.natLit y) lst = .ok (.natLit (x * y), lst)) ∧
    (∀ (ra rb : VReg) (lst : LowerState), LowerStateWF lst →
      lst.blocks[lst.curBlock]!.stmts = #[] →
      ra < lst.nextVReg → rb < lst.nextVReg →
      ∀ (st : IRState),
      ∃ (prod : VReg) (lst' : LowerState),
        lowerNatMul (.reg ra) (.reg rb) lst = .ok (.reg prod, lst') ∧
        let f : Func := { name := "natMul", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        let a := st.vregs ra
        let b := st.vregs rb
        if a.toNat * b.toNat < 2 ^ 64 then
          ∃ steps st', evalIRSteps f steps lst.curBlock st = .next lst'.curBlock st' ∧
            (st'.vregs prod).toNat = a.toNat * b.toNat ∧
            (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
            st'.mem = st.mem
        else
          ∃ st', evalIRSteps f 3 lst.curBlock st = .halted Err.arithmeticOverflow st' ∧
            st'.mem = st.mem) := by
  refine ⟨fun x y lst hlt => by simp [lowerNatMul, hlt, pure, StateT.pure, Except.pure], ?_⟩
  intro ra rb lst hWF hEmpty hRaLt hRbLt st
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  let n := lst.blocks.size
  let prod := lst.nextVReg
  let quot := lst.nextVReg + 1
  let errReg := lst.nextVReg + 2
  let nzBlkId := n
  let ovfBlkId := n + 1
  let okBlkId := n + 2
  let blkCur0 : Block := { lst.blocks[lst.curBlock]! with stmts := lst.blocks[lst.curBlock]!.stmts.push (.binOp .mul64 prod ra rb) }
  let blkCur' : Block := { blkCur0 with term := .brCmpImm .eq ra 0 okBlkId #[] nzBlkId #[] }
  let blkNz : Block := { id := nzBlkId, params := #[], stmts := #[.binOp .div64 quot prod ra], term := .brCmp .eq quot rb okBlkId #[] ovfBlkId #[] }
  let blkOvf : Block := { id := ovfBlkId, params := #[], stmts := #[.constImm errReg Err.arithmeticOverflow], term := .ret errReg }
  let blkOk : Block := { id := okBlkId, params := #[], stmts := #[], term := .unreach }
  let blks' : Array Block := (((lst.blocks.set! lst.curBlock blkCur').push blkNz).push blkOvf).push blkOk
  let lst' : LowerState := { lst with blocks := blks', curBlock := okBlkId, nextVReg := lst.nextVReg + 3 }
  have hLowerEq : lowerNatMul (.reg ra) (.reg rb) lst = .ok (.reg prod, lst') := by
    let b0 : Block := { id := nzBlkId }
    let b1 : Block := { id := ovfBlkId }
    let a0 := lst.blocks.set! lst.curBlock blkCur0
    let aCur := lst.blocks.set! lst.curBlock blkCur'
    have hSz0 : a0.size = lst.blocks.size := Array.size_setIfInBounds
    have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
    have hSetCur : a0.set! lst.curBlock ({ a0[lst.curBlock]! with term := .brCmpImm .eq ra 0 okBlkId #[] nzBlkId #[] }) = aCur := by
      exact blocks1_update_cur lst.blocks lst.curBlock blkCur0 hCurLt
        (fun b => { b with term := .brCmpImm .eq ra 0 okBlkId #[] nzBlkId #[] })
    let b0s : Block := { b0 with stmts := #[.binOp .div64 quot prod ra] }
    let b1s : Block := { b1 with stmts := #[.constImm errReg Err.arithmeticOverflow] }
    unfold lowerNatMul; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq (.binOp .mul64 prod ra rb) { lst with nextVReg := lst.nextVReg + 1 } a0 rfl)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
    simp only [Array.size_push, hSz0]
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push b0).push b1).push blkOk) (by
          rw [blocks3_update_cur a0 b0 b1 blkOk lst.curBlock (by rw [hSz0]; exact hCurLt)
            (fun b => { b with term := .brCmpImm .eq ra 0 okBlkId #[] nzBlkId #[] }), hSetCur]))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push b0s).push b1).push blkOk)
          (blocks3_update_slot0 aCur b0 b1 blkOk n hSzCur.symm
            (fun b => { b with stmts := b.stmts.push (.binOp .div64 quot prod ra) })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push b1).push blkOk)
          (blocks3_update_slot0 aCur b0s b1 blkOk n hSzCur.symm
            (fun b => { b with term := .brCmp .eq quot rb okBlkId #[] ovfBlkId #[] })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ (((aCur.push blkNz).push b1s).push blkOk)
          (blocks3_update_slot1 aCur blkNz b1 blkOk (n + 1) (congrArg (· + 1) hSzCur.symm)
            (fun b => { b with stmts := b.stmts.push (.constImm errReg Err.arithmeticOverflow) })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push blkOvf).push blkOk)
          (blocks3_update_slot1 aCur blkNz b1s blkOk (n + 1) (congrArg (· + 1) hSzCur.symm)
            (fun b => { b with term := .ret errReg })))]; dsimp only
    rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
    rfl
  have hIdCur : blkCur'.id = lst.curBlock := by
    change lst.blocks[lst.curBlock]!.id = lst.curBlock
    simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
  have ⟨_, hFindCur, hFindNz, hFindOvf, hFindOk⟩ :=
    blocks_3_ids lst.blocks lst.curBlock blkCur' blkNz blkOvf blkOk hCurLt hWF.ids_eq hIdCur rfl rfl rfl
  have hCurStmts : blkCur'.stmts = #[.binOp .mul64 prod ra rb] := by
    change lst.blocks[lst.curBlock]!.stmts.push (.binOp .mul64 prod ra rb) = _
    rw [hEmpty]; rfl
  refine ⟨prod, lst', hLowerEq, ?_⟩
  let f : Func := { name := "natMul", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
  let st1 := st.setVReg prod (st.vregs ra * st.vregs rb)
  have hRaNeProd : ra ≠ prod := Nat.ne_of_lt hRaLt
  have hRbNeProd : rb ≠ prod := Nat.ne_of_lt hRbLt
  have hRbNeQuot : rb ≠ quot := Nat.ne_of_lt (Nat.lt_succ_of_lt hRbLt)
  have hProdNeQuot : prod ≠ quot := Nat.ne_of_lt (Nat.lt_succ_self lst.nextVReg)
  have hNoDiv64Mul : ((BinOp.mul64 == .div64 || BinOp.mul64 == .mod64) && st.vregs rb == 0) = false := rfl
  have hNoDiv32Mul : ((BinOp.mul64 == .div32 || BinOp.mul64 == .mod32) && (st.vregs rb).toUInt32 == 0) = false := rfl
  have hSign0 : signExt32 0 = 0 := by decide
  have hCurEval : evalIRStmts blkCur'.stmts.toList st = some st1 := by
    rw [hCurStmts]
    simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
      hNoDiv64Mul, hNoDiv32Mul, Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, st1]
  by_cases hA0 : st.vregs ra = 0
  · have hMul0 : (st.vregs ra).toNat * (st.vregs rb).toNat < 2 ^ 64 := by
      have : (st.vregs ra).toNat = 0 := by rw [hA0]; rfl
      rw [this, Nat.zero_mul]; decide
    simp only [hMul0, ↓reduceIte]
    have hStep1 : evalIRStep f lst.curBlock st = .next okBlkId st1 := by
      have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
      have hF2 : findBlock? f.blocks.toList okBlkId = some blkOk := hFindOk
      unfold evalIRStep; rw [hF1]; dsimp only
      unfold evalIRBlock; rw [hCurEval]; dsimp only [blkCur']
      simp only [evalIRTerm, CmpOp.evalU64, hSign0, st1, IRState.setVReg_ne _ prod ra _ hRaNeProd,
        hA0, beq_self_eq_true, ↓reduceIte, hF2, blkOk, Array.size_empty, bindBlockParams_empty]
    refine ⟨1, st1, ?_, ?_, ?_, rfl⟩
    · change evalIRSteps f 1 lst.curBlock st = .next lst'.curBlock st1
      simp only [evalIRSteps, hStep1, lst']
    · simp only [st1, IRState.setVReg_same, UInt64.toNat_mul, Nat.mod_eq_of_lt hMul0]
    · intro v hv; exact IRState.setVReg_ne st prod v _ (Nat.ne_of_lt hv)
  · have hRaNe0Beq : (st.vregs ra == 0) = false := beq_false_of_ne hA0
    have hStep1 : evalIRStep f lst.curBlock st = .next nzBlkId st1 := by
      have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
      have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
      unfold evalIRStep; rw [hF1]; dsimp only
      unfold evalIRBlock; rw [hCurEval]; dsimp only [blkCur']
      simp only [evalIRTerm, CmpOp.evalU64, hSign0, st1, IRState.setVReg_ne _ prod ra _ hRaNeProd,
        hRaNe0Beq, Bool.false_eq_true, ↓reduceIte, hF2, blkNz, Array.size_empty,
        beq_self_eq_true, bindBlockParams_empty]
    have hNoDiv32 : ((BinOp.div64 == .div32 || BinOp.div64 == .mod32) && (st.vregs ra).toUInt32 == 0) = false := rfl
    let st2 := st1.setVReg quot ((st.vregs ra * st.vregs rb) / st.vregs ra)
    have hNzEval : evalIRStmts blkNz.stmts.toList st1 = some st2 := by
      simp only [blkNz, evalIRStmts_cons, evalIRStmts_nil,
        evalIRStmt, st1, IRState.setVReg_same, IRState.setVReg_ne _ prod ra _ hRaNeProd,
        hNoDiv32, hRaNe0Beq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32,
        BinOp.toAluOp, evalAlu64, st2]
    by_cases hOk : (st.vregs ra).toNat * (st.vregs rb).toNat < 2 ^ 64
    · simp only [hOk, ↓reduceIte]
      have hQuotEq : (st.vregs ra * st.vregs rb) / st.vregs ra = st.vregs rb :=
        (ui64_mul_div_eq_iff_no_overflow (st.vregs ra) (st.vregs rb) hA0).mpr hOk
      have hStep2 : evalIRStep f nzBlkId st1 = .next okBlkId st2 := by
        have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
        have hF3 : findBlock? f.blocks.toList okBlkId = some blkOk := hFindOk
        unfold evalIRStep; rw [hF2]; dsimp only
        unfold evalIRBlock; rw [hNzEval]; dsimp only [blkNz]
        simp only [evalIRTerm, CmpOp.evalU64, st2, IRState.setVReg_same,
          IRState.setVReg_ne _ quot rb _ hRbNeQuot, st1, IRState.setVReg_ne _ prod rb _ hRbNeProd,
          hQuotEq, beq_self_eq_true, ↓reduceIte, hF3, blkOk, Array.size_empty, bindBlockParams_empty]
      refine ⟨2, st2, ?_, ?_, ?_, rfl⟩
      · change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp only [st2, IRState.setVReg_ne _ quot prod _ hProdNeQuot, st1, IRState.setVReg_same,
          UInt64.toNat_mul, Nat.mod_eq_of_lt hOk]
      · intro v hv
        have h1 : v ≠ quot := Nat.ne_of_lt (Nat.lt_succ_of_lt hv)
        have h2 : v ≠ prod := Nat.ne_of_lt hv
        simp only [st2, IRState.setVReg_ne _ quot v _ h1, st1, IRState.setVReg_ne _ prod v _ h2]
    · simp only [hOk, ↓reduceIte]
      have hQuotNe : ((st.vregs ra * st.vregs rb) / st.vregs ra == st.vregs rb) = false := by
        apply beq_false_of_ne
        intro hEq
        exact hOk ((ui64_mul_div_eq_iff_no_overflow (st.vregs ra) (st.vregs rb) hA0).mp hEq)
      have hStep2 : evalIRStep f nzBlkId st1 = .next ovfBlkId st2 := by
        have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
        have hF3 : findBlock? f.blocks.toList ovfBlkId = some blkOvf := hFindOvf
        unfold evalIRStep; rw [hF2]; dsimp only
        unfold evalIRBlock; rw [hNzEval]; dsimp only [blkNz]
        simp only [evalIRTerm, CmpOp.evalU64, st2, IRState.setVReg_same,
          IRState.setVReg_ne _ quot rb _ hRbNeQuot, st1, IRState.setVReg_ne _ prod rb _ hRbNeProd,
          hQuotNe, Bool.false_eq_true, ↓reduceIte, hF3, blkOvf, Array.size_empty,
          beq_self_eq_true, bindBlockParams_empty]
      let st3 := st2.setVReg errReg Err.arithmeticOverflow
      have hStep3 : evalIRStep f ovfBlkId st2 = .halted Err.arithmeticOverflow st3 := by
        have hF3 : findBlock? f.blocks.toList ovfBlkId = some blkOvf := hFindOvf
        unfold evalIRStep; rw [hF3]; dsimp only
        unfold evalIRBlock
        simp only [blkOvf, evalIRStmts_cons, evalIRStmts_nil, evalIRStmt, evalIRTerm,
          IRState.setVReg_same, st3]
      refine ⟨st3, ?_, rfl⟩
      change evalIRSteps f 3 lst.curBlock st = .halted Err.arithmeticOverflow st3
      simp only [evalIRSteps, hStep1, hStep2, hStep3]

private theorem u64_and_ffff_ffff_eq (x : UInt64) : (x &&& 0xFFFFFFFF) = x.toUInt32.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem u32_div_zero_eq (a : UInt32) : a / 0 = 0 := by
  apply UInt32.toNat_inj.mp; simp

private theorem u32_mod_zero_eq (a : UInt32) : a % 0 = a := by
  apply UInt32.toNat_inj.mp; simp

private theorem u64_div_zero_eq (a : UInt64) : a / 0 = 0 := by
  apply UInt64.toNat_inj.mp; simp

private theorem u64_mod_zero_eq (a : UInt64) : a % 0 = a := by
  apply UInt64.toNat_inj.mp; simp

private theorem u64_toUInt32_mask (x : UInt64) : (x &&& 0xFFFFFFFF).toUInt32 = x.toUInt32 := by
  rw [u64_and_ffff_ffff_eq]
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt x.toUInt32.toNat_lt

private theorem u64_toUInt32_eq_zero_iff (x : UInt64) : ((x &&& 0xFFFFFFFF) == 0) = (x.toUInt32 == 0) := by
  rw [u64_and_ffff_ffff_eq]
  by_cases h : x.toUInt32 = 0
  · simp [h]
  · have h64 : x.toUInt32.toUInt64 ≠ 0 := fun h0 => h (by
      apply UInt32.toNat_inj.mp
      have := congrArg UInt64.toNat h0
      simpa [UInt32.toNat_toUInt64] using this)
    rw [beq_false_of_ne h64, beq_false_of_ne h]

/-- **THEOREM (`lowerDivModScalar_64_sound`)**:
    Directly on production `Lower.lowerDivModScalar` for `.div64` and `.mod64`:
    Executing the emitted 4-block diamond CFG for 2 steps under `evalIRSteps` NEVER raises
    `DivisionByZero` (even when `st.vregs rb = 0`!) and ALWAYS reaches `joinBlk` with:
    - `.div64`: `st'.vregs jp = st.vregs ra / st.vregs rb` (exact Lean `UInt64.div`, `x / 0 = 0`!)
    - `.mod64`: `st'.vregs jp = st.vregs ra % st.vregs rb` (exact Lean `UInt64.mod`, `x % 0 = x`!)
    preserving all prior `VReg`s and all memory! -/
theorem lowerDivModScalar_64_sound (isDiv : Bool) (ra rb : VReg)
    (lst : LowerState) (hWF : LowerStateWF lst)
    (hEmpty : lst.blocks[lst.curBlock]!.stmts = #[])
    (st : IRState) :
    let op : BinOp := if isDiv then .div64 else .mod64
    ∃ (jp : VReg) (lst' : LowerState) (st' : IRState),
      lowerDivModScalar op (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') ∧
      let f : Func := { name := "divMod64", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
      evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st' ∧
      st'.vregs jp = (if isDiv then st.vregs ra / st.vregs rb else st.vregs ra % st.vregs rb) ∧
      (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
      st'.mem = st.mem := by
  intro op
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  let n := lst.blocks.size
  let jp := lst.nextVReg
  let dstReg := lst.nextVReg + 1
  let nzBlkId := n
  let zeroBlkId := n + 1
  let joinBlkId := n + 2
  let blkCur' : Block :=
    { lst.blocks[lst.curBlock]! with term := .brCmpImm .ne rb 0 nzBlkId #[] zeroBlkId #[] }
  let blkNz : Block :=
    { id := nzBlkId, params := #[], stmts := #[.binOp op dstReg ra rb], term := .jmp joinBlkId #[dstReg] }
  let blkJoin : Block := { id := joinBlkId, params := #[jp], stmts := #[], term := .unreach }
  cases isDiv with
  | true =>
    let zeroReg := lst.nextVReg + 2
    let blkZero : Block :=
      { id := zeroBlkId, params := #[], stmts := #[.constImm zeroReg 0], term := .jmp joinBlkId #[zeroReg] }
    let blks' : Array Block :=
      (((lst.blocks.set! lst.curBlock blkCur').push blkNz).push blkZero).push blkJoin
    let lst' : LowerState :=
      { lst with blocks := blks', curBlock := joinBlkId, nextVReg := lst.nextVReg + 3 }
    have hLowerEq : lowerDivModScalar .div64 (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') := by
      let b0 : Block := { id := nzBlkId }
      let b1 : Block := { id := zeroBlkId }
      let aCur := lst.blocks.set! lst.curBlock blkCur'
      have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
      let b0s : Block := { b0 with stmts := #[.binOp .div64 dstReg ra rb] }
      let b1s : Block := { b1 with stmts := #[.constImm zeroReg 0] }
      unfold lowerDivModScalar
      dsimp only
      simp only [BinOp.is32, Bool.false_eq_true, ↓reduceIte]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (show (pure rb : LowerM VReg) lst = .ok (rb, lst) from rfl)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      simp only [Array.size_push]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push b0).push b1).push blkJoin)
            (blocks3_update_cur lst.blocks b0 b1 blkJoin lst.curBlock hCurLt (fun b => { b with term := .brCmpImm .ne rb 0 nzBlkId #[] zeroBlkId #[] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push b0s).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0 b1 blkJoin n hSzCur.symm (fun b => { b with stmts := b.stmts.push (.binOp .div64 dstReg ra rb) })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0s b1 blkJoin n hSzCur.symm (fun b => { b with term := .jmp joinBlkId #[dstReg] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ (((aCur.push blkNz).push b1s).push blkJoin)
            (blocks3_update_slot1 aCur blkNz b1 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with stmts := b.stmts.push (.constImm zeroReg 0) })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push blkZero).push blkJoin)
            (blocks3_update_slot1 aCur blkNz b1s blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with term := .jmp joinBlkId #[zeroReg] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rfl
    have hIdCur : blkCur'.id = lst.curBlock := by
      change lst.blocks[lst.curBlock]!.id = lst.curBlock
      simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
    have ⟨_, hFindCur, hFindNz, hFindZero, hFindJoin⟩ :=
      blocks_3_ids lst.blocks lst.curBlock blkCur' blkNz blkZero blkJoin hCurLt hWF.ids_eq hIdCur rfl rfl rfl
    have hCurEmpty : blkCur'.stmts = #[] := hEmpty
    have hSx0 : signExt32 0 = 0 := rfl
    by_cases hzb : st.vregs rb = 0
    · let st1 := st.setVReg zeroReg 0
      let st2 := st1.setVReg jp 0
      refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod64", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next zeroBlkId st := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEmpty]
          simp only [blkCur', evalIRStmts_nil, evalIRTerm, CmpOp.evalU64, hSx0, hzb,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hF2, blkZero, Array.size_empty,
            beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f zeroBlkId st = .next joinBlkId st2 := by
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          simp only [blkZero, evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
            evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true, ↓reduceIte,
            bindBlockParams_singleton, st1, st2, IRState.setVReg_same]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st2, hzb]
      · intro v hv
        have h1 : v ≠ jp := Nat.ne_of_lt hv
        have h2 : v ≠ zeroReg := by dsimp [zeroReg]; omega
        simp [st2, st1, h1, h2]
    · have hBeqF : (st.vregs rb == 0) = false := beq_false_of_ne hzb
      have hBneT : (st.vregs rb != 0) = true := by simp [bne, hBeqF]
      let st1 := st.setVReg dstReg (st.vregs ra / st.vregs rb)
      let st2 := st1.setVReg jp (st.vregs ra / st.vregs rb)
      refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod64", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next nzBlkId st := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEmpty]
          simp only [blkCur', evalIRStmts_nil, evalIRTerm, CmpOp.evalU64, hSx0, hBneT,
            ↓reduceIte, hF2, blkNz, Array.size_empty, beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f nzBlkId st = .next joinBlkId st2 := by
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          have hNoDiv32 : ((BinOp.div64 == .div32 || BinOp.div64 == .mod32) && (st.vregs rb).toUInt32 == 0) = false := rfl
          have hBlkNzEq : blkNz = { id := nzBlkId, params := #[], stmts := #[.binOp .div64 dstReg ra rb], term := .jmp joinBlkId #[dstReg] } := rfl
          rw [hBlkNzEq]
          simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
            hNoDiv32, hBeqF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32,
            BinOp.toAluOp, evalAlu64, evalIRTerm, hF3, blkJoin, Array.size_singleton,
            beq_self_eq_true, bindBlockParams_singleton, st1, st2, IRState.setVReg_same]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st2]
      · intro v hv
        have h1 : v ≠ jp := Nat.ne_of_lt hv
        have h2 : v ≠ dstReg := by dsimp [dstReg]; omega
        simp [st2, st1, h1, h2]
  | false =>
    let blkZero : Block :=
      { id := zeroBlkId, params := #[], stmts := #[], term := .jmp joinBlkId #[ra] }
    let blks' : Array Block :=
      (((lst.blocks.set! lst.curBlock blkCur').push blkNz).push blkZero).push blkJoin
    let lst' : LowerState :=
      { lst with blocks := blks', curBlock := joinBlkId, nextVReg := lst.nextVReg + 2 }
    have hLowerEq : lowerDivModScalar .mod64 (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') := by
      let b0 : Block := { id := nzBlkId }
      let b1 : Block := { id := zeroBlkId }
      let aCur := lst.blocks.set! lst.curBlock blkCur'
      have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
      let b0s : Block := { b0 with stmts := #[.binOp .mod64 dstReg ra rb] }
      unfold lowerDivModScalar
      dsimp only
      simp only [BinOp.is32, Bool.false_eq_true, ↓reduceIte]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (show (pure rb : LowerM VReg) lst = .ok (rb, lst) from rfl)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      simp only [Array.size_push]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push b0).push b1).push blkJoin)
            (blocks3_update_cur lst.blocks b0 b1 blkJoin lst.curBlock hCurLt (fun b => { b with term := .brCmpImm .ne rb 0 nzBlkId #[] zeroBlkId #[] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push b0s).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0 b1 blkJoin n hSzCur.symm (fun b => { b with stmts := b.stmts.push (.binOp .mod64 dstReg ra rb) })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0s b1 blkJoin n hSzCur.symm (fun b => { b with term := .jmp joinBlkId #[dstReg] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (show (pure ra : LowerM VReg) _ = .ok (ra, _) from rfl)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push blkZero).push blkJoin)
            (blocks3_update_slot1 aCur blkNz b1 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with term := .jmp joinBlkId #[ra] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rfl
    have hIdCur : blkCur'.id = lst.curBlock := by
      change lst.blocks[lst.curBlock]!.id = lst.curBlock
      simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
    have ⟨_, hFindCur, hFindNz, hFindZero, hFindJoin⟩ :=
      blocks_3_ids lst.blocks lst.curBlock blkCur' blkNz blkZero blkJoin hCurLt hWF.ids_eq hIdCur rfl rfl rfl
    have hCurEmpty : blkCur'.stmts = #[] := hEmpty
    have hSx0 : signExt32 0 = 0 := rfl
    by_cases hzb : st.vregs rb = 0
    · let st1 := st.setVReg jp (st.vregs ra)
      refine ⟨jp, lst', st1, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod64", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next zeroBlkId st := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEmpty]
          simp only [blkCur', evalIRStmts_nil, evalIRTerm, CmpOp.evalU64, hSx0, hzb,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hF2, blkZero, Array.size_empty,
            beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f zeroBlkId st = .next joinBlkId st1 := by
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          simp only [blkZero, evalIRStmts_nil, evalIRTerm, hF3, blkJoin,
            Array.size_singleton, beq_self_eq_true, ↓reduceIte, bindBlockParams_singleton, st1]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st1
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st1, hzb]
      · intro v hv; exact IRState.setVReg_ne st jp v _ (Nat.ne_of_lt hv)
    · have hBeqF : (st.vregs rb == 0) = false := beq_false_of_ne hzb
      have hBneT : (st.vregs rb != 0) = true := by simp [bne, hBeqF]
      let st1 := st.setVReg dstReg (st.vregs ra % st.vregs rb)
      let st2 := st1.setVReg jp (st.vregs ra % st.vregs rb)
      refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod64", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next nzBlkId st := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEmpty]
          simp only [blkCur', evalIRStmts_nil, evalIRTerm, CmpOp.evalU64, hSx0, hBneT,
            ↓reduceIte, hF2, blkNz, Array.size_empty, beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f nzBlkId st = .next joinBlkId st2 := by
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          have hNoDiv32 : ((BinOp.mod64 == .div32 || BinOp.mod64 == .mod32) && (st.vregs rb).toUInt32 == 0) = false := rfl
          have hBlkNzEq : blkNz = { id := nzBlkId, params := #[], stmts := #[.binOp .mod64 dstReg ra rb], term := .jmp joinBlkId #[dstReg] } := rfl
          rw [hBlkNzEq]
          simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
            hNoDiv32, hBeqF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32,
            BinOp.toAluOp, evalAlu64, evalIRTerm, hF3, blkJoin, Array.size_singleton,
            beq_self_eq_true, bindBlockParams_singleton, st1, st2, IRState.setVReg_same]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st2]
      · intro v hv
        have h1 : v ≠ jp := Nat.ne_of_lt hv
        have h2 : v ≠ dstReg := by dsimp [dstReg]; omega
        simp [st2, st1, h1, h2]

/-- **THEOREM (`lowerDivModScalar_32_sound`)**:
    Directly on production `Lower.lowerDivModScalar` for `.div32` and `.mod32`:
    Even when `ra` or `rb` carry dirty nonzero upper 32 bits, `lowerDivModScalar` masks `rb`
    to 32 bits before the zero guard (and masks `ra` on the zero-mod path!), NEVER raising
    `DivisionByZero` and ALWAYS reaching `joinBlk` with exact Lean `UInt32` total div/mod! -/
theorem lowerDivModScalar_32_sound (isDiv : Bool) (ra rb : VReg)
    (lst : LowerState) (hWF : LowerStateWF lst)
    (hEmpty : lst.blocks[lst.curBlock]!.stmts = #[])
    (hRaLt : ra < lst.nextVReg) (hRbLt : rb < lst.nextVReg)
    (st : IRState) :
    let op : BinOp := if isDiv then .div32 else .mod32
    ∃ (jp : VReg) (lst' : LowerState) (st' : IRState),
      lowerDivModScalar op (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') ∧
      let f : Func := { name := "divMod32", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
      evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st' ∧
      st'.vregs jp =
        (if isDiv then ((st.vregs ra).toUInt32 / (st.vregs rb).toUInt32).toUInt64
         else ((st.vregs ra).toUInt32 % (st.vregs rb).toUInt32).toUInt64) ∧
      (∀ v, v < lst.nextVReg → st'.vregs v = st.vregs v) ∧
      st'.mem = st.mem := by
  intro op
  have hCurLt : lst.curBlock < lst.blocks.size := hWF.cur_lt
  let n := lst.blocks.size
  let mReg := lst.nextVReg
  let rbCheck := lst.nextVReg + 1
  let jp := lst.nextVReg + 2
  let dstReg := lst.nextVReg + 3
  let nzBlkId := n
  let zeroBlkId := n + 1
  let joinBlkId := n + 2
  let blkCur' : Block :=
    { lst.blocks[lst.curBlock]! with
      stmts := #[.constImm mReg 0xFFFFFFFF, .binOp .and64 rbCheck rb mReg],
      term := .brCmpImm .ne rbCheck 0 nzBlkId #[] zeroBlkId #[] }
  let blkNz : Block :=
    { id := nzBlkId, params := #[], stmts := #[.binOp op dstReg ra rbCheck], term := .jmp joinBlkId #[dstReg] }
  let blkJoin : Block := { id := joinBlkId, params := #[jp], stmts := #[], term := .unreach }
  have hRbNeM : rb ≠ mReg := Nat.ne_of_lt hRbLt
  have hRaNeM : ra ≠ mReg := Nat.ne_of_lt hRaLt
  have hRaNeChk : ra ≠ rbCheck := Nat.ne_of_lt (Nat.lt_succ_of_lt hRaLt)
  have hSx0 : signExt32 0 = 0 := rfl
  let stCur1 := st.setVReg mReg 0xFFFFFFFF
  let stCur2 := stCur1.setVReg rbCheck (st.vregs rb &&& 0xFFFFFFFF)
  have hCurEval : evalIRStmts blkCur'.stmts.toList st = some stCur2 := by
    change evalIRStmts [.constImm mReg 0xFFFFFFFF, .binOp .and64 rbCheck rb mReg] st = some stCur2
    simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
      Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp,
      evalAlu64, stCur1, stCur2, IRState.setVReg_same, IRState.setVReg_ne _ mReg rb _ hRbNeM]
    rfl
  cases isDiv with
  | true =>
    let zeroReg := lst.nextVReg + 4
    let blkZero : Block :=
      { id := zeroBlkId, params := #[], stmts := #[.constImm zeroReg 0], term := .jmp joinBlkId #[zeroReg] }
    let blks' : Array Block :=
      (((lst.blocks.set! lst.curBlock blkCur').push blkNz).push blkZero).push blkJoin
    let lst' : LowerState :=
      { lst with blocks := blks', curBlock := joinBlkId, nextVReg := lst.nextVReg + 5 }
    have hLowerEq : lowerDivModScalar .div32 (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') := by
      let blkCur1 : Block := { lst.blocks[lst.curBlock]! with stmts := #[.constImm mReg 0xFFFFFFFF] }
      let blkCur2 : Block := { lst.blocks[lst.curBlock]! with stmts := #[.constImm mReg 0xFFFFFFFF, .binOp .and64 rbCheck rb mReg] }
      let aCur1 := lst.blocks.set! lst.curBlock blkCur1
      let aCur2 := lst.blocks.set! lst.curBlock blkCur2
      let aCur := lst.blocks.set! lst.curBlock blkCur'
      have hSzCur2 : aCur2.size = lst.blocks.size := Array.size_setIfInBounds
      have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
      let b0 : Block := { id := nzBlkId }
      let b1 : Block := { id := zeroBlkId }
      let b0s : Block := { b0 with stmts := #[.binOp .div32 dstReg ra rbCheck] }
      let b1s : Block := { b1 with stmts := #[.constImm zeroReg 0] }
      unfold lowerDivModScalar
      dsimp only
      simp only [BinOp.is32, ↓reduceIte]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (by
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ aCur1 (by simp only [aCur1, blkCur1, mReg, hEmpty]; rfl))]
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ aCur2
              (blocks1_update_cur lst.blocks lst.curBlock blkCur1 hCurLt
                (fun b => { b with stmts := b.stmts.push (.binOp .and64 rbCheck rb mReg) })))]; dsimp only
            rfl)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      simp only [hSzCur2, Array.size_push]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push b0).push b1).push blkJoin) (by
            have h1 := blocks3_update_cur aCur2 b0 b1 blkJoin lst.curBlock (by rw [hSzCur2]; exact hCurLt)
              (fun b => { b with term := .brCmpImm .ne rbCheck 0 nzBlkId #[] zeroBlkId #[] })
            have h2 := blocks1_update_cur lst.blocks lst.curBlock blkCur2 hCurLt
              (fun b => { b with term := .brCmpImm .ne rbCheck 0 nzBlkId #[] zeroBlkId #[] })
            exact h1.trans (by rw [show aCur2.set! lst.curBlock _ = aCur from h2])))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push b0s).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0 b1 blkJoin n hSzCur.symm (fun b => { b with stmts := b.stmts.push (.binOp .div32 dstReg ra rbCheck) })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0s b1 blkJoin n hSzCur.symm (fun b => { b with term := .jmp joinBlkId #[dstReg] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ (((aCur.push blkNz).push b1s).push blkJoin)
            (blocks3_update_slot1 aCur blkNz b1 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with stmts := b.stmts.push (.constImm zeroReg 0) })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push blkZero).push blkJoin)
            (blocks3_update_slot1 aCur blkNz b1s blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with term := .jmp joinBlkId #[zeroReg] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rfl
    have hIdCur : blkCur'.id = lst.curBlock := by
      change lst.blocks[lst.curBlock]!.id = lst.curBlock
      simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
    have ⟨_, hFindCur, hFindNz, hFindZero, hFindJoin⟩ :=
      blocks_3_ids lst.blocks lst.curBlock blkCur' blkNz blkZero blkJoin hCurLt hWF.ids_eq hIdCur rfl rfl rfl
    by_cases hzb : (st.vregs rb).toUInt32 = 0
    · have hMask0 : (st.vregs rb &&& 0xFFFFFFFF) = 0 := by
        rw [u64_and_ffff_ffff_eq, hzb]; rfl
      let st1 := stCur2.setVReg zeroReg 0
      let st2 := st1.setVReg jp 0
      refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod32", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next zeroBlkId stCur2 := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEval]
          simp only [blkCur', evalIRTerm, CmpOp.evalU64, hSx0, stCur2, IRState.setVReg_same, hMask0,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hF2, blkZero, Array.size_empty,
            beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f zeroBlkId stCur2 = .next joinBlkId st2 := by
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          simp only [blkZero, evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
            evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true, ↓reduceIte,
            bindBlockParams_singleton, st1, st2, IRState.setVReg_same]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st2, hzb]
      · intro v hv
        have h1 : v ≠ jp := by dsimp [jp]; omega
        have h2 : v ≠ zeroReg := by dsimp [zeroReg]; omega
        have h3 : v ≠ rbCheck := by dsimp [rbCheck]; omega
        have h4 : v ≠ mReg := Nat.ne_of_lt hv
        simp [st2, st1, stCur2, stCur1, h1, h2, h3, h4]
    · have hBeq32F : ((st.vregs rb).toUInt32 == 0) = false := beq_false_of_ne hzb
      have hBeqMaskF : ((st.vregs rb &&& 0xFFFFFFFF) == 0) = false := by
        rw [u64_toUInt32_eq_zero_iff]; exact hBeq32F
      have hBneT : ((st.vregs rb &&& 0xFFFFFFFF) != 0) = true := by simp [bne, hBeqMaskF]
      have hRaVal : stCur2.vregs ra = st.vregs ra := by
        simp [stCur2, stCur1, hRaNeChk, hRaNeM]
      let st1 := stCur2.setVReg dstReg ((st.vregs ra).toUInt32 / (st.vregs rb).toUInt32).toUInt64
      let st2 := st1.setVReg jp ((st.vregs ra).toUInt32 / (st.vregs rb).toUInt32).toUInt64
      refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod32", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next nzBlkId stCur2 := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEval]
          simp only [blkCur', evalIRTerm, CmpOp.evalU64, hSx0, stCur2, IRState.setVReg_same, hBneT,
            ↓reduceIte, hF2, blkNz, Array.size_empty, beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f nzBlkId stCur2 = .next joinBlkId st2 := by
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          have hBlkNzEq : blkNz = { id := nzBlkId, params := #[], stmts := #[.binOp .div32 dstReg ra rbCheck], term := .jmp joinBlkId #[dstReg] } := rfl
          rw [hBlkNzEq]
          simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
            stCur2, IRState.setVReg_same, hBeqMaskF, u64_toUInt32_mask, hBeq32F, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32,
            hRaVal, evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true,
            bindBlockParams_singleton, st1, st2]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st2]
      · intro v hv
        have h1 : v ≠ jp := by dsimp [jp]; omega
        have h2 : v ≠ dstReg := by dsimp [dstReg]; omega
        have h3 : v ≠ rbCheck := by dsimp [rbCheck]; omega
        have h4 : v ≠ mReg := Nat.ne_of_lt hv
        simp [st2, st1, stCur2, stCur1, h1, h2, h3, h4]
  | false =>
    let mReg2 := lst.nextVReg + 4
    let raMasked := lst.nextVReg + 5
    let blkZero : Block :=
      { id := zeroBlkId, params := #[],
        stmts := #[.constImm mReg2 0xFFFFFFFF, .binOp .and64 raMasked ra mReg2],
        term := .jmp joinBlkId #[raMasked] }
    let blks' : Array Block :=
      (((lst.blocks.set! lst.curBlock blkCur').push blkNz).push blkZero).push blkJoin
    let lst' : LowerState :=
      { lst with blocks := blks', curBlock := joinBlkId, nextVReg := lst.nextVReg + 6 }
    have hLowerEq : lowerDivModScalar .mod32 (.reg ra) (.reg rb) lst = .ok (.reg jp, lst') := by
      let blkCur1 : Block := { lst.blocks[lst.curBlock]! with stmts := #[.constImm mReg 0xFFFFFFFF] }
      let blkCur2 : Block := { lst.blocks[lst.curBlock]! with stmts := #[.constImm mReg 0xFFFFFFFF, .binOp .and64 rbCheck rb mReg] }
      let aCur1 := lst.blocks.set! lst.curBlock blkCur1
      let aCur2 := lst.blocks.set! lst.curBlock blkCur2
      let aCur := lst.blocks.set! lst.curBlock blkCur'
      have hSzCur2 : aCur2.size = lst.blocks.size := Array.size_setIfInBounds
      have hSzCur : aCur.size = lst.blocks.size := Array.size_setIfInBounds
      let b0 : Block := { id := nzBlkId }
      let b1 : Block := { id := zeroBlkId }
      let b0s : Block := { b0 with stmts := #[.binOp .mod32 dstReg ra rbCheck] }
      let b1s1 : Block := { b1 with stmts := #[.constImm mReg2 0xFFFFFFFF] }
      let b1s2 : Block := { b1 with stmts := #[.constImm mReg2 0xFFFFFFFF, .binOp .and64 raMasked ra mReg2] }
      unfold lowerDivModScalar
      dsimp only
      simp only [BinOp.is32, ↓reduceIte]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg ra lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_valToReg_reg rb lst)]
      rw [lowerM_bind_ok _ _ _ _ _ (by
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ aCur1 (by simp only [aCur1, blkCur1, mReg, hEmpty]; rfl))]
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ aCur2
              (blocks1_update_cur lst.blocks lst.curBlock blkCur1 hCurLt
                (fun b => { b with stmts := b.stmts.push (.binOp .and64 rbCheck rb mReg) })))]; dsimp only
            rfl)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_newBlock _ _)]; dsimp only
      simp only [hSzCur2, Array.size_push]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push b0).push b1).push blkJoin) (by
            have h1 := blocks3_update_cur aCur2 b0 b1 blkJoin lst.curBlock (by rw [hSzCur2]; exact hCurLt)
              (fun b => { b with term := .brCmpImm .ne rbCheck 0 nzBlkId #[] zeroBlkId #[] })
            have h2 := blocks1_update_cur lst.blocks lst.curBlock blkCur2 hCurLt
              (fun b => { b with term := .brCmpImm .ne rbCheck 0 nzBlkId #[] zeroBlkId #[] })
            exact h1.trans (by rw [show aCur2.set! lst.curBlock _ = aCur from h2])))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push b0s).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0 b1 blkJoin n hSzCur.symm (fun b => { b with stmts := b.stmts.push (.binOp .mod32 dstReg ra rbCheck) })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push b1).push blkJoin)
            (blocks3_update_slot0 aCur b0s b1 blkJoin n hSzCur.symm (fun b => { b with term := .jmp joinBlkId #[dstReg] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [lowerM_bind_ok _ _ _ _ _ (by
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emitConst_eq _ _ (((aCur.push blkNz).push b1s1).push blkJoin)
                  (blocks3_update_slot1 aCur blkNz b1 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with stmts := b.stmts.push (.constImm mReg2 0xFFFFFFFF) })))]; dsimp only
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_freshVReg _)]; dsimp only
            rw [lowerM_bind_ok _ _ _ _ _ (lowerM_emit_eq _ _ (((aCur.push blkNz).push b1s2).push blkJoin)
                  (blocks3_update_slot1 aCur blkNz b1s1 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with stmts := b.stmts.push (.binOp .and64 raMasked ra mReg2) })))]; dsimp only
            rfl)]
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_setTerm_eq _ _ (((aCur.push blkNz).push blkZero).push blkJoin)
            (blocks3_update_slot1 aCur blkNz b1s2 blkJoin (n + 1) (congrArg (· + 1) hSzCur.symm) (fun b => { b with term := .jmp joinBlkId #[raMasked] })))]; dsimp only
      rw [lowerM_bind_ok _ _ _ _ _ (lowerM_switchBlock _ _)]; dsimp only
      rfl
    have hIdCur : blkCur'.id = lst.curBlock := by
      change lst.blocks[lst.curBlock]!.id = lst.curBlock
      simp [hCurLt, hWF.ids_eq lst.curBlock hCurLt]
    have ⟨_, hFindCur, hFindNz, hFindZero, hFindJoin⟩ :=
      blocks_3_ids lst.blocks lst.curBlock blkCur' blkNz blkZero blkJoin hCurLt hWF.ids_eq hIdCur rfl rfl rfl
    have hRaVal : stCur2.vregs ra = st.vregs ra := by
      simp [stCur2, stCur1, hRaNeChk, hRaNeM]
    by_cases hzb : (st.vregs rb).toUInt32 = 0
    · have hMask0 : (st.vregs rb &&& 0xFFFFFFFF) = 0 := by
        rw [u64_and_ffff_ffff_eq, hzb]; rfl
      have hRaNeM2 : ra ≠ mReg2 := Nat.ne_of_lt (Nat.lt_trans hRaLt (by omega))
      let stZ1 := stCur2.setVReg mReg2 0xFFFFFFFF
      let stZ2 := stZ1.setVReg raMasked (st.vregs ra &&& 0xFFFFFFFF)
      let stZ3 := stZ2.setVReg jp (st.vregs ra &&& 0xFFFFFFFF)
      have hZeroEval : evalIRStmts blkZero.stmts.toList stCur2 = some stZ2 := by
        change evalIRStmts [.constImm mReg2 0xFFFFFFFF, .binOp .and64 raMasked ra mReg2] stCur2 = some stZ2
        simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
          Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp,
          evalAlu64, stZ1, stZ2, IRState.setVReg_same, IRState.setVReg_ne _ mReg2 ra _ hRaNeM2,
          hRaVal]
        rfl
      refine ⟨jp, lst', stZ3, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod32", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next zeroBlkId stCur2 := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEval]
          simp only [blkCur', evalIRTerm, CmpOp.evalU64, hSx0, stCur2, IRState.setVReg_same, hMask0,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hF2, blkZero, Array.size_empty,
            beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f zeroBlkId stCur2 = .next joinBlkId stZ3 := by
          have hF2 : findBlock? f.blocks.toList zeroBlkId = some blkZero := hFindZero
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock; rw [hZeroEval]
          simp only [blkZero, evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true, ↓reduceIte,
            bindBlockParams_singleton, stZ2, stZ3, IRState.setVReg_same]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock stZ3
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [stZ3, hzb, u64_and_ffff_ffff_eq]
      · intro v hv
        have h1 : v ≠ jp := by dsimp [jp]; omega
        have h2 : v ≠ raMasked := by dsimp [raMasked]; omega
        have h3 : v ≠ mReg2 := by dsimp [mReg2]; omega
        have h4 : v ≠ rbCheck := by dsimp [rbCheck]; omega
        have h5 : v ≠ mReg := Nat.ne_of_lt hv
        simp [stZ3, stZ2, stZ1, stCur2, stCur1, h1, h2, h3, h4, h5]
    · have hBeq32F : ((st.vregs rb).toUInt32 == 0) = false := beq_false_of_ne hzb
      have hBeqMaskF : ((st.vregs rb &&& 0xFFFFFFFF) == 0) = false := by
        rw [u64_toUInt32_eq_zero_iff]; exact hBeq32F
      have hBneT : ((st.vregs rb &&& 0xFFFFFFFF) != 0) = true := by simp [bne, hBeqMaskF]
      let st1 := stCur2.setVReg dstReg ((st.vregs ra).toUInt32 % (st.vregs rb).toUInt32).toUInt64
      let st2 := st1.setVReg jp ((st.vregs ra).toUInt32 % (st.vregs rb).toUInt32).toUInt64
      refine ⟨jp, lst', st2, hLowerEq, ?_, ?_, ?_, rfl⟩
      · let f : Func := { name := "divMod32", params := #[], blocks := lst'.blocks, nextVReg := lst'.nextVReg }
        have hStep1 : evalIRStep f lst.curBlock st = .next nzBlkId stCur2 := by
          have hF1 : findBlock? f.blocks.toList lst.curBlock = some blkCur' := hFindCur
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          unfold evalIRStep; rw [hF1]; dsimp only
          unfold evalIRBlock; rw [hCurEval]
          simp only [blkCur', evalIRTerm, CmpOp.evalU64, hSx0, stCur2, IRState.setVReg_same, hBneT,
            ↓reduceIte, hF2, blkNz, Array.size_empty, beq_self_eq_true, bindBlockParams_empty]
        have hStep2 : evalIRStep f nzBlkId stCur2 = .next joinBlkId st2 := by
          have hF2 : findBlock? f.blocks.toList nzBlkId = some blkNz := hFindNz
          have hF3 : findBlock? f.blocks.toList joinBlkId = some blkJoin := hFindJoin
          unfold evalIRStep; rw [hF2]; dsimp only
          unfold evalIRBlock
          have hBlkNzEq : blkNz = { id := nzBlkId, params := #[], stmts := #[.binOp .mod32 dstReg ra rbCheck], term := .jmp joinBlkId #[dstReg] } := rfl
          rw [hBlkNzEq]
          simp only [evalIRStmts_cons, evalIRStmts_nil, evalIRStmt,
            stCur2, IRState.setVReg_same, hBeqMaskF, u64_toUInt32_mask, hBeq32F, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32,
            hRaVal, evalIRTerm, hF3, blkJoin, Array.size_singleton, beq_self_eq_true,
            bindBlockParams_singleton, st1, st2]
        change evalIRSteps f 2 lst.curBlock st = .next lst'.curBlock st2
        simp only [evalIRSteps, hStep1, hStep2, lst']
      · simp [st2]
      · intro v hv
        have h1 : v ≠ jp := by dsimp [jp]; omega
        have h2 : v ≠ dstReg := by dsimp [dstReg]; omega
        have h3 : v ≠ rbCheck := by dsimp [rbCheck]; omega
        have h4 : v ≠ mReg := Nat.ne_of_lt hv
        simp [st2, st1, stCur2, stCur1, h1, h2, h3, h4]

/-! ## 4. Whole-Program CFG Translation Validation & Refinement (`validateIrFunc`, `validateBlockCodegen`, `validateCfgRefinement`) -/

/-- True iff `s` is an intra-procedural straight-line `SbfIR` statement (no external call/syscall
    and no internal branch diamond). -/
def isStraightIRStmt : Stmt → Bool
  | .constImm _ _ | .constRodata _ _ | .mov _ _ | .binOp _ _ _ _ | .binImm _ _ _ _
  | .neg64 _ _ | .load _ _ _ _ | .store _ _ _ _ | .storeImm _ _ _ _
  | .loadStack _ _ _ | .storeStack _ _ _ | .storeStackImm _ _ _ | .stackAddr _ _ => true
  | .cmp .. | .syscall .. | .call .. => false

/-- True iff `s` is any intra-procedural `SbfIR` statement (including `.cmp`, excluding external
    `.syscall`/`.call`). -/
def isIntraIRStmt : Stmt → Bool
  | .syscall .. | .call .. => false
  | _ => true

/-- True iff a `VReg` is allocated to a register or rematerialized immediate (not a stack spill). -/
def isRegOrImmLoc (alloc : AllocResult) (v : VReg) : Bool :=
  match getLoc alloc v with
  | .stack _ => false
  | _ => true

/-- Decidable whole-function CFG & SSA structural validator for `IR.Func`.
    Checks:
    1. `checkBlocksCFG f.params f.blocks.toList` (unique block IDs, block 0 present, strict SSA
       unique-def, every edge target exists with exact block-param arity, verifier-legal shift
       and non-`Int32.minValue` sub immediates).
    2. Every statement in every block is a supported intra-procedural `SbfIR` statement. -/
def validateIrFunc (f : Func) : Bool :=
  checkBlocksCFG f.params f.blocks.toList &&
  f.blocks.toList.all fun blk => blk.stmts.toList.all isIntraIRStmt

/-- Live-set backward step matching `checkStmtsBackward` for a single statement `s`. -/
def liveBeforeStmt (s : Stmt) (liveAfter : List VReg) : List VReg :=
  (liveAfter.filter (fun u => some u != s.defReg?)) ++
  (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || some u == s.defReg?))

/-- Decidable per-block lowering & register-allocation validator for `validateCfgRefinement`.
    Verifies for block `blk` under `alloc` and liveness certificate `(inCert, outCert)`:
    1. `checkAllocCert f alloc inCert outCert` holds.
    2. `blk` appears in `alloc.orderedBlocks` and every statement is straight-line & imm-valid.
    3. Zero-spill register/imm allocation for all live/defined/used VRegs of `blk` (guaranteeing
       exact full-memory preservation `irst.mem = mst.mem` with zero spill-slot aliasing).
    4. All `bIn`, `bOut`, and `blk.params` VRegs pass `vregLocValid` (hence never `r0` or `r10`),
       and `.brCmp` left operand is disjoint from scratch `r5`.
    5. `checkStmtsBackward` produces `liveBefore ⊆ bIn ∪ blk.params`.
    6. Every outgoing edge targets an existing block `tb` with exact parameter arity and
       coalesced matching locations (`getLoc alloc p == getLoc alloc a`). -/
def validateBlockCodegen (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg)) (blk : Block) : Bool :=
  let blocks := alloc.orderedBlocks.toList
  let baseAligned := alignedBaseStack f.stackAllocBytes
  let totalStack := alloc.totalStackBytes
  let bIn := lookupLive inCert blk.id
  let bOut := lookupLive outCert blk.id
  let liveAtTerm := bOut ++ blk.term.directUses.filter (fun u => !bOut.contains u)
  let regValid (v : VReg) : Bool :=
    vregLocValid baseAligned totalStack alloc v && isRegOrImmLoc alloc v
  let termSafe : Bool :=
    match blk.term with
    | .brCmp _ l _ _ _ _ _ => getLoc alloc l != .reg Reg.r5
    | _ => true
  let entryOk : Bool :=
    match checkStmtsBackward baseAligned totalStack alloc blk.stmts.toList.reverse liveAtTerm with
    | some liveBefore => liveBefore.all (fun v => blk.params.contains v || bIn.contains v)
    | none => false
  checkAllocCert f alloc inCert outCert &&
  (findBlock? blocks blk.id == some blk) &&
  blk.stmts.toList.all (fun s =>
    isStraightIRStmt s && stmtImmWellFormed s &&
    (s.defReg?.map (isRegOrImmLoc alloc)).getD true &&
    s.usedRegs.toList.all (isRegOrImmLoc alloc)) &&
  bIn.all regValid &&
  bOut.all regValid &&
  blk.params.toList.all regValid &&
  blk.term.usedRegs.toList.all regValid &&
  termSafe &&
  entryOk &&
  blk.term.edges.all (fun (tgt, args) =>
    match findBlock? blocks tgt with
    | some tb =>
      args.size == tb.params.size &&
      (List.zip tb.params.toList args.toList).all (fun (p, a) => getLoc alloc p == getLoc alloc a)
    | none => false)

/-- Decidable whole-program CFG translation & lowering validator combining `validateIrFunc`,
    `checkAllocCert`, and `validateBlockCodegen` over every block of `f`. -/
def validateCfgRefinement (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg)) : Bool :=
  validateIrFunc f &&
  checkAllocCert f alloc inCert outCert &&
  (f.blocks.toList == alloc.orderedBlocks.toList) &&
  alloc.orderedBlocks.toList.all (validateBlockCodegen f alloc inCert outCert)

/-- **THEOREM (`validateIrFunc_sound`)**:
    Whenever `validateIrFunc f = true`, `f` has unique block IDs, block 0 present, strict SSA
    unique-def, exact block-parameter arity on every CFG edge, verifier-legal immediates, and
    intra-procedural statements across all blocks! -/
theorem validateIrFunc_sound (f : Func) (h : validateIrFunc f = true) :
    f.params.size ≤ 5 ∧
    listNoDup (f.blocks.toList.map (·.id)) = true ∧
    checkFuncSSA f.params f.blocks.toList = true ∧
    (findBlock? f.blocks.toList 0).isSome = true ∧
    ∀ blk ∈ f.blocks.toList,
      listNoDup blk.params.toList = true ∧
      (∀ s ∈ blk.stmts.toList, stmtImmWellFormed s = true ∧ isIntraIRStmt s = true) ∧
      (∀ tgt args, (tgt, args) ∈ blk.term.edges →
        ∃ tb, findBlock? f.blocks.toList tgt = some tb ∧ args.size = tb.params.size) := by
  unfold validateIrFunc checkBlocksCFG at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hP, hNoDup⟩, hSSA⟩, hB0⟩, hBlks⟩, hIntra⟩
  refine ⟨hP, hNoDup, hSSA, hB0, ?_⟩
  intro blk hmem
  have hb := hBlks blk hmem
  refine ⟨hb.1.1, fun s hs => ⟨hb.1.2 s hs, hIntra blk hmem s hs⟩, ?_⟩
  intro tgt args hedge
  have he := hb.2 (tgt, args) hedge
  cases htb : findBlock? f.blocks.toList tgt with
  | none => rw [htb] at he; cases he
  | some tb =>
    rw [htb] at he
    exact ⟨tb, rfl, eq_of_beq he⟩

/-- Refinement relation between an `SbfIR` state `irst` and a `MachState` `mst` over a live
    `VReg` set `live` under register allocation `alloc`: exact memory, stack pointer `r10`,
    `.rodata` base VA, and every live `VReg`'s value stored in its allocated `Loc`. -/
structure IRRefinesMach (alloc : AllocResult) (live : List VReg)
    (irst : IRState) (mst : MachState) : Prop where
  mem_eq    : irst.mem = mst.mem
  sp_eq     : irst.stackPtr = mst.regs Reg.r10
  rodata_eq : irst.rodataBase = mst.rodataBase
  live_eq   : ∀ v ∈ live, irst.vregs v = readLoc mst (getLoc alloc v)

theorem IRRefinesMach.mono {alloc : AllocResult} {l1 l2 : List VReg} {irst : IRState} {mst : MachState}
    (hRef : IRRefinesMach alloc l1 irst mst) (hSub : ∀ v ∈ l2, v ∈ l1) :
    IRRefinesMach alloc l2 irst mst :=
  ⟨hRef.mem_eq, hRef.sp_eq, hRef.rodata_eq, fun v hv => hRef.live_eq v (hSub v hv)⟩

/-- Soundness of `CodeGen.emitStmt` on `.constRodata` (completing `Proofs.lean`'s straight-line set). -/
theorem emitStmt_constRodata_sound (f : Func) (alloc : AllocResult) (dst : VReg) (roOff : UInt32)
    (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.constRodata dst roOff) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = st.rodataBase + roOff.toUInt64 ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    st'.regs Reg.r10 = st.regs Reg.r10 ∧
    st'.rodataBase = st.rodataBase ∧
    (∀ dr, getLoc alloc dst = .reg dr → st'.mem = st.mem) := by
  unfold emitStmt; dsimp only
  cases hloc : getLoc alloc dst with
  | imm v => exact absurd hloc (hDstNotImm v)
  | reg dr =>
    have hdrR10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hloc.trans (congrArg Loc.reg h))
    simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setReg_same, setReg_mem, setReg_rodata]
    refine ⟨trivial, ?_, setReg_ne st dr Reg.r10 _ hdrR10.symm, trivial, fun _ _ => trivial⟩
    intro r' _ hne
    exact setReg_ne st dr r' _ (fun h => hne (congrArg Loc.reg h))
  | stack off =>
    simp only [Array.toList_push, List.nil_append, List.cons_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setMem_regs, setMem_mem, setReg_same, setReg_mem, setReg_rodata,
      setMem_rodata]
    have hR10Ne : Reg.r10 ≠ Reg.r0 := by decide
    refine ⟨?_, ?_, setReg_ne st Reg.r0 Reg.r10 _ hR10Ne, trivial, fun dr hd => by cases hd⟩
    · rw [setReg_ne st Reg.r0 Reg.r10 _ hR10Ne, loadBytes_storeBytes_b8_same]
    · intro r' hr0 _; exact setReg_ne st Reg.r0 r' _ hr0

/-- Every instruction in `execStraight` unconditionally preserves `rodataBase`. -/
theorem execStraight_rodata (insns : List Insn) (st : MachState) :
    (execStraight insns st).rodataBase = st.rodataBase := by
  induction insns generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rw [execStraight_cons, ih]
    cases i <;> simp only [execInsn] <;> (try split) <;> rfl

/-- Any instruction sequence containing no `stx`/`stImm` preserves `st.mem` identically. -/
private def insnIsStore : Insn → Bool
  | .stx .. | .stImm .. => true
  | _ => false

theorem execStraight_mem_of_noStore (insns : List Insn) (st : MachState)
    (hNo : ∀ i ∈ insns, insnIsStore i = false) :
    (execStraight insns st).mem = st.mem := by
  induction insns generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rw [execStraight_cons, ih _ (fun j hj => hNo j (List.mem_cons_of_mem _ hj))]
    have hi := hNo i (List.mem_cons_self ..)
    cases i <;> simp only [insnIsStore, execInsn] at hi ⊢ <;> (try split) <;> (try rfl) <;> cases hi

/-- Lower an entire list of straight-line IR statements via `CodeGen.emitStmt`. -/
def emitStmtList (f : Func) (alloc : AllocResult) : List Stmt → Nat → Array Insn → Array Insn × Nat
  | [], cnt, acc => (acc, cnt)
  | s :: rest, cnt, acc =>
    let (acc1, cnt1) := emitStmt f alloc s cnt acc
    emitStmtList f alloc rest cnt1 acc1

private theorem emitConst64_noStore (dst : Reg) (val : UInt64) (acc : Array Insn)
    (hAcc : ∀ i ∈ acc.toList, insnIsStore i = false) :
    ∀ i ∈ (emitConst64 dst val acc).toList, insnIsStore i = false := by
  unfold emitConst64
  cases fitsInt32 val with
  | some _ =>
    intro i hi; rw [Array.toList_push, List.mem_append] at hi
    rcases hi with h | h
    · exact hAcc i h
    · simp at h; subst h; rfl
  | none =>
    cases fitsUInt32 val with
    | some _ =>
      intro i hi; rw [Array.toList_push, List.mem_append] at hi
      rcases hi with h | h
      · exact hAcc i h
      · simp at h; subst h; rfl
    | none =>
      intro i hi; rw [Array.toList_push, List.mem_append] at hi
      rcases hi with h | h
      · exact hAcc i h
      · simp at h; subst h; rfl

private theorem loadVReg_noStore (alloc : AllocResult) (v : VReg) (sc : Reg) (acc : Array Insn)
    (hAcc : ∀ i ∈ acc.toList, insnIsStore i = false) :
    ∀ i ∈ (loadVReg alloc v sc acc).2.toList, insnIsStore i = false := by
  unfold loadVReg
  cases getLoc alloc v with
  | reg _ => exact hAcc
  | stack _ =>
    intro i hi; rw [Array.toList_push, List.mem_append] at hi
    rcases hi with h | h
    · exact hAcc i h
    · simp at h; subst h; rfl
  | imm val => exact emitConst64_noStore sc val acc hAcc

/-- Non-memory-writing `SbfIR` statement predicate. -/
def stmtIsNonMem : Stmt → Bool
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. => false
  | _ => true

private theorem emitStmt_noStore_of_nonMem (f : Func) (alloc : AllocResult) (s : Stmt) (cnt : Nat)
    (hStraight : isStraightIRStmt s = true)
    (hNotMem : stmtIsNonMem s = true)
    (hDstNoStack : ∀ d, s.defReg? = some d → isRegOrImmLoc alloc d = true) :
    ∀ i ∈ (emitStmt f alloc s cnt #[]).1.toList, insnIsStore i = false := by
  have hNil : ∀ i ∈ (#[] : Array Insn).toList, insnIsStore i = false := fun _ h => by simp at h
  have hPush : ∀ (arr : Array Insn) (x : Insn),
      (∀ i ∈ arr.toList, insnIsStore i = false) → insnIsStore x = false →
      ∀ i ∈ (arr.push x).toList, insnIsStore i = false := by
    intro arr x ha hx i hi
    rw [Array.toList_push, List.mem_append] at hi
    rcases hi with h | h
    · exact ha i h
    · simp at h; subst h; exact hx
  cases s with
  | constImm d val =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr => exact emitConst64_noStore dr val #[] hNil
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | constRodata d off =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr => exact hPush #[] _ hNil rfl
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | mov d src =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr =>
      dsimp only
      have hl := loadVReg_noStore alloc src dr #[] hNil
      split
      · exact hl
      · exact hPush _ _ hl rfl
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ =>
      dsimp only; unfold storeVReg; rw [hloc]
      exact loadVReg_noStore alloc src Reg.r0 #[] hNil
  | neg64 d src =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr =>
      dsimp only
      have hl := loadVReg_noStore alloc src dr #[] hNil
      split
      · exact hPush _ _ hl rfl
      · exact hPush _ _ (hPush _ _ hl rfl) rfl
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | binImm op d l imm =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr =>
      dsimp only
      have hl := loadVReg_noStore alloc l dr #[] hNil
      have h2 : ∀ i ∈ (if dr == (loadVReg alloc l dr #[]).1 then (loadVReg alloc l dr #[]).2
          else (loadVReg alloc l dr #[]).2.push (.alu64Reg .mov dr (loadVReg alloc l dr #[]).1)).toList,
          insnIsStore i = false := by
        split
        · exact hl
        · exact hPush _ _ hl rfl
      have hAlu : ∀ (eo : BinOp) (ei : Int32) (a : Array Insn),
          (∀ i ∈ a.toList, insnIsStore i = false) →
          ∀ i ∈ (if op == .sub64 && imm.toInt == -2147483648 then
            (a.push (.alu64Imm .add dr 1073741824)).push (.alu64Imm .add dr 1073741824)
          else if eo.is32 then
            let acc1 := a.push (.alu32Imm eo.toAluOp dr ei)
            if eo.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov dr dr) else acc1
          else a.push (.alu64Imm eo.toAluOp dr ei)).toList, insnIsStore i = false := by
        intro eo ei a ha
        split
        · exact hPush _ _ (hPush _ _ ha rfl) rfl
        · split
          · split
            · exact hPush _ _ (hPush _ _ ha rfl) rfl
            · exact hPush _ _ ha rfl
          · exact hPush _ _ ha rfl
      exact hAlu _ _ _ h2
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | binOp op d l r =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr =>
      dsimp only
      have hAlu : ∀ (d1 s1 : Reg) (a : Array Insn),
          (∀ i ∈ a.toList, insnIsStore i = false) →
          ∀ i ∈ (if op.is32 then
            let acc1 := a.push (.alu32Reg op.toAluOp d1 s1)
            if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d1 d1) else acc1
          else a.push (.alu64Reg op.toAluOp d1 s1)).toList, insnIsStore i = false := by
        intro d1 s1 a ha
        split
        · split
          · exact hPush _ _ (hPush _ _ ha rfl) rfl
          · exact hPush _ _ ha rfl
        · exact hPush _ _ ha rfl
      have hBody : ∀ (lsc : Reg),
          ∀ i ∈ (
            let (lr, acc1) := loadVReg alloc l lsc #[]
            let (rr, acc2) := loadVReg alloc r Reg.r5 acc1
            let emitAlu := fun (d s : Reg) (a : Array Insn) =>
              if op.is32 then
                let a1 := a.push (.alu32Reg op.toAluOp d s)
                if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov d d) else a1
              else a.push (.alu64Reg op.toAluOp d s)
            if dr == lr then (emitAlu dr rr acc2, cnt)
            else if dr == rr then
              if op.isCommutative then (emitAlu dr lr acc2, cnt)
              else
                let acc3 := acc2.push (.alu64Reg .mov Reg.r0 lr)
                let acc4 := emitAlu Reg.r0 rr acc3
                (acc4.push (.alu64Reg .mov dr Reg.r0), cnt)
            else
              let acc3 := acc2.push (.alu64Reg .mov dr lr)
              (emitAlu dr rr acc3, cnt)).1.toList, insnIsStore i = false := by
        intro lsc
        dsimp only
        have hl := loadVReg_noStore alloc l lsc #[] hNil
        have hr := loadVReg_noStore alloc r Reg.r5 (loadVReg alloc l lsc #[]).2 hl
        split
        · exact hAlu _ _ _ hr
        · split
          · split
            · exact hAlu _ _ _ hr
            · exact hPush _ _ (hAlu _ _ _ (hPush _ _ hr rfl)) rfl
          · exact hAlu _ _ _ (hPush _ _ hr rfl)
      exact hBody (if getLoc alloc r != .reg dr then dr else Reg.r0)
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | load sz d b off =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr => exact hPush _ _ (loadVReg_noStore alloc b dr #[] hNil) rfl
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | loadStack sz d off =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr => exact hPush #[] _ hNil rfl
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | stackAddr d off =>
    have hns := hDstNoStack d rfl
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | reg dr => exact hPush _ _ (hPush #[] _ hNil rfl) rfl
    | stack _ => simp [isRegOrImmLoc, hloc] at hns
    | imm _ => exact hNil
  | store _ _ _ _ => simp [stmtIsNonMem] at hNotMem
  | storeImm _ _ _ _ => simp [stmtIsNonMem] at hNotMem
  | storeStack _ _ _ => simp [stmtIsNonMem] at hNotMem
  | storeStackImm _ _ _ => simp [stmtIsNonMem] at hNotMem
  | cmp _ _ _ _ => simp [isStraightIRStmt] at hStraight
  | syscall _ _ _ => simp [isStraightIRStmt] at hStraight
  | call _ _ _ => simp [isStraightIRStmt] at hStraight

private theorem array_push_append (a b : Array α) (x : α) :
    (a ++ b).push x = a ++ b.push x :=
  Array.toList_inj.mp (by simp)

/-- Helper: `emitStmt` for any straight-line statement purely appends instructions to `acc`. -/
private theorem emitStmt_append_straight (f : Func) (alloc : AllocResult) (s : Stmt)
    (hs : isStraightIRStmt s = true) (cnt : Nat) (acc : Array Insn) :
    (emitStmt f alloc s cnt acc).1 = acc ++ (emitStmt f alloc s cnt #[]).1 ∧
    (emitStmt f alloc s cnt acc).2 = cnt := by
  have hPushSingle : ∀ (a : Array Insn) (x : Insn), a.push x = a ++ #[x] := fun a x =>
    Array.toList_inj.mp (by simp)
  have hConstApp : ∀ (dst : Reg) (val : UInt64) (a : Array Insn),
      emitConst64 dst val a = a ++ emitConst64 dst val #[] := by
    intro dst val a
    unfold emitConst64
    cases fitsInt32 val with
    | some _ => exact hPushSingle a _
    | none =>
      cases fitsUInt32 val with
      | some _ => exact hPushSingle a _
      | none => exact hPushSingle a _
  have hLoadApp : ∀ (v : VReg) (sc : Reg) (a : Array Insn),
      (loadVReg alloc v sc a).1 = (loadVReg alloc v sc #[]).1 ∧
      (loadVReg alloc v sc a).2 = a ++ (loadVReg alloc v sc #[]).2 := by
    intro v sc a
    unfold loadVReg
    cases getLoc alloc v with
    | reg _ => exact ⟨rfl, Array.append_empty.symm⟩
    | stack _ => exact ⟨rfl, hPushSingle a _⟩
    | imm _ => exact ⟨rfl, hConstApp ..⟩
  have hStoreApp : ∀ (v : VReg) (sr : Reg) (a : Array Insn),
      storeVReg alloc v sr a = a ++ storeVReg alloc v sr #[] := by
    intro v sr a
    unfold storeVReg
    cases getLoc alloc v with
    | reg r =>
      dsimp only
      by_cases h : (r == sr) = true
      · simp only [h, ↓reduceIte]; exact Array.append_empty.symm
      · simp only [h]; exact hPushSingle a _
    | stack _ => exact hPushSingle a _
    | imm _ => exact Array.append_empty.symm
  cases s with
  | constImm d val =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg dr => exact ⟨hConstApp dr val acc, rfl⟩
    | stack _ =>
      cases fitsInt32 val with
      | some _ => exact ⟨hPushSingle acc _, rfl⟩
      | none => refine ⟨?_, rfl⟩; dsimp only; rw [hConstApp Reg.r0 val acc, array_push_append]
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | constRodata d _ =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg _ => exact ⟨hPushSingle acc _, rfl⟩
    | stack _ => refine ⟨?_, rfl⟩; dsimp only; rw [hPushSingle acc _, array_push_append]; rfl
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | mov d src =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg dr =>
      have ⟨h1, h2⟩ := hLoadApp src dr acc
      refine ⟨?_, rfl⟩
      dsimp only
      rw [h1, h2]
      split
      · rfl
      · exact array_push_append ..
    | stack _ | imm _ =>
      have ⟨h1, h2⟩ := hLoadApp src Reg.r0 acc
      refine ⟨?_, rfl⟩
      dsimp only
      rw [h1, h2, hStoreApp d _ (acc ++ _), hStoreApp d _ (loadVReg alloc src Reg.r0 #[]).2, Array.append_assoc]
  | neg64 d src =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg dr =>
      have ⟨h1, h2⟩ := hLoadApp src dr acc
      refine ⟨?_, rfl⟩; dsimp only; rw [h1, h2]
      split
      · rw [array_push_append]
      · rw [array_push_append, array_push_append]
    | stack _ =>
      have ⟨h1, h2⟩ := hLoadApp src Reg.r0 acc
      refine ⟨?_, rfl⟩; dsimp only; rw [h1, h2]
      split
      · rw [array_push_append, array_push_append]
      · rw [array_push_append, array_push_append, array_push_append]
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | binImm op d l imm =>
    unfold emitStmt; dsimp only
    have hAluImm : ∀ (eo : BinOp) (ei : Int32) (dr : Reg) (a b : Array Insn),
        (if op == .sub64 && imm.toInt == -2147483648 then
          ((a ++ b).push (.alu64Imm .add dr 1073741824)).push (.alu64Imm .add dr 1073741824)
        else if eo.is32 then
          let acc1 := (a ++ b).push (.alu32Imm eo.toAluOp dr ei)
          if eo.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov dr dr) else acc1
        else (a ++ b).push (.alu64Imm eo.toAluOp dr ei)) =
        a ++ (if op == .sub64 && imm.toInt == -2147483648 then
          (b.push (.alu64Imm .add dr 1073741824)).push (.alu64Imm .add dr 1073741824)
        else if eo.is32 then
          let acc1 := b.push (.alu32Imm eo.toAluOp dr ei)
          if eo.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov dr dr) else acc1
        else b.push (.alu64Imm eo.toAluOp dr ei)) := by
      intro eo ei dr a b
      cases (op == .sub64 && imm.toInt == -2147483648) with
      | true => simp only [↓reduceIte, array_push_append]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases eo.is32 with
        | false => exact array_push_append a b _
        | true =>
          cases eo.toAluOp.signExtendsInAlu32 with
          | false => exact array_push_append a b _
          | true => simp only [↓reduceIte, array_push_append]
    cases getLoc alloc d with
    | reg dr =>
      have ⟨h1, h2⟩ := hLoadApp l dr acc
      refine ⟨?_, rfl⟩; dsimp only; rw [h1, h2]
      have hMov : (if dr == (loadVReg alloc l dr #[]).1 then acc ++ (loadVReg alloc l dr #[]).2
          else (acc ++ (loadVReg alloc l dr #[]).2).push (.alu64Reg .mov dr (loadVReg alloc l dr #[]).1)) =
          acc ++ (if dr == (loadVReg alloc l dr #[]).1 then (loadVReg alloc l dr #[]).2
          else (loadVReg alloc l dr #[]).2.push (.alu64Reg .mov dr (loadVReg alloc l dr #[]).1)) := by
        split
        · rfl
        · exact array_push_append ..
      rw [hMov, hAluImm]
    | stack soff =>
      have ⟨h1, h2⟩ := hLoadApp l Reg.r0 acc
      refine ⟨?_, rfl⟩; dsimp only; rw [h1, h2]
      have hMov : (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then acc ++ (loadVReg alloc l Reg.r0 #[]).2
          else (acc ++ (loadVReg alloc l Reg.r0 #[]).2).push (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)) =
          acc ++ (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then (loadVReg alloc l Reg.r0 #[]).2
          else (loadVReg alloc l Reg.r0 #[]).2.push (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)) := by
        split
        · rfl
        · exact array_push_append ..
      rw [hMov, hAluImm, array_push_append]
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | binOp op d l r =>
    unfold emitStmt; dsimp only
    have hAluReg : ∀ (d1 s1 : Reg) (a b : Array Insn),
        (if op.is32 then
          let acc1 := (a ++ b).push (.alu32Reg op.toAluOp d1 s1)
          if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d1 d1) else acc1
        else (a ++ b).push (.alu64Reg op.toAluOp d1 s1)) =
        a ++ (if op.is32 then
          let acc1 := b.push (.alu32Reg op.toAluOp d1 s1)
          if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d1 d1) else acc1
        else b.push (.alu64Reg op.toAluOp d1 s1)) := by
      intro d1 s1 a b
      cases op.is32 with
      | false => exact array_push_append a b _
      | true =>
        cases op.toAluOp.signExtendsInAlu32 with
        | false => exact array_push_append a b _
        | true => simp only [↓reduceIte, array_push_append]
    cases hld : getLoc alloc d with
    | reg dr =>
      dsimp only
      have hBody : ∀ (lsc : Reg),
          let run := fun (a : Array Insn) =>
            let (lr, acc1) := loadVReg alloc l lsc a
            let (rr, acc2) := loadVReg alloc r Reg.r5 acc1
            let emitAlu := fun (d s : Reg) (x : Array Insn) =>
              if op.is32 then
                let x1 := x.push (.alu32Reg op.toAluOp d s)
                if op.toAluOp.signExtendsInAlu32 then x1.push (.alu32Reg .mov d d) else x1
              else x.push (.alu64Reg op.toAluOp d s)
            if dr == lr then (emitAlu dr rr acc2, cnt)
            else if dr == rr then
              if op.isCommutative then (emitAlu dr lr acc2, cnt)
              else
                let acc3 := acc2.push (.alu64Reg .mov Reg.r0 lr)
                let acc4 := emitAlu Reg.r0 rr acc3
                (acc4.push (.alu64Reg .mov dr Reg.r0), cnt)
            else
              let acc3 := acc2.push (.alu64Reg .mov dr lr)
              (emitAlu dr rr acc3, cnt)
          (run acc).1 = acc ++ (run #[]).1 ∧ (run acc).2 = cnt := by
        intro lsc
        dsimp only
        have ⟨hl1, hl2⟩ := hLoadApp l lsc acc
        have ⟨hr1, hr2⟩ := hLoadApp r Reg.r5 (loadVReg alloc l lsc acc).2
        have ⟨hr1', hr2'⟩ := hLoadApp r Reg.r5 (loadVReg alloc l lsc #[]).2
        have hr1Eq : (loadVReg alloc r Reg.r5 (loadVReg alloc l lsc acc).2).1 =
            (loadVReg alloc r Reg.r5 (loadVReg alloc l lsc #[]).2).1 := hr1.trans hr1'.symm
        have hr2Eq : (loadVReg alloc r Reg.r5 (loadVReg alloc l lsc acc).2).2 =
            acc ++ (loadVReg alloc r Reg.r5 (loadVReg alloc l lsc #[]).2).2 := by
          rw [hr2, hr2', hl2, Array.append_assoc]
        rw [hl1, hr1Eq, hr2Eq]
        split
        · refine ⟨?_, rfl⟩; dsimp only; rw [hAluReg]
        · split
          · split
            · refine ⟨?_, rfl⟩; dsimp only; rw [hAluReg]
            · refine ⟨?_, rfl⟩; dsimp only; rw [array_push_append, hAluReg, array_push_append]
          · refine ⟨?_, rfl⟩; dsimp only; rw [array_push_append, hAluReg]
      exact hBody (if getLoc alloc r != .reg dr then dr else Reg.r0)
    | stack _ =>
      dsimp only
      have ⟨hl1, hl2⟩ := hLoadApp l Reg.r0 acc
      have ⟨hr1, hr2⟩ := hLoadApp r Reg.r5 (loadVReg alloc l Reg.r0 acc).2
      have ⟨hr1', hr2'⟩ := hLoadApp r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2
      have hr1Eq : (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 acc).2).1 =
          (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).1 := hr1.trans hr1'.symm
      have hr2Eq : (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 acc).2).2 =
          acc ++ (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2 := by
        rw [hr2, hr2', hl2, Array.append_assoc]
      refine ⟨?_, rfl⟩
      rw [hl1, hr1Eq, hr2Eq]
      have hMov : (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then
          acc ++ (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2
          else (acc ++ (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2).push
            (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)) =
          acc ++ (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then
            (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2
          else (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2.push
            (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)) := by
        split
        · rfl
        · exact array_push_append ..
      rw [hMov, hAluReg, array_push_append]
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | load _ d b _ =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg dr =>
      have ⟨h1, h2⟩ := hLoadApp b dr acc
      refine ⟨?_, rfl⟩; dsimp only; rw [h1, h2, array_push_append]
    | stack _ =>
      have ⟨h1, h2⟩ := hLoadApp b Reg.r0 acc
      refine ⟨?_, rfl⟩; dsimp only; rw [h1, h2, array_push_append, array_push_append]
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | store _ b _ v =>
    unfold emitStmt; dsimp only
    have ⟨hb1, hb2⟩ := hLoadApp b Reg.r0 acc
    have ⟨hv1, hv2⟩ := hLoadApp v Reg.r5 (loadVReg alloc b Reg.r0 acc).2
    have ⟨hv1', hv2'⟩ := hLoadApp v Reg.r5 (loadVReg alloc b Reg.r0 #[]).2
    refine ⟨?_, rfl⟩
    rw [hb1, hv1.trans hv1'.symm, hv2, hv2', hb2, Array.append_assoc, array_push_append]
  | storeImm _ b _ _ =>
    unfold emitStmt; dsimp only
    have ⟨h1, h2⟩ := hLoadApp b Reg.r0 acc
    refine ⟨?_, rfl⟩; rw [h1, h2, array_push_append]
  | loadStack _ d _ =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg _ => exact ⟨hPushSingle acc _, rfl⟩
    | stack _ => refine ⟨?_, rfl⟩; dsimp only; rw [hPushSingle acc _, array_push_append]; rfl
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | storeStack _ _ v =>
    unfold emitStmt; dsimp only
    have ⟨h1, h2⟩ := hLoadApp v Reg.r0 acc
    refine ⟨?_, rfl⟩; rw [h1, h2, array_push_append]
  | storeStackImm _ _ _ => exact ⟨hPushSingle acc _, rfl⟩
  | stackAddr d _ =>
    unfold emitStmt; dsimp only
    cases getLoc alloc d with
    | reg _ => refine ⟨?_, rfl⟩; dsimp only; rw [hPushSingle acc _, array_push_append]; rfl
    | stack _ => refine ⟨?_, rfl⟩; dsimp only; rw [hPushSingle acc _, array_push_append, array_push_append]; rfl
    | imm _ => exact ⟨Array.append_empty.symm, rfl⟩
  | cmp _ _ _ _ => simp [isStraightIRStmt] at hs
  | syscall _ _ _ => simp [isStraightIRStmt] at hs
  | call _ _ _ => simp [isStraightIRStmt] at hs

theorem emitStmtList_cons_straight (f : Func) (alloc : AllocResult) (s : Stmt) (rest : List Stmt)
    (hs : isStraightIRStmt s = true) (hRest : ∀ t ∈ rest, isStraightIRStmt t = true) (cnt : Nat) :
    (emitStmtList f alloc (s :: rest) cnt #[]).1 =
      (emitStmt f alloc s cnt #[]).1 ++ (emitStmtList f alloc rest cnt #[]).1 := by
  have hApp : ∀ (stmts : List Stmt) (c : Nat) (acc : Array Insn),
      (∀ t ∈ stmts, isStraightIRStmt t = true) →
      (emitStmtList f alloc stmts c acc).1 = acc ++ (emitStmtList f alloc stmts c #[]).1 := by
    intro stmts
    induction stmts with
    | nil => intro c acc _; simp [emitStmtList]
    | cons x xs ih =>
      intro c acc hall
      have hx := hall x (List.mem_cons_self ..)
      have hxs := fun t ht => hall t (List.mem_cons_of_mem _ ht)
      have ⟨ha1, hc1⟩ := emitStmt_append_straight f alloc x hx c acc
      have ⟨_, hc2⟩ := emitStmt_append_straight f alloc x hx c #[]
      simp only [emitStmtList]
      rw [ha1, hc1, hc2, ih c (acc ++ (emitStmt f alloc x c #[]).1) hxs,
          ih c ((emitStmt f alloc x c #[]).1) hxs]
      simp [Array.append_assoc]
  simp only [emitStmtList]
  have ⟨_, hc⟩ := emitStmt_append_straight f alloc s hs cnt #[]
  rw [hc, hApp rest cnt _ hRest]

/-- Outcome of executing one compiled basic block at the `MachState` level. -/
inductive MachStepResult where
  | next (bid : BlockId) (mst : MachState)
  | halted (retVal : UInt64) (mst : MachState)
  | stuck

/-- Evaluates a compiled block's terminator on `mst` using the exact `CodeGen` instruction
    lowering (`loadVReg`, `evalJmpCond`, `.ret` → `r0`), matching `codegen_ret_and_branch_sound`. -/
def execMachTerm (alloc : AllocResult) (t : Term) (mst : MachState) : MachStepResult :=
  match t with
  | .jmp tgt _ => .next tgt mst
  | .br cond tBlk _ eBlk _ =>
    let (cr, o1) := loadVReg alloc cond Reg.r0 #[]
    let mst1 := execStraight o1.toList mst
    if evalJmpCond .ne (mst1.regs cr) 0 then .next tBlk mst1 else .next eBlk mst1
  | .brCmp op l r tBlk _ eBlk _ =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    let mst2 := execStraight o2.toList mst
    if evalJmpCond op.toJmpCond (mst2.regs lr) (mst2.regs rr) then .next tBlk mst2 else .next eBlk mst2
  | .brCmpImm op l imm tBlk _ eBlk _ =>
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let mst1 := execStraight o1.toList mst
    if evalJmpCond op.toJmpCond (mst1.regs lr) (signExt32 imm) then .next tBlk mst1 else .next eBlk mst1
  | .ret v =>
    let (vr, o1) := loadVReg alloc v Reg.r0 #[]
    let o2 := if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)
    let mst' := execStraight o2.toList mst
    .halted (mst'.regs Reg.r0) mst'
  | .unreach => .stuck

/-- Execute one basic block of compiled sBPF instructions (`emitStmtList` + `execMachTerm`). -/
def execMachBlock (f : Func) (alloc : AllocResult) (blk : Block) (mst : MachState) : MachStepResult :=
  let (bodyInsns, _) := emitStmtList f alloc blk.stmts.toList 0 #[]
  let mstAfterBody := execStraight bodyInsns.toList mst
  execMachTerm alloc blk.term mstAfterBody

/-- Multi-step CFG execution at the lowered `MachState` level. -/
def execMachSteps (f : Func) (alloc : AllocResult) : Nat → BlockId → MachState → MachStepResult
  | 0, bid, mst => .next bid mst
  | n + 1, bid, mst =>
    match findBlock? alloc.orderedBlocks.toList bid with
    | none => .stuck
    | some blk =>
      match execMachBlock f alloc blk mst with
      | .next bid' mst' => execMachSteps f alloc n bid' mst'
      | .halted v mst' => .halted v mst'
      | .stuck => .stuck

/-- **THEOREM (`evalIRStmt_refines_emitStmt`)**:
    For EVERY straight-line `SbfIR` statement `s` (`.constImm`, `.constRodata`, `.mov`, `.neg64`,
    `.binOp`, `.binImm`, `.load`, `.store`, `.storeImm`, `.loadStack`, `.storeStack`,
    `.storeStackImm`, `.stackAddr`) satisfying `checkStmtsBackward` + zero-spill register validity,
    executing `evalIRStmt s irst = some irst'` refines `execStraight (emitStmt f alloc s cnt #[]).1.toList mst`
    preserving `IRRefinesMach` across `liveAfter`! -/
theorem evalIRStmt_refines_emitStmt (f : Func) (alloc : AllocResult)
    (base total : Nat) (s : Stmt) (liveAfter : List VReg)
    (hsStraight : isStraightIRStmt s = true)
    (hImmWf : stmtImmWellFormed s = true)
    (hDstV : stmtDstValid base total alloc s = true)
    (hUsesV : ∀ u ∈ s.usedRegs.toList, vregLocValid base total alloc u = true)
    (hRegS : stmtRegSafety alloc s liveAfter = true)
    (hInterf : ∀ d, s.defReg? = some d → ∀ u ∈ liveAfter, u ≠ d →
      locsConflict (getLoc alloc d) (getLoc alloc u) = false)
    (hDstNoStack : ∀ d, s.defReg? = some d → isRegOrImmLoc alloc d = true)
    (hLiveAfterValid : ∀ u ∈ liveAfter, vregLocValid base total alloc u = true ∧ isRegOrImmLoc alloc u = true)
    (irst irst' : IRState) (mst : MachState) (cnt : Nat)
    (hStep : evalIRStmt s irst = some irst')
    (hRef : IRRefinesMach alloc (liveBeforeStmt s liveAfter) irst mst) :
    let (insns, _) := emitStmt f alloc s cnt #[]
    let mst' := execStraight insns.toList mst
    IRRefinesMach alloc liveAfter irst' mst' := by
  have hUseVal : ∀ u ∈ s.usedRegs.toList, irst.vregs u = readLoc mst (getLoc alloc u) := by
    intro u hu
    apply hRef.live_eq u
    unfold liveBeforeStmt
    by_cases hDef : some u = s.defReg?
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by simp [hDef]⟩)
    · by_cases hIn : liveAfter.contains u
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hIn, by simp [bne, beq_false_of_ne hDef]⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          exact Or.inl hIn⟩)
  have hLivePre : ∀ u ∈ liveAfter, some u ≠ s.defReg? → irst.vregs u = readLoc mst (getLoc alloc u) := by
    intro u hu hne
    apply hRef.live_eq u
    unfold liveBeforeStmt
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, by simp [bne, beq_false_of_ne hne]⟩)
  -- Helper: finish any pure def-statement case (no memory write, destination `d`, no `r5` clobber)
  have finishDefNoR5 : ∀ (d : VReg) (val : UInt64),
      s.defReg? = some d →
      irst' = irst.setVReg d val →
      stmtIsNonMem s = true →
      let mst' := execStraight (emitStmt f alloc s cnt #[]).1.toList mst
      readLoc mst' (getLoc alloc d) = val →
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc d → mst'.regs r' = mst.regs r') →
      IRRefinesMach alloc liveAfter irst' mst' := by
    intro d val hDef hIrstEq hNotMem mst' hReadD hRegPres
    have hdstProps := stmtDstValid_sound base total alloc s d hDstV hDef
    have hR10 : mst'.regs Reg.r10 = mst.regs Reg.r10 :=
      hRegPres Reg.r10 (by decide) (fun h => hdstProps.2.2.1 h.symm)
    have hMem : mst'.mem = mst.mem :=
      execStraight_mem_of_noStore _ mst (emitStmt_noStore_of_nonMem f alloc s cnt hsStraight hNotMem hDstNoStack)
    refine ⟨by rw [hIrstEq, IRState.setVReg_mem, hMem, hRef.mem_eq],
            by rw [hIrstEq, IRState.setVReg_stackPtr, hR10, hRef.sp_eq],
            by rw [hIrstEq, IRState.setVReg_rodata, execStraight_rodata, hRef.rodata_eq], ?_⟩
    intro u hu
    by_cases hud : u = d
    · subst hud; rw [hIrstEq, IRState.setVReg_same, hReadD]
    · rw [hIrstEq, IRState.setVReg_ne _ d u _ hud, hLivePre u hu (by simp [hDef, hud])]
      have ⟨huV, huNS⟩ := hLiveAfterValid u hu
      have huProps := vregLocValid_sound base total alloc u huV
      have hnc := locsConflict_false_sound (getLoc alloc d) (getLoc alloc u) (hInterf d hDef u hu hud)
      cases hlocU : getLoc alloc u with
      | imm _ => rfl
      | stack _ => simp [isRegOrImmLoc, hlocU] at huNS
      | reg ru =>
        have hruR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
        have hruD : Loc.reg ru ≠ getLoc alloc d := fun h => hnc.1 ru ru h.symm hlocU rfl
        simp only [readLoc, hRegPres ru hruR0 hruD]
  -- Helper: finish any store-statement case (writes memory, no defReg)
  have finishStore : ∀ (newMem : UInt64 → UInt8),
      s.defReg? = none →
      irst' = irst.setMem newMem →
      let mst' := execStraight (emitStmt f alloc s cnt #[]).1.toList mst
      mst'.mem = newMem →
      (∀ r', r' ≠ Reg.r0 →
        (∀ u ∈ liveAfter, getLoc alloc u = .reg r' → mst'.regs r' = mst.regs r')) →
      mst'.regs Reg.r10 = mst.regs Reg.r10 →
      IRRefinesMach alloc liveAfter irst' mst' := by
    intro newMem hDef hIrstEq mst' hMem hRegPres hR10
    refine ⟨by rw [hIrstEq, IRState.setMem_mem, hMem],
            by rw [hIrstEq, IRState.setMem_stackPtr, hR10, hRef.sp_eq],
            by rw [hIrstEq, IRState.setMem_rodata, execStraight_rodata, hRef.rodata_eq], ?_⟩
    intro u hu
    rw [hIrstEq, IRState.setMem_vregs, hLivePre u hu (by simp [hDef])]
    have ⟨huV, huNS⟩ := hLiveAfterValid u hu
    have huProps := vregLocValid_sound base total alloc u huV
    cases hlocU : getLoc alloc u with
    | imm _ => rfl
    | stack _ => simp [isRegOrImmLoc, hlocU] at huNS
    | reg ru =>
      have hruR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
      simp only [readLoc, hRegPres ru hruR0 u hu hlocU]
  cases s with
  | constImm d val =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.constImm d val) d hDstV rfl
    by_cases hImm : ∃ v, getLoc alloc d = .imm v
    · rcases hImm with ⟨v, hloc⟩
      have hv : v = val := hdstProps.2.2.2.2 d val v rfl hloc
      subst hv
      refine finishDefNoR5 d v rfl hStep.symm rfl ?_ ?_
      · simp [hloc, readLoc]
      · intro r' _ _; simp [emitStmt, hloc]
    · have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := fun v hv => hImm ⟨v, hv⟩
      have hE := emitStmt_constImm_sound f alloc d val cnt mst hNotImm hdstProps.2.2.1
      exact finishDefNoR5 d val rfl hStep.symm rfl hE.1 hE.2.1
  | constRodata d off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.constRodata d off) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_constRodata_sound f alloc d off cnt mst hNotImm hdstProps.2.2.1
    exact finishDefNoR5 d (irst.rodataBase + off.toUInt64) rfl hStep.symm rfl
      (by rw [hRef.rodata_eq]; exact hE.1) hE.2.1
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.mov d src) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_mov_sound f alloc d src cnt mst hNotImm hdstProps.2.2.1
    have hSrc := hUseVal src (by simp [Stmt.usedRegs])
    exact finishDefNoR5 d (irst.vregs src) rfl hStep.symm rfl (by rw [hSrc]; exact hE.1) hE.2.1
  | neg64 d src =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.neg64 d src) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_neg64_sound f alloc d src cnt mst hNotImm hdstProps.2.2.1
    have hSrc := hUseVal src (by simp [Stmt.usedRegs])
    exact finishDefNoR5 d (0 - irst.vregs src) rfl hStep.symm rfl (by rw [hSrc]; exact hE.1) hE.2.1
  | binImm op d l imm =>
    unfold evalIRStmt at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hStep
    have hdstProps := stmtDstValid_sound base total alloc (.binImm op d l imm) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_binImm_sound f alloc op d l imm cnt mst hNotImm hdstProps.2.2.1
    have hL := hUseVal l (by simp [Stmt.usedRegs])
    exact finishDefNoR5 d (evalBinImm op (irst.vregs l) imm) rfl hStep.symm rfl
      (by rw [hL]; exact hE.1) hE.2.1
  | binOp op d l r =>
    unfold evalIRStmt at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hStep
    have hdstProps := stmtDstValid_sound base total alloc (.binOp op d l r) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hrV := vregLocValid_sound base total alloc r (hUsesV r (by simp [Stmt.usedRegs]))
    have hR5 : match getLoc alloc r with
        | .reg _ => True
        | _ => getLoc alloc l ≠ .reg Reg.r5 ∧ getLoc alloc d ≠ .reg Reg.r5 := by
      unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
      cases hrl : getLoc alloc r with
      | reg _ => trivial
      | stack _ | imm _ =>
        simp only [hrl, ↓reduceIte, Bool.and_eq_true, Stmt.isCallLike, Bool.false_eq_true, and_true] at hRegS
        exact ⟨bne_iff_ne.mp hRegS.1.1, bne_iff_ne.mp hRegS.1.2⟩
    have hE := emitStmt_binOp_sound f alloc op d l r cnt mst hNotImm hdstProps.2.1 hdstProps.2.2.1
      hrV.2.1 hR5
    have hL := hUseVal l (by simp [Stmt.usedRegs])
    have hR := hUseVal r (by simp [Stmt.usedRegs])
    have h10Ne5 : Reg.r10 ≠ Reg.r5 := by decide
    have hR10 : (execStraight (emitStmt f alloc (.binOp op d l r) cnt #[]).1.toList mst).regs Reg.r10 =
        mst.regs Reg.r10 := by
      have h10 : Reg.r10 ≠ Reg.r0 := by decide
      have h10D : Loc.reg Reg.r10 ≠ getLoc alloc d := fun h => hdstProps.2.2.1 h.symm
      have h10R5 : match getLoc alloc r with | .reg _ => True | _ => Reg.r10 ≠ Reg.r5 := by
        cases getLoc alloc r with
        | reg _ => trivial
        | stack _ => exact h10Ne5
        | imm _ => exact h10Ne5
      exact hE.2.1 Reg.r10 h10 h10R5 h10D
    have hMem : (execStraight (emitStmt f alloc (.binOp op d l r) cnt #[]).1.toList mst).mem = mst.mem :=
      execStraight_mem_of_noStore _ mst (emitStmt_noStore_of_nonMem f alloc _ cnt hsStraight rfl hDstNoStack)
    change IRRefinesMach alloc liveAfter irst' (execStraight (emitStmt f alloc (.binOp op d l r) cnt #[]).1.toList mst)
    refine ⟨by rw [← hStep, IRState.setVReg_mem, hMem, hRef.mem_eq],
            by rw [← hStep, IRState.setVReg_stackPtr, hR10, hRef.sp_eq],
            by rw [← hStep, IRState.setVReg_rodata, execStraight_rodata, hRef.rodata_eq], ?_⟩
    intro u hu
    by_cases hud : u = d
    · subst hud; rw [← hStep, IRState.setVReg_same, hL, hR]; exact hE.1.symm
    · rw [← hStep, IRState.setVReg_ne _ d u _ hud, hLivePre u hu (by simp [Stmt.defReg?, hud])]
      have ⟨huV, huNS⟩ := hLiveAfterValid u hu
      have huProps := vregLocValid_sound base total alloc u huV
      have hnc := locsConflict_false_sound (getLoc alloc d) (getLoc alloc u) (hInterf d rfl u hu hud)
      cases hlocU : getLoc alloc u with
      | imm _ => simp [readLoc]
      | stack _ => simp [isRegOrImmLoc, hlocU] at huNS
      | reg ru =>
        have hruR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
        have hruD : Loc.reg ru ≠ getLoc alloc d := fun h => hnc.1 ru ru h.symm hlocU rfl
        have hruR5 : match getLoc alloc r with | .reg _ => True | _ => ru ≠ Reg.r5 := by
          unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
          cases hrl : getLoc alloc r with
          | reg _ => trivial
          | stack _ | imm _ =>
            simp only [hrl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              beq_iff_eq, Stmt.isCallLike, Bool.false_eq_true, and_true,
              Stmt.defReg?, Option.some.injEq] at hRegS
            rcases hRegS.2 u hu with hEq | hNe5
            · exact absurd hEq hud
            · intro h5; exact bne_iff_ne.mp hNe5 (hlocU.trans (congrArg Loc.reg h5))
        change mst.regs ru = (execStraight (emitStmt f alloc (.binOp op d l r) cnt #[]).1.toList mst).regs ru
        exact (hE.2.1 ru hruR0 hruR5 hruD).symm
  | load sz d b off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.load sz d b off) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_load_sound f alloc sz d b off cnt mst hNotImm hdstProps.2.2.1
    have hB := hUseVal b (by simp [Stmt.usedRegs])
    exact finishDefNoR5 d (loadBytes irst.mem (irst.vregs b + signExt16 off) sz) rfl hStep.symm rfl
      (by rw [hRef.mem_eq, hB]; exact hE.1) hE.2.1
  | loadStack sz d off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.loadStack sz d off) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_loadStack_sound f alloc sz d off cnt mst hNotImm hdstProps.2.2.1
    exact finishDefNoR5 d (loadBytes irst.mem (irst.stackPtr + signExt16 off) sz) rfl hStep.symm rfl
      (by rw [hRef.mem_eq, hRef.sp_eq]; exact hE.1) hE.2.1
  | stackAddr d off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstProps := stmtDstValid_sound base total alloc (.stackAddr d off) d hDstV rfl
    have hNotImm : ∀ v, getLoc alloc d ≠ .imm v := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_stackAddr_sound f alloc d off cnt mst hNotImm hdstProps.2.2.1
    exact finishDefNoR5 d (irst.stackPtr + signExt16 off) rfl hStep.symm rfl
      (by rw [hRef.sp_eq]; exact hE.1) hE.2.1
  | store sz b off v =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hvV := vregLocValid_sound base total alloc v (hUsesV v (by simp [Stmt.usedRegs]))
    have hR5 : match getLoc alloc v with | .reg _ => True | _ => getLoc alloc b ≠ .reg Reg.r5 := by
      unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
      cases hvl : getLoc alloc v with
      | reg _ => trivial
      | stack _ | imm _ =>
        simp only [hvl, ↓reduceIte, Bool.and_eq_true, Stmt.isCallLike, Bool.false_eq_true, and_true] at hRegS
        exact bne_iff_ne.mp hRegS.1
    have hE := emitStmt_store_sound f alloc sz b off v cnt mst hvV.2.1 hR5
    have hB := hUseVal b (by simp [Stmt.usedRegs])
    have hV := hUseVal v (by simp [Stmt.usedRegs])
    have h10Ne5 : Reg.r10 ≠ Reg.r5 := by decide
    have h10R5 : match getLoc alloc v with | .reg _ => True | _ => Reg.r10 ≠ Reg.r5 := by
      cases getLoc alloc v with
      | reg _ => trivial
      | stack _ => exact h10Ne5
      | imm _ => exact h10Ne5
    refine finishStore _ rfl hStep.symm (by rw [hRef.mem_eq, hB, hV]; exact hE.1) ?_
      (hE.2 Reg.r10 (by decide) h10R5)
    intro r' hr0 u hu hlocU
    apply hE.2 r' hr0
    unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
    cases hvl : getLoc alloc v with
    | reg _ => trivial
    | stack _ | imm _ =>
      simp only [hvl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, Stmt.isCallLike, Bool.false_eq_true, and_true,
        Stmt.defReg?, reduceCtorEq, false_or] at hRegS
      intro h5; exact bne_iff_ne.mp (hRegS.2 u hu) (hlocU.trans (congrArg Loc.reg h5))
  | storeImm sz b off imm =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hE := emitStmt_storeImm_sound f alloc sz b off imm cnt mst
    have hB := hUseVal b (by simp [Stmt.usedRegs])
    exact finishStore _ rfl hStep.symm (by rw [hRef.mem_eq, hB]; exact hE.1)
      (fun r' hr0 _ _ _ => hE.2 r' hr0) (hE.2 Reg.r10 (by decide))
  | storeStack sz off v =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hE := emitStmt_storeStack_sound f alloc sz off v cnt mst
    have hV := hUseVal v (by simp [Stmt.usedRegs])
    exact finishStore _ rfl hStep.symm (by rw [hRef.mem_eq, hRef.sp_eq, hV]; exact hE.1)
      (fun r' hr0 _ _ _ => hE.2 r' hr0) (hE.2 Reg.r10 (by decide))
  | storeStackImm sz off imm =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hE := emitStmt_storeStackImm_sound f alloc sz off imm cnt mst
    exact finishStore _ rfl hStep.symm (by rw [hRef.mem_eq, hRef.sp_eq]; exact hE.1)
      (fun r' _ _ _ _ => hE.2 r') (hE.2 Reg.r10)
  | cmp _ _ _ _ => simp [isStraightIRStmt] at hsStraight
  | syscall _ _ _ => simp [isStraightIRStmt] at hsStraight
  | call _ _ _ => simp [isStraightIRStmt] at hsStraight

private theorem checkStmtsBackward_cons_some (base total : Nat) (alloc : AllocResult)
    (s : Stmt) (rest : List Stmt) (liveAfter liveRes : List VReg)
    (h : checkStmtsBackward base total alloc (s :: rest) liveAfter = some liveRes) :
    stmtDstValid base total alloc s = true ∧
    (∀ u ∈ s.usedRegs.toList, vregLocValid base total alloc u = true) ∧
    stmtRegSafety alloc s liveAfter = true ∧
    (∀ d, s.defReg? = some d → ∀ u ∈ liveAfter, u ≠ d →
      locsConflict (getLoc alloc d) (getLoc alloc u) = false) ∧
    checkStmtsBackward base total alloc rest (liveBeforeStmt s liveAfter) = some liveRes := by
  unfold checkStmtsBackward at h
  dsimp only at h
  cases hdef : s.defReg? with
  | none =>
    simp only [hdef] at h
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, List.all_eq_true, and_true] at hCond
      refine ⟨hCond.1.1, hCond.1.2, hCond.2, (fun _ hd => by cases hd), ?_⟩
      simpa [liveBeforeStmt, hdef] using h
    · cases h
  | some d =>
    simp only [hdef] at h
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, List.all_eq_true] at hCond
      refine ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, ?_, ?_⟩
      · intro d' hd' u hu hne
        injection hd' with hd'; subst hd'
        have hMem := hCond.2 u hu
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hMem
        exact hMem.resolve_left hne
      · simpa [liveBeforeStmt, hdef] using h
    · cases h

/-- Inductive lift of `evalIRStmt_refines_emitStmt` across an entire block statement list! -/
theorem evalIRStmts_refines_emitStmtList (f : Func) (alloc : AllocResult) (base total : Nat)
    (stmts : List Stmt) (liveEnd liveStart : List VReg)
    (hBW : checkStmtsBackward base total alloc stmts.reverse liveEnd = some liveStart)
    (hStraight : ∀ s ∈ stmts, isStraightIRStmt s = true ∧ stmtImmWellFormed s = true ∧
      (∀ d, s.defReg? = some d → isRegOrImmLoc alloc d = true) ∧
      (∀ u ∈ s.usedRegs.toList, isRegOrImmLoc alloc u = true))
    (hLiveEndV : ∀ u ∈ liveEnd, vregLocValid base total alloc u = true ∧ isRegOrImmLoc alloc u = true)
    (irst irst' : IRState) (mst : MachState)
    (hEval : evalIRStmts stmts irst = some irst')
    (hRef : IRRefinesMach alloc liveStart irst mst) :
    let (insns, _) := emitStmtList f alloc stmts 0 #[]
    IRRefinesMach alloc liveEnd irst' (execStraight insns.toList mst) := by
  induction stmts generalizing liveStart irst mst with
  | nil =>
    simp [checkStmtsBackward] at hBW; subst hBW
    simp [evalIRStmts] at hEval; subst hEval
    simpa [emitStmtList] using hRef
  | cons s rest ih =>
    have hRev : (s :: rest).reverse = rest.reverse ++ [s] := List.reverse_cons
    rw [hRev] at hBW
    have hSplit : ∀ (xs : List Stmt) (x : Stmt) (la lb : List VReg),
        checkStmtsBackward base total alloc (xs ++ [x]) la = some lb →
        ∃ lm, checkStmtsBackward base total alloc xs la = some lm ∧
              checkStmtsBackward base total alloc [x] lm = some lb := by
      intro xs
      induction xs with
      | nil => intro x la lb h; exact ⟨la, rfl, h⟩
      | cons y ys ihy =>
        intro x la lb h
        simp only [List.cons_append] at h
        obtain ⟨hd, hu, hr, hi, hrest⟩ := checkStmtsBackward_cons_some base total alloc y (ys ++ [x]) la lb h
        obtain ⟨lm, hlm, hx⟩ := ihy x (liveBeforeStmt y la) lb hrest
        refine ⟨lm, ?_, hx⟩
        unfold checkStmtsBackward
        dsimp only
        cases hdy : y.defReg? with
        | none =>
          have hCond : (stmtDstValid base total alloc y &&
              y.usedRegs.toList.all (vregLocValid base total alloc) &&
              stmtRegSafety alloc y la && true) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true, and_true]
            exact ⟨⟨hd, hu⟩, hr⟩
          simp only [hCond, ↓reduceIte]
          simpa [liveBeforeStmt, hdy] using hlm
        | some d =>
          have hCond : (stmtDstValid base total alloc y &&
              y.usedRegs.toList.all (vregLocValid base total alloc) &&
              stmtRegSafety alloc y la &&
              la.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true]
            refine ⟨⟨⟨hd, hu⟩, hr⟩, ?_⟩
            intro u hum
            by_cases hud : u = d
            · simp [hud]
            · simp [hi d hdy u hum hud]
          simp only [hCond, ↓reduceIte]
          simpa [liveBeforeStmt, hdy] using hlm
    rcases hSplit rest.reverse s liveEnd liveStart hBW with ⟨liveMid, hBWRest, hBWS⟩
    obtain ⟨hDstV, hUsesV, hRegS, hInterf, hNil⟩ := checkStmtsBackward_cons_some base total alloc s [] liveMid liveStart hBWS
    simp only [checkStmtsBackward, Option.some.injEq] at hNil
    subst hNil
    have hSProps := hStraight s (List.mem_cons_self ..)
    have hRestProps : ∀ t ∈ rest, isStraightIRStmt t = true ∧ stmtImmWellFormed t = true ∧
        (∀ d, t.defReg? = some d → isRegOrImmLoc alloc d = true) ∧
        (∀ u ∈ t.usedRegs.toList, isRegOrImmLoc alloc u = true) :=
      fun t ht => hStraight t (List.mem_cons_of_mem _ ht)
    have hMidV : ∀ (xs : List Stmt) (la lm : List VReg),
        checkStmtsBackward base total alloc xs la = some lm →
        (∀ t ∈ xs, ∀ u ∈ t.usedRegs.toList, isRegOrImmLoc alloc u = true) →
        (∀ u ∈ la, vregLocValid base total alloc u = true ∧ isRegOrImmLoc alloc u = true) →
        ∀ u ∈ lm, vregLocValid base total alloc u = true ∧ isRegOrImmLoc alloc u = true := by
      intro xs
      induction xs with
      | nil => intro la lm h _ hV; simp [checkStmtsBackward] at h; subst h; exact hV
      | cons y ys ihy =>
        intro la lm h hNoS hV
        obtain ⟨_, huy, _, _, hrest⟩ := checkStmtsBackward_cons_some base total alloc y ys la lm h
        apply ihy _ lm hrest (fun t ht => hNoS t (List.mem_cons_of_mem _ ht))
        intro u hu
        unfold liveBeforeStmt at hu
        rw [List.mem_append] at hu
        rcases hu with h1 | h2
        · exact hV u (List.mem_filter.mp h1).1
        · have huUse := (List.mem_filter.mp h2).1
          exact ⟨huy u huUse, hNoS y (List.mem_cons_self ..) u huUse⟩
    have hLiveMidV := hMidV rest.reverse liveEnd liveMid hBWRest
      (fun t ht => (hRestProps t (List.mem_reverse.mp ht)).2.2.2) hLiveEndV
    simp only [evalIRStmts_cons] at hEval
    cases hStepS : evalIRStmt s irst with
    | none => rw [hStepS] at hEval; cases hEval
    | some irstMid =>
      rw [hStepS] at hEval
      have hRefMid := evalIRStmt_refines_emitStmt f alloc base total s liveMid
        hSProps.1 hSProps.2.1 hDstV hUsesV hRegS hInterf hSProps.2.2.1 hLiveMidV
        irst irstMid mst 0 hStepS hRef
      have hCons := emitStmtList_cons_straight f alloc s rest hSProps.1
        (fun t ht => (hRestProps t ht).1) 0
      dsimp only
      rw [hCons, Array.toList_append, execStraight_append]
      exact ih liveMid hBWRest hRestProps irstMid (execStraight (emitStmt f alloc s 0 #[]).1.toList mst)
        hEval hRefMid

/-- **THEOREM (`validateBlockCodegen_sound`)**:
    For ANY basic block `blk` passing `validateBlockCodegen f alloc inCert outCert blk = true`,
    a single IR step `evalIRStep f blk.id irst` refines `execMachBlock f alloc blk mst`!
    - On `.next tgt irst'`: `execMachBlock` reaches `.next tgt mst'` with
      `IRRefinesMach alloc (lookupLive inCert tgt ++ tb.params.toList) irst' mst'`.
    - On `.halted retVal irst'`: `execMachBlock` halts with `.halted retVal mst'` where
      `mst'.regs Reg.r0 = retVal` and `mst'.mem = irst'.mem`! -/
theorem validateBlockCodegen_sound (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg)) (blk : Block)
    (hEqBlks : f.blocks.toList = alloc.orderedBlocks.toList)
    (hVal : validateBlockCodegen f alloc inCert outCert blk = true)
    (irst : IRState) (mst : MachState)
    (hRef : IRRefinesMach alloc (lookupLive inCert blk.id ++ blk.params.toList) irst mst) :
    match evalIRStep f blk.id irst with
    | .next tgt irst' =>
      ∃ tb mst', findBlock? alloc.orderedBlocks.toList tgt = some tb ∧
        execMachBlock f alloc blk mst = .next tgt mst' ∧
        IRRefinesMach alloc (lookupLive inCert tgt ++ tb.params.toList) irst' mst'
    | .halted retVal irst' =>
      ∃ mst', execMachBlock f alloc blk mst = .halted retVal mst' ∧
        mst'.regs Reg.r0 = retVal ∧ mst'.mem = irst'.mem
    | .stuck => True := by
  unfold validateBlockCodegen at hVal
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hVal
  rcases hVal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hCert, hFindBlk⟩, hStmtsAll⟩, hInReg⟩, hOutReg⟩, hParamsReg⟩, hTermUsesReg⟩, hTermSafe⟩, hEntryOk⟩, hEdgesAll⟩
  -- Extract block-level properties from `checkAllocCert`
  have hBlkMem : blk ∈ alloc.orderedBlocks.toList := by
    unfold findBlock? at hFindBlk
    exact List.mem_of_find?_eq_some hFindBlk
  have hCertCopy := hCert
  unfold checkAllocCert at hCertCopy; dsimp only at hCertCopy
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCertCopy
  have hCfg := hCertCopy.1.1.1.2
  have hBlkCert := hCertCopy.2 blk hBlkMem
  rcases hBlkCert with ⟨⟨⟨⟨_, hEdgesCert⟩, _⟩, hTermR5Cert⟩, _⟩
  let base := alignedBaseStack f.stackAllocBytes
  let total := alloc.totalStackBytes
  let bIn := lookupLive inCert blk.id
  let bOut := lookupLive outCert blk.id
  let liveAtTerm := bOut ++ blk.term.directUses.filter (fun u => !bOut.contains u)
  cases hBW : checkStmtsBackward base total alloc blk.stmts.toList.reverse liveAtTerm with
  | none => rw [hBW] at hEntryOk; cases hEntryOk
  | some liveStart =>
    rw [hBW] at hEntryOk
    simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, Array.contains_iff_mem] at hEntryOk
    have hRefStart : IRRefinesMach alloc liveStart irst mst :=
      hRef.mono fun v hv => by
        rcases hEntryOk v hv with hp | hin
        · exact List.mem_append_right _ (Array.mem_def.mp hp)
        · exact List.mem_append_left _ hin
    have hStraightAll : ∀ s ∈ blk.stmts.toList,
        isStraightIRStmt s = true ∧ stmtImmWellFormed s = true ∧
        (∀ d, s.defReg? = some d → isRegOrImmLoc alloc d = true) ∧
        (∀ u ∈ s.usedRegs.toList, isRegOrImmLoc alloc u = true) := by
      intro s hs
      have h1 := hStmtsAll s hs
      refine ⟨h1.1.1.1, h1.1.1.2, ?_, h1.2⟩
      intro d hd; simpa [hd] using h1.1.2
    have hDirectSubUsed : ∀ u ∈ blk.term.directUses, u ∈ blk.term.usedRegs.toList := by
      intro u hu
      cases hT : blk.term with
      | jmp _ _ => simp [hT, Term.directUses] at hu
      | br c _ _ _ _ => simp [hT, Term.directUses] at hu; simp [Term.usedRegs, hu]
      | brCmp _ l r _ _ _ _ =>
        simp [hT, Term.directUses] at hu
        rcases hu with rfl | rfl <;> simp [Term.usedRegs]
      | brCmpImm _ l _ _ _ _ _ => simp [hT, Term.directUses] at hu; simp [Term.usedRegs, hu]
      | ret v => simp [hT, Term.directUses] at hu; simp [Term.usedRegs, hu]
      | unreach => simp [hT, Term.directUses] at hu
    have hLiveEndV : ∀ u ∈ liveAtTerm,
        vregLocValid base total alloc u = true ∧ isRegOrImmLoc alloc u = true := by
      intro u hu
      rw [List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hOutReg u h1
      · exact hTermUsesReg u (hDirectSubUsed u (List.mem_filter.mp h2).1)
    -- Unfold `evalIRStep`
    unfold evalIRStep
    rw [hEqBlks, hFindBlk]
    dsimp only
    unfold evalIRBlock
    cases hEvalBody : evalIRStmts blk.stmts.toList irst with
    | none => dsimp only
    | some irst1 =>
      dsimp only
      let bodyInsns := (emitStmtList f alloc blk.stmts.toList 0 #[]).1
      let mst1 := execStraight bodyInsns.toList mst
      have hRef1 : IRRefinesMach alloc liveAtTerm irst1 mst1 :=
        evalIRStmts_refines_emitStmtList f alloc base total blk.stmts.toList liveAtTerm liveStart
          hBW hStraightAll hLiveEndV irst irst1 mst hEvalBody hRefStart
      have hRefOut : IRRefinesMach alloc bOut irst1 mst1 :=
        hRef1.mono (fun v hv => List.mem_append_left _ hv)
      have hDirectVal : ∀ u ∈ blk.term.directUses, irst1.vregs u = readLoc mst1 (getLoc alloc u) := by
        intro u hu
        apply hRef1.live_eq u
        by_cases hb : bOut.contains u
        · exact List.mem_append_left _ (List.contains_iff_mem.mp hb)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by rw [Bool.eq_false_iff.mpr hb]; rfl⟩)
      -- Helper to prove edge preservation when `mst2` preserves `mem`, `r10`, `rodata`, and every `bOut` loc
      have finishJump : ∀ (tgt : BlockId) (args : Array VReg) (mst2 : MachState),
          (tgt, args) ∈ blk.term.edges →
          mst2.mem = mst1.mem →
          mst2.regs Reg.r10 = mst1.regs Reg.r10 →
          mst2.rodataBase = mst1.rodataBase →
          (∀ v ∈ bOut, readLoc mst2 (getLoc alloc v) = readLoc mst1 (getLoc alloc v)) →
          ∀ (tb : Block), findBlock? alloc.orderedBlocks.toList tgt = some tb →
            args.size = tb.params.size →
            IRRefinesMach alloc (lookupLive inCert tgt ++ tb.params.toList)
              (bindBlockParams tb.params args irst1) mst2 := by
        intro tgt args mst2 hEdge hMem2 hSp2 hRo2 hPresOut tb hFindTb hArity
        have hEdgeCert := hEdgesCert (tgt, args) hEdge
        rw [hFindTb] at hEdgeCert
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, Array.contains_iff_mem] at hEdgeCert
        have hEdgeCoalesce := hEdgesAll (tgt, args) hEdge
        rw [hFindTb] at hEdgeCoalesce
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hEdgeCoalesce
        -- Extract `listNoDup tb.params.toList = true` from `hCfg`
        have hTbMem : tb ∈ alloc.orderedBlocks.toList := List.mem_of_find?_eq_some hFindTb
        unfold checkBlocksCFG at hCfg
        simp only [Bool.and_eq_true, List.all_eq_true] at hCfg
        have hTbNoDup : listNoDup tb.params.toList = true := (hCfg.2 tb hTbMem).1.1
        refine ⟨by rw [bindBlockParams, bindParallelVals_mem, hMem2, hRefOut.mem_eq],
                by rw [bindBlockParams, bindParallelVals_stackPtr, hSp2, hRefOut.sp_eq],
                by rw [bindBlockParams, bindParallelVals_rodata, hRo2, hRefOut.rodata_eq], ?_⟩
        intro v hv
        by_cases hvP : v ∈ tb.params.toList
        · rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, rfl⟩
          have hiA : i < args.toList.length := by simp at hi ⊢; omega
          have hLenEq : tb.params.toList.length = (args.toList.map irst1.vregs).length := by
            simp [hArity]
          have hBound := bindParallelVals_vregs_mem_nodup irst1 tb.params.toList
            (args.toList.map irst1.vregs) hLenEq hTbNoDup i hi
          unfold bindBlockParams
          rw [hBound]
          simp only [List.getElem_map]
          have hArgMem : args.toList[i] ∈ args.toList := List.getElem_mem hiA
          have hArgOut : args.toList[i] ∈ bOut := (hEdgeCert.1.2 args.toList[i] hArgMem).1
          have hZipMem : (tb.params.toList[i], args.toList[i]) ∈ List.zip tb.params.toList args.toList := by
            rw [List.mem_iff_getElem]
            refine ⟨i, by simp only [List.length_zip, Array.length_toList]; simp only [Array.length_toList] at hi hiA; omega, by simp⟩
          have hLocEq : getLoc alloc tb.params.toList[i] = getLoc alloc args.toList[i] :=
            hEdgeCoalesce.2 (tb.params.toList[i], args.toList[i]) hZipMem
          rw [hLocEq, hPresOut _ hArgOut, hRefOut.live_eq _ hArgOut]
        · have hvIn : v ∈ lookupLive inCert tgt := by
            rw [List.mem_append] at hv
            exact hv.resolve_right hvP
          have hvOut : v ∈ bOut := (hEdgeCert.1.1 v hvIn).resolve_left (fun hp => hvP (Array.mem_def.mp hp))
          have hNotParam : ∀ p u, (p, u) ∈ tb.params.toList.zip (args.toList.map irst1.vregs) → p ≠ v := by
            intro p u hm hEq; subst hEq
            exact hvP (List.of_mem_zip hm).1
          unfold bindBlockParams
          rw [bindParallelVals_vregs_not_mem _ _ _ hNotParam, hPresOut v hvOut, hRefOut.live_eq v hvOut]
      -- Case-split on the block terminator `blk.term`
      cases hTerm : blk.term with
      | unreach =>
        simp [evalIRTerm]
      | ret v =>
        simp only [evalIRTerm]
        have hV := hDirectVal v (by simp [hTerm, Term.directUses])
        have hL := loadVReg_sound alloc v Reg.r0 mst1
        rcases hload : loadVReg alloc v Reg.r0 #[] with ⟨vr, o1⟩
        rw [hload] at hL; dsimp only at hL
        unfold execMachBlock execMachTerm
        dsimp only
        rw [hTerm]; dsimp only
        rw [hload]; dsimp only
        by_cases h0 : vr = Reg.r0
        · subst h0
          simp only [beq_self_eq_true, ↓reduceIte]
          have hRetVal : (execStraight o1.toList mst1).regs Reg.r0 = irst1.vregs v := hL.1.trans hV.symm
          refine ⟨execStraight o1.toList mst1, ?_, hRetVal, ?_⟩
          · exact congrArg (fun x => MachStepResult.halted x _) hRetVal
          · rw [hL.2.2.1, ← hRef1.mem_eq]
        · have hne : (vr == Reg.r0) = false := beq_false_of_ne h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
            execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]
          have hRetVal : (execStraight o1.toList mst1).regs vr = irst1.vregs v := hL.1.trans hV.symm
          let mstFin := (execStraight o1.toList mst1).setReg Reg.r0 ((execStraight o1.toList mst1).regs vr)
          refine ⟨mstFin,
            congrArg (fun x => MachStepResult.halted x mstFin) hRetVal,
            by simp [mstFin, hRetVal],
            by rw [show mstFin.mem = (execStraight o1.toList mst1).mem from setReg_mem .., hL.2.2.1, ← hRef1.mem_eq]⟩
      | jmp tgt args =>
        simp only [evalIRTerm]
        have hEdge : (tgt, args) ∈ blk.term.edges := by simp [hTerm, Term.edges]
        have hEc := hEdgesAll (tgt, args) hEdge
        cases hTb : findBlock? alloc.orderedBlocks.toList tgt with
        | none => rw [hTb] at hEc; cases hEc
        | some tb =>
          rw [hTb] at hEc
          have hAr : args.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
          dsimp only
          simp only [hAr, beq_self_eq_true, ↓reduceIte]
          refine ⟨tb, mst1, hTb, ?_, finishJump tgt args mst1 hEdge rfl rfl rfl (fun _ _ => rfl) tb hTb hAr⟩
          unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]
      | br cond tBlk tArgs eBlk eArgs =>
        simp only [evalIRTerm]
        have hC := hDirectVal cond (by simp [hTerm, Term.directUses])
        have hL := loadVReg_sound alloc cond Reg.r0 mst1
        rcases hload : loadVReg alloc cond Reg.r0 #[] with ⟨cr, o1⟩
        rw [hload] at hL; dsimp only at hL
        let mst2 := execStraight o1.toList mst1
        have hPresOut : ∀ v ∈ bOut, readLoc mst2 (getLoc alloc v) = readLoc mst1 (getLoc alloc v) := by
          intro v hv
          have ⟨hvV, hvNS⟩ := hOutReg v hv
          have hvP := vregLocValid_sound base total alloc v hvV
          cases hlv : getLoc alloc v with
          | imm _ => rfl
          | stack _ => simp [isRegOrImmLoc, hlv] at hvNS
          | reg rv =>
            have hrv0 : rv ≠ Reg.r0 := fun h => hvP.2.1 (hlv.trans (congrArg Loc.reg h))
            exact hL.2.1 rv hrv0
        have hCondEq : evalJmpCond .ne (mst2.regs cr) 0 = (irst1.vregs cond != 0) := by
          change ((execStraight o1.toList mst1).regs cr != 0) = (irst1.vregs cond != 0)
          rw [hL.1, ← hC]
        by_cases hTake : (irst1.vregs cond != 0) = true
        · simp only [hTake, ↓reduceIte]
          have hEdge : (tBlk, tArgs) ∈ blk.term.edges := by simp [hTerm, Term.edges]
          have hEc := hEdgesAll (tBlk, tArgs) hEdge
          cases hTb : findBlock? alloc.orderedBlocks.toList tBlk with
          | none => rw [hTb] at hEc; cases hEc
          | some tb =>
            rw [hTb] at hEc
            have hAr : tArgs.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
            dsimp only
            simp only [hAr, beq_self_eq_true, ↓reduceIte]
            refine ⟨tb, mst2, hTb, ?_,
              finishJump tBlk tArgs mst2 hEdge hL.2.2.1 (hL.2.1 Reg.r10 (by decide))
                (execStraight_rodata _ _) hPresOut tb hTb hAr⟩
            unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]; dsimp only; rw [hload]
            change (if evalJmpCond .ne (mst2.regs cr) 0 = true then MachStepResult.next tBlk mst2 else MachStepResult.next eBlk mst2) = _
            simp only [hCondEq, hTake, ↓reduceIte]
        · have hF : (irst1.vregs cond != 0) = false := Bool.eq_false_iff.mpr hTake
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          have hEdge : (eBlk, eArgs) ∈ blk.term.edges := by simp [hTerm, Term.edges]
          have hEc := hEdgesAll (eBlk, eArgs) hEdge
          cases hTb : findBlock? alloc.orderedBlocks.toList eBlk with
          | none => rw [hTb] at hEc; cases hEc
          | some tb =>
            rw [hTb] at hEc
            have hAr : eArgs.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
            dsimp only
            simp only [hAr, beq_self_eq_true, ↓reduceIte]
            refine ⟨tb, mst2, hTb, ?_,
              finishJump eBlk eArgs mst2 hEdge hL.2.2.1 (hL.2.1 Reg.r10 (by decide))
                (execStraight_rodata _ _) hPresOut tb hTb hAr⟩
            unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]; dsimp only; rw [hload]
            change (if evalJmpCond .ne (mst2.regs cr) 0 = true then MachStepResult.next tBlk mst2 else MachStepResult.next eBlk mst2) = _
            simp only [hCondEq, hF, Bool.false_eq_true, ↓reduceIte]
      | brCmpImm op l imm tBlk tArgs eBlk eArgs =>
        simp only [evalIRTerm]
        have hLv := hDirectVal l (by simp [hTerm, Term.directUses])
        have hL := loadVReg_sound alloc l Reg.r0 mst1
        rcases hload : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
        rw [hload] at hL; dsimp only at hL
        let mst2 := execStraight o1.toList mst1
        have hPresOut : ∀ v ∈ bOut, readLoc mst2 (getLoc alloc v) = readLoc mst1 (getLoc alloc v) := by
          intro v hv
          have ⟨hvV, hvNS⟩ := hOutReg v hv
          have hvP := vregLocValid_sound base total alloc v hvV
          cases hlv : getLoc alloc v with
          | imm _ => rfl
          | stack _ => simp [isRegOrImmLoc, hlv] at hvNS
          | reg rv =>
            have hrv0 : rv ≠ Reg.r0 := fun h => hvP.2.1 (hlv.trans (congrArg Loc.reg h))
            exact hL.2.1 rv hrv0
        have hCondEq : evalJmpCond op.toJmpCond (mst2.regs lr) (signExt32 imm) =
            op.evalU64 (irst1.vregs l) (signExt32 imm) := by
          change evalJmpCond op.toJmpCond ((execStraight o1.toList mst1).regs lr) (signExt32 imm) = _
          rw [hL.1, ← hLv, CmpOp.toJmpCond_sound]
        by_cases hTake : op.evalU64 (irst1.vregs l) (signExt32 imm) = true
        · simp only [hTake, ↓reduceIte]
          have hEdge : (tBlk, tArgs) ∈ blk.term.edges := by simp [hTerm, Term.edges]
          have hEc := hEdgesAll (tBlk, tArgs) hEdge
          cases hTb : findBlock? alloc.orderedBlocks.toList tBlk with
          | none => rw [hTb] at hEc; cases hEc
          | some tb =>
            rw [hTb] at hEc
            have hAr : tArgs.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
            dsimp only
            simp only [hAr, beq_self_eq_true, ↓reduceIte]
            refine ⟨tb, mst2, hTb, ?_,
              finishJump tBlk tArgs mst2 hEdge hL.2.2.1 (hL.2.1 Reg.r10 (by decide))
                (execStraight_rodata _ _) hPresOut tb hTb hAr⟩
            unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]; dsimp only; rw [hload]
            change (if evalJmpCond op.toJmpCond (mst2.regs lr) (signExt32 imm) = true then MachStepResult.next tBlk mst2 else MachStepResult.next eBlk mst2) = _
            simp only [hCondEq, hTake, ↓reduceIte]
        · have hF : op.evalU64 (irst1.vregs l) (signExt32 imm) = false := Bool.eq_false_iff.mpr hTake
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          have hEdge : (eBlk, eArgs) ∈ blk.term.edges := by simp [hTerm, Term.edges]
          have hEc := hEdgesAll (eBlk, eArgs) hEdge
          cases hTb : findBlock? alloc.orderedBlocks.toList eBlk with
          | none => rw [hTb] at hEc; cases hEc
          | some tb =>
            rw [hTb] at hEc
            have hAr : eArgs.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
            dsimp only
            simp only [hAr, beq_self_eq_true, ↓reduceIte]
            refine ⟨tb, mst2, hTb, ?_,
              finishJump eBlk eArgs mst2 hEdge hL.2.2.1 (hL.2.1 Reg.r10 (by decide))
                (execStraight_rodata _ _) hPresOut tb hTb hAr⟩
            unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]; dsimp only; rw [hload]
            change (if evalJmpCond op.toJmpCond (mst2.regs lr) (signExt32 imm) = true then MachStepResult.next tBlk mst2 else MachStepResult.next eBlk mst2) = _
            simp only [hCondEq, hF, Bool.false_eq_true, ↓reduceIte]
      | brCmp op l r tBlk tArgs eBlk eArgs =>
        simp only [evalIRTerm]
        have hLv := hDirectVal l (by simp [hTerm, Term.directUses])
        have hRv := hDirectVal r (by simp [hTerm, Term.directUses])
        have hLNotR5 : getLoc alloc l ≠ .reg Reg.r5 := by
          rw [hTerm] at hTermSafe; exact bne_iff_ne.mp hTermSafe
        have hrV := vregLocValid_sound base total alloc r
          (hTermUsesReg r (by simp [hTerm, Term.usedRegs])).1
        have hBranch := (codegen_ret_and_branch_sound alloc l l r op 0 mst1 hLNotR5 hrV.2.1).2.1
        rcases hloadL : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
        rcases hloadR : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
        rw [hloadL] at hBranch; dsimp only at hBranch
        rw [hloadR] at hBranch; dsimp only at hBranch
        let mst2 := execStraight o2.toList mst1
        have hL := loadVReg_sound alloc l Reg.r0 mst1
        rw [hloadL] at hL; dsimp only at hL
        have hAppR := loadVReg_append alloc r Reg.r5 o1
        rcases hloadR0 : loadVReg alloc r Reg.r5 #[] with ⟨rr0, oR0⟩
        rw [hloadR, hloadR0] at hAppR; dsimp only at hAppR
        rcases hAppR with ⟨_, ho2Eq⟩
        have hR := loadVReg_sound alloc r Reg.r5 (execStraight o1.toList mst1)
        rw [hloadR0] at hR; dsimp only at hR
        have hMem2 : mst2.mem = mst1.mem := by
          change (execStraight o2.toList mst1).mem = mst1.mem
          rw [ho2Eq, execStraight_append, hR.2.2.1, hL.2.2.1]
        have hSp2 : mst2.regs Reg.r10 = mst1.regs Reg.r10 := by
          change (execStraight o2.toList mst1).regs Reg.r10 = mst1.regs Reg.r10
          rw [ho2Eq, execStraight_append, hR.2.1 Reg.r10 (by decide), hL.2.1 Reg.r10 (by decide)]
        have hPresOut : ∀ v ∈ bOut, readLoc mst2 (getLoc alloc v) = readLoc mst1 (getLoc alloc v) := by
          intro v hv
          have ⟨hvV, hvNS⟩ := hOutReg v hv
          have hvP := vregLocValid_sound base total alloc v hvV
          cases hlv : getLoc alloc v with
          | imm _ => rfl
          | stack _ => simp [isRegOrImmLoc, hlv] at hvNS
          | reg rv =>
            have hrv0 : rv ≠ Reg.r0 := fun h => hvP.2.1 (hlv.trans (congrArg Loc.reg h))
            change (execStraight o2.toList mst1).regs rv = mst1.regs rv
            rw [ho2Eq, execStraight_append]
            cases hlr : getLoc alloc r with
            | reg _ =>
              have hoR0Nil : oR0 = #[] := by simp [loadVReg, hlr] at hloadR0; exact hloadR0.2
              rw [hoR0Nil]; simpa using hL.2.1 rv hrv0
            | stack _ | imm _ =>
              rw [hTerm] at hTermR5Cert
              simp only [isNonRegLoc, hlr, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
                bne_iff_ne, ne_eq] at hTermR5Cert
              have hrv5 : rv ≠ Reg.r5 := fun h => hTermR5Cert.2 v hv (hlv.trans (congrArg Loc.reg h))
              rw [hR.2.1 rv hrv5, hL.2.1 rv hrv0]
        have hCondEq : evalJmpCond op.toJmpCond (mst2.regs lr) (mst2.regs rr) =
            op.evalU64 (irst1.vregs l) (irst1.vregs r) := by
          rw [hLv, hRv]; exact hBranch.1
        by_cases hTake : op.evalU64 (irst1.vregs l) (irst1.vregs r) = true
        · simp only [hTake, ↓reduceIte]
          have hEdge : (tBlk, tArgs) ∈ blk.term.edges := by simp [hTerm, Term.edges]
          have hEc := hEdgesAll (tBlk, tArgs) hEdge
          cases hTb : findBlock? alloc.orderedBlocks.toList tBlk with
          | none => rw [hTb] at hEc; cases hEc
          | some tb =>
            rw [hTb] at hEc
            have hAr : tArgs.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
            dsimp only
            simp only [hAr, beq_self_eq_true, ↓reduceIte]
            refine ⟨tb, mst2, hTb, ?_,
              finishJump tBlk tArgs mst2 hEdge hMem2 hSp2 (execStraight_rodata _ _) hPresOut tb hTb hAr⟩
            unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]; dsimp only; rw [hloadL]; dsimp only; rw [hloadR]
            change (if evalJmpCond op.toJmpCond (mst2.regs lr) (mst2.regs rr) = true then MachStepResult.next tBlk mst2 else MachStepResult.next eBlk mst2) = _
            simp only [hCondEq, hTake, ↓reduceIte]
        · have hF : op.evalU64 (irst1.vregs l) (irst1.vregs r) = false := Bool.eq_false_iff.mpr hTake
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          have hEdge : (eBlk, eArgs) ∈ blk.term.edges := by simp [hTerm, Term.edges]
          have hEc := hEdgesAll (eBlk, eArgs) hEdge
          cases hTb : findBlock? alloc.orderedBlocks.toList eBlk with
          | none => rw [hTb] at hEc; cases hEc
          | some tb =>
            rw [hTb] at hEc
            have hAr : eArgs.size = tb.params.size := eq_of_beq (Bool.and_eq_true_iff.mp hEc).1
            dsimp only
            simp only [hAr, beq_self_eq_true, ↓reduceIte]
            refine ⟨tb, mst2, hTb, ?_,
              finishJump eBlk eArgs mst2 hEdge hMem2 hSp2 (execStraight_rodata _ _) hPresOut tb hTb hAr⟩
            unfold execMachBlock execMachTerm; dsimp only; rw [hTerm]; dsimp only; rw [hloadL]; dsimp only; rw [hloadR]
            change (if evalJmpCond op.toJmpCond (mst2.regs lr) (mst2.regs rr) = true then MachStepResult.next tBlk mst2 else MachStepResult.next eBlk mst2) = _
            simp only [hCondEq, hF, Bool.false_eq_true, ↓reduceIte]

/-- **HEADLINE THEOREM (`validateCfgRefinement_sound` — Whole-Program CFG Translation Validation & Refinement)**:
    If `validateCfgRefinement f alloc inCert outCert = true` (decidable checker over `IR.Func`,
    `AllocResult`, and `(inCert, outCert)`), then for **EVERY `n`-step `evalIRSteps` execution**
    of `f` starting from any valid block `bid0` with matching entry state `IRRefinesMach`:
    1. If `evalIRSteps f n bid0 irst0 = .next bidN irstN`, then `execMachSteps f alloc n bid0 mst0`
       reaches `.next bidN mstN` with `IRRefinesMach alloc (lookupLive inCert bidN ++ blkN.params.toList) irstN mstN`!
    2. If `evalIRSteps f n bid0 irst0 = .halted retVal irstN`, then `execMachSteps f alloc n bid0 mst0`
       halts with `.halted retVal mstN`, exact return code `mstN.regs Reg.r0 = retVal`, and
       bit-for-bit identical final memory `mstN.mem = irstN.mem`! -/
theorem validateCfgRefinement_sound (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hVal : validateCfgRefinement f alloc inCert outCert = true) :
    ∀ (n : Nat) (bid0 : BlockId) (blk0 : Block) (irst0 : IRState) (mst0 : MachState),
      findBlock? alloc.orderedBlocks.toList bid0 = some blk0 →
      IRRefinesMach alloc (lookupLive inCert bid0 ++ blk0.params.toList) irst0 mst0 →
      match evalIRSteps f n bid0 irst0 with
      | .next bidN irstN =>
        ∃ blkN mstN, findBlock? alloc.orderedBlocks.toList bidN = some blkN ∧
          execMachSteps f alloc n bid0 mst0 = .next bidN mstN ∧
          IRRefinesMach alloc (lookupLive inCert bidN ++ blkN.params.toList) irstN mstN
      | .halted retVal irstN =>
        ∃ mstN, execMachSteps f alloc n bid0 mst0 = .halted retVal mstN ∧
          mstN.regs Reg.r0 = retVal ∧ mstN.mem = irstN.mem
      | .stuck => True := by
  unfold validateCfgRefinement at hVal
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hVal
  rcases hVal with ⟨⟨⟨_, _⟩, hEqBlks⟩, hAllBlks⟩
  intro n
  induction n with
  | zero =>
    intro bid0 blk0 irst0 mst0 hFind0 hRef0
    exact ⟨blk0, mst0, hFind0, rfl, hRef0⟩
  | succ k ih =>
    intro bid0 blk0 irst0 mst0 hFind0 hRef0
    have hBlkMem : blk0 ∈ alloc.orderedBlocks.toList := List.mem_of_find?_eq_some hFind0
    have hBlkId : blk0.id = bid0 := by
      unfold findBlock? at hFind0
      exact eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid0) hFind0)
    have hBlkVal := hAllBlks blk0 hBlkMem
    have hStep := validateBlockCodegen_sound f alloc inCert outCert blk0 hEqBlks hBlkVal irst0 mst0
      (by rwa [hBlkId])
    rw [hBlkId] at hStep
    unfold evalIRSteps execMachSteps
    rw [hFind0]
    dsimp only
    cases hIrStep : evalIRStep f bid0 irst0 with
    | stuck => trivial
    | halted retVal irst1 =>
      rw [hIrStep] at hStep
      rcases hStep with ⟨mst1, hMachStep, hR0, hMem⟩
      dsimp only
      rw [hMachStep]
      exact ⟨mst1, rfl, hR0, hMem⟩
    | next bid1 irst1 =>
      rw [hIrStep] at hStep
      rcases hStep with ⟨blk1, mst1, hFind1, hMachStep, hRef1⟩
      dsimp only
      rw [hMachStep]
      exact ih bid1 blk1 irst1 mst1 hFind1 hRef1

/-- **Explicit Non-Stuck / Fault-Freedom Block Preservation (`validateBlockCodegen_fault_free_next`)**:
    States forward non-stuck preservation WITHOUT any `| .stuck => True` match: whenever the source
    IR block takes a non-stuck `.next tgt irst'` step, the compiled `execMachBlock` is guaranteed
    NOT to get `.stuck` and reaches `.next tgt mst'` with exact register/memory refinement. -/
theorem validateBlockCodegen_fault_free_next (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg)) (blk : Block)
    (hEqBlks : f.blocks.toList = alloc.orderedBlocks.toList)
    (hVal : validateBlockCodegen f alloc inCert outCert blk = true)
    (irst irst' : IRState) (mst : MachState) (tgt : BlockId)
    (hRef : IRRefinesMach alloc (lookupLive inCert blk.id ++ blk.params.toList) irst mst)
    (hStep : evalIRStep f blk.id irst = .next tgt irst') :
    execMachBlock f alloc blk mst ≠ .stuck ∧
    ∃ tb mst', findBlock? alloc.orderedBlocks.toList tgt = some tb ∧
      execMachBlock f alloc blk mst = .next tgt mst' ∧
      IRRefinesMach alloc (lookupLive inCert tgt ++ tb.params.toList) irst' mst' := by
  have h := validateBlockCodegen_sound f alloc inCert outCert blk hEqBlks hVal irst mst hRef
  rw [hStep] at h; dsimp only at h
  rcases h with ⟨tb, mst', hFind, hExec, hRef'⟩
  exact ⟨(by rw [hExec]; intro hc; cases hc), tb, mst', hFind, hExec, hRef'⟩

/-- **Explicit Non-Stuck / Fault-Freedom Block Halt Preservation (`validateBlockCodegen_fault_free_halted`)**:
    Whenever the source IR block halts cleanly with `.halted retVal irst'`, `execMachBlock` NEVER
    gets `.stuck` and halts with `.halted retVal mst'`, `mst'.regs Reg.r0 = retVal`, and
    bit-for-bit identical `mst'.mem = irst'.mem`. -/
theorem validateBlockCodegen_fault_free_halted (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg)) (blk : Block)
    (hEqBlks : f.blocks.toList = alloc.orderedBlocks.toList)
    (hVal : validateBlockCodegen f alloc inCert outCert blk = true)
    (irst irst' : IRState) (mst : MachState) (retVal : UInt64)
    (hRef : IRRefinesMach alloc (lookupLive inCert blk.id ++ blk.params.toList) irst mst)
    (hStep : evalIRStep f blk.id irst = .halted retVal irst') :
    execMachBlock f alloc blk mst ≠ .stuck ∧
    ∃ mst', execMachBlock f alloc blk mst = .halted retVal mst' ∧
      mst'.regs Reg.r0 = retVal ∧ mst'.mem = irst'.mem := by
  have h := validateBlockCodegen_sound f alloc inCert outCert blk hEqBlks hVal irst mst hRef
  rw [hStep] at h; dsimp only at h
  rcases h with ⟨mst', hExec, hR0, hMem⟩
  exact ⟨(by rw [hExec]; intro hc; cases hc), mst', hExec, hR0, hMem⟩

/-- **Explicit Non-Stuck / Fault-Freedom Whole-CFG Preservation (`validateCfgRefinement_fault_free_next`)**:
    For ANY `n`-step non-stuck IR execution reaching `.next bidN irstN`, `execMachSteps` NEVER
    returns `.stuck` and reaches `.next bidN mstN` preserving `IRRefinesMach`. -/
theorem validateCfgRefinement_fault_free_next (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hVal : validateCfgRefinement f alloc inCert outCert = true)
    (n : Nat) (bid0 bidN : BlockId) (blk0 : Block) (irst0 irstN : IRState) (mst0 : MachState)
    (hFind0 : findBlock? alloc.orderedBlocks.toList bid0 = some blk0)
    (hRef0 : IRRefinesMach alloc (lookupLive inCert bid0 ++ blk0.params.toList) irst0 mst0)
    (hSteps : evalIRSteps f n bid0 irst0 = .next bidN irstN) :
    execMachSteps f alloc n bid0 mst0 ≠ .stuck ∧
    ∃ blkN mstN, findBlock? alloc.orderedBlocks.toList bidN = some blkN ∧
      execMachSteps f alloc n bid0 mst0 = .next bidN mstN ∧
      IRRefinesMach alloc (lookupLive inCert bidN ++ blkN.params.toList) irstN mstN := by
  have h := validateCfgRefinement_sound f alloc inCert outCert hVal n bid0 blk0 irst0 mst0 hFind0 hRef0
  rw [hSteps] at h; dsimp only at h
  rcases h with ⟨blkN, mstN, hFindN, hExec, hRefN⟩
  exact ⟨(by rw [hExec]; intro hc; cases hc), blkN, mstN, hFindN, hExec, hRefN⟩

/-- **Explicit Non-Stuck / Fault-Freedom Whole-CFG Halt Preservation (`validateCfgRefinement_fault_free_halted`)**:
    For ANY `n`-step IR execution halting cleanly with `.halted retVal irstN`, `execMachSteps` NEVER
    returns `.stuck` and halts with exact return value `mstN.regs Reg.r0 = retVal` and exact memory
    `mstN.mem = irstN.mem`. -/
theorem validateCfgRefinement_fault_free_halted (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hVal : validateCfgRefinement f alloc inCert outCert = true)
    (n : Nat) (bid0 : BlockId) (blk0 : Block) (irst0 irstN : IRState) (mst0 : MachState) (retVal : UInt64)
    (hFind0 : findBlock? alloc.orderedBlocks.toList bid0 = some blk0)
    (hRef0 : IRRefinesMach alloc (lookupLive inCert bid0 ++ blk0.params.toList) irst0 mst0)
    (hSteps : evalIRSteps f n bid0 irst0 = .halted retVal irstN) :
    execMachSteps f alloc n bid0 mst0 ≠ .stuck ∧
    ∃ mstN, execMachSteps f alloc n bid0 mst0 = .halted retVal mstN ∧
      mstN.regs Reg.r0 = retVal ∧ mstN.mem = irstN.mem := by
  have h := validateCfgRefinement_sound f alloc inCert outCert hVal n bid0 blk0 irst0 mst0 hFind0 hRef0
  rw [hSteps] at h; dsimp only at h
  rcases h with ⟨mstN, hExec, hR0, hMem⟩
  exact ⟨(by rw [hExec]; intro hc; cases hc), mstN, hExec, hR0, hMem⟩

/-- **REGRESSION THEOREM (`instDecidableEqBool` Lowering Soundness)**:
    Proves that lowering `instDecidableEqBool a b` (`decide (a = b)`) to `Stmt.cmp .eq dst rA rB`
    computes the EXACT Lean boolean equality truth table `(false, false) ↦ 1`, `(false, true) ↦ 0`,
    `(true, false) ↦ 0`, `(true, true) ↦ 1`!
    Regression guard for the soundness bug fixed in `Lower.lean` where `instDecidableEqBool`
    previously returned `arg 0` instead of comparing `arg 0 == arg 1` (silently miscomputing
    `false = false` as `0` and `true = false` as `1`). -/
theorem instDecidableEqBool_lower_sound (st : IRState) (dst rA rB : VReg) (a b : Bool)
    (hA : st.vregs rA = if a then 1 else 0) (hB : st.vregs rB = if b then 1 else 0) :
    evalIRStmt (.cmp .eq dst rA rB) st =
      some (st.setVReg dst (if decide (a = b) then 1 else 0)) := by
  unfold evalIRStmt CmpOp.evalU64; dsimp only
  rw [hA, hB]
  cases a <;> cases b <;> rfl

/-- **REGRESSION THEOREM (`emitCheckedNatLit` Rejects `n ≥ 2^64`)**:
    Proves `emitCheckedNatLit` returns `.error` on EVERY natural literal `n ≥ 2^64` (never silently
    truncating modulo `2^64` in `packValToLayout`, `lowerEntryReturn`, or `.cases`)! -/
theorem emitCheckedNatLit_rejects_ge_2pow64 (n : Nat) (lst : LowerState)
    (hGe : n ≥ 18446744073709551616) :
    ∃ msg, emitCheckedNatLit n lst = Except.error msg := by
  unfold emitCheckedNatLit
  have hNotLt : ¬ (n < 18446744073709551616) := by omega
  simp only [hNotLt, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **REGRESSION THEOREM (`UInt{8,16,32,64}.ofNatTruncate` Saturating Literal Clamping)**:
    Proves `tryLowerPrimitive` saturates/clamps `ofNatTruncate` on out-of-range literals
    (`300 ↦ 255`, `70000 ↦ 65535`, `5000000000 ↦ 0xFFFFFFFF`, `2^64 + 42 ↦ 0xFFFFFFFFFFFFFFFF`)
    by emitting the exact clamped `constImm` instead of wrapping modulo `2^w`! -/
theorem ofNatTruncate_literal_clamp_exact (lst : LowerState) :
    tryLowerPrimitive `UInt8.ofNatTruncate  #[.natLit 300] lst =
      (do let r ← emitConst 255; pure (some (Val.reg r))) lst ∧
    tryLowerPrimitive `UInt16.ofNatTruncate #[.natLit 70000] lst =
      (do let r ← emitConst 65535; pure (some (Val.reg r))) lst ∧
    tryLowerPrimitive `UInt32.ofNatTruncate #[.natLit 5000000000] lst =
      (do let r ← emitConst 0xFFFFFFFF; pure (some (Val.reg r))) lst ∧
    tryLowerPrimitive `UInt64.ofNatTruncate #[.natLit 18446744073709551658] lst =
      (do let r ← emitConst 0xFFFFFFFFFFFFFFFF; pure (some (Val.reg r))) lst := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **REGRESSION THEOREM (`bne` Rejects Custom `BEq` Instances from Raw `cmp .ne`)**:
    Proves `tryLowerPrimitive `bne` returns `none` when passed a non-builtin `BEq` instance
    (`.fnRef `customBeq`), forcing lowering through the actual user `BEq` implementation rather
    than silently miscompiling to raw 64-bit register `cmp .ne`! -/
theorem bne_custom_beq_not_raw_cmp (lst : LowerState) :
    isBuiltinScalarBEq `MyModule.instBEqParityId = false ∧
    tryLowerPrimitive `bne #[.erased, .fnRef `MyModule.instBEqParityId, .reg 0, .reg 1] lst =
      .ok (none, lst) := by
  exact ⟨rfl, rfl⟩

end LeanSVM.Compiler.LowerProofs
