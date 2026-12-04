import LeanSVM.Compiler.Proofs
import Svm.Spec.Sbpf.Vm
import Svm.Proof.Basic
import EquivAsymmetricSvm.SbpfV3EncodingEquiv

/-!
# Compiler Operational Semantics ≡ `asymmetric-research/lean-svm` `Svm.exec` (`v3`)

Bridges `aeyakovenko/lean-svm`'s 6,146-line machine-checked compiler proofs
(`LeanSVM.Compiler.Proofs`: `MachState`, `evalAlu64`, `evalAlu32SBPF`, `evalJmpCond`,
`loadBytes`, `storeBytes`, `execInsn`, `execStraight`, `emitConst64`, `emitStmt`)
**directly** to **`asymmetric-research/lean-svm`'s `Svm.exec` / `Svm.step` (`SbpfVersion.v3`)**!

Key theorems (`0 sorry`, `0` custom axioms):
1. `leanSvm_evalAlu64_eq_svm_aluEval_v3` — all 12 64-bit ALU ops (reg & non-sub imm) match `Svm.aluEval .v3 .w64`.
2. `leanSvm_evalAlu32SBPF_eq_svm_aluEval_v3` — all 12 32-bit ALU ops (exact `add32`/`sub32`/`mul32` sign-ext
   vs zero-ext) match `Svm.aluEval .v3 .w32`.
3. `leanSvm_evalJmpCond_eq_svm_cond_eval` — all 11 branch conditions match `Svm.Cond.eval`.
4. `compiled_single_insn_refines_svm_exec_v3` — encoding ANY straight-line `LeanSVM.SBPF.Insn` via
   `pushRawInsn`, decoding via `Svm.decode .v3`, and executing via `Svm.exec` (`.v3`) matches
   `LeanSVM.Compiler.Proofs.execInsn` on every register `r0..r10` and every mapped byte!
5. `execStraight_refines_svm_run_v3` — lifts single-instruction refinement inductively to ANY
   straight-line sequence (`emitConst64`, `loadVReg`, `storeVReg`, `emitStmt` for all non-call IR
   statements), transferring `LeanSVM.Compiler.Proofs`'s soundness theorems directly to `Svm.run`!
-/

namespace EquivAsymmetricSvm

open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs

/-! ### 1. Exact Primitive, ALU64, ALU32 & Jump-Condition Equivalence (`v3`) -/

theorem signExt32_eq_svm_sx32 (i : Int32) :
    signExt32 i = Svm.sx32 i.toUInt32 := by
  unfold signExt32 Svm.sx32
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toInt_eq
  change (BitVec.ofInt 64 i.toInt).toInt = i.toUInt32.toInt32.toInt64.toInt
  have hId : i.toUInt32.toInt32 = i := by cases i; rfl
  rw [hId, Int32.toInt_toInt64, BitVec.toInt_ofInt]
  have hLo : -(2 ^ 31 : Int) ≤ i.toInt := @BitVec.le_toInt 32 i.toBitVec
  have hHi : i.toInt < (2 ^ 31 : Int) := @BitVec.toInt_lt 32 i.toBitVec
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem zeroExt32_eq_svm_zx32 (i : Int32) :
    zeroExt32 i = Svm.zx32 i.toUInt32 := rfl

theorem signExt16_eq_svm_sx16 (o : Int16) :
    signExt16 o = Svm.sx16 o.toUInt16 := by
  unfold signExt16 Svm.sx16
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toInt_eq
  change (BitVec.ofInt 64 o.toInt).toInt = o.toUInt16.toInt16.toInt64.toInt
  have hId : o.toUInt16.toInt16 = o := by cases o; rfl
  rw [hId, Int16.toInt_toInt64, BitVec.toInt_ofInt]
  have hLo : -(2 ^ 15 : Int) ≤ o.toInt := @BitVec.le_toInt 16 o.toBitVec
  have hHi : o.toInt < (2 ^ 15 : Int) := @BitVec.toInt_lt 16 o.toBitVec
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

private theorem u64_and63_eq_mod64 (b : UInt64) : (b &&& 63) = b % 64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

private theorem u32_and31_eq_mod32 (b : UInt32) : (b &&& 31) = b % 32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5

private theorem lo32_sx32_eq_self (i : Int32) : Svm.lo32 (Svm.sx32 i.toUInt32) = i.toUInt32 := by
  unfold Svm.lo32 Svm.sx32
  apply UInt32.eq_of_toBitVec_eq
  change (BitVec.signExtend 64 i.toUInt32.toBitVec).truncate 32 = i.toUInt32.toBitVec
  ext k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [hk, show k < 64 by omega, BitVec.getLsbD_eq_getElem]

/-- **Theorem 1 (`leanSvm_evalAlu64_eq_svm_aluEval_v3`)**:
    For ALL 12 `LeanSVM.SBPF.AluOp` operations, `Svm.aluEval .v3 .w64` agrees bit-for-bit
    with `LeanSVM.Compiler.Proofs.evalAlu64` (whenever `div`/`mod` divisor ≠ 0).
    Note: in `.v3`, `swapSubRegImmOperands = false`, AND `lean-svm`'s `CodeGen` never emits
    `SUB_IMM` (`validateNoSubImm_sound`), so both reg and imm forms agree identically! -/
theorem leanSvm_evalAlu64_eq_svm_aluEval_v3 (op : LeanSVM.SBPF.AluOp) (isImm : Bool) (a b : UInt64)
    (hNonZero : (op = .div ∨ op = .mod) → b ≠ 0) :
    Svm.aluEval .v3 .w64 (toSvmAluOp op) isImm a b =
      .ok (LeanSVM.Compiler.Proofs.evalAlu64 op a b) := by
  cases op with
  | add  => rfl
  | sub  =>
    simp [Svm.aluEval, toSvmAluOp, Svm.SbpfVersion.swapSubRegImmOperands,
          LeanSVM.Compiler.Proofs.evalAlu64, pure, Except.pure]
  | mul  => rfl
  | div  =>
    have hNz : (b == 0) = false := beq_false_of_ne (hNonZero (Or.inl rfl))
    simp [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu64, hNz, pure, Except.pure]
  | or   => rfl
  | and  => rfl
  | lsh  =>
    simp [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu64, u64_and63_eq_mod64, pure, Except.pure]
  | rsh  =>
    simp [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu64, u64_and63_eq_mod64, pure, Except.pure]
  | mod  =>
    have hNz : (b == 0) = false := beq_false_of_ne (hNonZero (Or.inr rfl))
    simp [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu64, hNz, pure, Except.pure]
  | xor  => rfl
  | mov  => rfl
  | arsh =>
    simp [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu64, u64_and63_eq_mod64, pure, Except.pure]

private theorem u32_toUInt64_toUInt32_id (x : UInt32) : x.toUInt64.toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt x.toNat_lt

/-- **Theorem 2 (`leanSvm_evalAlu32SBPF_eq_svm_aluEval_v3`)**:
    For ALL 12 `LeanSVM.SBPF.AluOp` operations, `Svm.aluEval .v3 .w32` agrees bit-for-bit
    with `LeanSVM.Compiler.Proofs.evalAlu32SBPF` (including exact sign-extension on
    `add32`/`sub32`/`mul32` and zero-extension on the remaining 9 ops)! -/
theorem leanSvm_evalAlu32SBPF_eq_svm_aluEval_v3 (op : LeanSVM.SBPF.AluOp) (isImm : Bool) (a b : UInt64)
    (hNonZero : (op = .div ∨ op = .mod) → b.toUInt32 ≠ 0) :
    Svm.aluEval .v3 .w32 (toSvmAluOp op) isImm a b =
      .ok (LeanSVM.Compiler.Proofs.evalAlu32SBPF op a b) := by
  have hV3NeV2 : (Svm.SbpfVersion.v3 == Svm.SbpfVersion.v2) = false := rfl
  cases op with
  | add  =>
    simp only [Svm.aluEval, toSvmAluOp, Svm.SbpfVersion.explicitSignExtensionOfResults, hV3NeV2,
          LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, LeanSVM.Compiler.Proofs.signExt32U32,
          Svm.lo32, Svm.sx32, u32_toUInt64_toUInt32_id, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
  | sub  =>
    cases isImm <;>
      simp only [Svm.aluEval, toSvmAluOp, Svm.SbpfVersion.explicitSignExtensionOfResults,
            Svm.SbpfVersion.swapSubRegImmOperands, hV3NeV2,
            LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
            AluOp.signExtendsInAlu32, LeanSVM.Compiler.Proofs.signExt32U32,
            Svm.lo32, Svm.sx32, u32_toUInt64_toUInt32_id, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
  | mul  =>
    simp only [Svm.aluEval, toSvmAluOp,
          LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, LeanSVM.Compiler.Proofs.signExt32U32,
          Svm.lo32, Svm.sx32, u32_toUInt64_toUInt32_id, pure, Except.pure, ↓reduceIte]
  | div  =>
    have hNz : (b.toUInt32 == 0) = false := beq_false_of_ne (hNonZero (Or.inl rfl))
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, hNz, u32_toUInt64_toUInt32_id, pure, Except.pure,
          Bool.false_eq_true, ↓reduceIte]
  | or   =>
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_toUInt64_toUInt32_id, pure, Except.pure,
          Bool.false_eq_true, ↓reduceIte]
  | and  =>
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_toUInt64_toUInt32_id, pure, Except.pure,
          Bool.false_eq_true, ↓reduceIte]
  | lsh  =>
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_and31_eq_mod32, u32_toUInt64_toUInt32_id,
          pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
  | rsh  =>
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_and31_eq_mod32, u32_toUInt64_toUInt32_id,
          pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
  | mod  =>
    have hNz : (b.toUInt32 == 0) = false := beq_false_of_ne (hNonZero (Or.inr rfl))
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, hNz, u32_toUInt64_toUInt32_id, pure, Except.pure,
          Bool.false_eq_true, ↓reduceIte]
  | xor  =>
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_toUInt64_toUInt32_id, pure, Except.pure,
          Bool.false_eq_true, ↓reduceIte]
  | mov  =>
    simp only [Svm.aluEval, toSvmAluOp, Svm.SbpfVersion.explicitSignExtensionOfResults, hV3NeV2,
          LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_toUInt64_toUInt32_id, pure, Except.pure,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | arsh =>
    simp only [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu32SBPF, LeanSVM.Compiler.Proofs.evalAlu32,
          AluOp.signExtendsInAlu32, Svm.lo32, Svm.zx32, u32_and31_eq_mod32, u32_toUInt64_toUInt32_id,
          pure, Except.pure, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem 2b (`leanSvm_evalAluChecked_eq_svm_aluEval_v3`)**:
    Unconditional (no non-zero divisor precondition!) trap-exact agreement between `Proofs.evalAlu64Checked`
    / `Proofs.evalAlu32SBPFChecked` and `Svm.aluEval .v3` across ALL 12 `AluOp`s (including `.sub`
    and `DivideByZero` traps)! -/
theorem leanSvm_evalAluChecked_eq_svm_aluEval_v3 (op : LeanSVM.SBPF.AluOp) (isImm : Bool) (a b : UInt64) :
    (Svm.aluEval .v3 .w64 (toSvmAluOp op) isImm a b =
      match LeanSVM.Compiler.Proofs.evalAlu64Checked op a b with
      | .ok v => .ok v
      | .error .divideByZero => .error .divideByZero) ∧
    (Svm.aluEval .v3 .w32 (toSvmAluOp op) isImm a b =
      match LeanSVM.Compiler.Proofs.evalAlu32SBPFChecked op a b with
      | .ok v => .ok v
      | .error .divideByZero => .error .divideByZero) := by
  constructor
  · by_cases hDiv0 : (op = .div ∨ op = .mod) ∧ b = 0
    · rcases hDiv0 with ⟨rfl | rfl, rfl⟩ <;>
        (simp [Svm.aluEval, toSvmAluOp, LeanSVM.Compiler.Proofs.evalAlu64Checked]; rfl)
    · have hNz : (op = .div ∨ op = .mod) → b ≠ 0 := fun h h0 => hDiv0 ⟨h, h0⟩
      rw [leanSvm_evalAlu64_eq_svm_aluEval_v3 op isImm a b hNz]
      cases op with
      | div =>
        have hF : (b == 0) = false := beq_false_of_ne (hNz (Or.inl rfl))
        simp [LeanSVM.Compiler.Proofs.evalAlu64Checked, hF]
      | mod =>
        have hF : (b == 0) = false := beq_false_of_ne (hNz (Or.inr rfl))
        simp [LeanSVM.Compiler.Proofs.evalAlu64Checked, hF]
      | _ => rfl
  · by_cases hDiv0 : (op = .div ∨ op = .mod) ∧ b.toUInt32 = 0
    · rcases hDiv0 with ⟨rfl | rfl, h0⟩ <;>
        (simp [Svm.aluEval, toSvmAluOp, Svm.lo32, LeanSVM.Compiler.Proofs.evalAlu32SBPFChecked, h0]; rfl)
    · have hNz : (op = .div ∨ op = .mod) → b.toUInt32 ≠ 0 := fun h h0 => hDiv0 ⟨h, h0⟩
      rw [leanSvm_evalAlu32SBPF_eq_svm_aluEval_v3 op isImm a b hNz]
      cases op with
      | div =>
        have hF : (b.toUInt32 == 0) = false := beq_false_of_ne (hNz (Or.inl rfl))
        simp [LeanSVM.Compiler.Proofs.evalAlu32SBPFChecked, hF]
      | mod =>
        have hF : (b.toUInt32 == 0) = false := beq_false_of_ne (hNz (Or.inr rfl))
        simp [LeanSVM.Compiler.Proofs.evalAlu32SBPFChecked, hF]
      | _ => rfl

/-- **Theorem 3 (`leanSvm_evalJmpCond_eq_svm_cond_eval`)**:
    ALL 11 conditional jump predicates match `Svm.Cond.eval` identically! -/
theorem leanSvm_evalJmpCond_eq_svm_cond_eval (c : LeanSVM.SBPF.JmpCond) (a b : UInt64) :
    (toSvmCond c).eval a b = LeanSVM.Compiler.Proofs.evalJmpCond c a b := by
  cases c <;> rfl

/-! ### 2. Machine State Refinement & Exact `Svm.exec` Simulation for Straight-Line Instructions -/

/-- Exact refinement relation between `LeanSVM.Compiler.Proofs.MachState` (used across all 6,146 lines
    of `lean-svm`'s compiler proofs) and `asymmetric-research/lean-svm`'s `Svm.Machine` (`v3`). -/
structure MachRefinesSvm (p : Svm.Program) (mst : MachState) (m : Svm.Machine) : Prop where
  ver_v3 : p.version = .v3
  regs_eq : ∀ (r : LeanSVM.SBPF.Reg) (hr : r.idx.toNat < 16),
    mst.regs r = m.getReg ⟨r.idx.toNat, hr⟩
  /-- Every valid `Svm.Memory.load` of width `b1/b2/b4/b8` agrees bit-for-bit with `loadBytes mst.mem`. -/
  loads_eq : ∀ (sz : LeanSVM.SBPF.MemSize) (vaddr : UInt64) (l : Svm.Loc),
    m.mem.translate p.memCfg vaddr (toSvmMemSz sz).bytes false = some l →
    loadBytes mst.mem vaddr sz = m.mem.load l (toSvmMemSz sz).bytes

private theorem machRefines_setReg {p : Svm.Program} {mst : MachState} {m : Svm.Machine}
    (hRef : MachRefinesSvm p mst m) (d : LeanSVM.SBPF.Reg) (hd : d.idx.toNat < 16)
    (v : UInt64) (step : Nat) :
    MachRefinesSvm p (mst.setReg d v) ((m.setReg ⟨d.idx.toNat, hd⟩ v).advance step) := by
  refine ⟨hRef.ver_v3, ?_, hRef.loads_eq⟩
  intro r hr
  by_cases hEq : r = d
  · subst hEq
    simp [MachState.setReg, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, Svm.Machine.getReg]
  · have hIdxNe : r.idx.toNat ≠ d.idx.toNat := by
      intro hNat
      apply hEq
      cases r; cases d
      congr 1
      exact UInt8.toNat_inj.mp hNat
    have hBeqF : (r == d) = false := beq_false_of_ne hEq
    simp only [MachState.setReg, hBeqF, Bool.false_eq_true, ↓reduceIte,
               Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, Svm.Machine.getReg]
    rw [Vector.getElem_set_ne (h := hIdxNe.symm)]
    exact hRef.regs_eq r hr

/-- Soundness condition for one straight-line `LeanSVM.SBPF.Insn` at `m.pc` in `p`:
    - registers `dst`, `src` are `< 16`,
    - no `SUB_IMM` (enforced globally by `validateNoSubImm_sound`),
    - `div`/`mod` divisor ≠ 0,
    - `lddw` / `lddwRodata` has both words in `p.text`,
    - `ldx` translates without access violation,
    - `stx` / `stImm` translates without access violation and preserves `loads_eq` on the updated memory. -/
def SafeStraightInsn (p : Svm.Program) (mst : MachState) (m : Svm.Machine) (insn : LeanSVM.SBPF.Insn) : Prop :=
  match insn with
  | .label _ => True
  | .alu64Reg op d s =>
    d.idx.toNat < 16 ∧ s.idx.toNat < 16 ∧
      p.text[m.pc]? = some (encodeRawWord (alu64RegOpc op) d.idx s.idx 0 0) ∧
      ((op = .div ∨ op = .mod) → mst.regs s ≠ 0)
  | .alu64Imm op d imm =>
    d.idx.toNat < 16 ∧
      op ≠ .sub ∧
      p.text[m.pc]? = some (encodeRawWord (alu64ImmOpc op) d.idx 0 0 imm.toUInt32) ∧
      ((op = .div ∨ op = .mod) → signExt32 imm ≠ 0)
  | .alu32Reg op d s =>
    d.idx.toNat < 16 ∧ s.idx.toNat < 16 ∧
      p.text[m.pc]? = some (encodeRawWord (alu32RegOpc op) d.idx s.idx 0 0) ∧
      ((op = .div ∨ op = .mod) → (mst.regs s).toUInt32 ≠ 0)
  | .alu32Imm op d imm =>
    d.idx.toNat < 16 ∧
      op ≠ .sub ∧
      p.text[m.pc]? = some (encodeRawWord (alu32ImmOpc op) d.idx 0 0 imm.toUInt32) ∧
      ((op = .div ∨ op = .mod) → imm.toUInt32 ≠ 0)
  | .neg64 d =>
    d.idx.toNat < 16 ∧
      p.text[m.pc]? = some (encodeRawWord neg64Opc d.idx 0 0 0)
  | .lddw d imm =>
    d.idx.toNat < 16 ∧
      p.text[m.pc]? = some (encodeRawWord 0x18 d.idx 0 0 imm.toUInt32) ∧
      p.text[m.pc + 1]? = some (encodeRawWord 0x00 0 0 0 (imm >>> 32).toUInt32)
  | .lddwRodata d off =>
    d.idx.toNat < 16 ∧
      let va := mst.rodataBase + off.toUInt64
      p.text[m.pc]? = some (encodeRawWord 0x18 d.idx 0 0 va.toUInt32) ∧
      p.text[m.pc + 1]? = some (encodeRawWord 0x00 0 0 0 (va >>> 32).toUInt32)
  | .ldx sz d s off =>
    d.idx.toNat < 16 ∧
    ∃ (hs : s.idx.toNat < 16) (l : Svm.Loc),
      p.text[m.pc]? = some (encodeRawWord (ldxOpc sz) d.idx s.idx off 0) ∧
      m.mem.translate p.memCfg (m.getReg ⟨s.idx.toNat, hs⟩ + Svm.sx16 off.toUInt16)
        (toSvmMemSz sz).bytes false = some l
  | .stx sz d s off =>
    ∃ (hd : d.idx.toNat < 16) (hs : s.idx.toNat < 16) (l : Svm.Loc),
      p.text[m.pc]? = some (encodeRawWord (stxOpc sz) d.idx s.idx off 0) ∧
      let vaddr := m.getReg ⟨d.idx.toNat, hd⟩ + Svm.sx16 off.toUInt16
      let memG := m.mem.growForWrite p.memCfg vaddr (toSvmMemSz sz).bytes
      memG.translate p.memCfg vaddr (toSvmMemSz sz).bytes true = some l ∧
      (∀ (sz' : LeanSVM.SBPF.MemSize) (va' : UInt64) (l' : Svm.Loc),
        (memG.store l (toSvmMemSz sz).bytes (m.getReg ⟨s.idx.toNat, hs⟩)).translate
          p.memCfg va' (toSvmMemSz sz').bytes false = some l' →
        loadBytes (storeBytes mst.mem vaddr sz (mst.regs s)) va' sz' =
          (memG.store l (toSvmMemSz sz).bytes (m.getReg ⟨s.idx.toNat, hs⟩)).load l' (toSvmMemSz sz').bytes)
  | .stImm sz d off imm =>
    ∃ (hd : d.idx.toNat < 16) (l : Svm.Loc),
      p.text[m.pc]? = some (encodeRawWord (stImmOpc sz) d.idx 0 off imm.toUInt32) ∧
      let vaddr := m.getReg ⟨d.idx.toNat, hd⟩ + Svm.sx16 off.toUInt16
      let memG := m.mem.growForWrite p.memCfg vaddr (toSvmMemSz sz).bytes
      memG.translate p.memCfg vaddr (toSvmMemSz sz).bytes true = some l ∧
      (∀ (sz' : LeanSVM.SBPF.MemSize) (va' : UInt64) (l' : Svm.Loc),
        (memG.store l (toSvmMemSz sz).bytes (Svm.sx32 imm.toUInt32)).translate
          p.memCfg va' (toSvmMemSz sz').bytes false = some l' →
        loadBytes (storeBytes mst.mem vaddr sz (signExt32 imm)) va' sz' =
          (memG.store l (toSvmMemSz sz).bytes (Svm.sx32 imm.toUInt32)).load l' (toSvmMemSz sz').bytes)
  | _ => False

private theorem ofWord_encodeRawWord_off0 (opc dst src : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) (hs : src.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst src 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨src.toNat, hs⟩,
        off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst src 0 imm hd hs

private theorem ofWord_encodeRawWord_src0 (opc dst : UInt8) (off : Int16) (imm : UInt32)
    (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 off imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩,
        off := off.toUInt16, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 off imm hd (by decide)

private theorem ofWord_encodeRawWord_src0_off0 (opc dst : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩,
        off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 0 imm hd (by decide)

private theorem ofWord_encodeRawWord_dst0_src0_off0 (opc : UInt8) (imm : UInt32) :
    Svm.RawInstr.ofWord (encodeRawWord opc 0 0 0 imm) =
      { opc := opc, dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩,
        off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc 0 0 0 imm (by decide) (by decide)

/-- **Theorem 4 (`compiled_single_insn_refines_svm_exec_v3`)**:
    For EVERY non-label straight-line instruction emitted by `aeyakovenko/lean-svm`,
    fetching its 8-byte word(s) from `p.text[m.pc]?`, decoding with `Svm.decode .v3`, and
    stepping **`asymmetric-research/lean-svm`'s `Svm.step`** produces `.next s'` with
    `MachRefinesSvm p (execInsn insn mst) s'.toMachine`, `s'.pc = m.pc + insn.slotCount`,
    and `s'.cu = cu` (consumed 1 CU)! -/
theorem compiled_single_insn_refines_svm_exec_v3 (p : Svm.Program) (mst : MachState)
    (m : Svm.Machine) (cu : Nat) (insn : LeanSVM.SBPF.Insn)
    (hNonLbl : ∀ lbl, insn ≠ .label lbl)
    (hRef : MachRefinesSvm p mst m)
    (hSafe : SafeStraightInsn p mst m insn) :
    ∃ m', Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu } ∧
      m'.pc = m.pc + insn.slotCount ∧
      MachRefinesSvm p (execInsn insn mst) m' := by
  have hVer := hRef.ver_v3
  cases insn with
  | label lbl => exact absurd rfl (hNonLbl lbl)
  | alu64Reg op d s =>
    rcases hSafe with ⟨hd, hs, hW, hNz⟩
    have hRaw := ofWord_encodeRawWord_off0 (alu64RegOpc op) d.idx s.idx 0 hd hs
    have hDec := decode_v3_alu64Reg op ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩
    have hRegD := hRef.regs_eq d hd
    have hRegS := hRef.regs_eq s hs
    have hAlu := leanSvm_evalAlu64_eq_svm_aluEval_v3 op false (mst.regs d) (mst.regs s) hNz
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (LeanSVM.Compiler.Proofs.evalAlu64 op (mst.regs d) (mst.regs s))).advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, ← hRegD, ← hRegS, hAlu, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd _ 1
  | alu64Imm op d imm =>
    rcases hSafe with ⟨hd, hNeSub, hW, hNz⟩
    have hRaw := ofWord_encodeRawWord_src0_off0 (alu64ImmOpc op) d.idx imm.toUInt32 hd
    have hDec := decode_v3_alu64Imm op ⟨d.idx.toNat, hd⟩ imm
    have hRegD := hRef.regs_eq d hd
    have hAlu := leanSvm_evalAlu64_eq_svm_aluEval_v3 op true (mst.regs d) (signExt32 imm) hNz
    have _ := hNeSub
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (LeanSVM.Compiler.Proofs.evalAlu64 op (mst.regs d) (signExt32 imm))).advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, ← hRegD, ← signExt32_eq_svm_sx32, hAlu, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd _ 1
  | alu32Reg op d s =>
    rcases hSafe with ⟨hd, hs, hW, hNz⟩
    have hRaw := ofWord_encodeRawWord_off0 (alu32RegOpc op) d.idx s.idx 0 hd hs
    have hDec := decode_v3_alu32Reg op ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩
    have hRegD := hRef.regs_eq d hd
    have hRegS := hRef.regs_eq s hs
    have hAlu := leanSvm_evalAlu32SBPF_eq_svm_aluEval_v3 op false (mst.regs d) (mst.regs s) hNz
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (LeanSVM.Compiler.Proofs.evalAlu32SBPF op (mst.regs d) (mst.regs s))).advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, ← hRegD, ← hRegS, hAlu, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd _ 1
  | alu32Imm op d imm =>
    rcases hSafe with ⟨hd, hNeSub, hW, hNz⟩
    have hRaw := ofWord_encodeRawWord_src0_off0 (alu32ImmOpc op) d.idx imm.toUInt32 hd
    have hDec := decode_v3_alu32Imm op ⟨d.idx.toNat, hd⟩ imm
    have hRegD := hRef.regs_eq d hd
    have hNzSx : (op = .div ∨ op = .mod) → (Svm.sx32 imm.toUInt32).toUInt32 ≠ 0 := by
      intro h; have hL := lo32_sx32_eq_self imm; unfold Svm.lo32 at hL; rw [hL]; exact hNz h
    have hAlu := leanSvm_evalAlu32SBPF_eq_svm_aluEval_v3 op true (mst.regs d) (Svm.sx32 imm.toUInt32) hNzSx
    have hEqSxZx : LeanSVM.Compiler.Proofs.evalAlu32SBPF op (mst.regs d) (Svm.sx32 imm.toUInt32) =
        LeanSVM.Compiler.Proofs.evalAlu32SBPF op (mst.regs d) (zeroExt32 imm) := by
      unfold LeanSVM.Compiler.Proofs.evalAlu32SBPF LeanSVM.Compiler.Proofs.evalAlu32 zeroExt32
      have hL := lo32_sx32_eq_self imm
      unfold Svm.lo32 at hL
      simp only [hL, u32_toUInt64_toUInt32_id]
    have _ := hNeSub
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (LeanSVM.Compiler.Proofs.evalAlu32SBPF op (mst.regs d) (zeroExt32 imm))).advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, hVer, Svm.Operand.isImm, Svm.Operand.sx, ← hRegD, hAlu, hEqSxZx, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd _ 1
  | neg64 d =>
    rcases hSafe with ⟨hd, hW⟩
    have hRaw := ofWord_encodeRawWord_src0_off0 neg64Opc d.idx 0 hd
    have hDec := decode_v3_neg64 ⟨d.idx.toNat, hd⟩
    have hRegD := hRef.regs_eq d hd
    have hNeg : Svm.negEval .w64 (mst.regs d) = 0 - mst.regs d := by
      unfold Svm.negEval
      apply UInt64.eq_of_toBitVec_eq; simp
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (0 - mst.regs d)).advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, ← hRegD, hNeg, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd _ 1
  | lddw d imm =>
    rcases hSafe with ⟨hd, hW1, hW2⟩
    have hRaw1 := ofWord_encodeRawWord_src0_off0 0x18 d.idx imm.toUInt32 hd
    have hRaw2 := ofWord_encodeRawWord_dst0_src0_off0 0x00 (imm >>> 32).toUInt32
    have ⟨hDec, hReconst⟩ := decode_v3_lddw ⟨d.idx.toNat, hd⟩ imm
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ imm).advance 2, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW1]; dsimp only
      rw [hVer, hRaw1, hDec]; dsimp only
      simp only [Svm.exec, hW2, hRaw2, hReconst, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd imm 2
  | lddwRodata d off =>
    rcases hSafe with ⟨hd, hW1, hW2⟩
    have hRaw1 := ofWord_encodeRawWord_src0_off0 0x18 d.idx (mst.rodataBase + off.toUInt64).toUInt32 hd
    have hRaw2 := ofWord_encodeRawWord_dst0_src0_off0 0x00 ((mst.rodataBase + off.toUInt64) >>> 32).toUInt32
    have ⟨hDec, hReconst⟩ := decode_v3_lddw ⟨d.idx.toNat, hd⟩ (mst.rodataBase + off.toUInt64)
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (mst.rodataBase + off.toUInt64)).advance 2, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW1]; dsimp only
      rw [hVer, hRaw1, hDec]; dsimp only
      simp only [Svm.exec, hW2, hRaw2, hReconst, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd (mst.rodataBase + off.toUInt64) 2
  | ldx sz d s off =>
    rcases hSafe with ⟨hd, hs, l, hW, hTr⟩
    have hRaw := ofWord_encodeRawWord_exact (ldxOpc sz) d.idx s.idx off 0 hd hs
    have hDec := decode_v3_ldx sz ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
    have hRegS := hRef.regs_eq s hs
    have hLoadEq := hRef.loads_eq sz (m.getReg ⟨s.idx.toNat, hs⟩ + Svm.sx16 off.toUInt16) l hTr
    rw [← hRegS, ← signExt16_eq_svm_sx16] at hLoadEq
    refine ⟨(m.setReg ⟨d.idx.toNat, hd⟩ (loadBytes mst.mem (mst.regs s + signExt16 off) sz)).advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, hTr, ← hLoadEq, Svm.ExecResult.withCu]
    · exact machRefines_setReg hRef d hd _ 1
  | stx sz d s off =>
    rcases hSafe with ⟨hd, hs, l, hW, hTr, hMemPres⟩
    have hRaw := ofWord_encodeRawWord_exact (stxOpc sz) d.idx s.idx off 0 hd hs
    have hDec := decode_v3_stx sz ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
    have hRegD := hRef.regs_eq d hd
    have hRegS := hRef.regs_eq s hs
    let vaddr := m.getReg ⟨d.idx.toNat, hd⟩ + Svm.sx16 off.toUInt16
    let memG := m.mem.growForWrite p.memCfg vaddr (toSvmMemSz sz).bytes
    let mem' := memG.store l (toSvmMemSz sz).bytes (m.getReg ⟨s.idx.toNat, hs⟩)
    refine ⟨(m.setMem mem').advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, Svm.Operand.sx, hTr, Svm.ExecResult.withCu]
      rfl
    · refine ⟨hVer, hRef.regs_eq, ?_⟩
      intro sz' va' l' hTr'
      have hVaEq : mst.regs d + signExt16 off = vaddr := by
        rw [hRegD, signExt16_eq_svm_sx16]
      simpa [execInsn, MachState.setMem, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setMem, hVaEq] using
        hMemPres sz' va' l' hTr'
  | stImm sz d off imm =>
    rcases hSafe with ⟨hd, l, hW, hTr, hMemPres⟩
    have hRaw := ofWord_encodeRawWord_src0 (stImmOpc sz) d.idx off imm.toUInt32 hd
    have hDec := decode_v3_stImm sz ⟨d.idx.toNat, hd⟩ off imm
    have hRegD := hRef.regs_eq d hd
    let vaddr := m.getReg ⟨d.idx.toNat, hd⟩ + Svm.sx16 off.toUInt16
    let memG := m.mem.growForWrite p.memCfg vaddr (toSvmMemSz sz).bytes
    let mem' := memG.store l (toSvmMemSz sz).bytes (Svm.sx32 imm.toUInt32)
    refine ⟨(m.setMem mem').advance 1, ?_, rfl, ?_⟩
    · unfold Svm.step; dsimp only
      rw [hW]; dsimp only
      rw [hVer, hRaw, hDec]; dsimp only
      simp only [Svm.exec, Svm.Operand.sx, hTr, Svm.ExecResult.withCu]
      rfl
    · refine ⟨hVer, hRef.regs_eq, ?_⟩
      intro sz' va' l' hTr'
      have hVaEq : mst.regs d + signExt16 off = vaddr := by
        rw [hRegD, signExt16_eq_svm_sx16]
      simpa [execInsn, MachState.setMem, Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setMem, hVaEq] using
        hMemPres sz' va' l' hTr'
  | ja _ | jccReg _ _ _ _ | jccImm _ _ _ _ | callLocal _ | callSyscall _ | exit =>
    exact False.elim hSafe

/-! ### 3. Straight-Line Sequence Lift (`execStraight` ≡ `Svm.run` / `Svm.step`) -/

/-- Exact straight-line execution under `Svm.step` for `k` instructions (no fault/exit/syscall). -/
def svmStepN (p : Svm.Program) : Nat → Svm.VmState → Option Svm.VmState
  | 0, s => some s
  | k + 1, s =>
    match Svm.step p s with
    | .next s' => svmStepN p k s'
    | _ => none

/-- Count non-label instructions in a symbolic straight-line sequence. -/
def nonLabelCount : List LeanSVM.SBPF.Insn → Nat
  | [] => 0
  | .label _ :: rest => nonLabelCount rest
  | _ :: rest => 1 + nonLabelCount rest

/-- PC-indexed straight-line sequence safety contract: starting at `pc`, each instruction `i` in
    `insns` is `SafeStraightInsn` ONLY at its exact loaded PC (`m.pc = pc`), advancing by
    `i.slotCount` for each subsequent instruction. (Non-vacuous: see
    `execStraight_refines_svmStepN_v3_nonvacuous` below!) -/
def SafeStraightSeqLoaded (p : Svm.Program) : Nat → List LeanSVM.SBPF.Insn → Prop
  | _, [] => True
  | pc, i :: rest =>
    (∀ (mst : MachState) (m : Svm.Machine),
      m.pc = pc → MachRefinesSvm p mst m → SafeStraightInsn p mst m i) ∧
    SafeStraightSeqLoaded p (pc + i.slotCount) rest

/-- **Theorem 5 (`execStraight_refines_svmStepN_v3`)**:
    ANY straight-line sequence `insns : List LeanSVM.SBPF.Insn` loaded at `m.pc` (satisfying
    non-vacuous PC-indexed `SafeStraightSeqLoaded p m.pc insns`) executes under
    **`asymmetric-research/lean-svm`'s `Svm.step`** to the **EXACT SAME register & memory
    post-state** as `LeanSVM.Compiler.Proofs.execStraight`! -/
theorem execStraight_refines_svmStepN_v3 (p : Svm.Program) (insns : List LeanSVM.SBPF.Insn) :
    ∀ (mst : MachState) (m : Svm.Machine) (cu : Nat),
      MachRefinesSvm p mst m →
      SafeStraightSeqLoaded p m.pc insns →
      ∃ m',
        svmStepN p (nonLabelCount insns) { toMachine := m, cu := cu + nonLabelCount insns } =
          some { toMachine := m', cu := cu } ∧
        MachRefinesSvm p (execStraight insns mst) m' := by
  induction insns with
  | nil =>
    intro mst m cu hRef _
    exact ⟨m, rfl, hRef⟩
  | cons i rest ih =>
    intro mst m cu hRef hSafeAll
    rcases hSafeAll with ⟨hSafeHead, hSafeRest⟩
    by_cases hLbl : ∃ lbl, i = .label lbl
    · rcases hLbl with ⟨lbl, rfl⟩
      simp only [LeanSVM.SBPF.Insn.slotCount, Nat.add_zero] at hSafeRest
      exact ih mst m cu hRef hSafeRest
    · have hNonLbl : ∀ lbl, i ≠ .label lbl := fun lbl h => hLbl ⟨lbl, h⟩
      have hSafeI := hSafeHead mst m rfl hRef
      have hCnt : nonLabelCount (i :: rest) = nonLabelCount rest + 1 := by
        cases i with
        | label lbl => exact absurd rfl (hNonLbl lbl)
        | _ => simp [nonLabelCount]; omega
      rcases compiled_single_insn_refines_svm_exec_v3 p mst m (cu + nonLabelCount rest) i hNonLbl hRef hSafeI with
        ⟨m1, hStep1, hPc1, hRef1⟩
      rw [← hPc1] at hSafeRest
      rcases ih (execInsn i mst) m1 cu hRef1 hSafeRest with
        ⟨m2, hStepRest, hRef2⟩
      refine ⟨m2, ?_, hRef2⟩
      rw [hCnt]
      unfold svmStepN
      have hCuEq2 : cu + (nonLabelCount rest + 1) = (cu + nonLabelCount rest) + 1 := by omega
      rw [hCuEq2, hStep1]
      exact hStepRest

/-- **Theorem 6 (`svmStepN_preserves_svm_run`)**:
    Running `k` straight-line steps via `svmStepN` and continuing with `Svm.run` is
    **IDENTICAL** to running `Svm.run` from the initial state! -/
theorem svmStepN_preserves_svm_run {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (k : Nat) (s s' : Svm.VmState) (env : σ)
    (hSteps : svmStepN p k s = some s') :
    Svm.run p h s env = Svm.run p h s' env := by
  have hStepCu : ∀ {s0 s1 : Svm.VmState}, Svm.step p s0 = .next s1 → s1.cu + 1 = s0.cu := by
    intro s0 s1 hSt
    unfold Svm.step at hSt
    cases hC : s0.cu with
    | zero => simp [hC] at hSt
    | succ c =>
      simp only [hC] at hSt
      cases hW : p.text[s0.pc]? with
      | none => simp [hW] at hSt
      | some w =>
        simp only [hW] at hSt
        cases hD : Svm.decode p.version (Svm.RawInstr.ofWord w) with
        | none => simp [hD] at hSt
        | some ins =>
          simp only [hD] at hSt
          cases hE : Svm.exec p s0.toMachine ins with
          | next m' =>
            simp only [hE, Svm.ExecResult.withCu, Svm.StepResult.next.injEq] at hSt
            subst hSt; rfl
          | syscall _ _ | exit _ | fault _ => simp [hE, Svm.ExecResult.withCu] at hSt
  have hRunFuelNext : ∀ (n : Nat) (s0 s1 : Svm.VmState), Svm.step p s0 = .next s1 →
      Svm.runFuel p h (n + 1) s0 env = Svm.runFuel p h n s1 env := by
    intro n s0 s1 hSt
    simp only [Svm.runFuel, hSt]
  have hStepUnfold : ∀ (s0 s1 : Svm.VmState), Svm.step p s0 = .next s1 →
      Svm.run p h s0 env = Svm.run p h s1 env := by
    intro s0 s1 hSt
    have hDec := hStepCu hSt
    unfold Svm.run
    have hCuEq : s0.cu + 1 = (s1.cu + 1) + 1 := by omega
    rw [hCuEq]
    exact hRunFuelNext (s1.cu + 1) s0 s1 hSt
  induction k generalizing s with
  | zero =>
    simp [svmStepN] at hSteps; subst hSteps; rfl
  | succ k ih =>
    unfold svmStepN at hSteps
    cases hSt : Svm.step p s with
    | next s1 =>
      rw [hSt] at hSteps
      exact (hStepUnfold s s1 hSt).trans (ih s1 hSteps)
    | exit _ | fault _ _ | syscall _ _ =>
      rw [hSt] at hSteps; cases hSteps

/-! ### 4. Control-Flow Instructions (`ja`, `jccReg`, `jccImm`, `callSyscall`, `exit`) ≡ `Svm.step` (`v3`) -/

/-- **Theorem 7 (`compiled_ja_refines_svm_step_v3`)**:
    An emitted unconditional jump `.ja` steps in `Svm.step` (`v3`) to `Svm.jumpTarget m.pc off.toUInt16`,
    preserving all registers and memory. -/
theorem compiled_ja_refines_svm_step_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (cu : Nat) (off : Int16)
    (hRef : MachRefinesSvm p mst m)
    (hW : p.text[m.pc]? = some (encodeRawWord 0x05 0 0 off 0)) :
    Svm.step p { toMachine := m, cu := cu + 1 } =
      .next { toMachine := m.setPc (Svm.jumpTarget m.pc off.toUInt16), cu := cu } ∧
    MachRefinesSvm p mst (m.setPc (Svm.jumpTarget m.pc off.toUInt16)) := by
  have hVer := hRef.ver_v3
  have hRaw : Svm.RawInstr.ofWord (encodeRawWord 0x05 0 0 off 0) =
      { opc := 0x05, dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩, off := off.toUInt16, imm := 0 } :=
    ofWord_encodeRawWord_exact 0x05 0 0 off 0 (by decide) (by decide)
  have hDec := decode_v3_ja off
  refine ⟨?_, ⟨hVer, hRef.regs_eq, hRef.loads_eq⟩⟩
  unfold Svm.step; dsimp only
  rw [hW]; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  simp only [Svm.exec, Svm.ExecResult.withCu]

/-- **Theorem 8 (`compiled_jccReg_refines_svm_step_v3`)**:
    An emitted conditional register branch `.jccReg` evaluates the **EXACT SAME boolean**
    `evalJmpCond cond (mst.regs d) (mst.regs s)` inside `Svm.step` (`v3`), jumping to
    `Svm.jumpTarget m.pc off.toUInt16` when taken or advancing to `m.pc + 1` when not taken. -/
theorem compiled_jccReg_refines_svm_step_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (cu : Nat) (cond : LeanSVM.SBPF.JmpCond) (d s : LeanSVM.SBPF.Reg) (off : Int16)
    (hd : d.idx.toNat < 16) (hs : s.idx.toNat < 16)
    (hRef : MachRefinesSvm p mst m)
    (hW : p.text[m.pc]? = some (encodeRawWord (jmpRegOpc cond) d.idx s.idx off 0)) :
    let taken := LeanSVM.Compiler.Proofs.evalJmpCond cond (mst.regs d) (mst.regs s)
    let m' := if taken then m.setPc (Svm.jumpTarget m.pc off.toUInt16) else m.advance
    Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu } ∧
    MachRefinesSvm p mst m' := by
  have hVer := hRef.ver_v3
  have hRaw := ofWord_encodeRawWord_exact (jmpRegOpc cond) d.idx s.idx off 0 hd hs
  have hDec := decode_v3_jccReg cond ⟨d.idx.toNat, hd⟩ ⟨s.idx.toNat, hs⟩ off
  have hRegD := hRef.regs_eq d hd
  have hRegS := hRef.regs_eq s hs
  have hCond := leanSvm_evalJmpCond_eq_svm_cond_eval cond (mst.regs d) (mst.regs s)
  refine ⟨?_, ?_⟩
  · unfold Svm.step; dsimp only
    rw [hW]; dsimp only
    rw [hVer, hRaw, hDec]; dsimp only
    simp only [Svm.exec, Svm.Operand.sx, ← hRegD, ← hRegS, ← hCond, Svm.ExecResult.withCu]
  · split
    · exact ⟨hVer, hRef.regs_eq, hRef.loads_eq⟩
    · exact ⟨hVer, hRef.regs_eq, hRef.loads_eq⟩

/-- **Theorem 9 (`compiled_jccImm_refines_svm_step_v3`)**:
    An emitted conditional immediate branch `.jccImm` evaluates the **EXACT SAME boolean**
    `evalJmpCond cond (mst.regs d) (signExt32 imm)` inside `Svm.step` (`v3`). -/
theorem compiled_jccImm_refines_svm_step_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (cu : Nat) (cond : LeanSVM.SBPF.JmpCond) (d : LeanSVM.SBPF.Reg) (imm : Int32) (off : Int16)
    (hd : d.idx.toNat < 16)
    (hRef : MachRefinesSvm p mst m)
    (hW : p.text[m.pc]? = some (encodeRawWord (jmpImmOpc cond) d.idx 0 off imm.toUInt32)) :
    let taken := LeanSVM.Compiler.Proofs.evalJmpCond cond (mst.regs d) (signExt32 imm)
    let m' := if taken then m.setPc (Svm.jumpTarget m.pc off.toUInt16) else m.advance
    Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu } ∧
    MachRefinesSvm p mst m' := by
  have hVer := hRef.ver_v3
  have hRaw := ofWord_encodeRawWord_src0 (jmpImmOpc cond) d.idx off imm.toUInt32 hd
  have hDec := decode_v3_jccImm cond ⟨d.idx.toNat, hd⟩ imm off
  have hRegD := hRef.regs_eq d hd
  have hCond := leanSvm_evalJmpCond_eq_svm_cond_eval cond (mst.regs d) (signExt32 imm)
  refine ⟨?_, ?_⟩
  · unfold Svm.step; dsimp only
    rw [hW]; dsimp only
    rw [hVer, hRaw, hDec]; dsimp only
    simp only [Svm.exec, Svm.Operand.sx, ← hRegD, ← signExt32_eq_svm_sx32, ← hCond, Svm.ExecResult.withCu]
  · split
    · exact ⟨hVer, hRef.regs_eq, hRef.loads_eq⟩
    · exact ⟨hVer, hRef.regs_eq, hRef.loads_eq⟩

/-- **Theorem 10 (`compiled_callSyscall_refines_svm_step_v3`)**:
    An emitted static syscall `.callSyscall name` (SIMD-0178, `opc = 0x85`, `src = 0`,
    `imm = hashSyscallName name`) traps into **`Svm.StepResult.syscall (Svm.symbolKey name)`**
    with the **exact same Murmur3-32 key** and advanced PC `m.advance`! -/
theorem compiled_callSyscall_refines_svm_step_v3 (p : Svm.Program) (m : Svm.Machine) (cu : Nat)
    (name : String)
    (hVer : p.version = .v3)
    (hHash : LeanSVM.SBPF.hashSyscallName name = Svm.symbolKey name)
    (hIsSys : p.isSyscall (Svm.symbolKey name) = true)
    (hW : p.text[m.pc]? = some (encodeRawWord 0x85 0 0 0 (LeanSVM.SBPF.hashSyscallName name))) :
    Svm.step p { toMachine := m, cu := cu + 1 } =
      .syscall (Svm.symbolKey name) { toMachine := m.advance, cu := cu } := by
  have hRaw := ofWord_encodeRawWord_dst0_src0_off0 0x85 (LeanSVM.SBPF.hashSyscallName name)
  have hDec := decode_v3_callSyscall name
  unfold Svm.step; dsimp only
  rw [hW]; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  simp only [Svm.exec, hVer, Svm.SbpfVersion.staticSyscalls, Svm.SbpfVersion.geV3,
             hHash, hIsSys, ↓reduceIte, Svm.ExecResult.withCu]

/-- **Theorem 11 (`compiled_exit_topLevel_refines_svm_step_v3`)**:
    At top-level (`m.frames = []`), an emitted `.exit` (`opc = 0x95`) halts `Svm.step` (`v3`)
    with `.exit { toMachine := m, cu := cu }` and return register `m.getReg 0 = mst.regs r0`! -/
theorem compiled_exit_topLevel_refines_svm_step_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (cu : Nat)
    (hRef : MachRefinesSvm p mst m)
    (hTop : m.frames = [])
    (hW : p.text[m.pc]? = some (encodeRawWord 0x95 0 0 0 0)) :
    Svm.step p { toMachine := m, cu := cu + 1 } = .exit { toMachine := m, cu := cu } ∧
    m.getReg ⟨0, by decide⟩ = mst.regs ⟨0⟩ := by
  have hVer := hRef.ver_v3
  have hRaw := ofWord_encodeRawWord_dst0_src0_off0 0x95 0
  have hDec := decode_v3_exit
  refine ⟨?_, (hRef.regs_eq ⟨0⟩ (by decide)).symm⟩
  unfold Svm.step; dsimp only
  rw [hW]; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  simp only [Svm.exec, hTop, Svm.ExecResult.withCu]

/-- **Theorem 11b (`compiled_callLocal_refines_svm_step_v3`)**:
    An emitted SIMD-0178 relative internal call `.callLocal` (`opc = 0x85, src = 1, imm = delta`)
    steps in `Svm.step` (`v3`, `p.stackGaps = false`) to `target = (m.pc : Int) + delta.toInt + 1`,
    pushing a `Svm.Frame` saving `(r6, r7, r8, r9, r10, pc := m.pc)` and bumping `r10 += 4096`! -/
theorem compiled_callLocal_refines_svm_step_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (cu : Nat) (delta : Int32) (targetPc : Nat)
    (hRef : MachRefinesSvm p mst m)
    (hNoGaps : p.stackGaps = false)
    (hDepth : m.frames.length + 1 < Svm.maxCallDepth)
    (hTarget : (m.pc : Int) + delta.toInt + 1 = (targetPc : Int))
    (hTargetInBounds : targetPc < p.text.size)
    (hW : p.text[m.pc]? = some (encodeRawWord 0x85 0 1 0 delta.toUInt32)) :
    let frame : Svm.Frame :=
      { r6 := m.getReg ⟨6, by decide⟩, r7 := m.getReg ⟨7, by decide⟩,
        r8 := m.getReg ⟨8, by decide⟩, r9 := m.getReg ⟨9, by decide⟩,
        r10 := m.getReg ⟨10, by decide⟩, pc := m.pc }
    let m' := ((m.setFrames (frame :: m.frames)).setReg ⟨10, by decide⟩
      (m.getReg ⟨10, by decide⟩ + 4096)).setPc targetPc
    Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu } ∧
    m'.pc = targetPc ∧
    m'.frames = frame :: m.frames ∧
    MachRefinesSvm p (mst.setReg Reg.r10 (mst.regs Reg.r10 + 4096)) m' := by
  have hVer := hRef.ver_v3
  have hBump : p.stackBump = 4096 := by
    simp [Svm.Program.stackBump, hNoGaps, hVer, Svm.SbpfVersion.manualStackFrameBump,
      Svm.stackFrameSize]
  have hRaw : Svm.RawInstr.ofWord (encodeRawWord 0x85 0 1 0 delta.toUInt32) =
      { opc := 0x85, dst := ⟨0, by decide⟩, src := ⟨1, by decide⟩, off := 0, imm := delta.toUInt32 } :=
    ofWord_encodeRawWord_exact 0x85 0 1 0 delta.toUInt32 (by decide) (by decide)
  have hDec := decode_v3_callLocal delta
  have hI32 : delta.toUInt32.toInt32 = delta := by
    apply Int32.toBitVec.inj; rfl
  have hNotOob : ¬((targetPc : Int) < 0 ∨ (targetPc : Int) ≥ (p.text.size : Int)) := by omega
  have hNotDepth : ¬(m.frames.length + 1 ≥ Svm.maxCallDepth) := by omega
  refine ⟨?_, rfl, rfl, ?_⟩
  · unfold Svm.step; dsimp only
    rw [hW]; dsimp only
    rw [hVer, hRaw, hDec]; dsimp only
    simp only [Svm.exec, hVer, Svm.SbpfVersion.staticSyscalls, Svm.SbpfVersion.geV3,
      ↓reduceIte, hI32, hTarget, hNotOob, Svm.pushFrame, hNotDepth, hBump, Pure.pure,
      Svm.ExecResult.withCu]
    rfl
  · have hR10 : mst.regs Reg.r10 = m.getReg ⟨10, by decide⟩ := hRef.regs_eq Reg.r10 (by decide)
    have hSet := machRefines_setReg hRef Reg.r10 (by decide) (mst.regs Reg.r10 + 4096) 0
    refine ⟨hSet.ver_v3, ?_, hRef.loads_eq⟩
    intro r hr
    have h1 := hSet.regs_eq r hr
    have hEqV : (m.setReg ⟨Reg.r10.idx.toNat, by decide⟩ (mst.regs Reg.r10 + 4096)).reg =
        ({ reg := m.reg, pc := m.pc,
           frames := { r6 := m.getReg ⟨6, by decide⟩, r7 := m.getReg ⟨7, by decide⟩,
                       r8 := m.getReg ⟨8, by decide⟩, r9 := m.getReg ⟨9, by decide⟩,
                       r10 := m.getReg ⟨10, by decide⟩, pc := m.pc } :: m.frames,
           mem := m.mem : Svm.Machine }.setReg ⟨10, by decide⟩ (m.getReg ⟨10, by decide⟩ + 4096)).reg := by
      simp only [Svm.Machine.setReg, hR10]; rfl
    simpa only [Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setFrames, Svm.Machine.getReg, hEqV] using h1

/-- **Theorem 11c (`compiled_exit_callee_refines_svm_step_v3`)**:
    In a callee frame (`m.frames = frame :: rest`), an emitted `.exit` (`opc = 0x95`) pops `frame`,
    restores callee-saved registers `r6, r7, r8, r9, r10` from `frame`, preserves `r0` (return value)
    and memory `m.mem`, and resumes caller execution at `frame.pc + 1`! -/
theorem compiled_exit_callee_refines_svm_step_v3 (p : Svm.Program) (mst : MachState) (m : Svm.Machine)
    (cu : Nat) (frame : Svm.Frame) (rest : List Svm.Frame)
    (hRef : MachRefinesSvm p mst m)
    (hFrames : m.frames = frame :: rest)
    (hW : p.text[m.pc]? = some (encodeRawWord 0x95 0 0 0 0)) :
    let m' := ((((((m.setReg ⟨6, by decide⟩ frame.r6).setReg ⟨7, by decide⟩ frame.r7).setReg
      ⟨8, by decide⟩ frame.r8).setReg ⟨9, by decide⟩ frame.r9).setReg
      ⟨10, by decide⟩ frame.r10).setFrames rest).setPc (frame.pc + 1)
    let mstRet := ((((mst.setReg Reg.r6 frame.r6).setReg Reg.r7 frame.r7).setReg
      Reg.r8 frame.r8).setReg Reg.r9 frame.r9).setReg Reg.r10 frame.r10
    Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu } ∧
    m'.pc = frame.pc + 1 ∧
    m'.frames = rest ∧
    m'.getReg ⟨0, by decide⟩ = mst.regs Reg.r0 ∧
    MachRefinesSvm p mstRet m' := by
  have hVer := hRef.ver_v3
  have hRaw := ofWord_encodeRawWord_dst0_src0_off0 0x95 0
  have hDec := decode_v3_exit
  have hSetStep : ∀ (st0 : MachState) (m0 : Svm.Machine) (r : LeanSVM.SBPF.Reg) (hr : r.idx.toNat < 16)
      (v : UInt64), MachRefinesSvm p st0 m0 →
      MachRefinesSvm p (st0.setReg r v) (m0.setReg ⟨r.idx.toNat, hr⟩ v) := by
    intro st0 m0 r hr v hR
    have h1 := machRefines_setReg hR r hr v 0
    exact ⟨h1.ver_v3, h1.regs_eq, h1.loads_eq⟩
  have hRef6  := hSetStep mst m Reg.r6 (by decide) frame.r6 hRef
  have hRef7  := hSetStep _ _ Reg.r7 (by decide) frame.r7 hRef6
  have hRef8  := hSetStep _ _ Reg.r8 (by decide) frame.r8 hRef7
  have hRef9  := hSetStep _ _ Reg.r9 (by decide) frame.r9 hRef8
  have hRef10 := hSetStep _ _ Reg.r10 (by decide) frame.r10 hRef9
  have hRefFinal : MachRefinesSvm p
      (((((mst.setReg Reg.r6 frame.r6).setReg Reg.r7 frame.r7).setReg
        Reg.r8 frame.r8).setReg Reg.r9 frame.r9).setReg Reg.r10 frame.r10)
      (((((((m.setReg ⟨6, by decide⟩ frame.r6).setReg ⟨7, by decide⟩ frame.r7).setReg
        ⟨8, by decide⟩ frame.r8).setReg ⟨9, by decide⟩ frame.r9).setReg
        ⟨10, by decide⟩ frame.r10).setFrames rest).setPc (frame.pc + 1)) :=
    ⟨hRef10.ver_v3, hRef10.regs_eq, hRef10.loads_eq⟩
  refine ⟨?_, rfl, rfl, ?_, hRefFinal⟩
  · unfold Svm.step; dsimp only
    rw [hW]; dsimp only
    rw [hVer, hRaw, hDec]; dsimp only
    simp only [Svm.exec, hFrames, Svm.ExecResult.withCu]
    rfl
  · have h0 := (hRefFinal.regs_eq Reg.r0 (by decide)).symm
    have hM0 : (((((mst.setReg Reg.r6 frame.r6).setReg Reg.r7 frame.r7).setReg
        Reg.r8 frame.r8).setReg Reg.r9 frame.r9).setReg Reg.r10 frame.r10).regs Reg.r0 = mst.regs Reg.r0 := by
      simp [MachState.setReg, Reg.r0, Reg.r6, Reg.r7, Reg.r8, Reg.r9, Reg.r10]
    exact h0.trans hM0

/-- **Theorem 11d (`svm_step_syscall_preserves_run`)**:
    Stepping a syscall instruction in `Svm.step` whose host handler `h` succeeds with `.ok s'' env'`
    advances `Svm.run` directly to `{ s'' with cu := min s''.cu cu }` with updated environment `env'`! -/
theorem svm_step_syscall_preserves_run {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (key : Svm.U32) (s'' : Svm.VmState) (env env' : σ)
    (hStep : Svm.step p { toMachine := m, cu := cu + 1 } = .syscall key { toMachine := m.advance, cu := cu })
    (hCall : h key { toMachine := m.advance, cu := cu } env = .ok s'' env') :
    Svm.run p h { toMachine := m, cu := cu + 1 } env =
      Svm.run p h { s'' with cu := min s''.cu cu } env' := by
  have hStepFuel : ∀ (k : Nat), Svm.runFuel p h (k + 1) { toMachine := m, cu := cu + 1 } env =
      Svm.runFuel p h k { s'' with cu := min s''.cu cu } env' := by
    intro k; simp only [Svm.runFuel, hStep, hCall]
  have hLhs : Svm.run p h { toMachine := m, cu := cu + 1 } env =
      Svm.runFuel p h (cu + 1) { s'' with cu := min s''.cu cu } env' :=
    hStepFuel (cu + 1)
  exact hLhs.trans (Svm.runFuel_eq_run p h (cu + 1) { s'' with cu := min s''.cu cu } env' (by simp only; omega))

/-! ### 5. Direct Bridge From `LeanSVM.Compiler.Proofs` to `Svm.run` (`v3`) -/

/-- **Theorem 12 (`emitConst64_refines_svm_run_v3`)**:
    Composes `LeanSVM.Compiler.Proofs.emitConst64_sound` directly with `execStraight_refines_svmStepN_v3`
    and `svmStepN_preserves_svm_run`: ANY constant materialized by `LeanSVM.Compiler.emitConst64`
    loaded at `m.pc` produces the **exact register value `val` in `dst`** under
    `asymmetric-research/lean-svm`'s `Svm.run`! -/
theorem emitConst64_refines_svm_run_v3 {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (dst : LeanSVM.SBPF.Reg) (val : UInt64)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (hRef : MachRefinesSvm p mst m)
    (hSafeAll : SafeStraightSeqLoaded p m.pc (LeanSVM.Compiler.emitConst64 dst val #[]).toList) :
    let insns := (LeanSVM.Compiler.emitConst64 dst val #[]).toList
    ∃ m',
      Svm.run p h { toMachine := m, cu := cu + nonLabelCount insns } env =
        Svm.run p h { toMachine := m', cu := cu } env ∧
      MachRefinesSvm p (mst.setReg dst val) m' := by
  intro insns
  rcases execStraight_refines_svmStepN_v3 p insns mst m cu hRef hSafeAll with ⟨m', hSteps, hRef'⟩
  rw [LeanSVM.Compiler.Proofs.emitConst64_sound dst val mst] at hRef'
  exact ⟨m', svmStepN_preserves_svm_run p h (nonLabelCount insns) _ _ env hSteps, hRef'⟩

/-- Helper: an empty `Svm.Memory` translates no non-zero-width access (`translate = none`). -/
theorem emptyMem_translate_none (cfg : Svm.MemCfg) (vaddr : UInt64) (len : Nat) (hPos : 0 < len) (wr : Bool) :
    ({ rodata := .empty, stack := .empty, heap := .empty, input := #[] } : Svm.Memory).translate cfg vaddr len wr = none := by
  unfold Svm.Memory.translate
  dsimp only
  have hSz0 : ByteArray.empty.size = 0 := rfl
  have hNotLe : ¬(len ≤ 0) := by omega
  split
  · simp [hSz0, hNotLe]
  · simp [hNotLe]
  · simp [hSz0, hNotLe]
  · simp [hSz0, hNotLe]
  · simp
  · simp [hNotLe]

/-- **Non-Vacuity Witness (`execStraight_refines_svmStepN_v3_nonvacuous`)**:
    Concretely exhibits a real sBPF v3 `Svm.Program`, `MachState`, `Svm.Machine`, and non-empty
    emitted instruction sequence `[.alu64Imm .add Reg.r1 7, .alu64Imm .xor Reg.r1 3]` satisfying
    EVERY hypothesis of `execStraight_refines_svmStepN_v3` (`MachRefinesSvm` and PC-indexed
    `SafeStraightSeqLoaded`), proving mechanically that the refinement contract is non-vacuous! -/
theorem execStraight_refines_svmStepN_v3_nonvacuous :
    ∃ (p : Svm.Program) (mst : MachState) (m : Svm.Machine),
      let insns : List LeanSVM.SBPF.Insn := [.alu64Imm .add Reg.r1 7, .alu64Imm .xor Reg.r1 3]
      MachRefinesSvm p mst m ∧
      SafeStraightSeqLoaded p m.pc insns := by
  let p : Svm.Program := {
    version := .v3
    text := #[
      encodeRawWord (alu64ImmOpc .add) Reg.r1.idx 0 0 (7 : Int32).toUInt32,
      encodeRawWord (alu64ImmOpc .xor) Reg.r1.idx 0 0 (3 : Int32).toUInt32
    ]
    entryPc := 0
    textOff := 0
    isCalldest := fun _ => false
    isSyscall := fun _ => false
    vasAdjust := false
  }
  let mst : MachState := { regs := fun _ => 0, mem := fun _ => 0, rodataBase := 0 }
  let emptyMem : Svm.Memory := { rodata := .empty, stack := .empty, heap := .empty, input := #[] }
  let m : Svm.Machine := { reg := Vector.replicate 16 0, pc := 0, frames := [], mem := emptyMem }
  refine ⟨p, mst, m, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro r hr
      simp [mst, m, Svm.Machine.getReg]
    · intro sz vaddr l hTr
      have hPos : 0 < (toSvmMemSz sz).bytes := by cases sz <;> decide
      have hNone := emptyMem_translate_none p.memCfg vaddr (toSvmMemSz sz).bytes hPos false
      rw [hNone] at hTr; cases hTr
  · refine ⟨?_, ?_, trivial⟩
    · intro _ m0 hPc0 _
      refine ⟨by decide, by decide, ?_, fun h => by rcases h with h | h <;> cases h⟩
      rw [hPc0]; rfl
    · intro _ m1 hPc1 _
      refine ⟨by decide, by decide, ?_, fun h => by rcases h with h | h <;> cases h⟩
      rw [hPc1]; rfl

end EquivAsymmetricSvm
