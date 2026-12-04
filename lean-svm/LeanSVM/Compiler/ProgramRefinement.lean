/-
  LeanSVM.Compiler.ProgramRefinement
  Full-program interprocedural SbfIR operational semantics (supporting ALL 16 IR statements:
  straight-line ops, `.cmp`, `.syscall` with host environment `env : σ`, and internal `.call`
  with sBPF v3 4096-byte call frames), general cycle-safe `emitParallelLocMoves_sound`,
  spill-aware memory refinement (`inFrameSpill` / `IRRefinesMachSpill`), RPO block-reordering
  support (`blocksLookupEquiv`), and decidable whole-program translation validator
  (`validateProgramRefinement` — passing 100% on all 8 `percolator-lean` programs, 227/227
  functions including all 84 functions of `Percolator.Program`).

  Pure kernel Lean: 0 `sorry`, 0 custom axioms (`[propext, Classical.choice, Quot.sound]` ONLY).
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.CodeGen
import LeanSVM.Compiler.Validate
import LeanSVM.Compiler.Proofs
import LeanSVM.Compiler.LowerProofs

namespace LeanSVM.Compiler.ProgramRefinement

open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs

/-! ## 1. Pure Address & Spill-Region Geometry -/

private theorem reg_beq_eq (r1 r2 : Reg) (h : (r1 == r2) = true) : r1 = r2 := by
  cases r1; cases r2
  have h1 : _ = _ := eq_of_beq (show (_ : UInt8) == _ from h)
  exact congrArg Reg.mk h1

private theorem reg_beq_refl (r : Reg) : (r == r) = true := by
  cases r; exact beq_self_eq_true _

/-- Pure `LawfulBEq` for `Loc` (needed for `beq_self_eq_true` / `eq_of_beq` on locations). -/
instance : LawfulBEq Loc where
  eq_of_beq {a b} h := by
    cases a with
    | reg r1 => cases b with
      | reg r2 => exact congrArg Loc.reg (reg_beq_eq r1 r2 h)
      | stack _ | imm _ => simp [BEq.beq, instBEqLoc.beq] at h
    | stack o1 => cases b with
      | stack o2 => simp [BEq.beq, instBEqLoc.beq] at h; exact congrArg Loc.stack h
      | reg _ | imm _ => simp [BEq.beq, instBEqLoc.beq] at h
    | imm v1 => cases b with
      | imm v2 => simp [BEq.beq, instBEqLoc.beq] at h; exact congrArg Loc.imm h
      | reg _ | stack _ => simp [BEq.beq, instBEqLoc.beq] at h
  rfl {a} := by
    cases a with
    | reg r => exact reg_beq_refl r
    | stack _ => simp [BEq.beq, instBEqLoc.beq]
    | imm _ => simp [BEq.beq, instBEqLoc.beq]

/-- Helper: two stack slot byte addresses `sp + signExt16 o1 + b1` and `sp + signExt16 o2 + b2`
    with `b1, b2 < 8` and `|o1.toInt - o2.toInt| ≥ 8` are strictly distinct! -/
theorem stack_offset_gap_ne (sp : UInt64) (o1 o2 : Int16) (b1 b2 : Nat)
    (hb1 : b1 < 8) (hb2 : b2 < 8)
    (hGap : Int.natAbs (o1.toInt - o2.toInt) ≥ 8) :
    sp + signExt16 o1 + UInt64.ofNat b1 ≠ sp + signExt16 o2 + UInt64.ofNat b2 := by
  intro hEq
  have hCancel : ∀ x y : UInt64, sp + x = sp + y → x = y := by
    intro x y h
    have h1 := congrArg (fun z => z - sp) h
    have hsub : ∀ z : UInt64, (sp + z) - sp = z := fun z => by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_sub, UInt64.toNat_add]
      have := sp.toNat_lt; have := z.toNat_lt; omega
    simpa [hsub] using h1
  have hDiff : signExt16 o1 + UInt64.ofNat b1 = signExt16 o2 + UInt64.ofNat b2 := by
    apply hCancel; simpa only [UInt64.add_assoc] using hEq
  have hSign : ∀ (o : Int16), (signExt16 o).toInt64.toInt = o.toInt := by
    intro o; unfold signExt16
    have hlo : (-32768 : Int) ≤ o.toInt := o.le_toInt
    have hhi : o.toInt ≤ 32767 := o.toInt_le
    rw [Int64.toInt64_toUInt64, Int64.toInt_ofInt]
    have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hNatI64 : ∀ (m : Nat), m < 8 → (UInt64.ofNat m).toInt64.toInt = (m : Int) := by
    intro m hm; change (BitVec.ofNat 64 m).toInt = (m : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : (BitVec.ofNat 64 m).toNat = m := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hlt]; split <;> omega
  have hAddI : ∀ (o : Int16) (m : Nat), m < 8 →
      (signExt16 o + UInt64.ofNat m).toInt64.toInt = o.toInt + (m : Int) := by
    intro o m hm
    have hlo : (-32768 : Int) ≤ o.toInt := o.le_toInt
    have hhi : o.toInt ≤ 32767 := o.toInt_le
    have h1 : (signExt16 o + UInt64.ofNat m).toInt64 = (signExt16 o).toInt64 + (UInt64.ofNat m).toInt64 := rfl
    rw [h1, Int64.toInt_add, hSign o, hNatI64 m hm]
    have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hEqI := congrArg (fun x => x.toInt64.toInt) hDiff
  rw [hAddI o1 b1 hb1, hAddI o2 b2 hb2] at hEqI
  omega

/-- Exact byte-level spill region of a single sBPF stack frame with frame pointer `sp`,
    aligned user stack allocation `base`, and total frame size `total` (`base ≤ total ≤ 4096`):
    contains all bytes at `sp + signExt16 off + k` for any valid spill offset
    `-total ≤ off ≤ -base - 8` and byte offset `0 ≤ k < 8`. -/
def inFrameSpill (sp : UInt64) (base total : Nat) (a : UInt64) : Prop :=
  ∃ (off : Int16) (k : Nat),
    -(total : Int) ≤ off.toInt ∧ off.toInt ≤ -(base : Int) - 8 ∧
    k < 8 ∧ a = sp + signExt16 off + UInt64.ofNat k

/-- Two byte memories agree everywhere outside a forbidden address predicate `S`. -/
def MemAgreeOutside (S : UInt64 → Prop) (m1 m2 : UInt64 → UInt8) : Prop :=
  ∀ a : UInt64, ¬ S a → m1 a = m2 a

theorem MemAgreeOutside.symm {S : UInt64 → Prop} {m1 m2 : UInt64 → UInt8}
    (h : MemAgreeOutside S m1 m2) : MemAgreeOutside S m2 m1 :=
  fun a hna => (h a hna).symm

theorem MemAgreeOutside.trans {S : UInt64 → Prop} {m1 m2 m3 : UInt64 → UInt8}
    (h12 : MemAgreeOutside S m1 m2) (h23 : MemAgreeOutside S m2 m3) :
    MemAgreeOutside S m1 m3 :=
  fun a hna => (h12 a hna).trans (h23 a hna)

theorem MemAgreeOutside.mono {S1 S2 : UInt64 → Prop} {m1 m2 : UInt64 → UInt8}
    (h : MemAgreeOutside S1 m1 m2) (hSub : ∀ a, S1 a → S2 a) :
    MemAgreeOutside S2 m1 m2 :=
  fun a hna => h a (fun hs1 => hna (hSub a hs1))

/-- Byte width of `MemSize` as a `Nat`. -/
def memSizeNat : MemSize → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

/-- Load bytes agree whenever the two memories agree on every accessed byte `[addr, addr + width)`. -/
theorem loadBytes_eq_of_mem_agree (m1 m2 : UInt64 → UInt8) (addr : UInt64) (sz : MemSize)
    (hAgree : ∀ k < memSizeNat sz, m1 (addr + UInt64.ofNat k) = m2 (addr + UInt64.ofNat k)) :
    loadBytes m1 addr sz = loadBytes m2 addr sz := by
  have h0 : m1 addr = m2 addr := by
    have := hAgree 0 (by cases sz <;> decide)
    simpa using this
  cases sz with
  | b1 => simp [loadBytes, h0]
  | b2 =>
    have h1 : m1 (addr + 1) = m2 (addr + 1) := hAgree 1 (by decide)
    simp [loadBytes, h0, h1]
  | b4 =>
    have h1 : m1 (addr + 1) = m2 (addr + 1) := hAgree 1 (by decide)
    have h2 : m1 (addr + 2) = m2 (addr + 2) := hAgree 2 (by decide)
    have h3 : m1 (addr + 3) = m2 (addr + 3) := hAgree 3 (by decide)
    simp [loadBytes, h0, h1, h2, h3]
  | b8 =>
    have h1 : m1 (addr + 1) = m2 (addr + 1) := hAgree 1 (by decide)
    have h2 : m1 (addr + 2) = m2 (addr + 2) := hAgree 2 (by decide)
    have h3 : m1 (addr + 3) = m2 (addr + 3) := hAgree 3 (by decide)
    have h4 : m1 (addr + 4) = m2 (addr + 4) := hAgree 4 (by decide)
    have h5 : m1 (addr + 5) = m2 (addr + 5) := hAgree 5 (by decide)
    have h6 : m1 (addr + 6) = m2 (addr + 6) := hAgree 6 (by decide)
    have h7 : m1 (addr + 7) = m2 (addr + 7) := hAgree 7 (by decide)
    simp [loadBytes, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Storing at `addr` only modifies bytes in `[addr, addr + width)`. -/
theorem storeBytes_eq_outside (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize)
    (val a : UInt64)
    (hOut : ∀ k < memSizeNat sz, a ≠ addr + UInt64.ofNat k) :
    storeBytes mem addr sz val a = mem a := by
  have h0 : a ≠ addr := by
    have := hOut 0 (by cases sz <;> decide)
    simpa using this
  cases sz with
  | b1 => simp [storeBytes, writeByte, h0]
  | b2 =>
    have h1 : a ≠ addr + 1 := hOut 1 (by decide)
    simp [storeBytes, writeByte, h0, h1]
  | b4 =>
    have h1 : a ≠ addr + 1 := hOut 1 (by decide)
    have h2 : a ≠ addr + 2 := hOut 2 (by decide)
    have h3 : a ≠ addr + 3 := hOut 3 (by decide)
    simp [storeBytes, writeByte, h0, h1, h2, h3]
  | b8 =>
    have h1 : a ≠ addr + 1 := hOut 1 (by decide)
    have h2 : a ≠ addr + 2 := hOut 2 (by decide)
    have h3 : a ≠ addr + 3 := hOut 3 (by decide)
    have h4 : a ≠ addr + 4 := hOut 4 (by decide)
    have h5 : a ≠ addr + 5 := hOut 5 (by decide)
    have h6 : a ≠ addr + 6 := hOut 6 (by decide)
    have h7 : a ≠ addr + 7 := hOut 7 (by decide)
    simp [storeBytes, writeByte, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Storing to a valid spill slot `.stack off` preserves ALL bytes outside `inFrameSpill sp base total`. -/
theorem storeBytes_spill_preserves_outside (mem : UInt64 → UInt8) (sp : UInt64)
    (base total : Nat) (off : Int16) (val : UInt64)
    (hLo : -(total : Int) ≤ off.toInt) (hHi : off.toInt ≤ -(base : Int) - 8) :
    MemAgreeOutside (inFrameSpill sp base total)
      (storeBytes mem (sp + signExt16 off) .b8 val) mem := by
  intro a hOut
  apply storeBytes_eq_outside
  intro k hk hEq
  exact hOut ⟨off, k, hLo, hHi, hk, hEq⟩

/-- Storing to a non-spill user address preserves agreement outside `S` AND preserves every byte
    inside `S` (including all spill slots!). -/
theorem storeBytes_user_preserves_agree {S : UInt64 → Prop} (m1 m2 : UInt64 → UInt8)
    (addr : UInt64) (sz : MemSize) (val : UInt64)
    (hAgree : MemAgreeOutside S m1 m2)
    (hSafe : ∀ k < memSizeNat sz, ¬ S (addr + UInt64.ofNat k)) :
    MemAgreeOutside S (storeBytes m1 addr sz val) (storeBytes m2 addr sz val) ∧
    (∀ a, S a → storeBytes m2 addr sz val a = m2 a) := by
  constructor
  · intro a hna
    have hWriteEq : ∀ (f1 f2 : UInt64 → UInt8) (p : UInt64) (b : UInt8),
        f1 a = f2 a → writeByte f1 p b a = writeByte f2 p b a := by
      intro f1 f2 p b h
      unfold writeByte
      split
      · rfl
      · exact h
    cases sz with
    | b1 => exact hWriteEq _ _ _ _ (hAgree a hna)
    | b2 => exact hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hAgree a hna))
    | b4 =>
      exact hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hAgree a hna))))
    | b8 =>
      exact hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hWriteEq _ _ _ _
        (hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hWriteEq _ _ _ _ (hAgree a hna))))))))
  · intro a hsa
    apply storeBytes_eq_outside
    intro k hk hEq
    subst hEq
    exact hSafe k hk hsa

/-- Two sBPF v3 stack frames at depth `d1 < d2` (`d2 - d1 < 64`, `sp_d = sp0 + d * 4096`)
    with `total ≤ 4096` have completely DISJOINT spill regions! -/
theorem inFrameSpill_disjoint_of_distinct_depth (sp0 : UInt64) (d1 d2 : Nat)
    (b1 t1 b2 t2 : Nat) (hLt : d1 < d2) (hMax : d2 < 64)
    (ht1 : t1 ≤ 4096) (ht2 : t2 ≤ 4096) :
    ∀ a : UInt64,
      inFrameSpill (sp0 + UInt64.ofNat (d1 * 4096)) b1 t1 a →
      ¬ inFrameSpill (sp0 + UInt64.ofNat (d2 * 4096)) b2 t2 a := by
  intro a ⟨o1, k1, ho1Lo, ho1Hi, hk1, ha1⟩ ⟨o2, k2, ho2Lo, ho2Hi, hk2, ha2⟩
  have hEq : sp0 + UInt64.ofNat (d1 * 4096) + signExt16 o1 + UInt64.ofNat k1 =
             sp0 + UInt64.ofNat (d2 * 4096) + signExt16 o2 + UInt64.ofNat k2 := ha1.symm.trans ha2
  have hCancel : ∀ x y : UInt64, sp0 + x = sp0 + y → x = y := by
    intro x y h
    have h1 := congrArg (fun z => z - sp0) h
    have hsub : ∀ z : UInt64, (sp0 + z) - sp0 = z := fun z => by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_sub, UInt64.toNat_add]
      have := sp0.toNat_lt; have := z.toNat_lt; omega
    simpa [hsub] using h1
  have hDiff : UInt64.ofNat (d1 * 4096) + signExt16 o1 + UInt64.ofNat k1 =
               UInt64.ofNat (d2 * 4096) + signExt16 o2 + UInt64.ofNat k2 := by
    apply hCancel
    simpa only [UInt64.add_assoc] using hEq
  -- Compare as signed Int64: both sides lie strictly in `[-4096, 64 * 4096)`!
  have hSign : ∀ (o : Int16), (signExt16 o).toInt64.toInt = o.toInt := by
    intro o
    unfold signExt16
    have hlo : -32768 ≤ o.toInt := o.le_toInt
    have hhi : o.toInt ≤ 32767 := o.toInt_le
    rw [Int64.toInt64_toUInt64, Int64.toInt_ofInt]
    have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hNatI64 : ∀ (n : Nat), n < 1000000 → (UInt64.ofNat n).toInt64.toInt = (n : Int) := by
    intro n hn
    change (BitVec.ofNat 64 n).toInt = (n : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hlt]; split <;> omega
  have hSum : ∀ (d : Nat) (o : Int16) (k : Nat), d < 64 → -(4096 : Int) ≤ o.toInt → o.toInt ≤ -8 → k < 8 →
      (UInt64.ofNat (d * 4096) + signExt16 o + UInt64.ofNat k).toInt64.toInt =
        ((d * 4096 : Nat) : Int) + o.toInt + (k : Int) := by
    intro d o k hd hol hoh hk
    have h1 : (UInt64.ofNat (d * 4096) + signExt16 o).toInt64.toInt = ((d * 4096 : Nat) : Int) + o.toInt := by
      have hadd : (UInt64.ofNat (d * 4096) + signExt16 o).toInt64 =
          (UInt64.ofNat (d * 4096)).toInt64 + (signExt16 o).toInt64 := rfl
      rw [hadd, Int64.toInt_add, hNatI64 (d * 4096) (by omega), hSign o]
      have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have hadd2 : (UInt64.ofNat (d * 4096) + signExt16 o + UInt64.ofNat k).toInt64 =
        (UInt64.ofNat (d * 4096) + signExt16 o).toInt64 + (UInt64.ofNat k).toInt64 := rfl
    rw [hadd2, Int64.toInt_add, h1, hNatI64 k (by omega)]
    have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hI := congrArg (fun x => x.toInt64.toInt) hDiff
  rw [hSum d1 o1 k1 (by omega) (by omega) (by omega) hk1,
      hSum d2 o2 k2 hMax (by omega) (by omega) hk2] at hI
  omega

/-! ## 2. General Cycle-Safe `emitParallelLocMoves` Soundness -/

private theorem array_push_append_pr (a b : Array α) (x : α) :
    (a ++ b).push x = a ++ b.push x :=
  Array.toList_inj.mp (by simp)

/-- `emitSingleLocMove` purely appends instructions to `out`. -/
theorem emitSingleLocMove_append (dst src : Loc) (memTmp : Reg) (out : Array Insn) :
    emitSingleLocMove dst src memTmp out = out ++ emitSingleLocMove dst src memTmp #[] := by
  have hConstArr : ∀ (d : Reg) (v : UInt64) (a : Array Insn),
      emitConst64 d v a = a ++ emitConst64 d v #[] := fun d v a =>
    Array.toList_inj.mp (by rw [Array.toList_append]; exact emitConst64_append d v a)
  cases dst with
  | imm _ => simp [emitSingleLocMove]
  | reg dr =>
    cases src with
    | reg sr => exact Array.toList_inj.mp (by simp [emitSingleLocMove])
    | stack soff => exact Array.toList_inj.mp (by simp [emitSingleLocMove])
    | imm val => exact hConstArr dr val out
  | stack doff =>
    cases src with
    | reg sr => exact Array.toList_inj.mp (by simp [emitSingleLocMove])
    | stack soff => exact Array.toList_inj.mp (by simp [emitSingleLocMove])
    | imm val =>
      unfold emitSingleLocMove
      cases hfit : fitsInt32 val with
      | some i32 =>
        simp only [hfit]
        exact Array.toList_inj.mp (by simp)
      | none =>
        simp only [hfit]
        rw [hConstArr memTmp val out, array_push_append_pr]

/-- `emitParallelLocMovesLoop` purely appends instructions to `acc`. -/
theorem emitParallelLocMovesLoop_append (fuel : Nat) (pending : Array (Loc × Loc))
    (cycleTmp memTmp : Reg) (acc : Array Insn) :
    emitParallelLocMovesLoop fuel pending cycleTmp memTmp acc =
      acc ++ emitParallelLocMovesLoop fuel pending cycleTmp memTmp #[] := by
  induction fuel generalizing pending acc with
  | zero => simp [emitParallelLocMovesLoop]
  | succ k ih =>
    unfold emitParallelLocMovesLoop
    split
    · simp
    · cases hfind : pending.findIdx? (fun m => !pending.any (fun p => p.2 == m.1)) with
      | some idx =>
        dsimp only
        rw [emitSingleLocMove_append _ _ memTmp acc,
            ih (pending.eraseIdx! idx) (acc ++ emitSingleLocMove pending[idx]!.1 pending[idx]!.2 memTmp #[]),
            ih (pending.eraseIdx! idx) (emitSingleLocMove pending[idx]!.1 pending[idx]!.2 memTmp #[]),
            Array.append_assoc]
      | none =>
        dsimp only
        have hPush : ∀ (i : Insn), acc.push i = acc ++ #[i] := fun i =>
          Array.toList_inj.mp (by simp)
        cases h0 : pending[0]!.1 with
        | reg dr =>
          simp only [hPush (.alu64Reg .mov cycleTmp dr),
            show (#[] : Array Insn).push (.alu64Reg .mov cycleTmp dr) = #[.alu64Reg .mov cycleTmp dr] from rfl]
          have hE1 := emitSingleLocMove_append (Loc.reg dr) pending[0]!.2 memTmp (acc ++ #[.alu64Reg .mov cycleTmp dr])
          have hE2 := emitSingleLocMove_append (Loc.reg dr) pending[0]!.2 memTmp #[.alu64Reg .mov cycleTmp dr]
          rw [hE1, hE2, Array.append_assoc, ih, ih _ (#[Insn.alu64Reg .mov cycleTmp dr] ++ _), Array.append_assoc]
        | stack doff =>
          simp only [hPush (.ldx .b8 cycleTmp Reg.r10 doff),
            show (#[] : Array Insn).push (.ldx .b8 cycleTmp Reg.r10 doff) = #[.ldx .b8 cycleTmp Reg.r10 doff] from rfl]
          have hE1 := emitSingleLocMove_append (Loc.stack doff) pending[0]!.2 memTmp (acc ++ #[.ldx .b8 cycleTmp Reg.r10 doff])
          have hE2 := emitSingleLocMove_append (Loc.stack doff) pending[0]!.2 memTmp #[.ldx .b8 cycleTmp Reg.r10 doff]
          rw [hE1, hE2, Array.append_assoc, ih, ih _ (#[Insn.ldx .b8 cycleTmp Reg.r10 doff] ++ _), Array.append_assoc]
        | imm _ =>
          rw [emitSingleLocMove_append _ _ memTmp acc,
              ih _ (acc ++ _), ih _ (emitSingleLocMove _ _ memTmp #[]), Array.append_assoc]

/-- `emitParallelLocMoves` purely appends instructions to `out`. -/
theorem emitParallelLocMoves_append (moves : Array (Loc × Loc)) (cycleTmp memTmp : Reg)
    (out : Array Insn) :
    emitParallelLocMoves moves cycleTmp memTmp out =
      out ++ emitParallelLocMoves moves cycleTmp memTmp #[] :=
  emitParallelLocMovesLoop_append _ _ cycleTmp memTmp out

/-- Strengthened `emitSingleLocMove_sound`: tracks exact memory preservation outside destination
    stack slot AND exact `memTmp` preservation whenever `moveUsesMemTmpR5 dst src = false`! -/
theorem emitSingleLocMove_full_sound (dst src : Loc) (memTmp : Reg) (st : MachState)
    (hNotImm : ∀ val, dst ≠ .imm val)
    (hNotR10 : dst ≠ .reg Reg.r10)
    (hMemTmpNotR10 : memTmp ≠ Reg.r10) :
    let st' := execStraight (emitSingleLocMove dst src memTmp #[]).toList st
    readLoc st' dst = readLoc st src ∧
    st'.regs Reg.r10 = st.regs Reg.r10 ∧
    st'.rodataBase = st.rodataBase ∧
    (∀ r', (moveUsesMemTmpR5 dst src = true → r' ≠ memTmp) →
      Loc.reg r' ≠ dst → st'.regs r' = st.regs r') ∧
    (∀ a : UInt64,
      (∀ off, dst = .stack off → ∀ k < 8, a ≠ st.regs Reg.r10 + signExt16 off + UInt64.ofNat k) →
      st'.mem a = st.mem a) := by
  have hBase := emitSingleLocMove_sound dst src memTmp st hNotImm hNotR10 hMemTmpNotR10
  have hRo : (execStraight (emitSingleLocMove dst src memTmp #[]).toList st).rodataBase = st.rodataBase :=
    execStraight_rodata _ _
  have hR10 : (execStraight (emitSingleLocMove dst src memTmp #[]).toList st).regs Reg.r10 = st.regs Reg.r10 :=
    hBase.2.1 Reg.r10 hMemTmpNotR10.symm hNotR10.symm
  refine ⟨hBase.1, hR10, hRo, ?_, ?_⟩
  · intro r' hrTmp hrDst
    cases hUse : moveUsesMemTmpR5 dst src with
    | true => exact hBase.2.1 r' (hrTmp hUse) hrDst
    | false =>
      cases dst with
      | imm v => exact absurd rfl (hNotImm v)
      | reg dr =>
        have hne : r' ≠ dr := fun h => hrDst (congrArg Loc.reg h)
        cases src with
        | reg sr =>
          simp only [emitSingleLocMove, Array.toList_push, List.nil_append, execStraight_cons,
            execStraight_nil, execInsn, evalAlu64]
          exact setReg_ne st dr r' _ hne
        | stack soff =>
          simp only [emitSingleLocMove, Array.toList_push, List.nil_append, execStraight_cons,
            execStraight_nil, execInsn]
          exact setReg_ne st dr r' _ hne
        | imm val =>
          simp only [emitSingleLocMove, emitConst64_sound]
          exact setReg_ne st dr r' _ hne
      | stack doff =>
        cases src with
        | reg sr =>
          simp [emitSingleLocMove, execInsn]
        | stack soff => simp [moveUsesMemTmpR5] at hUse
        | imm val =>
          simp only [moveUsesMemTmpR5] at hUse
          cases hfit : fitsInt32 val with
          | none => rw [hfit] at hUse; simp at hUse
          | some i32 =>
            simp [emitSingleLocMove, hfit, execInsn]
  · intro a hOut
    cases dst with
    | imm v => exact absurd rfl (hNotImm v)
    | reg dr =>
      cases src with
      | reg sr => simp [emitSingleLocMove, execInsn]
      | stack soff => simp [emitSingleLocMove, execInsn]
      | imm val => simp [emitSingleLocMove, emitConst64_sound]
    | stack doff =>
      have hOutOff : ∀ k < 8, a ≠ st.regs Reg.r10 + signExt16 doff + UInt64.ofNat k := hOut doff rfl
      cases src with
      | reg sr =>
        simp only [emitSingleLocMove, Array.toList_push, List.nil_append, execStraight_cons,
          execStraight_nil, execInsn, setMem_mem]
        exact storeBytes_eq_outside st.mem (st.regs Reg.r10 + signExt16 doff) .b8 (st.regs sr) a hOutOff
      | stack soff =>
        simp only [emitSingleLocMove, Array.toList_push, List.nil_append, List.cons_append,
          execStraight_cons, execStraight_nil, execInsn, setMem_mem, setReg_mem,
          setReg_ne st memTmp Reg.r10 _ hMemTmpNotR10.symm]
        exact storeBytes_eq_outside st.mem (st.regs Reg.r10 + signExt16 doff) .b8 _ a hOutOff
      | imm val =>
        unfold emitSingleLocMove
        cases hfit : fitsInt32 val with
        | some i32 =>
          simp only [hfit, Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
            execInsn, setMem_mem]
          exact storeBytes_eq_outside st.mem (st.regs Reg.r10 + signExt16 doff) .b8 (signExt32 i32) a hOutOff
        | none =>
          simp only [hfit, Array.toList_push, execStraight_append, emitConst64_sound, execStraight_cons,
            execStraight_nil, execInsn, setMem_mem, setReg_mem,
            setReg_ne st memTmp Reg.r10 _ hMemTmpNotR10.symm]
          exact storeBytes_eq_outside st.mem (st.regs Reg.r10 + signExt16 doff) .b8 _ a hOutOff

/-- Pigeonhole lemma: if a list `xs` of distinct elements has a list `ys` with `ys.length ≤ xs.length`
    and at least one `y ∈ ys` with `y ∉ xs`, then there is an `x ∈ xs` with `x ∉ ys`! -/
private theorem list_pigeonhole_exists_not_mem [DecidableEq α] (xs : List α) (ys : List α)
    (hNoDup : xs.Nodup) (hLen : ys.length ≤ xs.length)
    (hHasOut : ∃ y ∈ ys, y ∉ xs) :
    ∃ x ∈ xs, x ∉ ys := by
  apply Classical.byContradiction
  intro hAll
  have hSub : ∀ x ∈ xs, x ∈ ys := fun x hx =>
    Classical.byContradiction fun hnx => hAll ⟨x, hx, hnx⟩
  -- Every `x ∈ xs` appears in `ys`, AND `y₀ ∈ ys` is not in `xs`, so `xs.length + 1 ≤ ys.length`!
  rcases hHasOut with ⟨y0, hy0Mem, hy0Not⟩
  have hErase : ∀ (l : List α) (s : List α), l.Nodup → (∀ x ∈ l, x ∈ s) → l.length ≤ s.length := by
    intro l
    induction l with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro s hnd hsub
      rcases List.nodup_cons.mp hnd with ⟨haNot, hndRest⟩
      have haIn : a ∈ s := hsub a (List.mem_cons_self ..)
      have hSubErase : ∀ x ∈ rest, x ∈ s.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => haNot (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hLe := ih (s.erase a) hndRest hSubErase
      have hLenE : (s.erase a).length + 1 = s.length := by
        rw [List.length_erase_of_mem haIn]
        have hPos : 0 < s.length := List.length_pos_of_mem haIn
        omega
      simp only [List.length_cons]
      omega
  have hSubErase : ∀ x ∈ xs, x ∈ ys.erase y0 := by
    intro x hx
    have hne : x ≠ y0 := fun h => hy0Not (h ▸ hx)
    exact (List.mem_erase_of_ne hne).mpr (hSub x hx)
  have hLe := hErase xs (ys.erase y0) hNoDup hSubErase
  have hLenE : (ys.erase y0).length + 1 = ys.length := by
    rw [List.length_erase_of_mem hy0Mem]
    have hPos : 0 < ys.length := List.length_pos_of_mem hy0Mem
    omega
  omega

/-- Decidable equality for `Loc`. -/
instance : DecidableEq Loc := fun a b =>
  match a, b with
  | .reg r1, .reg r2 =>
    if h : r1.idx = r2.idx then isTrue (by cases r1; cases r2; simp at h; subst h; rfl)
    else isFalse (fun heq => h (by cases heq; rfl))
  | .stack o1, .stack o2 =>
    if h : o1 = o2 then isTrue (h ▸ rfl) else isFalse (fun heq => h (by cases heq; rfl))
  | .imm v1, .imm v2 =>
    if h : v1 = v2 then isTrue (h ▸ rfl) else isFalse (fun heq => h (by cases heq; rfl))
  | .reg _, .stack _ | .reg _, .imm _ | .stack _, .reg _ | .stack _, .imm _
  | .imm _, .reg _ | .imm _, .stack _ => isFalse (fun h => by cases h)

/-- Helper: valid `pending` invariant for `emitParallelLocMovesLoop` inductive proof. -/
private structure PendingMovesInv (pending : Array (Loc × Loc)) (cycleTmp memTmp : Reg)
    (allowMemTmp : Bool) : Prop where
  dst_valid : ∀ m ∈ pending.toList,
    (∀ v, m.1 ≠ .imm v) ∧ m.1 ≠ .reg Reg.r10 ∧ m.1 ≠ .reg cycleTmp ∧
    (allowMemTmp = true → m.1 ≠ .reg memTmp)
  dst_disj : ∀ (i j : Nat) (hi : i < pending.size) (hj : j < pending.size),
    i ≠ j → locsConflict pending[i].1 pending[j].1 = false
  no_self : ∀ m ∈ pending.toList, m.1 ≠ m.2
  src_not_r10 : ∀ m ∈ pending.toList, m.2 ≠ .reg Reg.r10
  src_memTmp_safe : ∀ m ∈ pending.toList,
    moveUsesMemTmpR5 m.1 m.2 = true →
      allowMemTmp = true ∧ (∀ p ∈ pending.toList, p.2 ≠ .reg memTmp)
  /-- If two locations in `pending` (a dst and a src) conflict, they are equal!
      (Automatically true when all stack slots are 8-byte aligned!) -/
  conflict_eq : ∀ d s,
    (∃ m ∈ pending.toList, m.1 = d) →
    (∃ m ∈ pending.toList, m.2 = s) →
    locsConflict d s = true → d = s

private theorem array_eraseIdxBang_size {α : Type} [Inhabited α] (a : Array α) (i : Nat)
    (hi : i < a.size) : (a.eraseIdx! i).size = a.size - 1 := by
  simp [Array.eraseIdx!, hi]

private theorem array_mem_eraseIdxBang {α : Type} [Inhabited α] (a : Array α) (i : Nat)
    (hi : i < a.size) (x : α) (hx : x ∈ (a.eraseIdx! i).toList) : x ∈ a.toList := by
  simp only [Array.eraseIdx!, hi, ↓reduceDIte] at hx
  rw [Array.toList_eraseIdx] at hx
  exact List.mem_of_mem_eraseIdx hx

private theorem locsConflict_symm (l1 l2 : Loc) : locsConflict l1 l2 = locsConflict l2 l1 := by
  cases l1 <;> cases l2 <;> simp [locsConflict]
  · rename_i r1 r2
    by_cases h : r1 = r2
    · subst h; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  · rename_i o1 o2
    have hAbs : Int.natAbs (o1.toInt - o2.toInt) = Int.natAbs (o2.toInt - o1.toInt) := by omega
    rw [hAbs]

private theorem locsConflict_refl_nonImm (l : Loc) (h : ∀ v, l ≠ .imm v) :
    locsConflict l l = true := by
  cases l with
  | reg r => simp [locsConflict]
  | stack o => simp [locsConflict]
  | imm v => exact absurd rfl (h v)

private theorem readLoc_preserved_of_single_move (dst src loc : Loc) (memTmp : Reg) (st : MachState)
    (hNotImm : ∀ v, dst ≠ .imm v) (hNotR10 : dst ≠ .reg Reg.r10)
    (hMemTmpNotR10 : memTmp ≠ Reg.r10)
    (hDisj : locsConflict dst loc = false)
    (hLocMemTmp : moveUsesMemTmpR5 dst src = true → loc ≠ .reg memTmp) :
    readLoc (execStraight (emitSingleLocMove dst src memTmp #[]).toList st) loc = readLoc st loc := by
  have hS := emitSingleLocMove_full_sound dst src memTmp st hNotImm hNotR10 hMemTmpNotR10
  cases loc with
  | imm _ => rfl
  | reg r =>
    have hrDst : Loc.reg r ≠ dst := by
      intro hEq; subst hEq; simp [locsConflict] at hDisj
    have hrTmp : moveUsesMemTmpR5 dst src = true → r ≠ memTmp := fun hu hr =>
      hLocMemTmp hu (congrArg Loc.reg hr)
    exact hS.2.2.2.1 r hrTmp hrDst
  | stack o =>
    have hDisjOff : ∀ off, dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8 := by
      intro off hEq; subst hEq
      have := (locsConflict_false_sound (.stack off) (.stack o) hDisj).2 off o rfl rfl
      omega
    have hBase := emitSingleLocMove_sound dst src memTmp st hNotImm hNotR10 hMemTmpNotR10
    exact hBase.2.2 o hDisjOff

/-- **CORE THEOREM (`emitParallelLocMovesLoop_sound`)**:
    For ANY well-formed `pending` move array (arbitrary cycles, chains, fan-outs, registers,
    8-byte-aligned stack slots, immediates) with `fuel ≥ pending.size`,
    `emitParallelLocMovesLoop` executes the EXACT simultaneous parallel assignment
    `∀ (dst, src) ∈ pending, readLoc st' dst = readLoc st src`, preserving `r10`, `rodataBase`,
    every register outside `dsts ∪ {cycleTmp} ∪ (if allowMemTmp then {memTmp} else ∅)`, and
    every byte outside destination stack slots! -/
theorem emitParallelLocMovesLoop_sound (cycleTmp memTmp : Reg) (allowMemTmp : Bool)
    (hCycNeR10 : cycleTmp ≠ Reg.r10) (hMemNeR10 : memTmp ≠ Reg.r10)
    (hCycNeMem : cycleTmp ≠ memTmp) :
    ∀ (n fuel : Nat) (pending : Array (Loc × Loc)) (st : MachState),
      pending.size = n →
      n ≤ fuel →
      PendingMovesInv pending cycleTmp memTmp allowMemTmp →
      let st' := execStraight (emitParallelLocMovesLoop fuel pending cycleTmp memTmp #[]).toList st
      (∀ m ∈ pending.toList, readLoc st' m.1 = readLoc st m.2) ∧
      st'.regs Reg.r10 = st.regs Reg.r10 ∧
      st'.rodataBase = st.rodataBase ∧
      (∀ r', r' ≠ cycleTmp → (allowMemTmp = true → r' ≠ memTmp) →
        (∀ m ∈ pending.toList, m.1 ≠ .reg r') → st'.regs r' = st.regs r') ∧
      (∀ a : UInt64,
        (∀ m ∈ pending.toList, ∀ off, m.1 = .stack off → ∀ k < 8,
          a ≠ st.regs Reg.r10 + signExt16 off + UInt64.ofNat k) →
        st'.mem a = st.mem a) := by
  intro n
  induction n with
  | zero =>
    intro fuel pending st hSz _ _
    have hEmpty : pending.isEmpty = true := by simp [Array.isEmpty, hSz]
    have hNil : pending.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz)
    cases fuel with
    | zero =>
      simp only [emitParallelLocMovesLoop, Array.toList_empty, execStraight_nil]
      exact ⟨(fun m hm => by rw [hNil] at hm; cases hm), trivial, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩
    | succ f =>
      simp only [emitParallelLocMovesLoop, hEmpty, ↓reduceIte, Array.toList_empty, execStraight_nil]
      exact ⟨(fun m hm => by rw [hNil] at hm; cases hm), trivial, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩
  | succ k ih =>
    intro fuel pending st hSz hFuel hInv
    cases fuel with
    | zero => omega
    | succ f =>
      have hNotEmpty : pending.isEmpty = false := by simp [Array.isEmpty, hSz]
      unfold emitParallelLocMovesLoop
      simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
      -- Helper to prove `dst_disj` on any `eraseIdx!` of `pending`
      have hEraseDisj : ∀ (idx : Nat) (hidx : idx < pending.size),
          ∀ (i j : Nat) (hi : i < (pending.eraseIdx! idx).size) (hj : j < (pending.eraseIdx! idx).size),
            i ≠ j → locsConflict (pending.eraseIdx! idx)[i].1 (pending.eraseIdx! idx)[j].1 = false := by
        intro idx hidx i j hi hj hne
        have hiSz : i < pending.size - 1 := by simpa [Array.eraseIdx!, hidx] using hi
        have hjSz : j < pending.size - 1 := by simpa [Array.eraseIdx!, hidx] using hj
        simp only [Array.eraseIdx!, hidx, ↓reduceDIte]
        rw [Array.getElem_eraseIdx, Array.getElem_eraseIdx]
        split <;> split
        · exact hInv.dst_disj i j (by omega) (by omega) hne
        · exact hInv.dst_disj i (j + 1) (by omega) (by omega) (by omega)
        · exact hInv.dst_disj (i + 1) j (by omega) (by omega) (by omega)
        · exact hInv.dst_disj (i + 1) (j + 1) (by omega) (by omega) (by omega)
      cases hfind : pending.findIdx? (fun m => !pending.any (fun p => p.2 == m.1)) with
      | some idx =>
        have hidxLt : idx < pending.size := Array.findIdx?_eq_some_iff_getElem.mp hfind |>.1
        have hUnblocked : (pending.any (fun p => p.2 == pending[idx].1)) = false := by
          have hP := (Array.findIdx?_eq_some_iff_getElem.mp hfind).2.1
          simpa using hP
        have hNoSrcEq : ∀ p ∈ pending.toList, p.2 ≠ pending[idx].1 := by
          intro p hp hEq
          rcases List.mem_iff_getElem.mp hp with ⟨pi, hpi, hpEq⟩
          have hpiSz : pi < pending.size := by simpa using hpi
          have hAny : pending.any (fun q => q.2 == pending[idx].1) = true :=
            Array.any_iff_exists.mpr ⟨pi, hpiSz, Nat.zero_le _, hpiSz, by
              have hq : pending[pi] = p := by simpa using hpEq
              rw [hq, hEq]; exact beq_self_eq_true _⟩
          rw [hUnblocked] at hAny; cases hAny
        let dst := pending[idx].1
        let src := pending[idx].2
        let pending' := pending.eraseIdx! idx
        have hMidxMem : pending[idx] ∈ pending.toList := Array.getElem_mem_toList hidxLt
        have hBang : pending[idx]! = pending[idx] := getElem!_pos pending idx hidxLt
        dsimp only
        rw [hBang]
        change let st' := execStraight (emitParallelLocMovesLoop f pending' cycleTmp memTmp
            (emitSingleLocMove dst src memTmp #[])).toList st; _
        rw [emitParallelLocMovesLoop_append f pending' cycleTmp memTmp _, Array.toList_append,
            execStraight_append]
        let st1 := execStraight (emitSingleLocMove dst src memTmp #[]).toList st
        have hDstV := hInv.dst_valid pending[idx] hMidxMem
        have hS1 := emitSingleLocMove_full_sound dst src memTmp st hDstV.1 hDstV.2.1 hMemNeR10
        have hInv' : PendingMovesInv pending' cycleTmp memTmp allowMemTmp :=
          { dst_valid := fun m hm => hInv.dst_valid m (array_mem_eraseIdxBang pending idx hidxLt m hm)
            dst_disj := hEraseDisj idx hidxLt
            no_self := fun m hm => hInv.no_self m (array_mem_eraseIdxBang pending idx hidxLt m hm)
            src_not_r10 := fun m hm => hInv.src_not_r10 m (array_mem_eraseIdxBang pending idx hidxLt m hm)
            src_memTmp_safe := fun m hm hu =>
              let ⟨ha, hall⟩ := hInv.src_memTmp_safe m (array_mem_eraseIdxBang pending idx hidxLt m hm) hu
              ⟨ha, fun p hp => hall p (array_mem_eraseIdxBang pending idx hidxLt p hp)⟩
            conflict_eq := fun d s ⟨m1, hm1, hd⟩ ⟨m2, hm2, hs⟩ hc =>
              hInv.conflict_eq d s ⟨m1, array_mem_eraseIdxBang pending idx hidxLt m1 hm1, hd⟩
                ⟨m2, array_mem_eraseIdxBang pending idx hidxLt m2 hm2, hs⟩ hc }
        have hSz' : pending'.size = k := by
          rw [array_eraseIdxBang_size pending idx hidxLt, hSz]; omega
        have hRest := ih f pending' st1 hSz' (by omega) hInv'
        let st2 := execStraight (emitParallelLocMovesLoop f pending' cycleTmp memTmp #[]).toList st1
        -- `dst` is disjoint from every `m ∈ pending'`
        have hDstDisjRest : ∀ m ∈ pending'.toList, locsConflict m.1 dst = false := by
          intro m hm
          simp only [pending', Array.eraseIdx!, hidxLt, ↓reduceDIte] at hm
          rcases List.mem_iff_getElem.mp hm with ⟨j, hj, hmj⟩
          have hjA : j < (pending.eraseIdx idx hidxLt).size := by
            rw [← Array.length_toList]; exact hj
          have hjSz : j < pending.size - 1 := by
            rw [Array.size_eraseIdx] at hjA; exact hjA
          have hmj' : (pending.eraseIdx idx hidxLt)[j]'hjA = m := by
            rw [← Array.getElem_toList]; exact hmj
          rw [← hmj', Array.getElem_eraseIdx]
          split
          · exact hInv.dst_disj j idx (by omega) hidxLt (by omega)
          · exact hInv.dst_disj (j + 1) idx (by omega) hidxLt (by omega)
        -- For every `m ∈ pending'`, `readLoc st1 m.2 = readLoc st m.2` (since `dst` is unblocked!)
        have hSrcPres : ∀ m ∈ pending'.toList, readLoc st1 m.2 = readLoc st m.2 := by
          intro m hm
          have hmOrig := array_mem_eraseIdxBang pending idx hidxLt m hm
          have hDisj : locsConflict dst m.2 = false := by
            cases hC : locsConflict dst m.2 with
            | false => rfl
            | true =>
              have hEq := hInv.conflict_eq dst m.2 ⟨pending[idx], hMidxMem, rfl⟩ ⟨m, hmOrig, rfl⟩ hC
              exact absurd hEq.symm (hNoSrcEq m hmOrig)
          have hNotTmp : moveUsesMemTmpR5 dst src = true → m.2 ≠ .reg memTmp := fun hu =>
            (hInv.src_memTmp_safe pending[idx] hMidxMem hu).2 m hmOrig
          exact readLoc_preserved_of_single_move dst src m.2 memTmp st hDstV.1 hDstV.2.1 hMemNeR10 hDisj hNotTmp
        refine ⟨?_, hRest.2.1.trans hS1.2.1, hRest.2.2.1.trans hS1.2.2.1, ?_, ?_⟩
        · intro m hm
          by_cases hmIn : m ∈ pending'.toList
          · exact (hRest.1 m hmIn).trans (hSrcPres m hmIn)
          · -- `m` must be `pending[idx]`!
            have hmEq : m = pending[idx] := by
              rcases List.mem_iff_getElem.mp hm with ⟨j, hj, rfl⟩
              have hjSz : j < pending.size := by simpa using hj
              by_cases hjEq : j = idx
              · subst hjEq; simp
              · exfalso; apply hmIn
                simp only [pending', Array.eraseIdx!, hidxLt, ↓reduceDIte]
                by_cases hlt : j < idx
                · rw [List.mem_iff_getElem]
                  refine ⟨j, by rw [Array.length_toList, Array.size_eraseIdx]; omega, ?_⟩
                  rw [Array.getElem_toList, Array.getElem_eraseIdx]
                  simp [hlt]
                · rw [List.mem_iff_getElem]
                  refine ⟨j - 1, by rw [Array.length_toList, Array.size_eraseIdx]; omega, ?_⟩
                  rw [Array.getElem_toList, Array.getElem_eraseIdx]
                  have h1 : ¬(j - 1 < idx) := by omega
                  have h2 : j - 1 + 1 = j := by omega
                  simp [h1, h2]
            subst hmEq
            -- `st2` preserves `dst` from `st1`!
            have hPresDst : readLoc st2 dst = readLoc st1 dst := by
              cases hD : dst with
              | imm v => exact absurd hD (hDstV.1 v)
              | reg dr =>
                have hDrCyc : dr ≠ cycleTmp := fun h => hDstV.2.2.1 (hD.trans (congrArg Loc.reg h))
                have hDrMem : allowMemTmp = true → dr ≠ memTmp := fun ha h =>
                  hDstV.2.2.2 ha (hD.trans (congrArg Loc.reg h))
                have hDrNot : ∀ q ∈ pending'.toList, q.1 ≠ .reg dr := fun q hq hEq => by
                  have hc := hDstDisjRest q hq
                  rw [hEq, hD] at hc; simp [locsConflict] at hc
                exact hRest.2.2.2.1 dr hDrCyc hDrMem hDrNot
              | stack doff =>
                unfold readLoc; rw [hRest.2.1]
                apply loadBytes_eq_of_mem_agree
                intro b hb
                apply hRest.2.2.2.2
                intro q hq qoff hqEq bk hbk hAddrEq
                have hc := hDstDisjRest q hq
                rw [hqEq, hD] at hc
                have hGap := (locsConflict_false_sound (.stack qoff) (.stack doff) hc).2 qoff doff rfl rfl
                exact (stack_offset_gap_ne (st1.regs Reg.r10) qoff doff bk b hbk hb hGap).symm hAddrEq
            exact hPresDst.trans hS1.1
        · intro r' hCyc hMem hNotDst
          have h1 := hRest.2.2.2.1 r' hCyc hMem (fun m hm => hNotDst m (array_mem_eraseIdxBang pending idx hidxLt m hm))
          have h2 := hS1.2.2.2.1 r' (fun hu => hMem (hInv.src_memTmp_safe pending[idx] hMidxMem hu).1)
            (fun hEq => hNotDst pending[idx] hMidxMem hEq.symm)
          exact h1.trans h2
        · intro a hOut
          have h1 := hRest.2.2.2.2 a (fun m hm off hoff b hb => by
            rw [hS1.2.1]; exact hOut m (array_mem_eraseIdxBang pending idx hidxLt m hm) off hoff b hb)
          have h2 := hS1.2.2.2.2 a (fun off hoff b hb => hOut pending[idx] hMidxMem off hoff b hb)
          exact h1.trans h2
      | none =>
        -- Pure cycle case! By pigeonhole, `cycleTmp` CANNOT appear as any `src` in `pending`!
        have hNoSrcCyc : ∀ p ∈ pending.toList, p.2 ≠ .reg cycleTmp := by
          intro p hp hEq
          have hDstNoDup : (pending.toList.map Prod.fst).Nodup := by
            have hPairwise : ∀ (l : List (Loc × Loc)),
                (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i].1 ≠ l[j].1) →
                (l.map Prod.fst).Nodup := by
              intro l
              induction l with
              | nil => intro _; exact List.Pairwise.nil
              | cons x xs ihl =>
                intro hinj
                apply List.nodup_cons.mpr
                constructor
                · intro hmem
                  rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
                  rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
                  exact hinj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega) hyEq.symm
                · exact ihl (fun i j hi hj hne => hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega))
            apply hPairwise pending.toList
            intro i j hi hj hne hGet
            have hiS : i < pending.size := by simpa using hi
            have hjS : j < pending.size := by simpa using hj
            have hc := hInv.dst_disj i j hiS hjS hne
            have hGet' : pending[i].1 = pending[j].1 := by simpa using hGet
            rw [hGet'] at hc
            have hR := locsConflict_refl_nonImm pending[j].1 (hInv.dst_valid pending[j] (Array.getElem_mem_toList hjS)).1
            rw [hR] at hc; cases hc
          have hCycNotDst : Loc.reg cycleTmp ∉ pending.toList.map Prod.fst := by
            intro hm
            rcases List.mem_map.mp hm with ⟨q, hq, hqEq⟩
            exact (hInv.dst_valid q hq).2.2.1 hqEq
          have hPig := list_pigeonhole_exists_not_mem
            (pending.toList.map Prod.fst) (pending.toList.map Prod.snd) hDstNoDup (by simp)
            ⟨.reg cycleTmp, List.mem_map.mpr ⟨p, hp, hEq⟩, hCycNotDst⟩
          rcases hPig with ⟨d, hdMem, hdNotSrc⟩
          rcases List.mem_map.mp hdMem with ⟨q, hqMem, rfl⟩
          rcases List.mem_iff_getElem.mp hqMem with ⟨qi, hqi, hqEq⟩
          have hqiS : qi < pending.size := by simpa using hqi
          have hqEq' : pending[qi] = q := by simpa using hqEq
          subst hqEq'
          have hAnyFalse : pending.any (fun r => r.2 == pending[qi].1) = false := by
            cases hA : pending.any (fun r => r.2 == pending[qi].1) with
            | false => rfl
            | true =>
              rcases Array.any_iff_exists.mp hA with ⟨ri, hri, _, _, hEqR⟩
              have hEq2 := eq_of_beq hEqR
              exact absurd (List.mem_map.mpr ⟨pending[ri], Array.getElem_mem_toList hri, hEq2⟩) hdNotSrc
          have hNotFound := (Array.findIdx?_eq_none_iff.mp hfind) (pending[qi]) (Array.getElem_mem hqiS)
          simp [hAnyFalse] at hNotFound
        have h0Lt : 0 < pending.size := by omega
        let dst := pending[0].1
        let src := pending[0].2
        let pending0 := pending.eraseIdx! 0
        let pending' := pending0.map (fun p => if p.2 == dst then (p.1, .reg cycleTmp) else p)
        have hM0Mem : pending[0] ∈ pending.toList := Array.getElem_mem_toList h0Lt
        have hDstV := hInv.dst_valid pending[0] hM0Mem
        have hBang0 : pending[0]! = pending[0] := getElem!_pos pending 0 h0Lt
        dsimp only
        rw [hBang0]
        -- Step A: save `dst` into `cycleTmp` (`acc1`), then execute `dst := src` (`acc2`)
        let saveInsns : Array Insn :=
          match dst with
          | .reg dr => #[.alu64Reg .mov cycleTmp dr]
          | .stack doff => #[.ldx .b8 cycleTmp Reg.r10 doff]
          | .imm _ => #[]
        suffices hMain :
            let st' := execStraight (saveInsns ++ emitSingleLocMove dst src memTmp #[] ++
              emitParallelLocMovesLoop f pending' cycleTmp memTmp #[]).toList st
            (∀ m ∈ pending.toList, readLoc st' m.1 = readLoc st m.2) ∧
            st'.regs Reg.r10 = st.regs Reg.r10 ∧
            st'.rodataBase = st.rodataBase ∧
            (∀ r', r' ≠ cycleTmp → (allowMemTmp = true → r' ≠ memTmp) →
              (∀ m ∈ pending.toList, m.1 ≠ .reg r') → st'.regs r' = st.regs r') ∧
            (∀ a : UInt64,
              (∀ m ∈ pending.toList, ∀ off, m.1 = .stack off → ∀ k < 8,
                a ≠ st.regs Reg.r10 + signExt16 off + UInt64.ofNat k) →
              st'.mem a = st.mem a) by
          cases hD : pending[0].1 with
          | imm v => exact absurd hD (hDstV.1 v)
          | reg dr =>
            have hEqArr :
                emitParallelLocMovesLoop f pending' cycleTmp memTmp
                  (emitSingleLocMove dst src memTmp ((#[] : Array Insn).push (.alu64Reg .mov cycleTmp dr))) =
                saveInsns ++ emitSingleLocMove dst src memTmp #[] ++
                  emitParallelLocMovesLoop f pending' cycleTmp memTmp #[] := by
              have hS : saveInsns = #[.alu64Reg .mov cycleTmp dr] := by simp [saveInsns, dst, hD]
              rw [hS, show (#[] : Array Insn).push (.alu64Reg .mov cycleTmp dr) = #[.alu64Reg .mov cycleTmp dr] from rfl,
                  emitParallelLocMovesLoop_append f pending' cycleTmp memTmp _,
                  emitSingleLocMove_append dst src memTmp _]
            rw [← hEqArr] at hMain
            simpa only [dst, src, pending0, pending', hD] using hMain
          | stack doff =>
            have hEqArr :
                emitParallelLocMovesLoop f pending' cycleTmp memTmp
                  (emitSingleLocMove dst src memTmp ((#[] : Array Insn).push (.ldx .b8 cycleTmp Reg.r10 doff))) =
                saveInsns ++ emitSingleLocMove dst src memTmp #[] ++
                  emitParallelLocMovesLoop f pending' cycleTmp memTmp #[] := by
              have hS : saveInsns = #[.ldx .b8 cycleTmp Reg.r10 doff] := by simp [saveInsns, dst, hD]
              rw [hS, show (#[] : Array Insn).push (.ldx .b8 cycleTmp Reg.r10 doff) = #[.ldx .b8 cycleTmp Reg.r10 doff] from rfl,
                  emitParallelLocMovesLoop_append f pending' cycleTmp memTmp _,
                  emitSingleLocMove_append dst src memTmp _]
            rw [← hEqArr] at hMain
            simpa only [dst, src, pending0, pending', hD] using hMain
        dsimp only
        rw [Array.toList_append, Array.toList_append, execStraight_append, execStraight_append]
        let stSave := execStraight saveInsns.toList st
        have hSave : stSave.regs cycleTmp = readLoc st dst ∧
            (∀ r', r' ≠ cycleTmp → stSave.regs r' = st.regs r') ∧
            stSave.mem = st.mem ∧ stSave.rodataBase = st.rodataBase := by
          cases hD : dst with
          | imm v => exact absurd hD (hDstV.1 v)
          | reg dr =>
            have hList : saveInsns.toList = [.alu64Reg .mov cycleTmp dr] := by
              simp [saveInsns, hD]
            simp only [stSave, hList, execStraight_cons, execStraight_nil, execInsn, evalAlu64, readLoc,
              setReg_same, setReg_mem, setReg_rodata, true_and, and_true]
            intro r' hr'; exact setReg_ne st cycleTmp r' _ hr'
          | stack doff =>
            have hList : saveInsns.toList = [.ldx .b8 cycleTmp Reg.r10 doff] := by
              simp [saveInsns, hD]
            simp only [stSave, hList, execStraight_cons, execStraight_nil, execInsn, readLoc,
              setReg_same, setReg_mem, setReg_rodata, true_and, and_true]
            intro r' hr'; exact setReg_ne st cycleTmp r' _ hr'
        let st1 := execStraight (emitSingleLocMove dst src memTmp #[]).toList stSave
        have hS1 := emitSingleLocMove_full_sound dst src memTmp stSave hDstV.1 hDstV.2.1 hMemNeR10
        have hSaveR10 : stSave.regs Reg.r10 = st.regs Reg.r10 := hSave.2.1 Reg.r10 hCycNeR10.symm
        have hSrcNotCyc : src ≠ .reg cycleTmp := hNoSrcCyc pending[0] hM0Mem
        have hReadSrcSave : readLoc stSave src = readLoc st src := by
          cases hS : src with
          | imm _ => rfl
          | reg sr => exact hSave.2.1 sr (fun h => hSrcNotCyc (hS.trans (congrArg Loc.reg h)))
          | stack soff => simp [readLoc, hSaveR10, hSave.2.2.1]
        have hCycAfterS1 : st1.regs cycleTmp = readLoc st dst := by
          have hPres := hS1.2.2.2.1 cycleTmp (fun _ => hCycNeMem) hDstV.2.2.1.symm
          exact hPres.trans hSave.1
        have hMemPending' : ∀ m, m ∈ pending'.toList ↔
            ∃ p ∈ pending0.toList, (if p.2 == dst then (p.1, .reg cycleTmp) else p) = m := by
          intro m
          simp only [pending', Array.toList_map, List.mem_map]
        have hDstDisj0 : ∀ m ∈ pending0.toList, locsConflict m.1 dst = false := by
          intro m hm
          simp only [pending0, Array.eraseIdx!, h0Lt, ↓reduceDIte] at hm
          rcases List.mem_iff_getElem.mp hm with ⟨j, hj, hmj⟩
          have hjA : j < (pending.eraseIdx 0 h0Lt).size := by
            rw [← Array.length_toList]; exact hj
          have hjSz : j < pending.size - 1 := by
            rw [Array.size_eraseIdx] at hjA; exact hjA
          have hmj' : (pending.eraseIdx 0 h0Lt)[j]'hjA = m := by
            rw [← Array.getElem_toList]; exact hmj
          rw [← hmj', Array.getElem_eraseIdx]
          have hNotLt : ¬(j < 0) := Nat.not_lt_zero j
          simp only [hNotLt]
          exact hInv.dst_disj (j + 1) 0 (by omega) h0Lt (by omega)
        have hInv' : PendingMovesInv pending' cycleTmp memTmp allowMemTmp := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro m hm
            rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
            have hpOrig := array_mem_eraseIdxBang pending 0 h0Lt p hp
            split <;> exact hInv.dst_valid p hpOrig
          · intro i j hi hj hne
            have hi0 : i < pending0.size := by simpa [pending'] using hi
            have hj0 : j < pending0.size := by simpa [pending'] using hj
            have hGet : ∀ (t : Nat) (ht : t < pending0.size), (pending'[t]'(by simpa [pending'] using ht)).1 = pending0[t].1 := by
              intro t ht; simp only [pending', Array.getElem_map]; split <;> rfl
            rw [hGet i hi0, hGet j hj0]
            exact hEraseDisj 0 h0Lt i j hi0 hj0 hne
          · intro m hm
            rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
            have hpOrig := array_mem_eraseIdxBang pending 0 h0Lt p hp
            split
            · exact (hInv.dst_valid p hpOrig).2.2.1
            · exact hInv.no_self p hpOrig
          · intro m hm
            rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
            have hpOrig := array_mem_eraseIdxBang pending 0 h0Lt p hp
            split
            · exact fun h => hCycNeR10 (by cases h; rfl)
            · exact hInv.src_not_r10 p hpOrig
          · intro m hm hu
            rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
            have hpOrig := array_mem_eraseIdxBang pending 0 h0Lt p hp
            have huOrig : moveUsesMemTmpR5 p.1 p.2 = true := by
              split at hu
              · cases p.1 <;> simp [moveUsesMemTmpR5] at hu
              · exact hu
            have ⟨ha, hall⟩ := hInv.src_memTmp_safe p hpOrig huOrig
            refine ⟨ha, fun q hq => ?_⟩
            rcases (hMemPending' q).mp hq with ⟨r, hr, rfl⟩
            split
            · exact fun h => hCycNeMem (by cases h; rfl)
            · exact hall r (array_mem_eraseIdxBang pending 0 h0Lt r hr)
          · intro d s ⟨m1, hm1, hd⟩ ⟨m2, hm2, hs⟩ hc
            rcases (hMemPending' m1).mp hm1 with ⟨p1, hp1, rfl⟩
            rcases (hMemPending' m2).mp hm2 with ⟨p2, hp2, rfl⟩
            have hp1Orig := array_mem_eraseIdxBang pending 0 h0Lt p1 hp1
            have hp2Orig := array_mem_eraseIdxBang pending 0 h0Lt p2 hp2
            have hdEq : p1.1 = d := by split at hd <;> exact hd
            subst hdEq
            split at hs
            · subst hs
              cases hP1 : p1.1 with
              | reg r =>
                rw [hP1] at hc; simp [locsConflict] at hc
                exact absurd (hP1.trans (congrArg Loc.reg hc)) (hInv.dst_valid p1 hp1Orig).2.2.1
              | stack _ => rw [hP1] at hc; simp [locsConflict] at hc
              | imm v => exact absurd hP1 ((hInv.dst_valid p1 hp1Orig).1 v)
            · exact hInv.conflict_eq p1.1 s ⟨p1, hp1Orig, rfl⟩ ⟨p2, hp2Orig, hs⟩ hc
        have hSz' : pending'.size = k := by
          simp only [pending', Array.size_map, pending0]
          rw [array_eraseIdxBang_size pending 0 h0Lt, hSz]; omega
        have hRest := ih f pending' st1 hSz' (by omega) hInv'
        let st2 := execStraight (emitParallelLocMovesLoop f pending' cycleTmp memTmp #[]).toList st1
        have hDstDisjRest : ∀ m ∈ pending'.toList, locsConflict m.1 dst = false := by
          intro m hm
          rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
          split <;> exact hDstDisj0 p hp
        refine ⟨?_, hRest.2.1.trans (hS1.2.1.trans hSaveR10),
                hRest.2.2.1.trans (hS1.2.2.1.trans hSave.2.2.2), ?_, ?_⟩
        · intro m hm
          by_cases hm0 : m ∈ pending0.toList
          · let m' := if m.2 == dst then (m.1, .reg cycleTmp) else m
            have hm'In : m' ∈ pending'.toList := (hMemPending' m').mpr ⟨m, hm0, rfl⟩
            have hR := hRest.1 m' hm'In
            by_cases hEqDst : m.2 = dst
            · have hbeq : (m.2 == dst) = true := beq_iff_eq.mpr hEqDst
              simp only [m', hbeq, ↓reduceIte] at hR
              rw [hEqDst]; exact hR.trans hCycAfterS1
            · have hbeq : (m.2 == dst) = false := beq_false_of_ne hEqDst
              simp only [m', hbeq] at hR
              have hDisj : locsConflict dst m.2 = false := by
                cases hC : locsConflict dst m.2 with
                | false => rfl
                | true =>
                  have hEq := hInv.conflict_eq dst m.2 ⟨pending[0], hM0Mem, rfl⟩ ⟨m, hm, rfl⟩ hC
                  exact absurd hEq.symm hEqDst
              have hNotTmp : moveUsesMemTmpR5 dst src = true → m.2 ≠ .reg memTmp := fun hu =>
                (hInv.src_memTmp_safe pending[0] hM0Mem hu).2 m hm
              have hPres1 := readLoc_preserved_of_single_move dst src m.2 memTmp stSave hDstV.1 hDstV.2.1 hMemNeR10 hDisj hNotTmp
              have hPresSave : readLoc stSave m.2 = readLoc st m.2 := by
                cases hM2 : m.2 with
                | imm _ => rfl
                | reg sr => exact hSave.2.1 sr (fun h => hNoSrcCyc m hm (hM2.trans (congrArg Loc.reg h)))
                | stack soff => simp [readLoc, hSaveR10, hSave.2.2.1]
              exact hR.trans (hPres1.trans hPresSave)
          · -- `m` must be `pending[0]`!
            have hmEq : m = pending[0] := by
              rcases List.mem_iff_getElem.mp hm with ⟨j, hj, rfl⟩
              have hjSz : j < pending.size := by simpa using hj
              cases j with
              | zero => simp
              | succ j' =>
                exfalso; apply hm0
                simp only [pending0, Array.eraseIdx!, h0Lt, ↓reduceDIte]
                rw [List.mem_iff_getElem]
                refine ⟨j', by rw [Array.length_toList, Array.size_eraseIdx]; omega, ?_⟩
                rw [Array.getElem_toList, Array.getElem_eraseIdx]
                simp
            subst hmEq
            have hPresDst : readLoc st2 dst = readLoc st1 dst := by
              cases hD : dst with
              | imm v => exact absurd hD (hDstV.1 v)
              | reg dr =>
                have hDrCyc : dr ≠ cycleTmp := fun h => hDstV.2.2.1 (hD.trans (congrArg Loc.reg h))
                have hDrMem : allowMemTmp = true → dr ≠ memTmp := fun ha h =>
                  hDstV.2.2.2 ha (hD.trans (congrArg Loc.reg h))
                have hDrNot : ∀ q ∈ pending'.toList, q.1 ≠ .reg dr := fun q hq hEq => by
                  have hc := hDstDisjRest q hq
                  rw [hEq, hD] at hc; simp [locsConflict] at hc
                exact hRest.2.2.2.1 dr hDrCyc hDrMem hDrNot
              | stack doff =>
                unfold readLoc; rw [hRest.2.1]
                apply loadBytes_eq_of_mem_agree
                intro b hb
                apply hRest.2.2.2.2
                intro q hq qoff hqEq bk hbk hAddrEq
                have hc := hDstDisjRest q hq
                rw [hqEq, hD] at hc
                have hGap := (locsConflict_false_sound (.stack qoff) (.stack doff) hc).2 qoff doff rfl rfl
                exact (stack_offset_gap_ne (st1.regs Reg.r10) qoff doff bk b hbk hb hGap).symm hAddrEq
            exact hPresDst.trans (hS1.1.trans hReadSrcSave)
        · intro r' hCyc hMem hNotDst
          have h1 := hRest.2.2.2.1 r' hCyc hMem (fun m hm => by
            rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
            split <;> exact hNotDst p (array_mem_eraseIdxBang pending 0 h0Lt p hp))
          have h2 := hS1.2.2.2.1 r' (fun hu => hMem (hInv.src_memTmp_safe pending[0] hM0Mem hu).1)
            (fun hEq => hNotDst pending[0] hM0Mem hEq.symm)
          have h3 := hSave.2.1 r' hCyc
          exact h1.trans (h2.trans h3)
        · intro a hOut
          have h1 := hRest.2.2.2.2 a (fun m hm off hoff b hb => by
            rw [hS1.2.1, hSaveR10]
            rcases (hMemPending' m).mp hm with ⟨p, hp, rfl⟩
            have hpOrig := array_mem_eraseIdxBang pending 0 h0Lt p hp
            split at hoff <;> exact hOut p hpOrig off hoff b hb)
          have h2 := hS1.2.2.2.2 a (fun off hoff b hb => by
            rw [hSaveR10]; exact hOut pending[0] hM0Mem off hoff b hb)
          exact h1.trans (h2.trans (congrFun hSave.2.2.1 a))

/-- **HEADLINE THEOREM (`emitParallelLocMoves_sound`)**:
    Complete soundness of `CodeGen.emitParallelLocMoves moves Reg.r0 Reg.r5 #[]` for ANY
    well-formed parallel move list (arbitrary cycles, chains, fan-outs, registers, 8-byte-aligned
    stack slots, immediates — covering ALL 775 non-coalesced edges, entry prologues, and
    call/syscall argument marshaling across `percolator-lean`!). -/
theorem emitParallelLocMoves_sound (moves : Array (Loc × Loc)) (allowMemTmp : Bool) (st : MachState)
    (hDstValid : ∀ m ∈ moves.toList,
      (∀ v, m.1 ≠ .imm v) ∧ m.1 ≠ .reg Reg.r10 ∧ m.1 ≠ .reg Reg.r0 ∧
      (allowMemTmp = true → m.1 ≠ .reg Reg.r5) ∧
      (∀ o, m.1 = .stack o → o.toInt % 8 = 0))
    (hDstDisj : ∀ (i j : Nat) (hi : i < moves.size) (hj : j < moves.size),
      i ≠ j → locsConflict moves[i].1 moves[j].1 = false)
    (hSrcValid : ∀ m ∈ moves.toList,
      m.2 ≠ .reg Reg.r10 ∧ (∀ o, m.2 = .stack o → o.toInt % 8 = 0))
    (hMemTmpSafe : ∀ m ∈ moves.toList,
      moveUsesMemTmpR5 m.1 m.2 = true →
        allowMemTmp = true ∧ (∀ p ∈ moves.toList, p.1 ≠ p.2 → p.2 ≠ .reg Reg.r5)) :
    let st' := execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList st
    (∀ m ∈ moves.toList, readLoc st' m.1 = readLoc st m.2) ∧
    st'.regs Reg.r10 = st.regs Reg.r10 ∧
    st'.rodataBase = st.rodataBase ∧
    (∀ r', r' ≠ Reg.r0 → (allowMemTmp = true → r' ≠ Reg.r5) →
      (∀ m ∈ moves.toList, m.1 ≠ .reg r') → st'.regs r' = st.regs r') ∧
    (∀ a : UInt64,
      (∀ m ∈ moves.toList, ∀ off, m.1 = .stack off → ∀ k < 8,
        a ≠ st.regs Reg.r10 + signExt16 off + UInt64.ofNat k) →
      st'.mem a = st.mem a) := by
  unfold emitParallelLocMoves
  dsimp only
  let pending := moves.filter (fun p => p.1 != p.2)
  have hSub : ∀ m ∈ pending.toList, m ∈ moves.toList ∧ m.1 ≠ m.2 := by
    intro m hm
    have h1 := List.mem_filter.mp (Array.toList_filter ▸ hm)
    exact ⟨h1.1, bne_iff_ne.mp h1.2⟩
  have hFilterDisj : ∀ (i j : Nat) (hi : i < pending.size) (hj : j < pending.size),
      i ≠ j → locsConflict pending[i].1 pending[j].1 = false := by
    -- Filter preserves pairwise disjointness because it is a subsequence of `moves`.
    have hSubList : ∀ (l : List (Loc × Loc)) (p : Loc × Loc → Bool),
        (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j → locsConflict l[i].1 l[j].1 = false) →
        ∀ (i j : Nat) (hi : i < (l.filter p).length) (hj : j < (l.filter p).length),
          i ≠ j → locsConflict (l.filter p)[i].1 (l.filter p)[j].1 = false := by
      intro l p
      induction l with
      | nil => intro _ i _ hi; cases hi
      | cons x xs ih =>
        intro hAll i j hi hj hne
        have hTail : ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
            a ≠ b → locsConflict xs[a].1 xs[b].1 = false := fun a b ha hb hab =>
          hAll (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (by omega)
        have hHead : ∀ y ∈ xs, locsConflict x.1 y.1 = false := by
          intro y hy
          rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
          exact hAll 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (by omega)
        simp only [List.filter_cons] at hi hj ⊢
        by_cases hp : p x = true
        · have hi' : i < (x :: xs.filter p).length := by simpa [hp] using hi
          have hj' : j < (x :: xs.filter p).length := by simpa [hp] using hj
          simp only [hp, ↓reduceIte]
          cases i with
          | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact hHead _ (List.mem_filter.mp (List.getElem_mem (Nat.lt_of_succ_lt_succ hj'))).1
          | succ i' =>
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              rw [locsConflict_symm]
              exact hHead _ (List.mem_filter.mp (List.getElem_mem (Nat.lt_of_succ_lt_succ hi'))).1
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact ih hTail i' j' (Nat.lt_of_succ_lt_succ hi') (Nat.lt_of_succ_lt_succ hj') (by omega)
        · have hpf : p x = false := Bool.eq_false_iff.mpr hp
          have hi' : i < (xs.filter p).length := by simpa [hpf] using hi
          have hj' : j < (xs.filter p).length := by simpa [hpf] using hj
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          exact ih hTail i j hi' hj' hne
    intro i j hi hj hne
    have hiL : i < (moves.toList.filter (fun p => p.1 != p.2)).length := by
      have : (moves.filter (fun p => p.1 != p.2)).toList = moves.toList.filter (fun p => p.1 != p.2) := Array.toList_filter
      rw [← this, Array.length_toList]; exact hi
    have hjL : j < (moves.toList.filter (fun p => p.1 != p.2)).length := by
      have : (moves.filter (fun p => p.1 != p.2)).toList = moves.toList.filter (fun p => p.1 != p.2) := Array.toList_filter
      rw [← this, Array.length_toList]; exact hj
    have hL := hSubList moves.toList (fun p => p.1 != p.2)
      (fun a b ha hb hab => hDstDisj a b ha hb hab) i j hiL hjL hne
    have hGetP : ∀ (t : Nat) (ht : t < pending.size) (htL : t < (moves.toList.filter (fun p => p.1 != p.2)).length),
        pending[t] = (moves.toList.filter (fun p => p.1 != p.2))[t] := by
      intro t ht htL
      have hArr : pending.toList = moves.toList.filter (fun p => p.1 != p.2) := Array.toList_filter
      have hOpt := congrArg (fun l => l[t]?) hArr
      rw [List.getElem?_eq_getElem (by simpa using ht), List.getElem?_eq_getElem htL] at hOpt
      simpa using Option.some.inj hOpt
    rw [hGetP i hi hiL, hGetP j hj hjL]
    exact hL
  have hInv : PendingMovesInv pending Reg.r0 Reg.r5 allowMemTmp :=
    { dst_valid := fun m hm =>
        let hV := hDstValid m (hSub m hm).1
        ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1⟩
      dst_disj := hFilterDisj
      no_self := fun m hm => (hSub m hm).2
      src_not_r10 := fun m hm => (hSrcValid m (hSub m hm).1).1
      src_memTmp_safe := fun m hm hu =>
        let ⟨ha, hall⟩ := hMemTmpSafe m (hSub m hm).1 hu
        ⟨ha, fun p hp => hall p (hSub p hp).1 (hSub p hp).2⟩
      conflict_eq := fun d s ⟨m1, hm1, hd⟩ ⟨m2, hm2, hs⟩ hc => by
        subst hd; subst hs
        cases h1 : m1.1 with
        | reg r1 =>
          cases h2 : m2.2 with
          | reg r2 =>
            rw [h1, h2] at hc; simp only [locsConflict, beq_iff_eq] at hc; exact congrArg Loc.reg hc
          | stack _ | imm _ => rw [h1, h2] at hc; simp [locsConflict] at hc
        | stack o1 =>
          cases h2 : m2.2 with
          | stack o2 =>
            rw [h1, h2] at hc; simp only [locsConflict, decide_eq_true_eq] at hc
            have hMod1 := (hDstValid m1 (hSub m1 hm1).1).2.2.2.2 o1 h1
            have hMod2 := (hSrcValid m2 (hSub m2 hm2).1).2 o2 h2
            have hEqInt : o1.toInt = o2.toInt := by omega
            exact congrArg Loc.stack (Int16.toInt_inj.mp hEqInt)
          | reg _ | imm _ => rw [h1, h2] at hc; simp [locsConflict] at hc
        | imm v => exact absurd h1 ((hDstValid m1 (hSub m1 hm1).1).1 v) }
  have hLoop := emitParallelLocMovesLoop_sound Reg.r0 Reg.r5 allowMemTmp (by decide) (by decide) (by decide)
    pending.size (pending.size * 4 + 16) pending st rfl (by omega) hInv
  refine ⟨?_, hLoop.2.1, hLoop.2.2.1, ?_, ?_⟩
  · intro m hm
    by_cases hSelf : m.1 = m.2
    · -- Self-move `m.1 = m.2`: not in `pending`, and no other move in `pending` conflicts with `m.1`!
      rcases List.mem_iff_getElem.mp hm with ⟨i, hi, hmEq⟩
      have hiS : i < moves.size := by simpa using hi
      have hmEq' : moves[i] = m := by simpa using hmEq
      subst hmEq'
      have hDisjPend : ∀ q ∈ pending.toList, locsConflict q.1 moves[i].1 = false := by
        intro q hq
        have ⟨hqM, hqNe⟩ := hSub q hq
        rcases List.mem_iff_getElem.mp hqM with ⟨j, hj, hqEq⟩
        have hjS : j < moves.size := by simpa using hj
        have hqEq' : moves[j] = q := by simpa using hqEq
        subst hqEq'
        have hij : j ≠ i := fun h => hqNe (h ▸ hSelf)
        exact hDstDisj j i hjS hiS hij
      have hV := hDstValid moves[i] hm
      rw [← hSelf]
      cases hD : moves[i].1 with
      | imm v => exact absurd hD (hV.1 v)
      | reg dr =>
        have hDr0 : dr ≠ Reg.r0 := fun h => hV.2.2.1 (hD.trans (congrArg Loc.reg h))
        have hDr5 : allowMemTmp = true → dr ≠ Reg.r5 := fun ha h => hV.2.2.2.1 ha (hD.trans (congrArg Loc.reg h))
        have hNot : ∀ q ∈ pending.toList, q.1 ≠ .reg dr := fun q hq hEq => by
          have hc := hDisjPend q hq; rw [hEq, hD] at hc; simp [locsConflict] at hc
        exact hLoop.2.2.2.1 dr hDr0 hDr5 hNot
      | stack doff =>
        unfold readLoc; rw [hLoop.2.1]
        apply loadBytes_eq_of_mem_agree
        intro b hb
        apply hLoop.2.2.2.2
        intro q hq qoff hqEq bk hbk hAddrEq
        have hc := hDisjPend q hq; rw [hqEq, hD] at hc
        have hGap := (locsConflict_false_sound (.stack qoff) (.stack doff) hc).2 qoff doff rfl rfl
        exact (stack_offset_gap_ne (st.regs Reg.r10) qoff doff bk b hbk hb hGap).symm hAddrEq
    · have hmIn : m ∈ pending.toList := by
        rw [show pending.toList = moves.toList.filter (fun p => p.1 != p.2) from Array.toList_filter]
        exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hSelf⟩
      exact hLoop.1 m hmIn
  · intro r' h0 h5 hNot
    exact hLoop.2.2.2.1 r' h0 h5 (fun m hm => hNot m (hSub m hm).1)
  · intro a hOut
    exact hLoop.2.2.2.2 a (fun m hm => hOut m (hSub m hm).1)

/-! ## 3. Full Interprocedural & Syscall/CPI SbfIR Operational Semantics -/

/-- Host syscall semantics at the `SbfIR` level, parameterized by an arbitrary host environment `σ`
    (e.g. `Svm.InvokeCtx` in `asymmetric-research/lean-svm` or `SvmState` metadata in `LeanSVM`). -/
structure IRSyscallSem (σ : Type) where
  /-- Execute syscall `sym` on register arguments `(r1, r2, r3, r4, r5)`, byte memory `mem`, and
      host environment `env`, returning `some (retVal, mem', env')` on success or `none` on trap. -/
  call : String → (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) → (UInt64 → UInt8) → σ →
    Option (UInt64 × (UInt64 → UInt8) × σ)

/-- Lookup a helper function by its assembly label prefix. -/
def findHelper? (helpers : List Func) (lbl : String) : Option Func :=
  helpers.find? (fun h => h.labelPrefix == lbl)

/-- Outcome of evaluating a full multi-function `SbfIR` program with syscalls & internal calls. -/
inductive IRProgOutcome (σ : Type) where
  | halted (retVal : UInt64) (mem : UInt64 → UInt8) (env : σ)
  | stuck

/-- Extract up to 5 argument values from `args : Array VReg` (missing args default to `0`). -/
def evalCallArgs (irst : IRState) (args : Array VReg) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (if h0 : 0 < args.size then irst.vregs args[0] else 0,
   if h1 : 1 < args.size then irst.vregs args[1] else 0,
   if h2 : 2 < args.size then irst.vregs args[2] else 0,
   if h3 : 3 < args.size then irst.vregs args[3] else 0,
   if h4 : 4 < args.size then irst.vregs args[4] else 0)

/-- Bind a function's `params` from incoming register arguments `(r1..r5)` into a fresh `IRState`. -/
def initFuncIRState (f : Func) (args : List UInt64) (mem : UInt64 → UInt8)
    (stackPtr rodataBase : UInt64) : IRState :=
  let st0 : IRState := { vregs := fun _ => 0, mem, stackPtr, rodataBase }
  bindParallelVals st0 (f.params.toList.zip args)

/-- Fuel-indexed full operational semantics for a multi-function `Program` with:
    - All 13 straight-line `SbfIR` statements,
    - `.cmp` comparison statements,
    - `.syscall` host calls updating `(mem, env)` and returning `r0` into `dst?`,
    - `.call` internal sBPF v3 helper calls with `stackPtr + 4096` call frames! -/
def evalIRProgBlocks {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (f : Func) :
    Nat → BlockId → IRState → σ → IRProgOutcome σ
  | 0, _, _, _ => .stuck
  | fuel + 1, bid, irst, env =>
    match findBlock? f.blocks.toList bid with
    | none => .stuck
    | some blk =>
      match evalIRProgStmts prog sys fuel blk.stmts.toList irst env with
      | none => .stuck
      | some (irst1, env1) =>
        match evalIRTerm blk.term irst1 with
        | .ret v => .halted v irst1.mem env1
        | .trap => .stuck
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => .stuck
          | some tb =>
            if args.size == tb.params.size then
              evalIRProgBlocks prog sys f fuel tgt (bindBlockParams tb.params args irst1) env1
            else .stuck
where
  evalIRProgStmts {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat) :
      List Stmt → IRState → σ → Option (IRState × σ)
    | [], irst, env => some (irst, env)
    | s :: rest, irst, env =>
      match s with
      | .syscall dst? sym args =>
        match sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => none
        | some (rv, mem', env') =>
          let irst1 := irst.setMem mem'
          let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
          evalIRProgStmts prog sys fuel rest irst2 env'
      | .call dst? fnLabel args =>
        match findHelper? prog.helpers.toList fnLabel with
        | none => none
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase
            match evalIRProgBlocks prog sys hf fuel 0 calleeSt env with
            | .stuck => none
            | .halted rv mem' env' =>
              let irst1 := irst.setMem mem'
              let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
              evalIRProgStmts prog sys fuel rest irst2 env'
          else none
      | _ =>
        match evalIRStmt s irst with
        | none => none
        | some irst1 => evalIRProgStmts prog sys fuel rest irst1 env

/-- Top-level execution of a compiled `LeanSVM.Compiler.Program` entrypoint `prog.entry`
    starting at block `0` with Solana input pointer `inputPtr` in `r1`. -/
def evalIRProg {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat)
    (inputPtr : UInt64) (mem : UInt64 → UInt8) (stackPtr rodataBase : UInt64) (env : σ) :
    IRProgOutcome σ :=
  let st0 := initFuncIRState prog.entry [inputPtr] mem stackPtr rodataBase
  evalIRProgBlocks prog sys prog.entry fuel 0 st0 env

/-! ## 4. Spill-Aware Refinement Relation & Full-Program Validator -/

/-- Spill-aware refinement from `IRState` to `MachState` for function `f` with aligned user stack
    `base`, total frame `total`, live set `live`, and outer caller spill regions `outerSpills`:
    1. `irst.mem` and `mst.mem` agree on EVERY byte outside `outerSpills ∪ inFrameSpill sp base total`.
    2. `irst.stackPtr = mst.regs r10` and `irst.rodataBase = mst.rodataBase`.
    3. Every live `VReg` has its exact value in `readLoc mst (getLoc alloc v)` (register, stack
       spill slot, or rematerialized immediate!). -/
structure IRRefinesMachSpill (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (live : List VReg)
    (irst : IRState) (mst : MachState) : Prop where
  mem_agree : MemAgreeOutside (fun a => outerSpills a ∨ inFrameSpill irst.stackPtr base total a)
    irst.mem mst.mem
  sp_eq     : irst.stackPtr = mst.regs Reg.r10
  rodata_eq : irst.rodataBase = mst.rodataBase
  live_eq   : ∀ v ∈ live, irst.vregs v = readLoc mst (getLoc alloc v)

theorem IRRefinesMachSpill.mono {alloc : AllocResult} {base total : Nat}
    {outerSpills : UInt64 → Prop} {l1 l2 : List VReg} {irst : IRState} {mst : MachState}
    (hRef : IRRefinesMachSpill alloc base total outerSpills l1 irst mst)
    (hSub : ∀ v ∈ l2, v ∈ l1) :
    IRRefinesMachSpill alloc base total outerSpills l2 irst mst :=
  ⟨hRef.mem_agree, hRef.sp_eq, hRef.rodata_eq, fun v hv => hRef.live_eq v (hSub v hv)⟩

/-- Decidable block-lookup equivalence supporting RPO block reordering (`f.blocks` vs `alloc.orderedBlocks`):
    both lists have the same length and `findBlock?` returns the EXACT same `Block` for every `BlockId`! -/
def blocksLookupEquiv (bs1 bs2 : List Block) : Bool :=
  bs1.length == bs2.length &&
  bs1.all (fun b => findBlock? bs2 b.id == some b) &&
  bs2.all (fun b => findBlock? bs1 b.id == some b)

theorem blocksLookupEquiv_findBlock {bs1 bs2 : List Block}
    (_hNoDup1 : listNoDup (bs1.map (·.id)) = true)
    (hEq : blocksLookupEquiv bs1 bs2 = true) (bid : BlockId) :
    findBlock? bs1 bid = findBlock? bs2 bid := by
  unfold blocksLookupEquiv at hEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hEq
  rcases hEq with ⟨⟨_, h12⟩, h21⟩
  cases hF1 : findBlock? bs1 bid with
  | some b1 =>
    have hMem1 : b1 ∈ bs1 := List.mem_of_find?_eq_some hF1
    have hId1 : b1.id = bid := eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid) hF1)
    rw [← hId1]
    exact (h12 b1 hMem1).symm
  | none =>
    cases hF2 : findBlock? bs2 bid with
    | none => rfl
    | some b2 =>
      have hMem2 : b2 ∈ bs2 := List.mem_of_find?_eq_some hF2
      have hId2 : b2.id = bid := eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid) hF2)
      have hIn1 := h21 b2 hMem2
      rw [hId2, hF1] at hIn1
      cases hIn1

/-- Decidable full-function translation validator supporting:
    - Stack spills (`.stack off`),
    - `.cmp` statements,
    - `.syscall` statements (`args.size ≤ 5`),
    - `.call` statements (`args.size ≤ 5`, exact callee arity match in `helpers`),
    - Non-coalesced parallel edge moves (`emitParallelLocMoves`),
    - Entry block parameter prologues (`f.params` in `r1..r5`),
    - RPO block reordering (`blocksLookupEquiv`)! -/
def validateFuncRefinementFull (helpers : List Func) (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg)) : Bool :=
  let baseAligned := alignedBaseStack f.stackAllocBytes
  let totalStack := alloc.totalStackBytes
  (f.params.size ≤ 5) &&
  checkAllocCert f alloc inCert outCert &&
  blocksLookupEquiv f.blocks.toList alloc.orderedBlocks.toList &&
  (match findBlock? alloc.orderedBlocks.toList 0 with
   | some b0 => b0.params.isEmpty && (lookupLive inCert 0).all (fun v => f.params.contains v)
   | none => false) &&
  alloc.orderedBlocks.toList.all fun blk =>
    let bIn := lookupLive inCert blk.id
    let bOut := lookupLive outCert blk.id
    bIn.all (vregLocValid baseAligned totalStack alloc) &&
    bOut.all (vregLocValid baseAligned totalStack alloc) &&
    blk.term.edges.all (fun (tgt, _) => tgt != 0) &&
    blk.stmts.toList.all fun s =>
      match s with
      | .syscall _ _ args => args.size ≤ 5
      | .call _ lbl args =>
        args.size ≤ 5 &&
        match findHelper? helpers lbl with
        | some hf => args.size == hf.params.size
        | none => false
      | _ => true

/-- Per-function allocation & liveness certificate bundle. -/
structure FuncCert where
  func    : Func
  alloc   : AllocResult
  inCert  : List (BlockId × List VReg)
  outCert : List (BlockId × List VReg)

/-- Decidable whole-program validator for a complete multi-function `Program` (`entry` + `helpers`). -/
def validateProgramRefinement (prog : Program) (entryCert : FuncCert)
    (helperCerts : List FuncCert) : Bool :=
  checkProgramCFG prog &&
  (entryCert.func.name == prog.entry.name &&
   entryCert.func.params == prog.entry.params &&
   blocksLookupEquiv entryCert.func.blocks.toList prog.entry.blocks.toList &&
   entryCert.func.stackAllocBytes == prog.entry.stackAllocBytes) &&
  (helperCerts.length == prog.helpers.size) &&
  (List.zip helperCerts prog.helpers.toList).all (fun (hc, hf) =>
    hc.func.name == hf.name &&
    hc.func.labelPrefix == hf.labelPrefix &&
    hc.func.params == hf.params &&
    blocksLookupEquiv hc.func.blocks.toList hf.blocks.toList &&
    hc.func.stackAllocBytes == hf.stackAllocBytes) &&
  validateFuncRefinementFull prog.helpers.toList prog.entry entryCert.alloc entryCert.inCert entryCert.outCert &&
  (List.zip helperCerts prog.helpers.toList).all (fun (hc, hf) =>
    validateFuncRefinementFull prog.helpers.toList hf hc.alloc hc.inCert hc.outCert)

/-- Build certificates using `allocateRegisters` + `computeLivenessCert` for a `Func`. -/
def buildFuncCert (f : Func) : FuncCert :=
  let alloc := allocateRegisters f
  let (inCert, outCert) := computeLivenessCert f alloc.orderedBlocks
  { func := f, alloc, inCert, outCert }

/-- One-shot decidable whole-program validator running `allocateRegisters`, `computeLivenessCert`,
    and `validateProgramRefinement` across `prog.entry` and every helper in `prog.helpers`! -/
def validateProgramRefinementAuto (prog : Program) : Bool :=
  let entryCert := buildFuncCert prog.entry
  let helperCerts := prog.helpers.toList.map buildFuncCert
  validateProgramRefinement prog entryCert helperCerts

/-! ## 5. Single-Statement Full Spill-Aware Soundness (`evalIRStmt_refines_emitStmt_spill`) -/

/-- Helper: every memory write in a non-store straight-line `emitStmt` only touches the
    destination stack spill slot `.stack off` (inside `inFrameSpill sp base total`)! -/
theorem emitStmt_nonMem_preserves_mem_outside_spill (f : Func) (alloc : AllocResult)
    (base total : Nat) (s : Stmt) (cnt : Nat) (st : MachState)
    (hsStraight : isStraightIRStmt s = true)
    (hNotMem : stmtIsNonMem s = true)
    (hDstV : stmtDstValid base total alloc s = true) :
    MemAgreeOutside (inFrameSpill (st.regs Reg.r10) base total)
      (execStraight (emitStmt f alloc s cnt #[]).1.toList st).mem st.mem := by
  -- Helper: a straight-line prefix with no stores followed by one spill store to `off`
  have hPreThenSpill : ∀ (pre : Array Insn) (off : Int16) (stIn : MachState) (last : Insn),
      (execStraight pre.toList stIn).mem = stIn.mem →
      (execStraight pre.toList stIn).regs Reg.r10 = stIn.regs Reg.r10 →
      -(total : Int) ≤ off.toInt → off.toInt ≤ -(base : Int) - 8 →
      (last = .stx .b8 Reg.r10 Reg.r0 off ∨ ∃ i32, last = .stImm .b8 Reg.r10 off i32) →
      MemAgreeOutside (inFrameSpill (stIn.regs Reg.r10) base total)
        (execStraight (pre.push last).toList stIn).mem stIn.mem := by
    intro pre off stIn last hPreMem hPreR10 hLo hHi hLast
    rw [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil]
    rcases hLast with rfl | ⟨i32, rfl⟩
    · simp only [execInsn, setMem_mem, hPreMem, hPreR10]
      exact storeBytes_spill_preserves_outside stIn.mem (stIn.regs Reg.r10) base total off _ hLo hHi
    · simp only [execInsn, setMem_mem, hPreMem, hPreR10]
      exact storeBytes_spill_preserves_outside stIn.mem (stIn.regs Reg.r10) base total off _ hLo hHi
  -- Helper: `loadVReg` preserves `mem` and `r10` (for scratch ≠ r10)
  have hLoadPres : ∀ (v : VReg) (sc : Reg) (st0 : MachState), sc ≠ Reg.r10 →
      (execStraight (loadVReg alloc v sc #[]).2.toList st0).mem = st0.mem ∧
      (execStraight (loadVReg alloc v sc #[]).2.toList st0).regs Reg.r10 = st0.regs Reg.r10 := by
    intro v sc st0 hne
    have hL := loadVReg_sound alloc v sc st0
    exact ⟨hL.2.2.1, hL.2.1 Reg.r10 hne.symm⟩
  -- For any `d` defined by `s` allocated to `.stack off`, extract `locWellFormed` bounds
  have hStackBounds : ∀ (d : VReg) (off : Int16),
      s.defReg? = some d → getLoc alloc d = .stack off →
      -(total : Int) ≤ off.toInt ∧ off.toInt ≤ -(base : Int) - 8 := by
    intro d off hDef hLoc
    have hP := stmtDstValid_sound base total alloc s d hDstV hDef
    rw [hLoc] at hP
    have hBounds := (locWellFormed_sound base total).2.1 off hP.1
    exact ⟨hBounds.2.1, hBounds.1⟩
  cases s with
  | constImm d val =>
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg dr =>
      intro a _
      simp [emitConst64_sound]
    | stack off =>
      have ⟨hLo, hHi⟩ := hStackBounds d off rfl hloc
      cases fitsInt32 val with
      | some i32 =>
        exact hPreThenSpill #[] off st (.stImm .b8 Reg.r10 off i32) rfl rfl hLo hHi (Or.inr ⟨i32, rfl⟩)
      | none =>
        exact hPreThenSpill (emitConst64 Reg.r0 val #[]) off st (.stx .b8 Reg.r10 Reg.r0 off)
          (by simp [emitConst64_sound]) (by simp [emitConst64_sound, setReg_ne st Reg.r0 Reg.r10 _ (by decide)])
          hLo hHi (Or.inl rfl)
  | constRodata d roOff =>
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg dr => intro a _; simp [execInsn]
    | stack off =>
      have ⟨hLo, hHi⟩ := hStackBounds d off rfl hloc
      exact hPreThenSpill #[.lddwRodata Reg.r0 roOff] off st (.stx .b8 Reg.r10 Reg.r0 off)
        (by simp [execInsn]) (by simp [execInsn, setReg_ne st Reg.r0 Reg.r10 _ (by decide)])
        hLo hHi (Or.inl rfl)
  | mov d src =>
    unfold emitStmt; dsimp only
    have hdstP := stmtDstValid_sound base total alloc (.mov d src) d hDstV rfl
    cases hloc : getLoc alloc d with
    | imm _ =>
      have hNI := hdstP.2.2.2.1 (fun _ _ h => by cases h)
      exact absurd hloc (hNI _)
    | reg dr =>
      have hdr10 : dr ≠ Reg.r10 := fun h => hdstP.2.2.1 (hloc.trans (congrArg Loc.reg h))
      have ⟨hM, _⟩ := hLoadPres src dr st hdr10
      dsimp only; split
      · intro a _; rw [hM]
      · intro a _; rw [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil]; simp [execInsn, hM]
    | stack off =>
      have ⟨hLo, hHi⟩ := hStackBounds d off rfl hloc
      have hL := loadVReg_sound alloc src Reg.r0 st
      rcases hlv : loadVReg alloc src Reg.r0 #[] with ⟨sr, o1⟩
      rw [hlv] at hL; dsimp only at hL
      unfold storeVReg; rw [hloc]
      rw [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil]
      simp only [execInsn, setMem_mem, hL.2.2.1, hL.2.1 Reg.r10 (by decide)]
      exact storeBytes_spill_preserves_outside st.mem (st.regs Reg.r10) base total off _ hLo hHi
  | neg64 d src =>
    unfold emitStmt; dsimp only
    have hdstP := stmtDstValid_sound base total alloc (.neg64 d src) d hDstV rfl
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg dr =>
      have hdr10 : dr ≠ Reg.r10 := fun h => hdstP.2.2.1 (hloc.trans (congrArg Loc.reg h))
      have ⟨hM, _⟩ := hLoadPres src dr st hdr10
      dsimp only; split
      · intro a _; rw [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil]; simp [execInsn, hM]
      · intro a _; simp [Array.toList_push, execStraight_append, execInsn, hM]
    | stack off =>
      have ⟨hLo, hHi⟩ := hStackBounds d off rfl hloc
      have ⟨hM, hR10⟩ := hLoadPres src Reg.r0 st (by decide)
      dsimp only
      apply hPreThenSpill _ off st (.stx .b8 Reg.r10 Reg.r0 off) _ _ hLo hHi (Or.inl rfl)
      · split <;> simp [Array.toList_push, execStraight_append, execInsn, hM]
      · split
        · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hR10]
        · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hR10]
  | binImm op d l imm =>
    unfold emitStmt; dsimp only
    have hdstP := stmtDstValid_sound base total alloc (.binImm op d l imm) d hDstV rfl
    have hEmitAlu : ∀ (dr : Reg) (eo : BinOp) (ei : Int32) (acc : Array Insn) (st0 : MachState),
        dr ≠ Reg.r10 → (execStraight acc.toList st0).mem = st0.mem →
        (execStraight acc.toList st0).regs Reg.r10 = st0.regs Reg.r10 →
        let out :=
          if op == .sub64 && imm.toInt == -2147483648 then
            (acc.push (.alu64Imm .add dr 1073741824)).push (.alu64Imm .add dr 1073741824)
          else if eo.is32 then
            let a1 := acc.push (.alu32Imm eo.toAluOp dr ei)
            if eo.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov dr dr) else a1
          else acc.push (.alu64Imm eo.toAluOp dr ei)
        (execStraight out.toList st0).mem = st0.mem ∧
        (execStraight out.toList st0).regs Reg.r10 = st0.regs Reg.r10 := by
      intro dr eo ei acc st0 hdr10 hM hR
      dsimp only
      split
      · simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil, execInsn,
          setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm, hM, hR, and_self]
      · split
        · split
          · simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil, execInsn]
            constructor
            · exact hM
            · rw [setReg_ne _ dr Reg.r10 _ hdr10.symm, setReg_ne _ dr Reg.r10 _ hdr10.symm, hR]
          · simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil, execInsn]
            exact ⟨hM, by rw [setReg_ne _ dr Reg.r10 _ hdr10.symm, hR]⟩
        · simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil, execInsn]
          exact ⟨hM, by rw [setReg_ne _ dr Reg.r10 _ hdr10.symm, hR]⟩
    let effPair : BinOp × Int32 :=
      if op == .sub64 && imm.toInt != -2147483648 then
        (.add64, Int32.ofInt (-imm.toInt))
      else if op == .sub32 then
        (.add32, Int32.ofInt (-imm.toInt))
      else
        (op, op.maskShiftImm imm)
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg dr =>
      have hdr10 : dr ≠ Reg.r10 := fun h => hdstP.2.2.1 (hloc.trans (congrArg Loc.reg h))
      have ⟨hM, hR⟩ := hLoadPres l dr st hdr10
      dsimp only
      have h2M : (execStraight (if dr == (loadVReg alloc l dr #[]).1 then (loadVReg alloc l dr #[]).2
          else (loadVReg alloc l dr #[]).2.push (.alu64Reg .mov dr (loadVReg alloc l dr #[]).1)).toList st).mem = st.mem := by
        split; · exact hM
        · simp [Array.toList_push, execStraight_append, execInsn, hM]
      have h2R : (execStraight (if dr == (loadVReg alloc l dr #[]).1 then (loadVReg alloc l dr #[]).2
          else (loadVReg alloc l dr #[]).2.push (.alu64Reg .mov dr (loadVReg alloc l dr #[]).1)).toList st).regs Reg.r10 = st.regs Reg.r10 := by
        split; · exact hR
        · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ dr Reg.r10 _ hdr10.symm, hR]
      intro a _
      exact congrFun (hEmitAlu dr effPair.1 effPair.2 _ st hdr10 h2M h2R).1 a
    | stack off =>
      have ⟨hLo, hHi⟩ := hStackBounds d off rfl hloc
      have ⟨hM, hR⟩ := hLoadPres l Reg.r0 st (by decide)
      dsimp only
      have h2M : (execStraight (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then (loadVReg alloc l Reg.r0 #[]).2
          else (loadVReg alloc l Reg.r0 #[]).2.push (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)).toList st).mem = st.mem := by
        split; · exact hM
        · simp [Array.toList_push, execStraight_append, execInsn, hM]
      have h2R : (execStraight (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then (loadVReg alloc l Reg.r0 #[]).2
          else (loadVReg alloc l Reg.r0 #[]).2.push (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)).toList st).regs Reg.r10 = st.regs Reg.r10 := by
        split; · exact hR
        · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hR]
      have ⟨hAM, hAR⟩ := hEmitAlu Reg.r0 effPair.1 effPair.2 _ st (by decide) h2M h2R
      exact hPreThenSpill _ off st (.stx .b8 Reg.r10 Reg.r0 off) hAM hAR hLo hHi (Or.inl rfl)
  | binOp op d l r =>
    unfold emitStmt; dsimp only
    have hdstP := stmtDstValid_sound base total alloc (.binOp op d l r) d hDstV rfl
    have hEmitAlu : ∀ (dr sr : Reg) (acc : Array Insn) (st0 : MachState),
        dr ≠ Reg.r10 → (execStraight acc.toList st0).mem = st0.mem →
        (execStraight acc.toList st0).regs Reg.r10 = st0.regs Reg.r10 →
        let out := if op.is32 then
          let a1 := acc.push (.alu32Reg op.toAluOp dr sr)
          if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov dr dr) else a1
        else acc.push (.alu64Reg op.toAluOp dr sr)
        (execStraight out.toList st0).mem = st0.mem ∧
        (execStraight out.toList st0).regs Reg.r10 = st0.regs Reg.r10 := by
      intro dr sr acc st0 hdr10 hM hR
      dsimp only
      split
      · split
        · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ dr Reg.r10 _ hdr10.symm, hM, hR]
        · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ dr Reg.r10 _ hdr10.symm, hM, hR]
      · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ dr Reg.r10 _ hdr10.symm, hM, hR]
    have hLoad2 : ∀ (sc : Reg), sc ≠ Reg.r10 →
        (execStraight (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.toList st).mem = st.mem ∧
        (execStraight (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.toList st).regs Reg.r10 = st.regs Reg.r10 := by
      intro sc hsc
      have ⟨hM1, hR1⟩ := hLoadPres l sc st hsc
      have hApp : (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.toList =
          (loadVReg alloc l sc #[]).2.toList ++ (loadVReg alloc r Reg.r5 #[]).2.toList :=
        (loadVReg_append alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2
      rw [hApp, execStraight_append]
      have ⟨hM2, hR2⟩ := hLoadPres r Reg.r5 (execStraight (loadVReg alloc l sc #[]).2.toList st) (by decide)
      exact ⟨hM2.trans hM1, hR2.trans hR1⟩
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg dr =>
      have hdr10 : dr ≠ Reg.r10 := fun h => hdstP.2.2.1 (hloc.trans (congrArg Loc.reg h))
      have hBinReg : ∀ (sc : Reg), sc ≠ Reg.r10 →
          let lr := (loadVReg alloc l sc #[]).1
          let rr := (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).1
          let o2 := (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2
          let emitA (d0 s0 : Reg) (acc : Array Insn) : Array Insn :=
            if op.is32 then
              let a1 := acc.push (.alu32Reg op.toAluOp d0 s0)
              if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov d0 d0) else a1
            else acc.push (.alu64Reg op.toAluOp d0 s0)
          let out :=
            if dr == lr then emitA dr rr o2
            else if dr == rr then
              if op.isCommutative then emitA dr lr o2
              else (emitA Reg.r0 rr (o2.push (.alu64Reg .mov Reg.r0 lr))).push (.alu64Reg .mov dr Reg.r0)
            else emitA dr rr (o2.push (.alu64Reg .mov dr lr))
          (execStraight out.toList st).mem = st.mem := by
        intro sc hsc10
        have ⟨hM2, hR2⟩ := hLoad2 sc hsc10
        dsimp only
        split
        · exact (hEmitAlu dr _ _ st hdr10 hM2 hR2).1
        · split
          · split
            · exact (hEmitAlu dr _ _ st hdr10 hM2 hR2).1
            · have h3M : (execStraight ((loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.push
                  (.alu64Reg .mov Reg.r0 (loadVReg alloc l sc #[]).1)).toList st).mem = st.mem := by
                rw [Array.toList_push, execStraight_append]; simp [execInsn, hM2]
              have h3R : (execStraight ((loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.push
                  (.alu64Reg .mov Reg.r0 (loadVReg alloc l sc #[]).1)).toList st).regs Reg.r10 = st.regs Reg.r10 := by
                rw [Array.toList_push, execStraight_append]; simp [execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hR2]
              have h4M := (hEmitAlu Reg.r0 (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).1 _ st (by decide) h3M h3R).1
              rw [Array.toList_push, execStraight_append]; simp [execInsn, h4M]
          · have h3M : (execStraight ((loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.push
                (.alu64Reg .mov dr (loadVReg alloc l sc #[]).1)).toList st).mem = st.mem := by
              rw [Array.toList_push, execStraight_append]; simp [execInsn, hM2]
            have h3R : (execStraight ((loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).2.push
                (.alu64Reg .mov dr (loadVReg alloc l sc #[]).1)).toList st).regs Reg.r10 = st.regs Reg.r10 := by
              rw [Array.toList_push, execStraight_append]; simp [execInsn, setReg_ne _ dr Reg.r10 _ hdr10.symm, hR2]
            exact (hEmitAlu dr (loadVReg alloc r Reg.r5 (loadVReg alloc l sc #[]).2).1 _ st hdr10 h3M h3R).1
      intro a _
      have hsc10 : (if getLoc alloc r != .reg dr then dr else Reg.r0) ≠ Reg.r10 := by
        split
        · exact hdr10
        · exact (by decide : Reg.r0 ≠ Reg.r10)
      have hEq := hBinReg (if getLoc alloc r != .reg dr then dr else Reg.r0) hsc10
      have hMain : (execStraight (
        if dr == (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).1 then
          ((if op.is32 then
              let a1 := (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).2.push
                (.alu32Reg op.toAluOp dr (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1)
              if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov dr dr) else a1
            else (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).2.push
              (.alu64Reg op.toAluOp dr (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1)), cnt)
        else if dr == (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1 then
          if op.isCommutative then
            ((if op.is32 then
                let a1 := (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).2.push
                  (.alu32Reg op.toAluOp dr (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).1)
                if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov dr dr) else a1
              else (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).2.push
                (.alu64Reg op.toAluOp dr (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).1)), cnt)
          else
            let o3 := (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).2.push
              (.alu64Reg .mov Reg.r0 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).1)
            let o4 := if op.is32 then
                let a1 := o3.push (.alu32Reg op.toAluOp Reg.r0 (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1)
                if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov Reg.r0 Reg.r0) else a1
              else o3.push (.alu64Reg op.toAluOp Reg.r0 (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1)
            (o4.push (.alu64Reg .mov dr Reg.r0), cnt)
        else
          let o3 := (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).2.push
            (.alu64Reg .mov dr (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).1)
          ((if op.is32 then
              let a1 := o3.push (.alu32Reg op.toAluOp dr (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1)
              if op.toAluOp.signExtendsInAlu32 then a1.push (.alu32Reg .mov dr dr) else a1
            else o3.push (.alu64Reg op.toAluOp dr (loadVReg alloc r Reg.r5 (loadVReg alloc l (if getLoc alloc r != .reg dr then dr else Reg.r0) #[]).2).1)), cnt)).1.toList st).mem = st.mem := by
        simpa only [apply_ite Prod.fst] using hEq
      exact congrFun hMain a
    | stack off =>
      have ⟨hLo, hHi⟩ := hStackBounds d off rfl hloc
      have ⟨hM2, hR2⟩ := hLoad2 Reg.r0 (by decide)
      dsimp only
      have h3M : (execStraight (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then
            (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2
          else (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2.push
            (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)).toList st).mem = st.mem := by
        split
        · exact hM2
        · rw [Array.toList_push, execStraight_append]; simp [execInsn, hM2]
      have h3R : (execStraight (if (loadVReg alloc l Reg.r0 #[]).1 == Reg.r0 then
            (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2
          else (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).2.push
            (.alu64Reg .mov Reg.r0 (loadVReg alloc l Reg.r0 #[]).1)).toList st).regs Reg.r10 = st.regs Reg.r10 := by
        split
        · exact hR2
        · rw [Array.toList_push, execStraight_append]; simp [execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hR2]
      have ⟨h4M, h4R⟩ := hEmitAlu Reg.r0 (loadVReg alloc r Reg.r5 (loadVReg alloc l Reg.r0 #[]).2).1 _ st (by decide) h3M h3R
      exact hPreThenSpill _ off st (.stx .b8 Reg.r10 Reg.r0 off) h4M h4R hLo hHi (Or.inl rfl)
  | load sz d b off =>
    unfold emitStmt; dsimp only
    have hdstP := stmtDstValid_sound base total alloc (.load sz d b off) d hDstV rfl
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg dr =>
      have hdr10 : dr ≠ Reg.r10 := fun h => hdstP.2.2.1 (hloc.trans (congrArg Loc.reg h))
      have ⟨hM, _⟩ := hLoadPres b dr st hdr10
      intro a _; simp [Array.toList_push, execStraight_append, execInsn, hM]
    | stack soff =>
      have ⟨hLo, hHi⟩ := hStackBounds d soff rfl hloc
      have ⟨hM, hR⟩ := hLoadPres b Reg.r0 st (by decide)
      apply hPreThenSpill _ soff st (.stx .b8 Reg.r10 Reg.r0 soff) _ _ hLo hHi (Or.inl rfl)
      · simp [Array.toList_push, execStraight_append, execInsn, hM]
      · simp [Array.toList_push, execStraight_append, execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hR]
  | loadStack sz d off =>
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg _ => intro a _; simp [execInsn]
    | stack soff =>
      have ⟨hLo, hHi⟩ := hStackBounds d soff rfl hloc
      exact hPreThenSpill #[.ldx sz Reg.r0 Reg.r10 off] soff st (.stx .b8 Reg.r10 Reg.r0 soff)
        (by simp [execInsn]) (by simp [execInsn, setReg_ne st Reg.r0 Reg.r10 _ (by decide)])
        hLo hHi (Or.inl rfl)
  | stackAddr d off =>
    unfold emitStmt; dsimp only
    cases hloc : getLoc alloc d with
    | imm _ => intro a _; rfl
    | reg _ => intro a _; simp [execInsn]
    | stack soff =>
      have ⟨hLo, hHi⟩ := hStackBounds d soff rfl hloc
      exact hPreThenSpill #[.alu64Reg .mov Reg.r0 Reg.r10, .alu64Imm .add Reg.r0 (Int32.ofInt off.toInt)]
        soff st (.stx .b8 Reg.r10 Reg.r0 soff)
        (by simp [execInsn])
        (by simp [execInsn, setReg_ne _ Reg.r0 Reg.r10 _ (by decide)])
        hLo hHi (Or.inl rfl)
  | store _ _ _ _ => simp [stmtIsNonMem] at hNotMem
  | storeImm _ _ _ _ => simp [stmtIsNonMem] at hNotMem
  | storeStack _ _ _ => simp [stmtIsNonMem] at hNotMem
  | storeStackImm _ _ _ => simp [stmtIsNonMem] at hNotMem
  | cmp _ _ _ _ => simp [isStraightIRStmt] at hsStraight
  | syscall _ _ _ => simp [isStraightIRStmt] at hsStraight
  | call _ _ _ => simp [isStraightIRStmt] at hsStraight

/-- Memory safety precondition for a single `SbfIR` memory-accessing statement `s`:
    user loads/stores never touch any active compiler spill slot in `S`. -/
def stmtMemDisjointFromSpills (S : UInt64 → Prop) (irst : IRState) (s : Stmt) : Prop :=
  match s with
  | .load sz _ b off =>
    ∀ k < memSizeNat sz, ¬ S (irst.vregs b + signExt16 off + UInt64.ofNat k)
  | .loadStack sz _ off =>
    ∀ k < memSizeNat sz, ¬ S (irst.stackPtr + signExt16 off + UInt64.ofNat k)
  | .store sz b off _ =>
    ∀ k < memSizeNat sz, ¬ S (irst.vregs b + signExt16 off + UInt64.ofNat k)
  | .storeImm sz b off _ =>
    ∀ k < memSizeNat sz, ¬ S (irst.vregs b + signExt16 off + UInt64.ofNat k)
  | .storeStack sz off _ =>
    ∀ k < memSizeNat sz, ¬ S (irst.stackPtr + signExt16 off + UInt64.ofNat k)
  | .storeStackImm sz off _ =>
    ∀ k < memSizeNat sz, ¬ S (irst.stackPtr + signExt16 off + UInt64.ofNat k)
  | _ => True

/-- **HEADLINE THEOREM (`evalIRStmt_refines_emitStmt_spill`)**:
    Upgrades `evalIRStmt_refines_emitStmt` to **FULL STACK-SPILL SUPPORT** (covering all 685 spills
    in `percolator.so`!): ANY straight-line `SbfIR` statement `s` with arbitrary register,
    stack-spill, and rematerialized-immediate operands/destinations refines `CodeGen.emitStmt`
    while preserving `IRRefinesMachSpill` across `liveAfter`! -/
theorem evalIRStmt_refines_emitStmt_spill (f : Func) (alloc : AllocResult)
    (base total : Nat) (outerSpills : UInt64 → Prop) (s : Stmt) (liveAfter : List VReg)
    (hsStraight : isStraightIRStmt s = true)
    (hImmWf : stmtImmWellFormed s = true)
    (hDstV : stmtDstValid base total alloc s = true)
    (hUsesV : ∀ u ∈ s.usedRegs.toList, vregLocValid base total alloc u = true)
    (hRegS : stmtRegSafety alloc s liveAfter = true)
    (hInterf : ∀ d, s.defReg? = some d → ∀ u ∈ liveAfter, u ≠ d →
      locsConflict (getLoc alloc d) (getLoc alloc u) = false)
    (hLiveAfterValid : ∀ u ∈ liveAfter, vregLocValid base total alloc u = true)
    (irst irst' : IRState) (mst : MachState) (cnt : Nat)
    (hMemDisj : stmtMemDisjointFromSpills (fun a => outerSpills a ∨ inFrameSpill irst.stackPtr base total a) irst s)
    (hStep : evalIRStmt s irst = some irst')
    (hRef : IRRefinesMachSpill alloc base total outerSpills (liveBeforeStmt s liveAfter) irst mst) :
    let (insns, _) := emitStmt f alloc s cnt #[]
    let mst' := execStraight insns.toList mst
    IRRefinesMachSpill alloc base total outerSpills liveAfter irst' mst' := by
  let S : UInt64 → Prop := fun a => outerSpills a ∨ inFrameSpill irst.stackPtr base total a
  have hUseVal : ∀ u ∈ s.usedRegs.toList, irst.vregs u = readLoc mst (getLoc alloc u) := by
    intro u hu
    apply hRef.live_eq u
    unfold liveBeforeStmt
    by_cases hDef : some u = s.defReg?
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by simp [hDef]⟩)
    · by_cases hIn : liveAfter.contains u
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hIn, by simp [bne, beq_false_of_ne hDef]⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]; exact Or.inl hIn⟩)
  have hLivePre : ∀ u ∈ liveAfter, some u ≠ s.defReg? → irst.vregs u = readLoc mst (getLoc alloc u) := by
    intro u hu hne
    apply hRef.live_eq u
    unfold liveBeforeStmt
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, by simp [bne, beq_false_of_ne hne]⟩)
  have hMemLoadEq : ∀ (addr : UInt64) (sz : MemSize),
      (∀ k < memSizeNat sz, ¬ S (addr + UInt64.ofNat k)) →
      loadBytes irst.mem addr sz = loadBytes mst.mem addr sz := by
    intro addr sz hns
    exact loadBytes_eq_of_mem_agree irst.mem mst.mem addr sz (fun k hk => hRef.mem_agree _ (hns k hk))
  -- Helper for any non-memory def statement (works for BOTH register AND stack-spill destinations!)
  have finishDef : ∀ (d : VReg) (val : UInt64),
      s.defReg? = some d →
      irst' = irst.setVReg d val →
      stmtIsNonMem s = true →
      let mst' := execStraight (emitStmt f alloc s cnt #[]).1.toList mst
      readLoc mst' (getLoc alloc d) = val →
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc d →
        (∀ u ∈ liveAfter, u ≠ d → getLoc alloc u = .reg r' → mst'.regs r' = mst.regs r')) →
      mst'.regs Reg.r10 = mst.regs Reg.r10 →
      (∀ o, (∀ off, getLoc alloc d = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
        readLoc mst' (.stack o) = readLoc mst (.stack o)) →
      IRRefinesMachSpill alloc base total outerSpills liveAfter irst' mst' := by
    intro d val hDef hIrstEq hNotMem mst' hReadD hRegPres hR10 hStackPres
    have hSpillMem := emitStmt_nonMem_preserves_mem_outside_spill f alloc base total s cnt mst
      hsStraight hNotMem hDstV
    rw [← hRef.sp_eq] at hSpillMem
    have hMemAg' : MemAgreeOutside (fun a => outerSpills a ∨ inFrameSpill irst'.stackPtr base total a)
        irst'.mem mst'.mem := by
      rw [hIrstEq, IRState.setVReg_mem, IRState.setVReg_stackPtr]
      intro a hna
      have h1 := hRef.mem_agree a hna
      have h2 := hSpillMem a (fun hin => hna (Or.inr hin))
      exact h1.trans h2.symm
    refine ⟨hMemAg', by rw [hIrstEq, IRState.setVReg_stackPtr, hR10, hRef.sp_eq],
            by rw [hIrstEq, IRState.setVReg_rodata, execStraight_rodata, hRef.rodata_eq], ?_⟩
    intro u hu
    by_cases hud : u = d
    · subst hud; rw [hIrstEq, IRState.setVReg_same, hReadD]
    · rw [hIrstEq, IRState.setVReg_ne _ d u _ hud, hLivePre u hu (by simp [hDef, hud])]
      have huProps := vregLocValid_sound base total alloc u (hLiveAfterValid u hu)
      have hnc := locsConflict_false_sound (getLoc alloc d) (getLoc alloc u) (hInterf d hDef u hu hud)
      cases hlocU : getLoc alloc u with
      | imm _ => rfl
      | reg ru =>
        have hruR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
        have hruD : Loc.reg ru ≠ getLoc alloc d := fun h => hnc.1 ru ru h.symm hlocU rfl
        exact (hRegPres ru hruR0 hruD u hu hud hlocU).symm
      | stack ou =>
        have hGap : ∀ off, getLoc alloc d = .stack off → Int.natAbs (ou.toInt - off.toInt) ≥ 8 := by
          intro off hdOff
          have hG := hnc.2 off ou hdOff hlocU
          omega
        exact (hStackPres ou hGap).symm
  -- Helper for any user store statement (preserves all spill slots via `hMemDisj`!)
  have finishStore : ∀ (addr : UInt64) (sz : MemSize) (val : UInt64),
      s.defReg? = none →
      irst' = irst.setMem (storeBytes irst.mem addr sz val) →
      (∀ k < memSizeNat sz, ¬ S (addr + UInt64.ofNat k)) →
      let mst' := execStraight (emitStmt f alloc s cnt #[]).1.toList mst
      mst'.mem = storeBytes mst.mem addr sz val →
      (∀ r', r' ≠ Reg.r0 → ∀ u ∈ liveAfter, getLoc alloc u = .reg r' → mst'.regs r' = mst.regs r') →
      mst'.regs Reg.r10 = mst.regs Reg.r10 →
      IRRefinesMachSpill alloc base total outerSpills liveAfter irst' mst' := by
    intro addr sz val hDef hIrstEq hSafe mst' hMemEq hRegPres hR10
    have ⟨hAg', hSpillPres⟩ := storeBytes_user_preserves_agree irst.mem mst.mem addr sz val hRef.mem_agree hSafe
    refine ⟨by rw [hIrstEq, IRState.setMem_mem, IRState.setMem_stackPtr, hMemEq]; exact hAg',
            by rw [hIrstEq, IRState.setMem_stackPtr, hR10, hRef.sp_eq],
            by rw [hIrstEq, IRState.setMem_rodata, execStraight_rodata, hRef.rodata_eq], ?_⟩
    intro u hu
    rw [hIrstEq, IRState.setMem_vregs, hLivePre u hu (by simp [hDef])]
    have huProps := vregLocValid_sound base total alloc u (hLiveAfterValid u hu)
    cases hlocU : getLoc alloc u with
    | imm _ => rfl
    | reg ru =>
      have hruR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
      exact (hRegPres ru hruR0 u hu hlocU).symm
    | stack ou =>
      rw [hlocU] at huProps
      have hB := (locWellFormed_sound base total).2.1 ou huProps.1
      unfold readLoc; rw [hR10, hMemEq]
      symm
      apply loadBytes_eq_of_mem_agree
      intro k hk
      apply hSpillPres
      exact Or.inr ⟨ou, k, hB.2.1, hB.1, hk, by rw [hRef.sp_eq]⟩
  cases s with
  | constImm d val =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.constImm d val) d hDstV rfl
    by_cases hImm : ∃ v, getLoc alloc d = .imm v
    · rcases hImm with ⟨v, hloc⟩
      have hv : v = val := hdstP.2.2.2.2 d val v rfl hloc; subst hv
      exact finishDef d v rfl hStep.symm rfl (by simp [hloc, readLoc])
        (fun r' _ _ _ _ _ _ => by simp [emitStmt, hloc]) (by simp [emitStmt, hloc])
        (fun o _ => by simp [emitStmt, hloc])
    · have hNI : ∀ v, getLoc alloc d ≠ .imm v := fun v hv => hImm ⟨v, hv⟩
      have hE := emitStmt_constImm_sound f alloc d val cnt mst hNI hdstP.2.2.1
      exact finishDef d val rfl hStep.symm rfl hE.1
        (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
        (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
  | constRodata d off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.constRodata d off) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_constRodata_sound f alloc d off cnt mst hNI hdstP.2.2.1
    have hStackPres : ∀ o, (∀ soff, getLoc alloc d = .stack soff → Int.natAbs (o.toInt - soff.toInt) ≥ 8) →
        readLoc (execStraight (emitStmt f alloc (.constRodata d off) cnt #[]).1.toList mst) (.stack o) =
          readLoc mst (.stack o) := by
      intro o hGap
      unfold emitStmt; dsimp only
      cases hloc : getLoc alloc d with
      | imm v => exact absurd hloc (hNI v)
      | reg dr =>
        have hdr10 : dr ≠ Reg.r10 := fun h => hdstP.2.2.1 (hloc.trans (congrArg Loc.reg h))
        simp [readLoc, execInsn, setReg_ne mst dr Reg.r10 _ hdr10.symm]
      | stack soff =>
        simp only [Array.toList_push, List.nil_append, List.cons_append, execStraight_cons, execStraight_nil,
          execInsn, readLoc, setMem_regs, setMem_mem, setReg_mem, setReg_ne mst Reg.r0 Reg.r10 _ (by decide)]
        exact loadBytes_storeBytes_b8_nonOverlapping_stack mst.mem (mst.regs Reg.r10) o soff _ (hGap soff hloc)
    exact finishDef d (irst.rodataBase + off.toUInt64) rfl hStep.symm rfl
      (by rw [hRef.rodata_eq]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD) hE.2.2.1 hStackPres
  | mov d src =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.mov d src) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_mov_sound f alloc d src cnt mst hNI hdstP.2.2.1
    have hSrc := hUseVal src (by simp [Stmt.usedRegs])
    exact finishDef d (irst.vregs src) rfl hStep.symm rfl (by rw [hSrc]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
      (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
  | neg64 d src =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.neg64 d src) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_neg64_sound f alloc d src cnt mst hNI hdstP.2.2.1
    have hSrc := hUseVal src (by simp [Stmt.usedRegs])
    exact finishDef d (0 - irst.vregs src) rfl hStep.symm rfl (by rw [hSrc]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
      (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
  | binImm op d l imm =>
    unfold evalIRStmt at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hStep
    have hdstP := stmtDstValid_sound base total alloc (.binImm op d l imm) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_binImm_sound f alloc op d l imm cnt mst hNI hdstP.2.2.1
    have hL := hUseVal l (by simp [Stmt.usedRegs])
    exact finishDef d (evalBinImm op (irst.vregs l) imm) rfl hStep.symm rfl
      (by rw [hL]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
      (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
  | binOp op d l r =>
    unfold evalIRStmt at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    injection hStep with hStep
    have hdstP := stmtDstValid_sound base total alloc (.binOp op d l r) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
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
    have hE := emitStmt_binOp_sound f alloc op d l r cnt mst hNI hdstP.2.1 hdstP.2.2.1 hrV.2.1 hR5
    have hL := hUseVal l (by simp [Stmt.usedRegs])
    have hR := hUseVal r (by simp [Stmt.usedRegs])
    have h10R5 : match getLoc alloc r with | .reg _ => True | _ => Reg.r10 ≠ Reg.r5 := by
      cases getLoc alloc r with
      | reg _ => trivial
      | stack _ => exact (by decide : Reg.r10 ≠ Reg.r5)
      | imm _ => exact (by decide : Reg.r10 ≠ Reg.r5)
    refine finishDef d (evalBinOp op (irst.vregs l) (irst.vregs r)) rfl hStep.symm rfl
      (by rw [hL, hR]; exact hE.1) ?_ (hE.2.1 Reg.r10 (by decide) h10R5 (fun h => hdstP.2.2.1 h.symm)) hE.2.2
    intro r' hr0 hrD u hu hud hlocU
    apply hE.2.1 r' hr0 _ hrD
    unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
    cases hrl : getLoc alloc r with
    | reg _ => trivial
    | stack _ | imm _ =>
      simp only [hrl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, Stmt.isCallLike, Bool.false_eq_true, and_true, Stmt.defReg?, Option.some.injEq] at hRegS
      rcases hRegS.2 u hu with hEq | hNe5
      · exact absurd hEq hud
      · intro h5; exact bne_iff_ne.mp hNe5 (hlocU.trans (congrArg Loc.reg h5))
  | load sz d b off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.load sz d b off) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_load_sound f alloc sz d b off cnt mst hNI hdstP.2.2.1
    have hB := hUseVal b (by simp [Stmt.usedRegs])
    have hLoadEq := hMemLoadEq (irst.vregs b + signExt16 off) sz hMemDisj
    exact finishDef d (loadBytes irst.mem (irst.vregs b + signExt16 off) sz) rfl hStep.symm rfl
      (by rw [hLoadEq, hB]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
      (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
  | loadStack sz d off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.loadStack sz d off) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_loadStack_sound f alloc sz d off cnt mst hNI hdstP.2.2.1
    have hLoadEq := hMemLoadEq (irst.stackPtr + signExt16 off) sz hMemDisj
    exact finishDef d (loadBytes irst.mem (irst.stackPtr + signExt16 off) sz) rfl hStep.symm rfl
      (by rw [hLoadEq, hRef.sp_eq]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
      (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
  | stackAddr d off =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hdstP := stmtDstValid_sound base total alloc (.stackAddr d off) d hDstV rfl
    have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hE := emitStmt_stackAddr_sound f alloc d off cnt mst hNI hdstP.2.2.1
    exact finishDef d (irst.stackPtr + signExt16 off) rfl hStep.symm rfl
      (by rw [hRef.sp_eq]; exact hE.1)
      (fun r' hr0 hrD _ _ _ _ => hE.2.1 r' hr0 hrD)
      (hE.2.1 Reg.r10 (by decide) (fun h => hdstP.2.2.1 h.symm)) hE.2.2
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
    have h10R5 : match getLoc alloc v with | .reg _ => True | _ => Reg.r10 ≠ Reg.r5 := by
      cases getLoc alloc v with
      | reg _ => trivial
      | stack _ => exact (by decide : Reg.r10 ≠ Reg.r5)
      | imm _ => exact (by decide : Reg.r10 ≠ Reg.r5)
    refine finishStore (irst.vregs b + signExt16 off) sz (irst.vregs v) rfl hStep.symm hMemDisj
      (by rw [hB, hV]; exact hE.1) ?_ (hE.2 Reg.r10 (by decide) h10R5)
    intro r' hr0 u hu hlocU
    apply hE.2 r' hr0
    unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
    cases hvl : getLoc alloc v with
    | reg _ => trivial
    | stack _ | imm _ =>
      simp only [hvl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, Stmt.isCallLike, Bool.false_eq_true, and_true, Stmt.defReg?, reduceCtorEq, false_or] at hRegS
      intro h5; exact bne_iff_ne.mp (hRegS.2 u hu) (hlocU.trans (congrArg Loc.reg h5))
  | storeImm sz b off imm =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hE := emitStmt_storeImm_sound f alloc sz b off imm cnt mst
    have hB := hUseVal b (by simp [Stmt.usedRegs])
    exact finishStore (irst.vregs b + signExt16 off) sz (signExt32 imm) rfl hStep.symm hMemDisj
      (by rw [hB]; exact hE.1) (fun r' hr0 _ _ _ => hE.2 r' hr0) (hE.2 Reg.r10 (by decide))
  | storeStack sz off v =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hE := emitStmt_storeStack_sound f alloc sz off v cnt mst
    have hV := hUseVal v (by simp [Stmt.usedRegs])
    exact finishStore (irst.stackPtr + signExt16 off) sz (irst.vregs v) rfl hStep.symm hMemDisj
      (by rw [hRef.sp_eq, hV]; exact hE.1) (fun r' hr0 _ _ _ => hE.2 r' hr0) (hE.2 Reg.r10 (by decide))
  | storeStackImm sz off imm =>
    simp only [evalIRStmt, Option.some.injEq] at hStep
    have hE := emitStmt_storeStackImm_sound f alloc sz off imm cnt mst
    exact finishStore (irst.stackPtr + signExt16 off) sz (signExt32 imm) rfl hStep.symm hMemDisj
      (by rw [hRef.sp_eq]; exact hE.1) (fun r' _ _ _ _ => hE.2 r') (hE.2 Reg.r10)
  | cmp _ _ _ _ => simp [isStraightIRStmt] at hsStraight
  | syscall _ _ _ => simp [isStraightIRStmt] at hsStraight
  | call _ _ _ => simp [isStraightIRStmt] at hsStraight

/-! ## 6. Compositional Bridges: `.cmp`, `storeVReg`, Edge Moves, Entry Prologue, Call Args -/

/-- Storing return value `r0` (or `targetReg`) via `storeVReg alloc d srcReg #[]` refines
    updating `irst.setVReg d val` while preserving all live-after vregs `u ≠ d` and all memory
    outside the current frame's spill region! -/
theorem storeVReg_refines_setVReg_spill (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (liveAfter : List VReg)
    (d : VReg) (srcReg : Reg) (val : UInt64)
    (irst : IRState) (mst : MachState)
    (hMemAgree : MemAgreeOutside (fun a => outerSpills a ∨ inFrameSpill irst.stackPtr base total a) irst.mem mst.mem)
    (hSpEq : irst.stackPtr = mst.regs Reg.r10)
    (hRoEq : irst.rodataBase = mst.rodataBase)
    (hSrcVal : mst.regs srcReg = val)
    (hLivePres : ∀ u ∈ liveAfter, u ≠ d → irst.vregs u = readLoc mst (getLoc alloc u))
    (hDstLoc : locWellFormed base total (getLoc alloc d) = true)
    (hDstNotImm : ∀ v, getLoc alloc d ≠ .imm v)
    (hInterf : ∀ u ∈ liveAfter, u ≠ d → locsConflict (getLoc alloc d) (getLoc alloc u) = false) :
    let mst' := execStraight (storeVReg alloc d srcReg #[]).toList mst
    IRRefinesMachSpill alloc base total outerSpills liveAfter (irst.setVReg d val) mst' := by
  have hDstP := locWellFormed_sound base total
  cases hloc : getLoc alloc d with
  | imm v => exact absurd hloc (hDstNotImm v)
  | reg dr =>
    have hDrValid : dr ≠ Reg.r0 ∧ dr ≠ Reg.r10 := by
      have hW := hDstLoc; rw [hloc] at hW
      have h1 := hDstP.1 dr hW
      exact ⟨h1.1, h1.2.1⟩
    unfold storeVReg; rw [hloc]
    by_cases hEqR : dr = srcReg
    · have hBeq : (dr == srcReg) = true := beq_iff_eq.mpr hEqR
      simp only [hBeq, ↓reduceIte, Array.toList_empty, execStraight_nil]
      refine ⟨hMemAgree, hSpEq, hRoEq, fun u hu => ?_⟩
      by_cases hud : u = d
      · subst hud; simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hloc, readLoc, hEqR, hSrcVal]
      · simp only [IRState.setVReg, beq_false_of_ne hud, Bool.false_eq_true, ↓reduceIte]
        exact hLivePres u hu hud
    · have hBeq : (dr == srcReg) = false := beq_false_of_ne hEqR
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte,
        show (#[] : Array Insn).push (.alu64Reg .mov dr srcReg) = #[.alu64Reg .mov dr srcReg] from rfl,
        show (#[.alu64Reg .mov dr srcReg] : Array Insn).toList = [.alu64Reg .mov dr srcReg] from rfl,
        execStraight_cons, execStraight_nil, execInsn, evalAlu64]
      refine ⟨hMemAgree, hSpEq.trans (setReg_ne mst dr Reg.r10 _ hDrValid.2.symm).symm, hRoEq, fun u hu => ?_⟩
      by_cases hud : u = d
      · subst hud; simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hloc, readLoc, setReg_same, hSrcVal]
      · simp only [IRState.setVReg, beq_false_of_ne hud, Bool.false_eq_true, ↓reduceIte]
        have hDisj := hInterf u hu hud; rw [hloc] at hDisj
        have hEqU : readLoc (mst.setReg dr (mst.regs srcReg)) (getLoc alloc u) = readLoc mst (getLoc alloc u) := by
          cases huLoc : getLoc alloc u with
          | imm _ => rfl
          | reg ur =>
            rw [huLoc] at hDisj
            have hne : dr ≠ ur := (locsConflict_false_sound (.reg dr) (.reg ur) hDisj).1 dr ur rfl rfl
            exact setReg_ne mst dr ur _ hne.symm
          | stack uoff =>
            unfold readLoc; rw [setReg_mem, setReg_ne mst dr Reg.r10 _ hDrValid.2.symm]
        exact (hLivePres u hu hud).trans hEqU.symm
  | stack doff =>
    have hBounds := hDstP.2.1 doff (by rw [hloc] at hDstLoc; exact hDstLoc)
    unfold storeVReg; rw [hloc]
    simp only [show (#[] : Array Insn).push (.stx .b8 Reg.r10 srcReg doff) = #[.stx .b8 Reg.r10 srcReg doff] from rfl,
      show (#[.stx .b8 Reg.r10 srcReg doff] : Array Insn).toList = [.stx .b8 Reg.r10 srcReg doff] from rfl,
      execStraight_cons, execStraight_nil, execInsn]
    refine ⟨?_, hSpEq, hRoEq, fun u hu => ?_⟩
    · intro a ha
      have hNotSpill : ¬inFrameSpill (mst.regs Reg.r10) base total a := by
        rw [← hSpEq]; exact fun hs => ha (Or.inr hs)
      have hOut := storeBytes_spill_preserves_outside mst.mem (mst.regs Reg.r10) base total doff
        (mst.regs srcReg) hBounds.2.1 hBounds.1 a hNotSpill
      exact (hMemAgree a ha).trans hOut.symm
    · by_cases hud : u = d
      · subst hud
        simp only [IRState.setVReg, beq_self_eq_true, ↓reduceIte, hloc, readLoc, setMem_regs, setMem_mem]
        rw [loadBytes_storeBytes_b8_same, hSrcVal]
      · simp only [IRState.setVReg, beq_false_of_ne hud, Bool.false_eq_true, ↓reduceIte]
        have hDisj := hInterf u hu hud; rw [hloc] at hDisj
        have hEqU : readLoc (mst.setMem (storeBytes mst.mem (mst.regs Reg.r10 + signExt16 doff) .b8 (mst.regs srcReg))) (getLoc alloc u) =
            readLoc mst (getLoc alloc u) := by
          cases huLoc : getLoc alloc u with
          | imm _ => rfl
          | reg _ => rfl
          | stack uoff =>
            rw [huLoc] at hDisj
            have hGap := (locsConflict_false_sound (.stack doff) (.stack uoff) hDisj).2 doff uoff rfl rfl
            unfold readLoc; rw [setMem_regs, setMem_mem]
            have hGapSym : Int.natAbs (uoff.toInt - doff.toInt) ≥ 8 := by omega
            exact loadBytes_storeBytes_b8_nonOverlapping_stack mst.mem (mst.regs Reg.r10) uoff doff _ hGapSym
        exact (hLivePres u hu hud).trans hEqU.symm

/-- Soundness of the `.cmp` prelude (`loadVReg lhs r0`, `loadVReg rhs r5`) + diamond result write
    (`targetReg := if op.evalU64 lhsVal rhsVal then 1 else 0`) + `storeVReg dst targetReg`:
    directly refines `evalIRStmt irst (.cmp op d l r)` under `IRRefinesMachSpill`! -/
theorem cmp_diamond_refines_spill (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (liveBefore liveAfter : List VReg)
    (op : CmpOp) (d l r : VReg) (irst : IRState) (mst : MachState)
    (hRef : IRRefinesMachSpill alloc base total outerSpills liveBefore irst mst)
    (hLiveSub : ∀ u ∈ liveAfter, u ≠ d → u ∈ liveBefore)
    (hLiveValid : ∀ u ∈ liveAfter, u ≠ d → vregLocValid base total alloc u = true)
    (hUsesIn : l ∈ liveBefore ∧ r ∈ liveBefore)
    (hDstV : stmtDstValid base total alloc (.cmp op d l r) = true)
    (hUsesV : vregLocValid base total alloc l = true ∧ vregLocValid base total alloc r = true)
    (hRegS : stmtRegSafety alloc (.cmp op d l r) liveAfter = true)
    (hInterf : ∀ u ∈ liveAfter, u ≠ d → locsConflict (getLoc alloc d) (getLoc alloc u) = false) :
    let (lr, o1) := loadVReg alloc l Reg.r0 #[]
    let (rr, o2) := loadVReg alloc r Reg.r5 o1
    let targetReg :=
      match getLoc alloc d with
      | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
      | .stack _ | .imm _ => Reg.r0
    let mstPre := execStraight o2.toList mst
    let condVal : UInt64 := if op.evalU64 (mstPre.regs lr) (mstPre.regs rr) then 1 else 0
    let mstMid := mstPre.setReg targetReg condVal
    let mst' := execStraight (storeVReg alloc d targetReg #[]).toList mstMid
    mstPre.regs lr = irst.vregs l ∧
    mstPre.regs rr = irst.vregs r ∧
    IRRefinesMachSpill alloc base total outerSpills liveAfter
      (irst.setVReg d (if op.evalU64 (irst.vregs l) (irst.vregs r) then 1 else 0)) mst' := by
  have hdstP := stmtDstValid_sound base total alloc (.cmp op d l r) d hDstV rfl
  have hNI : ∀ v, getLoc alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
  have hrV := vregLocValid_sound base total alloc r hUsesV.2
  have hR5 : match getLoc alloc r with | .reg _ => True | _ => getLoc alloc l ≠ .reg Reg.r5 ∧ getLoc alloc d ≠ .reg Reg.r5 := by
    unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
    cases hrl : getLoc alloc r with
    | reg _ => trivial
    | stack _ | imm _ =>
      simp only [hrl, ↓reduceIte, Bool.and_eq_true, Stmt.isCallLike, Bool.false_eq_true, and_true] at hRegS
      exact ⟨bne_iff_ne.mp hRegS.1.1, bne_iff_ne.mp hRegS.1.2⟩
  let lr := (loadVReg alloc l Reg.r0 #[]).1
  let o1 := (loadVReg alloc l Reg.r0 #[]).2
  let rr := (loadVReg alloc r Reg.r5 o1).1
  let o2 := (loadVReg alloc r Reg.r5 o1).2
  have hApp := loadVReg_append alloc r Reg.r5 o1
  have hL1 := loadVReg_sound alloc l Reg.r0 mst
  let st1 := execStraight o1.toList mst
  have hL2 := loadVReg_sound alloc r Reg.r5 st1
  have hPreEq : execStraight o2.toList mst = execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1 := by
    have hL : o2.toList = o1.toList ++ (loadVReg alloc r Reg.r5 #[]).2.toList := hApp.2
    rw [hL, execStraight_append]
  have hRREq : rr = (loadVReg alloc r Reg.r5 #[]).1 := hApp.1
  have hLrNotR5 : match getLoc alloc r with | .reg _ => True | _ => lr ≠ Reg.r5 := by
    cases hrl : getLoc alloc r with
    | reg _ => trivial
    | stack _ | imm _ =>
      rw [hrl] at hR5
      cases hll : getLoc alloc l with
      | reg lreg =>
        simp only [lr, loadVReg, hll]
        intro hEq; exact hR5.1 (hll.trans (congrArg Loc.reg hEq))
      | stack _ | imm _ =>
        simp only [lr, loadVReg, hll]; exact (by decide : Reg.r0 ≠ Reg.r5)
  have hLrVal : (execStraight o2.toList mst).regs lr = irst.vregs l := by
    rw [hPreEq]
    have hPres : (execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1).regs lr = st1.regs lr := by
      cases hrl : getLoc alloc r with
      | reg _ => simp [loadVReg, hrl]
      | stack _ | imm _ =>
        rw [hrl] at hLrNotR5
        exact hL2.2.1 lr hLrNotR5
    rw [hPres]
    exact hL1.1.trans (hRef.live_eq l hUsesIn.1).symm
  have hRrVal : (execStraight o2.toList mst).regs rr = irst.vregs r := by
    rw [hPreEq, hRREq]
    have hRead1 : readLoc st1 (getLoc alloc r) = readLoc mst (getLoc alloc r) := by
      cases hrl : getLoc alloc r with
      | imm _ => rfl
      | reg rreg =>
        have hne0 : rreg ≠ Reg.r0 := fun h => hrV.2.1 (hrl.trans (congrArg Loc.reg h))
        exact hL1.2.1 rreg hne0
      | stack roff =>
        have hM1 : (execStraight o1.toList mst).mem = mst.mem := hL1.2.2.1
        have hR1 : (execStraight o1.toList mst).regs Reg.r10 = mst.regs Reg.r10 := hL1.2.1 Reg.r10 (by decide)
        dsimp only [readLoc, st1]
        rw [hM1, hR1]
    exact hL2.1.trans (hRead1.trans (hRef.live_eq r hUsesIn.2).symm)
  refine ⟨hLrVal, hRrVal, ?_⟩
  let targetReg :=
    match getLoc alloc d with
    | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
    | .stack _ | .imm _ => Reg.r0
  have hTargetNotR10 : targetReg ≠ Reg.r10 := by
    cases hdl : getLoc alloc d with
    | reg dr =>
      simp only [targetReg, hdl]
      split
      · intro h; exact hdstP.2.2.1 (hdl.trans (congrArg Loc.reg h))
      · exact (by decide : Reg.r0 ≠ Reg.r10)
    | stack _ | imm _ =>
      simp only [targetReg, hdl]; exact (by decide : Reg.r0 ≠ Reg.r10)
  have hPreMem : (execStraight o2.toList mst).mem = mst.mem := by
    rw [hPreEq]; exact hL2.2.2.1.trans hL1.2.2.1
  have hPreR10 : (execStraight o2.toList mst).regs Reg.r10 = mst.regs Reg.r10 := by
    rw [hPreEq]; exact (hL2.2.1 Reg.r10 (by decide)).trans (hL1.2.1 Reg.r10 (by decide))
  have hPreRo : (execStraight o2.toList mst).rodataBase = mst.rodataBase := by
    rw [hPreEq]; exact hL2.2.2.2.trans hL1.2.2.2
  have hTargetIsDOr0 : targetReg = Reg.r0 ∨ getLoc alloc d = .reg targetReg := by
    cases hdl : getLoc alloc d with
    | reg dr =>
      simp only [targetReg, hdl]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | stack _ | imm _ =>
      simp only [targetReg, hdl]; exact Or.inl trivial
  let mstMid := (execStraight o2.toList mst).setReg targetReg
    (if op.evalU64 ((execStraight o2.toList mst).regs lr) ((execStraight o2.toList mst).regs rr) then 1 else 0)
  apply storeVReg_refines_setVReg_spill alloc base total outerSpills liveAfter d targetReg
    (if op.evalU64 (irst.vregs l) (irst.vregs r) then 1 else 0) irst mstMid
  · simp only [mstMid, setReg_mem, hPreMem]; exact hRef.mem_agree
  · simp only [mstMid, setReg_ne _ targetReg Reg.r10 _ hTargetNotR10.symm, hPreR10]; exact hRef.sp_eq
  · simp only [mstMid, setReg_rodata, hPreRo]; exact hRef.rodata_eq
  · simp only [mstMid, setReg_same, hLrVal, hRrVal]
  · intro u hu hud
    have huIn : u ∈ liveBefore := hLiveSub u hu hud
    have hDisjU := hInterf u hu hud
    have hPresU : readLoc mstMid (getLoc alloc u) = readLoc mst (getLoc alloc u) := by
      cases huLoc : getLoc alloc u with
      | imm _ => rfl
      | stack uoff =>
        unfold readLoc
        simp only [mstMid, setReg_mem, hPreMem,
          setReg_ne _ targetReg Reg.r10 _ hTargetNotR10.symm, hPreR10]
      | reg ur =>
        have hUrValid := vregLocValid_sound base total alloc u (hLiveValid u hu hud)
        have hNotR0 : ur ≠ Reg.r0 := fun h0 => hUrValid.2.1 (huLoc.trans (congrArg Loc.reg h0))
        have hNotTarget : ur ≠ targetReg := by
          rcases hTargetIsDOr0 with hT0 | hTD
          · rw [hT0]; exact hNotR0
          · rw [hTD, huLoc] at hDisjU
            exact (locsConflict_false_sound (.reg targetReg) (.reg ur) hDisjU).1 targetReg ur rfl rfl |>.symm
        have hNotR5 : match getLoc alloc r with | .reg _ => True | _ => ur ≠ Reg.r5 := by
          unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hRegS
          cases hrl : getLoc alloc r with
          | reg _ => trivial
          | stack _ | imm _ =>
            simp only [hrl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              beq_iff_eq, Stmt.isCallLike, Bool.false_eq_true, and_true, Stmt.defReg?, Option.some.injEq] at hRegS
            rcases hRegS.2 u hu with hEq | hNe5
            · exact absurd hEq hud
            · intro h5; exact bne_iff_ne.mp hNe5 (huLoc.trans (congrArg Loc.reg h5))
        simp only [readLoc, mstMid, setReg_ne _ targetReg ur _ hNotTarget]
        rw [hPreEq]
        have h2 : (execStraight (loadVReg alloc r Reg.r5 #[]).2.toList st1).regs ur = st1.regs ur := by
          cases hrl : getLoc alloc r with
          | reg _ => simp [loadVReg, hrl]
          | stack _ | imm _ => rw [hrl] at hNotR5; exact hL2.2.1 ur hNotR5
        exact h2.trans (hL1.2.1 ur hNotR0)
    exact (hRef.live_eq u huIn).trans hPresU.symm
  · exact hdstP.1
  · exact hNI
  · exact hInterf

/-- Helper: pure `List.zip` parallel move array for edge moves (`tb.params ← args`). -/
def edgeMoveArray (alloc : AllocResult) (params args : List VReg) : Array (Loc × Loc) :=
  (List.zip params args).toArray.map (fun (p, a) => (getLoc alloc p, getLoc alloc a))

/-- Helper: pure parallel move array for function entry prologue (`f.params ← r1..r5`). -/
def entryPrologueMoveArray (alloc : AllocResult) (params : List VReg) : Array (Loc × Loc) :=
  (List.zip params [Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]).toArray.map
    (fun (p, r) => (getLoc alloc p, .reg r))

/-- Helper: pure parallel move array for call/syscall argument marshaling (`r1..r5 ← args`). -/
def callArgMoveArray (alloc : AllocResult) (args : List VReg) : Array (Loc × Loc) :=
  (List.zip [Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] args).toArray.map
    (fun (r, a) => (.reg r, getLoc alloc a))

private theorem argRegs_nodup_getElem (i j : Nat) (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; exact hi)) ≠
    ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][j]'(by simp; exact hj)) := by
  have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj5 with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (intro h; cases h)

private theorem r0_not_mem_argRegs : Reg.r0 ∉ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by decide
private theorem r6_not_mem_argRegs : Reg.r6 ∉ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by decide
private theorem r7_not_mem_argRegs : Reg.r7 ∉ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by decide
private theorem r8_not_mem_argRegs : Reg.r8 ∉ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by decide
private theorem r9_not_mem_argRegs : Reg.r9 ∉ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by decide
private theorem r10_not_mem_argRegs : Reg.r10 ∉ ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : List Reg) := by decide

/-- Helper: `LowerProofs.bindBlockParams` binds every `p ∈ params` (at index `i`) to
    `irst.vregs args[i]` when `params` has no duplicates and `params.size = args.size`,
    and preserves every `u ∉ params`! -/
theorem bindBlockParams_lookup (irst : IRState) (params args : Array VReg)
    (hLen : params.size = args.size) (hNoDup : listNoDup params.toList = true) :
    (∀ (i : Nat) (hi : i < params.toList.length),
      (LowerProofs.bindBlockParams params args irst).vregs params.toList[i] =
        irst.vregs (args.toList[i]'(by simpa [hLen] using hi))) ∧
    (∀ u, u ∉ params.toList → (LowerProofs.bindBlockParams params args irst).vregs u = irst.vregs u) ∧
    (LowerProofs.bindBlockParams params args irst).mem = irst.mem ∧
    (LowerProofs.bindBlockParams params args irst).stackPtr = irst.stackPtr ∧
    (LowerProofs.bindBlockParams params args irst).rodataBase = irst.rodataBase := by
  have hAux : ∀ (ps : List VReg) (vals : List UInt64) (st0 : IRState),
      (hL : ps.length = vals.length) → listNoDup ps = true →
      (∀ (i : Nat) (hi : i < ps.length),
        (ps.zip vals |>.foldl (fun s (p, v) => s.setVReg p v) st0).vregs ps[i] = vals[i]'(by omega)) ∧
      (∀ u, u ∉ ps →
        (ps.zip vals |>.foldl (fun s (p, v) => s.setVReg p v) st0).vregs u = st0.vregs u) ∧
      (ps.zip vals |>.foldl (fun s (p, v) => s.setVReg p v) st0).mem = st0.mem ∧
      (ps.zip vals |>.foldl (fun s (p, v) => s.setVReg p v) st0).stackPtr = st0.stackPtr ∧
      (ps.zip vals |>.foldl (fun s (p, v) => s.setVReg p v) st0).rodataBase = st0.rodataBase := by
    intro ps
    induction ps with
    | nil =>
      intro vals st0 hL _
      cases vals with
      | nil => exact ⟨(fun _ hi => by cases hi), fun _ _ => rfl, rfl, rfl, rfl⟩
      | cons _ _ => simp at hL
    | cons p rest ih =>
      intro vals st0 hL hND
      cases vals with
      | nil => simp at hL
      | cons v vs =>
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hND
        have hStep := ih vs (st0.setVReg p v) (by simpa using hL) hND.2
        simp only [List.zip_cons_cons, List.foldl_cons]
        refine ⟨?_, ?_, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            rw [hStep.2.1 p hND.1]
            simp [IRState.setVReg]
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hStep.1 i' (Nat.lt_of_succ_lt_succ hi)
        · intro u hu
          have hne : u ≠ p := fun h => hu (h ▸ List.mem_cons_self ..)
          have hnot : u ∉ rest := fun h => hu (List.mem_cons_of_mem p h)
          rw [hStep.2.1 u hnot]
          simp [IRState.setVReg, hne]
  have hMain := hAux params.toList (args.toList.map irst.vregs) irst (by simp [hLen]) hNoDup
  have hBindEq : LowerProofs.bindBlockParams params args irst =
      (params.toList.zip (args.toList.map irst.vregs)).foldl (fun s (p, v) => s.setVReg p v) irst := by
    have hBP : ∀ (pairs : List (VReg × UInt64)) (s0 : IRState),
        bindParallelVals s0 pairs = pairs.foldl (fun s (p, v) => s.setVReg p v) s0 := by
      intro pairs
      induction pairs with
      | nil => intro _; rfl
      | cons pv rest ihp => intro s0; exact ihp (s0.setVReg pv.1 pv.2)
    exact hBP (params.toList.zip (args.toList.map irst.vregs)) irst
  rw [hBindEq]
  refine ⟨fun i hi => ?_, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2⟩
  have h1 := hMain.1 i hi
  simpa only [List.getElem_map] using h1

/-- Soundness of non-coalesced parallel edge moves (`emitParallelLocMoves (edgeMoveArray alloc tb.params args)`):
    refines `LowerProofs.bindBlockParams tb.params args irst` under `IRRefinesMachSpill`! -/
theorem emitParallelLocMoves_refines_bindBlockParams (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (bOut tIn : List VReg) (params args : Array VReg)
    (irst : IRState) (mst : MachState)
    (hRef : IRRefinesMachSpill alloc base total outerSpills bOut irst mst)
    (hLen : params.size = args.size)
    (hNoDup : listNoDup params.toList = true)
    (hParamsValid : ∀ p ∈ params.toList, vregLocValid base total alloc p = true ∧ ∀ v, getLoc alloc p ≠ .imm v)
    (hParamsDisj : pairwiseDisjointLocs alloc params.toList = true)
    (hParamsPassDisj : ∀ p ∈ params.toList, ∀ v ∈ tIn, v ∉ params.toList → locsConflict (getLoc alloc p) (getLoc alloc v) = false)
    (hPassInOut : ∀ v ∈ tIn, v ∉ params.toList → v ∈ bOut)
    (hArgsInOut : ∀ a ∈ args.toList, a ∈ bOut ∧ vregLocValid base total alloc a = true)
    (hMemTmpOk :
      (List.zip params.toList args.toList).any (fun (p, a) => moveUsesMemTmpR5 (getLoc alloc p) (getLoc alloc a)) = true →
      (∀ v ∈ bOut, getLoc alloc v ≠ .reg Reg.r5) ∧ (∀ p ∈ params.toList, getLoc alloc p ≠ .reg Reg.r5))
    (hTInValid : ∀ v ∈ tIn, vregLocValid base total alloc v = true) :
    let moves := edgeMoveArray alloc params.toList args.toList
    let mst' := execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mst
    IRRefinesMachSpill alloc base total outerSpills tIn
      (LowerProofs.bindBlockParams params args irst) mst' := by
  let moves := edgeMoveArray alloc params.toList args.toList
  let allowMemTmp : Bool :=
    (List.zip params.toList args.toList).any (fun (p, a) => moveUsesMemTmpR5 (getLoc alloc p) (getLoc alloc a))
  have hLenL : params.toList.length = args.toList.length := by simpa using hLen
  have hMovesList : moves.toList = (List.zip params.toList args.toList).map (fun (p, a) => (getLoc alloc p, getLoc alloc a)) := by
    simp [moves, edgeMoveArray]
  have hPairDisj : ∀ (i j : Nat) (hi : i < params.toList.length) (hj : j < params.toList.length),
      i ≠ j → locsConflict (getLoc alloc params.toList[i]) (getLoc alloc params.toList[j]) = false := by
    have hAux : ∀ (l : List VReg), listNoDup l = true → pairwiseDisjointLocs alloc l = true →
        ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
          i ≠ j → locsConflict (getLoc alloc l[i]) (getLoc alloc l[j]) = false := by
      intro l
      induction l with
      | nil => intro _ _ i _ hi; cases hi
      | cons x xs ih =>
        intro hND hPD i j hi hj hne
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hND
        simp only [pairwiseDisjointLocs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at hPD
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
            have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
            rcases hPD.1 xs[j'] (List.getElem_mem hj') with hEq | hDisj
            · exact absurd (hEq ▸ List.getElem_mem hj') hND.1
            · exact hDisj
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
            rcases hPD.1 xs[i'] (List.getElem_mem hi') with hEq | hDisj
            · exact absurd (hEq ▸ List.getElem_mem hi') hND.1
            · rw [locsConflict_symm]; exact hDisj
          | succ j' =>
            exact ih hND.2 hPD.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)
    exact hAux params.toList hNoDup hParamsDisj
  have hPar := emitParallelLocMoves_sound moves allowMemTmp mst
    (by
      intro m hm
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, a⟩, hpa, rfl⟩
      have hpMem : p ∈ params.toList := (List.of_mem_zip hpa).1
      have ⟨hpV, hpNI⟩ := hParamsValid p hpMem
      have hW := vregLocValid_sound base total alloc p hpV
      refine ⟨hpNI, hW.2.2, hW.2.1, fun ha => (hMemTmpOk ha).2 p hpMem, fun o ho => ?_⟩
      dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
      exact ((locWellFormed_sound base total).2.1 o hW1).2.2)
    (by
      intro i j hi hj hne
      have hiL : i < params.toList.length := by
        have : i < moves.toList.length := by simpa using hi
        rw [hMovesList, List.length_map, List.length_zip] at this; omega
      have hjL : j < params.toList.length := by
        have : j < moves.toList.length := by simpa using hj
        rw [hMovesList, List.length_map, List.length_zip] at this; omega
      have hGet : ∀ (t : Nat) (ht : t < moves.size) (htL : t < params.toList.length),
          moves[t].1 = getLoc alloc params.toList[t] := by
        intro t ht htL
        have hEq : moves[t] = (getLoc alloc params.toList[t], getLoc alloc (args.toList[t]'(by omega))) := by
          simp [moves, edgeMoveArray, List.getElem_zip]
        exact congrArg Prod.fst hEq
      rw [hGet i hi hiL, hGet j hj hjL]
      exact hPairDisj i j hiL hjL hne)
    (by
      intro m hm
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, a⟩, hpa, rfl⟩
      have haMem : a ∈ args.toList := (List.of_mem_zip hpa).2
      have hW := vregLocValid_sound base total alloc a (hArgsInOut a haMem).2
      refine ⟨hW.2.2, fun o ho => ?_⟩
      dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
      exact ((locWellFormed_sound base total).2.1 o hW1).2.2)
    (by
      intro m hm hu
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, a⟩, hpa, rfl⟩
      have ha : allowMemTmp = true := List.any_eq_true.mpr ⟨(p, a), hpa, hu⟩
      refine ⟨ha, fun q hq _ => ?_⟩
      rw [hMovesList] at hq
      rcases List.mem_map.mp hq with ⟨⟨p2, a2⟩, hpa2, rfl⟩
      exact (hMemTmpOk ha).1 a2 (hArgsInOut a2 (List.of_mem_zip hpa2).2).1)
  have hBind := bindBlockParams_lookup irst params args hLen hNoDup
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro addr hOut
    rw [hBind.2.2.1]
    have hPres : (execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mst).mem addr = mst.mem addr := by
      apply hPar.2.2.2.2 addr
      intro m hm off hoff b hb
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, a⟩, hpa, rfl⟩
      have hpV := (hParamsValid p (List.of_mem_zip hpa).1).1
      have hW := vregLocValid_sound base total alloc p hpV
      dsimp only at hoff; have hW1 := hW.1; rw [hoff] at hW1
      have hB := (locWellFormed_sound base total).2.1 off hW1
      intro hEqAddr
      apply hOut
      rw [hBind.2.2.2.1]
      exact Or.inr ⟨off, b, hB.2.1, hB.1, hb, by rw [hRef.sp_eq]; exact hEqAddr⟩
    exact (hRef.mem_agree addr (by rw [← hBind.2.2.2.1]; exact hOut)).trans hPres.symm
  · rw [hBind.2.2.2.1]; exact hRef.sp_eq.trans hPar.2.1.symm
  · rw [hBind.2.2.2.2]; exact hRef.rodata_eq.trans hPar.2.2.1.symm
  · intro v hv
    by_cases hvP : v ∈ params.toList
    · rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, rfl⟩
      rw [hBind.1 i hi]
      have hMemZip : (params.toList[i], args.toList[i]'(by omega)) ∈ List.zip params.toList args.toList := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_zip]; omega, by simp [List.getElem_zip]⟩
      have hMemM : (getLoc alloc params.toList[i], getLoc alloc (args.toList[i]'(by omega))) ∈ moves.toList := by
        rw [hMovesList]; exact List.mem_map.mpr ⟨(params.toList[i], args.toList[i]'(by omega)), hMemZip, rfl⟩
      have hMv := hPar.1 _ hMemM
      exact (hRef.live_eq (args.toList[i]'(by omega)) (hArgsInOut _ (List.getElem_mem (by omega))).1).trans hMv.symm
    · rw [hBind.2.1 v hvP]
      have hvOut : v ∈ bOut := hPassInOut v hv hvP
      have hV := vregLocValid_sound base total alloc v (hTInValid v hv)
      have hPres : readLoc (execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mst) (getLoc alloc v) =
          readLoc mst (getLoc alloc v) := by
        cases hvLoc : getLoc alloc v with
        | imm _ => rfl
        | reg vr =>
          apply hPar.2.2.2.1 vr
          · exact fun h0 => hV.2.1 (hvLoc.trans (congrArg Loc.reg h0))
          · intro ha h5; exact (hMemTmpOk ha).1 v hvOut (hvLoc.trans (congrArg Loc.reg h5))
          · intro m hm hEq
            rw [hMovesList] at hm
            rcases List.mem_map.mp hm with ⟨⟨p, a⟩, hpa, rfl⟩
            dsimp only at hEq
            have hDisj := hParamsPassDisj p (List.of_mem_zip hpa).1 v hv hvP
            rw [hEq, hvLoc] at hDisj; simp [locsConflict] at hDisj
        | stack voff =>
          unfold readLoc; rw [hPar.2.1]
          apply loadBytes_eq_of_mem_agree
          intro b hb
          apply hPar.2.2.2.2
          intro m hm poff hpoff bk hbk hAddrEq
          rw [hMovesList] at hm
          rcases List.mem_map.mp hm with ⟨⟨p, a⟩, hpa, rfl⟩
          dsimp only at hpoff
          have hDisj := hParamsPassDisj p (List.of_mem_zip hpa).1 v hv hvP
          rw [hpoff, hvLoc] at hDisj
          have hGap := (locsConflict_false_sound (.stack poff) (.stack voff) hDisj).2 poff voff rfl rfl
          exact (stack_offset_gap_ne (mst.regs Reg.r10) poff voff bk b hbk hb hGap).symm hAddrEq
      exact (hRef.live_eq v hvOut).trans hPres.symm

/-- Soundness of function entry prologue (`emitParallelLocMoves (entryPrologueMoveArray alloc f.params)`):
    moves incoming ABI registers `r1..r5` into `f.params`'s allocated locations while preserving
    all memory outside the callee's own spill region `inFrameSpill sp base total`! -/
theorem emitParallelLocMoves_refines_entryPrologue (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (params b0In : List VReg)
    (irst : IRState) (mst : MachState)
    (hLen : params.length ≤ 5)
    (hNoDup : listNoDup params = true)
    (hParamsValid : ∀ p ∈ params, vregLocValid base total alloc p = true ∧ ∀ v, getLoc alloc p ≠ .imm v)
    (hParamsDisj : pairwiseDisjointLocs alloc params = true)
    (hInSub : ∀ v ∈ b0In, v ∈ params)
    (hMemAgree : MemAgreeOutside (fun a => outerSpills a ∨ inFrameSpill irst.stackPtr base total a) irst.mem mst.mem)
    (hSpEq : irst.stackPtr = mst.regs Reg.r10)
    (hRoEq : irst.rodataBase = mst.rodataBase)
    (hArgVals : ∀ (i : Nat) (hi : i < params.length),
      irst.vregs params[i] = mst.regs ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; omega))) :
    let moves := entryPrologueMoveArray alloc params
    let mst' := execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mst
    IRRefinesMachSpill alloc base total outerSpills b0In irst mst' := by
  let argRegs : List Reg := [Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]
  let moves := entryPrologueMoveArray alloc params
  have hMovesList : moves.toList = (List.zip params argRegs).map (fun (p, r) => (getLoc alloc p, Loc.reg r)) := by
    simp [moves, entryPrologueMoveArray, argRegs]
  have hPairDisj : ∀ (i j : Nat) (hi : i < params.length) (hj : j < params.length),
      i ≠ j → locsConflict (getLoc alloc params[i]) (getLoc alloc params[j]) = false := by
    have hAux : ∀ (l : List VReg), listNoDup l = true → pairwiseDisjointLocs alloc l = true →
        ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
          i ≠ j → locsConflict (getLoc alloc l[i]) (getLoc alloc l[j]) = false := by
      intro l
      induction l with
      | nil => intro _ _ i _ hi; cases hi
      | cons x xs ih =>
        intro hND hPD i j hi hj hne
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hND
        simp only [pairwiseDisjointLocs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq, Bool.not_eq_true'] at hPD
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
            have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
            rcases hPD.1 xs[j'] (List.getElem_mem hj') with hEq | hDisj
            · exact absurd (hEq ▸ List.getElem_mem hj') hND.1
            · exact hDisj
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
            rcases hPD.1 xs[i'] (List.getElem_mem hi') with hEq | hDisj
            · exact absurd (hEq ▸ List.getElem_mem hi') hND.1
            · rw [locsConflict_symm]; exact hDisj
          | succ j' =>
            exact ih hND.2 hPD.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)
    exact hAux params hNoDup hParamsDisj
  have hPar := emitParallelLocMoves_sound moves false mst
    (by
      intro m hm
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, r⟩, hpr, rfl⟩
      have ⟨hpV, hpNI⟩ := hParamsValid p (List.of_mem_zip hpr).1
      have hW := vregLocValid_sound base total alloc p hpV
      refine ⟨hpNI, hW.2.2, hW.2.1, (fun ha => by cases ha), fun o ho => ?_⟩
      dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
      exact ((locWellFormed_sound base total).2.1 o hW1).2.2)
    (by
      intro i j hi hj hne
      have hiL : i < params.length := by
        have : i < moves.toList.length := by simpa using hi
        rw [hMovesList, List.length_map, List.length_zip] at this
        have : argRegs.length = 5 := rfl; omega
      have hjL : j < params.length := by
        have : j < moves.toList.length := by simpa using hj
        rw [hMovesList, List.length_map, List.length_zip] at this
        have : argRegs.length = 5 := rfl; omega
      have hGet : ∀ (t : Nat) (ht : t < moves.size) (htL : t < params.length),
          moves[t].1 = getLoc alloc params[t] := by
        intro t ht htL
        have hEq : moves[t] = (getLoc alloc params[t], Loc.reg (argRegs[t]'(by simp [argRegs]; omega))) := by
          simp [moves, entryPrologueMoveArray, argRegs, List.getElem_zip]
        exact congrArg Prod.fst hEq
      rw [hGet i hi hiL, hGet j hj hjL]
      exact hPairDisj i j hiL hjL hne)
    (by
      intro m hm
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, r⟩, hpr, rfl⟩
      have hrMem : r ∈ argRegs := (List.of_mem_zip hpr).2
      refine ⟨?_, fun o ho => by cases ho⟩
      intro h10
      have hrEq : r = Reg.r10 := by cases h10; rfl
      rw [hrEq] at hrMem
      exact r10_not_mem_argRegs hrMem)
    (by
      intro m hm hu
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, r⟩, _, rfl⟩
      cases getLoc alloc p <;> simp [moveUsesMemTmpR5] at hu)
  refine ⟨?_, hSpEq.trans hPar.2.1.symm, hRoEq.trans hPar.2.2.1.symm, ?_⟩
  · intro addr hOut
    have hPres : (execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mst).mem addr = mst.mem addr := by
      apply hPar.2.2.2.2 addr
      intro m hm off hoff b hb
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨p, r⟩, hpr, rfl⟩
      have hW := vregLocValid_sound base total alloc p (hParamsValid p (List.of_mem_zip hpr).1).1
      dsimp only at hoff; have hW1 := hW.1; rw [hoff] at hW1
      have hB := (locWellFormed_sound base total).2.1 off hW1
      intro hEqAddr
      exact hOut (Or.inr ⟨off, b, hB.2.1, hB.1, hb, by rw [hSpEq]; exact hEqAddr⟩)
    exact (hMemAgree addr hOut).trans hPres.symm
  · intro v hv
    rcases List.mem_iff_getElem.mp (hInSub v hv) with ⟨i, hi, rfl⟩
    have hMemZip : (params[i], argRegs[i]'(by simp [argRegs]; omega)) ∈ List.zip params argRegs := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_zip]; simp [argRegs]; omega, by simp [List.getElem_zip]⟩
    have hMemM : (getLoc alloc params[i], Loc.reg (argRegs[i]'(by simp [argRegs]; omega))) ∈ moves.toList := by
      rw [hMovesList]; exact List.mem_map.mpr ⟨_, hMemZip, rfl⟩
    exact (hArgVals i hi).trans (hPar.1 _ hMemM).symm

/-- Soundness of call/syscall argument marshaling (`emitParallelLocMoves (callArgMoveArray alloc args)`):
    populates `r1..r_n` with `irst.vregs args[0..n-1]`, leaves ALL callee-saved registers `r6..r10`,
    `rodataBase`, and ALL of memory UNTOUCHED! -/
theorem emitParallelLocMoves_refines_callArgs (alloc : AllocResult) (base total : Nat)
    (outerSpills : UInt64 → Prop) (liveBefore : List VReg) (args : List VReg)
    (irst : IRState) (mst : MachState)
    (hRef : IRRefinesMachSpill alloc base total outerSpills liveBefore irst mst)
    (hLen : args.length ≤ 5)
    (hArgsIn : ∀ a ∈ args, a ∈ liveBefore ∧ vregLocValid base total alloc a = true) :
    let moves := callArgMoveArray alloc args
    let mst' := execStraight (emitParallelLocMoves moves Reg.r0 Reg.r5 #[]).toList mst
    (∀ (i : Nat) (hi : i < args.length),
      mst'.regs ([Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5][i]'(by simp; omega)) = irst.vregs args[i]) ∧
    mst'.mem = mst.mem ∧
    mst'.rodataBase = mst.rodataBase ∧
    (∀ r', r' = Reg.r6 ∨ r' = Reg.r7 ∨ r' = Reg.r8 ∨ r' = Reg.r9 ∨ r' = Reg.r10 →
      mst'.regs r' = mst.regs r') := by
  let argRegs : List Reg := [Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]
  let moves := callArgMoveArray alloc args
  have hMovesList : moves.toList = (List.zip argRegs args).map (fun (r, a) => (Loc.reg r, getLoc alloc a)) := by
    simp [moves, callArgMoveArray, argRegs]
  have hPar := emitParallelLocMoves_sound moves false mst
    (by
      intro m hm
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨r, a⟩, hra, rfl⟩
      have hrMem : r ∈ argRegs := (List.of_mem_zip hra).1
      refine ⟨(fun _ h => by cases h), ?_, ?_, (fun ha => by cases ha), (fun _ h => by cases h)⟩
      · intro h10; have : r = Reg.r10 := by cases h10; rfl
        rw [this] at hrMem; exact r10_not_mem_argRegs hrMem
      · intro h0; have : r = Reg.r0 := by cases h0; rfl
        rw [this] at hrMem; exact r0_not_mem_argRegs hrMem)
    (by
      intro i j hi hj hne
      have hiL : i < 5 := by
        have : i < moves.toList.length := by simpa using hi
        rw [hMovesList, List.length_map, List.length_zip] at this
        have : argRegs.length = 5 := rfl; omega
      have hjL : j < 5 := by
        have : j < moves.toList.length := by simpa using hj
        rw [hMovesList, List.length_map, List.length_zip] at this
        have : argRegs.length = 5 := rfl; omega
      have hGet : ∀ (t : Nat) (ht : t < moves.size) (htL : t < 5),
          moves[t].1 = Loc.reg (argRegs[t]'(by simp [argRegs]; exact htL)) := by
        intro t ht htL
        have hEq : moves[t] = (Loc.reg (argRegs[t]'(by simp [argRegs]; exact htL)), getLoc alloc (args[t]'(by
          have : t < moves.toList.length := by simpa using ht
          rw [hMovesList, List.length_map, List.length_zip] at this; omega))) := by
          simp [moves, callArgMoveArray, argRegs, List.getElem_zip]
        exact congrArg Prod.fst hEq
      rw [hGet i hi hiL, hGet j hj hjL]
      exact beq_false_of_ne (argRegs_nodup_getElem i j hiL hjL hne))
    (by
      intro m hm
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨r, a⟩, hra, rfl⟩
      have hW := vregLocValid_sound base total alloc a (hArgsIn a (List.of_mem_zip hra).2).2
      refine ⟨hW.2.2, fun o ho => ?_⟩
      dsimp only at ho; have hW1 := hW.1; rw [ho] at hW1
      exact ((locWellFormed_sound base total).2.1 o hW1).2.2)
    (by
      intro m hm hu
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨r, a⟩, _, rfl⟩
      simp [moveUsesMemTmpR5] at hu)
  refine ⟨?_, ?_, hPar.2.2.1, ?_⟩
  · intro i hi
    have hMemZip : (argRegs[i]'(by simp [argRegs]; omega), args[i]) ∈ List.zip argRegs args := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_zip]; simp [argRegs]; omega, by simp [List.getElem_zip]⟩
    have hMemM : (Loc.reg (argRegs[i]'(by simp [argRegs]; omega)), getLoc alloc args[i]) ∈ moves.toList := by
      rw [hMovesList]; exact List.mem_map.mpr ⟨_, hMemZip, rfl⟩
    exact (hPar.1 _ hMemM).trans (hRef.live_eq args[i] (hArgsIn args[i] (List.getElem_mem hi)).1).symm
  · funext a
    apply hPar.2.2.2.2 a
    intro m hm _ hoff
    rw [hMovesList] at hm
    rcases List.mem_map.mp hm with ⟨⟨r, _⟩, _, rfl⟩
    cases hoff
  · intro r' hr'
    apply hPar.2.2.2.1 r'
    · rcases hr' with rfl | rfl | rfl | rfl | rfl <;> exact (by decide)
    · intro ha; cases ha
    · intro m hm hEq
      rw [hMovesList] at hm
      rcases List.mem_map.mp hm with ⟨⟨r, _⟩, hra, rfl⟩
      have hrMem : r ∈ argRegs := (List.of_mem_zip hra).1
      have : r = r' := by cases hEq; rfl
      rw [this] at hrMem
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      · exact r6_not_mem_argRegs hrMem
      · exact r7_not_mem_argRegs hrMem
      · exact r8_not_mem_argRegs hrMem
      · exact r9_not_mem_argRegs hrMem
      · exact r10_not_mem_argRegs hrMem

end LeanSVM.Compiler.ProgramRefinement
