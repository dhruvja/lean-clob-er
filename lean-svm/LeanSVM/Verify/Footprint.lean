/-
  LeanSVM.Verify.Footprint
  Write-footprint algebra (`WritesWithin`, C1), read-footprint / non-interference
  (`ReadsWithin`, C2), and generic bounded-loop invariant rules (`forRange`, `forU64`,
  `natCountdown`, C6) for `SolanaM`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Specs

namespace LeanSVM.Verify

open Std.Do

/-! ### 1. Write-Footprint & Frame Algebra (`WritesWithin`, C1) -/

/-- `WritesWithin R m` asserts that whenever `m s` succeeds with post-state `s'`,
    every memory address outside `R` is byte-for-byte identical to `s.mem`. -/
def WritesWithin {α : Type} (R : UInt64 → Prop) (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → memEqOutside s'.mem s.mem R

/-- `PreservesMeta m` asserts that `m` never alters runtime metadata (`slot`, `rent`,
    `callerProgramId`, `cpiHandler`, etc.) on success. -/
def PreservesMeta {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' →
    s'.slot = s.slot ∧
    s'.epochStartTimestamp = s.epochStartTimestamp ∧
    s'.epoch = s.epoch ∧
    s'.leaderScheduleEpoch = s.leaderScheduleEpoch ∧
    s'.unixTimestamp = s.unixTimestamp ∧
    s'.rent = s.rent ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.cpiHandler = s.cpiHandler

/-- `PreservesStackSp m` asserts that `m` leaves `stackSp` unchanged on success. -/
def PreservesStackSp {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.stackSp = s.stackSp

namespace WritesWithin

theorem weaken {α : Type} {R1 R2 : UInt64 → Prop} {m : SolanaM α}
    (hSub : ∀ x, R1 x → R2 x) (h : WritesWithin R1 m) : WritesWithin R2 m :=
  fun s a s' hok x hx => h s a s' hok x (fun h1 => hx (hSub x h1))

theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) :
    WritesWithin (fun _ => False) m :=
  fun s a s' hok x _ => by rw [hp s a s' hok]

theorem of_pureM_any {α : Type} (R : UInt64 → Prop) {m : SolanaM α} (hp : PureM m) :
    WritesWithin R m :=
  weaken (fun _ h => False.elim h) (of_pureM hp)

theorem pure {α : Type} (R : UInt64 → Prop) (a : α) :
    WritesWithin R (Pure.pure a : SolanaM α) :=
  of_pureM_any R (PureM.pure a)

theorem fail {α : Type} (R : UInt64 → Prop) (code : UInt64) :
    WritesWithin R (SolanaM.fail code : SolanaM α) :=
  of_pureM_any R (PureM.fail code)

theorem require (R : UInt64 → Prop) (cond : Bool) (code : UInt64) :
    WritesWithin R (SolanaM.require cond code) :=
  of_pureM_any R (PureM.require cond code)

theorem bind {α β : Type} {R : UInt64 → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesWithin R m) (hf : ∀ a, WritesWithin R (f a)) :
    WritesWithin R (m >>= f) := by
  intro s b s' hok x hx
  rcases (bind_ok_iff m f b s s').mp hok with ⟨a, s1, h1, h2⟩
  exact (hf a s1 b s' h2 x hx).trans (hm s a s1 h1 x hx)

theorem bind_union {α β : Type} {R1 R2 : UInt64 → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesWithin R1 m) (hf : ∀ a, WritesWithin R2 (f a)) :
    WritesWithin (fun x => R1 x ∨ R2 x) (m >>= f) :=
  bind (weaken (fun _ h => Or.inl h) hm) (fun a => weaken (fun _ h => Or.inr h) (hf a))

theorem seqRight {α β : Type} {R : UInt64 → Prop} {m : SolanaM α} {n : SolanaM β}
    (hm : WritesWithin R m) (hn : WritesWithin R n) :
    WritesWithin R (m >>= fun _ => n) :=
  bind hm (fun _ => hn)

theorem ite {α : Type} {R : UInt64 → Prop} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → WritesWithin R t) (he : ¬ c → WritesWithin R e) :
    WritesWithin R (if c then t else e) := by
  intro s a s' hok
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at hok; exact ht hc s a s' hok
  · simp only [hc, ↓reduceIte] at hok; exact he hc s a s' hok

theorem dite {α : Type} {R : UInt64 → Prop} (c : Prop) [Decidable c]
    {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, WritesWithin R (t hc)) (he : ∀ hnc, WritesWithin R (e hnc)) :
    WritesWithin R (if hc : c then t hc else e hc) := by
  intro s a s' hok
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at hok; exact ht hc s a s' hok
  · simp only [hc, ↓reduceDIte] at hok; exact he hc s a s' hok

theorem cond {α : Type} {R : UInt64 → Prop} (b : Bool) {t e : SolanaM α}
    (ht : b = true → WritesWithin R t) (he : b = false → WritesWithin R e) :
    WritesWithin R (if b then t else e) := by
  cases b with
  | true => exact fun s a s' h => ht rfl s a s' h
  | false => exact fun s a s' h => he rfl s a s' h

/-! #### Master Frame Consequences -/

theorem frame {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {x : UInt64} (hx : ¬ R x) : s'.mem x = s.mem x :=
  hw s a s' hok x hx

theorem memEqRange_outside {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {base len : UInt64} (hDisj : ∀ x, inSpan base len x → ¬ R x) :
    memEqRange s'.mem s.mem base len :=
  fun x hx => hw s a s' hok x (hDisj x hx)

theorem readU8_outside {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hp : ¬ R p) : s'.readU8 p = s.readU8 p :=
  hw s a s' hok p hp

theorem readU16_outside {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hNoWrap : p.toNat + 2 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan p 2 x → ¬ R x) :
    s'.readU16 p = s.readU16 p :=
  readU16_eq_of_memEqRange hNoWrap (memEqRange_outside hw hok hDisj)

theorem readU32_outside {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hNoWrap : p.toNat + 4 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan p 4 x → ¬ R x) :
    s'.readU32 p = s.readU32 p :=
  readU32_eq_of_memEqRange hNoWrap (memEqRange_outside hw hok hDisj)

theorem readU64_outside {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hNoWrap : p.toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan p 8 x → ¬ R x) :
    s'.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hNoWrap (memEqRange_outside hw hok hDisj)

theorem readPubkey_outside {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hNoWrap : p.toNat + 32 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan p 32 x → ¬ R x) :
    readPubkey s' p = readPubkey s p :=
  readPubkey_eq_of_memEqRange hNoWrap (memEqRange_outside hw hok hDisj)

theorem readU64_disjoint_span {α : Type} {b1 l1 : UInt64} {m : SolanaM α}
    (hw : WritesWithin (inSpan b1 l1) m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hNoWrap : p.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint b1 l1 p 8) :
    s'.readU64 p = s.readU64 p :=
  readU64_outside hw hok hNoWrap (fun _ hx => not_inSpan_of_spansDisjoint hd hx)

theorem readPubkey_disjoint_span {α : Type} {b1 l1 : UInt64} {m : SolanaM α}
    (hw : WritesWithin (inSpan b1 l1) m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {p : UInt64} (hNoWrap : p.toNat + 32 ≤ 2 ^ 64) (hd : spansDisjoint b1 l1 p 32) :
    readPubkey s' p = readPubkey s p :=
  readPubkey_outside hw hok hNoWrap (fun _ hx => not_inSpan_of_spansDisjoint hd hx)

/-! #### Primitive Write-Footprint Instances -/

theorem rawStoreU8 (ptr : Ptr) (v : UInt8) :
    WritesWithin (inSpan ptr 1) (rawStoreU8 ptr v) := by
  intro s u s' hok x hx
  have hs' := (rawStoreU8_ok_iff ptr v u s s').mp hok
  subst hs'
  exact mem_writeU8_outside s ptr x v hx

theorem rawStoreU16 (ptr : Ptr) (v : UInt16) (h : ptr.toNat + 2 ≤ 2 ^ 64) :
    WritesWithin (inSpan ptr 2) (rawStoreU16 ptr v) := by
  intro s u s' hok x hx
  have hs' := (rawStoreU16_ok_iff ptr v u s s').mp hok
  subst hs'
  exact mem_writeU16_outside s ptr x v h hx

theorem rawStoreU32 (ptr : Ptr) (v : UInt32) (h : ptr.toNat + 4 ≤ 2 ^ 64) :
    WritesWithin (inSpan ptr 4) (rawStoreU32 ptr v) := by
  intro s u s' hok x hx
  have hs' := (rawStoreU32_ok_iff ptr v u s s').mp hok
  subst hs'
  exact mem_writeU32_outside s ptr x v h hx

theorem rawStoreU64 (ptr v : UInt64) (h : ptr.toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan ptr 8) (rawStoreU64 ptr v) := by
  intro s u s' hok x hx
  have hs' := (rawStoreU64_ok_iff ptr v u s s').mp hok
  subst hs'
  exact mem_writeU64_outside_span s ptr x v h hx

theorem storeU8 (ptr off : UInt64) (v : UInt8) :
    WritesWithin (inSpan (ptr + off) 1) (storeU8 ptr off v) :=
  rawStoreU8 (ptr + off) v

theorem storeU16 (ptr off : UInt64) (v : UInt16) (h : (ptr + off).toNat + 2 ≤ 2 ^ 64) :
    WritesWithin (inSpan (ptr + off) 2) (storeU16 ptr off v) :=
  rawStoreU16 (ptr + off) v h

theorem storeU32 (ptr off : UInt64) (v : UInt32) (h : (ptr + off).toNat + 4 ≤ 2 ^ 64) :
    WritesWithin (inSpan (ptr + off) 4) (storeU32 ptr off v) :=
  rawStoreU32 (ptr + off) v h

theorem storeU64 (ptr off v : UInt64) (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (ptr + off) 8) (storeU64 ptr off v) :=
  rawStoreU64 (ptr + off) v h

theorem addU64At (ptr off delta : UInt64) (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (ptr + off) 8) (addU64At ptr off delta) := by
  intro s r s' hok x hx
  rcases (addU64At_ok_iff ptr off delta r s s').mp hok with ⟨_, _, _, hs'⟩
  subst hs'
  exact mem_writeU64_outside_span s (ptr + off) x r h hx

theorem subU64At (ptr off delta err : UInt64) (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (ptr + off) 8) (subU64At ptr off delta err) := by
  intro s r s' hok x hx
  rcases (subU64At_ok_iff ptr off delta err r s s').mp hok with ⟨_, _, _, hs'⟩
  subst hs'
  exact mem_writeU64_outside_span s (ptr + off) x r h hx

theorem pubkeyCopy (dst src : Ptr) (hd : dst.toNat + 32 ≤ 2 ^ 64) :
    WritesWithin (inSpan dst 32) (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  have h8  : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hd8  : (dst + 8).toNat  = dst.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hd16 : (dst + 16).toNat = dst.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hd24 : (dst + 24).toNat = dst.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  refine bind (of_pureM_any _ (PureM.rawLoadU64 _)) fun _ =>
    bind (weaken (fun x hx => by unfold inSpan at hx ⊢; omega) (rawStoreU64 dst _ (by omega))) fun _ =>
    bind (of_pureM_any _ (PureM.rawLoadU64 _)) fun _ =>
    bind (weaken (fun x hx => by unfold inSpan at hx ⊢; omega) (rawStoreU64 (dst + 8) _ (by omega))) fun _ =>
    bind (of_pureM_any _ (PureM.rawLoadU64 _)) fun _ =>
    bind (weaken (fun x hx => by unfold inSpan at hx ⊢; omega) (rawStoreU64 (dst + 16) _ (by omega))) fun _ =>
    bind (of_pureM_any _ (PureM.rawLoadU64 _)) fun _ =>
    weaken (fun x hx => by unfold inSpan at hx ⊢; omega) (rawStoreU64 (dst + 24) _ (by omega))

theorem stackAlloc (size : UInt64) :
    WritesWithin (fun _ => False) (stackAlloc size) := by
  intro s p s' hok x _
  rcases (stackAlloc_ok_iff size p s s').mp hok with ⟨_, hs'⟩
  subst hs'; rfl

theorem setLamports (acc : AccountView) (v : UInt64)
    (h : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (acc + ABI.accLamportsOffset) 8) (AccountView.setLamports acc v) :=
  rawStoreU64 (acc + ABI.accLamportsOffset) v h

theorem writeDataU8 (acc : AccountView) (off : UInt64) (v : UInt8) :
    WritesWithin (inSpan (acc + (ABI.accDataOffset + off)) 1) (AccountView.writeDataU8 acc off v) :=
  storeU8 acc (ABI.accDataOffset + off) v

theorem writeDataU32 (acc : AccountView) (off : UInt64) (v : UInt32)
    (h : (acc + (ABI.accDataOffset + off)).toNat + 4 ≤ 2 ^ 64) :
    WritesWithin (inSpan (acc + (ABI.accDataOffset + off)) 4) (AccountView.writeDataU32 acc off v) :=
  storeU32 acc (ABI.accDataOffset + off) v h

theorem writeDataU64 (acc : AccountView) (off v : UInt64)
    (h : (acc + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (acc + (ABI.accDataOffset + off)) 8) (AccountView.writeDataU64 acc off v) :=
  storeU64 acc (ABI.accDataOffset + off) v h

theorem zeroWords (base off nWords : UInt64)
    (hNoWrap : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNoWrap : off.toNat + nWords.toNat * 8 < 2 ^ 64) :
    WritesWithin (inSpanNat (base + off) (nWords.toNat * 8)) (CPI.zeroWords base off nWords) := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      (base + o).toNat + nw.toNat * 8 ≤ 2 ^ 64 →
      o.toNat + nw.toNat * 8 < 2 ^ 64 →
      WritesWithin (inSpanNat (base + o) (nw.toNat * 8)) (CPI.zeroWords base o nw) from
    this nWords.toNat off nWords rfl hNoWrap hOffNoWrap
  intro n
  induction n with
  | zero =>
    intro o nw hnw _ _ s u s' hok x _
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw
    subst h0
    unfold CPI.zeroWords at hok
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; rfl
  | succ k ih =>
    intro o nw hnw hNW hONW s u s' hok x hx
    have hne : ¬ (nw == 0) = true := fun h => by
      have h0 : nw = 0 := beq_iff_eq.mp h
      subst h0; simp at hnw
    unfold CPI.zeroWords at hok
    simp only [hne] at hok
    rcases (bind_ok_iff _ _ u s s').mp hok with ⟨u1, s1, hst, hrec⟩
    have hs1 := (storeU64_ok_iff base o 0 u1 s s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (nw - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by omega), h1]; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), h8]
    have hMemRec : s'.mem x = s1.mem x := by
      cases k with
      | zero =>
        have hnw1 : nw - 1 = 0 := UInt64.toNat_inj.mp hSub
        rw [hnw1] at hrec
        unfold CPI.zeroWords at hrec
        simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hrec
        cases hrec; rfl
      | succ k' =>
        have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
          rw [← u64_add_assoc, u64_add_toNat_noWrap (by rw [h8]; omega), h8]
        have hRecW := ih (o + 8) (nw - 1) hSub (by rw [hbo8, hSub]; omega) (by rw [ho8, hSub]; omega)
        have hxRec : ¬ inSpanNat (base + (o + 8)) ((nw - 1).toNat * 8) x := by
          intro hin; apply hx; unfold inSpanNat at hin ⊢; rw [hbo8, hSub] at hin; omega
        exact hRecW s1 u s' hrec x hxRec
    rw [hMemRec, hs1]
    exact mem_writeU64_outside_span s (base + o) x 0 (by omega)
      (fun hin => hx (by unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; omega))

/-- Stack-confined writes for `Math.mulDiv64`: only touches `[0, STACK_MEM_HI)`. -/
theorem mulDiv64_stack_frame (a b denom r : UInt64) (s s' : SvmState)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hok : Math.mulDiv64 a b denom s = .ok r s') :
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have ⟨_, _, _, hmem⟩ := Math.mulDiv64_ok_spec a b denom r s s' hSpLo hok
  intro x hx
  apply hmem x
  right
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Stack-confined writes for `Math.mulDiv64Ceil`: only touches `[0, STACK_MEM_HI)`. -/
theorem mulDiv64Ceil_stack_frame (a b denom r : UInt64) (s s' : SvmState)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hok : Math.mulDiv64Ceil a b denom s = .ok r s') :
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have ⟨_, _, _, hmem⟩ := Math.mulDiv64Ceil_ok_spec a b denom r s s' hSpLo hok
  intro x hx
  apply hmem x
  right
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Stack-confined writes for `getClockSlot`: only touches `[0, STACK_MEM_HI)`. -/
theorem getClockSlot_stack_frame (slotOut : UInt64) (s s' : SvmState)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe : s.stackSp - 40 ≠ 0)
    (hok : getClockSlot s = .ok slotOut s') :
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have ⟨_, _, hmem⟩ := getClockSlot_ok_spec slotOut s s' hSpLo hSpNe hok
  intro x hx
  apply hmem x
  intro hin
  unfold inSpan at hin
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hsub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; exact hSpLo), h40]
  omega

end WritesWithin

/-! ### 2. Read-Footprint & Non-Interference (`ReadsWithin`, C2) -/

/-- Two `SvmState`s agree on all memory addresses satisfying `R` and on all runtime metadata. -/
structure StateAgreeOn (R : UInt64 → Prop) (s1 s2 : SvmState) : Prop where
  mem_eq        : ∀ x, R x → s1.mem x = s2.mem x
  stackSp_eq    : s1.stackSp = s2.stackSp
  slot_eq       : s1.slot = s2.slot
  epochStart_eq : s1.epochStartTimestamp = s2.epochStartTimestamp
  epoch_eq      : s1.epoch = s2.epoch
  leaderEp_eq   : s1.leaderScheduleEpoch = s2.leaderScheduleEpoch
  unixTs_eq     : s1.unixTimestamp = s2.unixTimestamp
  rent_eq       : s1.rent = s2.rent
  caller_eq     : s1.callerProgramId = s2.callerProgramId
  txAlloc_eq    : s1.txDataAllocated = s2.txDataAllocated
  cpi_eq        : s1.cpiHandler = s2.cpiHandler

theorem StateAgreeOn.refl (R : UInt64 → Prop) (s : SvmState) : StateAgreeOn R s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem StateAgreeOn.symm {R : UInt64 → Prop} {s1 s2 : SvmState}
    (h : StateAgreeOn R s1 s2) : StateAgreeOn R s2 s1 :=
  ⟨fun x hx => (h.mem_eq x hx).symm, h.stackSp_eq.symm, h.slot_eq.symm, h.epochStart_eq.symm,
   h.epoch_eq.symm, h.leaderEp_eq.symm, h.unixTs_eq.symm, h.rent_eq.symm, h.caller_eq.symm,
   h.txAlloc_eq.symm, h.cpi_eq.symm⟩

theorem StateAgreeOn.mono {R1 R2 : UInt64 → Prop} {s1 s2 : SvmState}
    (hSub : ∀ x, R1 x → R2 x) (h : StateAgreeOn R2 s1 s2) : StateAgreeOn R1 s1 s2 :=
  ⟨fun x hx => h.mem_eq x (hSub x hx), h.stackSp_eq, h.slot_eq, h.epochStart_eq,
   h.epoch_eq, h.leaderEp_eq, h.unixTs_eq, h.rent_eq, h.caller_eq, h.txAlloc_eq, h.cpi_eq⟩

theorem StateAgreeOn.writeU8 {R : UInt64 → Prop} {s1 s2 : SvmState}
    (h : StateAgreeOn R s1 s2) (p : UInt64) (v : UInt8) :
    StateAgreeOn R (s1.writeU8 p v) (s2.writeU8 p v) :=
  ⟨fun x hx => by
      unfold SvmState.writeU8; dsimp only
      by_cases hxp : x == p
      · simp [hxp]
      · simp [hxp, h.mem_eq x hx],
   h.stackSp_eq, h.slot_eq, h.epochStart_eq, h.epoch_eq, h.leaderEp_eq,
   h.unixTs_eq, h.rent_eq, h.caller_eq, h.txAlloc_eq, h.cpi_eq⟩

theorem StateAgreeOn.writeU16 {R : UInt64 → Prop} {s1 s2 : SvmState}
    (h : StateAgreeOn R s1 s2) (p : UInt64) (v : UInt16) :
    StateAgreeOn R (s1.writeU16 p v) (s2.writeU16 p v) :=
  (h.writeU8 p v.toUInt8).writeU8 (p + 1) (v >>> 8).toUInt8

theorem StateAgreeOn.writeU32 {R : UInt64 → Prop} {s1 s2 : SvmState}
    (h : StateAgreeOn R s1 s2) (p : UInt64) (v : UInt32) :
    StateAgreeOn R (s1.writeU32 p v) (s2.writeU32 p v) :=
  (h.writeU16 p v.toUInt16).writeU16 (p + 2) (v >>> 16).toUInt16

theorem StateAgreeOn.writeU64 {R : UInt64 → Prop} {s1 s2 : SvmState}
    (h : StateAgreeOn R s1 s2) (p v : UInt64) :
    StateAgreeOn R (s1.writeU64 p v) (s2.writeU64 p v) :=
  (h.writeU32 p v.toUInt32).writeU32 (p + 4) (v >>> 32).toUInt32

private theorem writeU8_mem_eq_of_eq (s1 s2 : SvmState) (p x : UInt64) (v : UInt8)
    (h : s1.mem x = s2.mem x) : (s1.writeU8 p v).mem x = (s2.writeU8 p v).mem x := by
  unfold SvmState.writeU8; dsimp only
  by_cases hxp : x == p <;> simp [hxp, h]

private theorem writeU16_mem_eq_of_eq (s1 s2 : SvmState) (p x : UInt64) (v : UInt16)
    (h : s1.mem x = s2.mem x) : (s1.writeU16 p v).mem x = (s2.writeU16 p v).mem x :=
  writeU8_mem_eq_of_eq _ _ _ _ _ (writeU8_mem_eq_of_eq s1 s2 p x _ h)

private theorem writeU32_mem_eq_of_eq (s1 s2 : SvmState) (p x : UInt64) (v : UInt32)
    (h : s1.mem x = s2.mem x) : (s1.writeU32 p v).mem x = (s2.writeU32 p v).mem x :=
  writeU16_mem_eq_of_eq _ _ _ _ _ (writeU16_mem_eq_of_eq s1 s2 p x _ h)

private theorem writeU64_mem_eq_of_eq (s1 s2 : SvmState) (p x v : UInt64)
    (h : s1.mem x = s2.mem x) : (s1.writeU64 p v).mem x = (s2.writeU64 p v).mem x :=
  writeU32_mem_eq_of_eq _ _ _ _ _ (writeU32_mem_eq_of_eq s1 s2 p x _ h)

/-- **`ReadsWithin R m` (C2 — Non-Interference)**:
    If `s1` and `s2` agree on region `R` (and runtime metadata), then `m s1` and `m s2`
    produce the exact same outcome (both `.ok` with identical return value and agreeing post-states,
    or both `.err` with identical error code), AND preserve pointwise memory agreement everywhere!
    Upward-monotone in `R` with ZERO side conditions and closed under `bind`! -/
def ReadsWithin {α : Type} (R : UInt64 → Prop) (m : SolanaM α) : Prop :=
  ∀ s1 s2, StateAgreeOn R s1 s2 →
    match m s1, m s2 with
    | .ok a1 s1', .ok a2 s2' =>
        a1 = a2 ∧ StateAgreeOn R s1' s2' ∧
        ∀ x, s1.mem x = s2.mem x → s1'.mem x = s2'.mem x
    | .err e1 _, .err e2 _ => e1 = e2
    | _, _ => False

namespace ReadsWithin

theorem weaken {α : Type} {R1 R2 : UInt64 → Prop} {m : SolanaM α}
    (hSub : ∀ x, R1 x → R2 x) (h : ReadsWithin R1 m) : ReadsWithin R2 m := by
  intro s1 s2 hag
  have h1 := h s1 s2 (hag.mono hSub)
  cases hm1 : m s1 <;> cases hm2 : m s2 <;> simp only [hm1, hm2] at h1 ⊢
  · rcases h1 with ⟨ha, hag', hpt⟩
    refine ⟨ha, ⟨fun x hx2 => hpt x (hag.mem_eq x hx2), hag'.stackSp_eq, hag'.slot_eq,
      hag'.epochStart_eq, hag'.epoch_eq, hag'.leaderEp_eq, hag'.unixTs_eq, hag'.rent_eq,
      hag'.caller_eq, hag'.txAlloc_eq, hag'.cpi_eq⟩, hpt⟩
  · exact h1

theorem pure {α : Type} (R : UInt64 → Prop) (a : α) :
    ReadsWithin R (Pure.pure a : SolanaM α) :=
  fun _ _ hag => ⟨rfl, hag, fun _ hx => hx⟩

theorem fail {α : Type} (R : UInt64 → Prop) (code : UInt64) :
    ReadsWithin R (SolanaM.fail code : SolanaM α) :=
  fun _ _ _ => rfl

theorem require (R : UInt64 → Prop) (cond : Bool) (code : UInt64) :
    ReadsWithin R (SolanaM.require cond code) := by
  intro s1 s2 hag
  unfold SolanaM.require
  cases cond
  · exact rfl
  · exact ⟨rfl, hag, fun _ hx => hx⟩

theorem bind {α β : Type} {R : UInt64 → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ReadsWithin R m) (hf : ∀ a, ReadsWithin R (f a)) :
    ReadsWithin R (m >>= f) := by
  intro s1 s2 hag
  have h1 := hm s1 s2 hag
  dsimp only [Bind.bind, SolanaM.bind]
  cases hm1 : m s1 with
  | err e1 st1 =>
    cases hm2 : m s2 with
    | ok a2 st2 => rw [hm1, hm2] at h1; exact False.elim h1
    | err e2 st2 => rw [hm1, hm2] at h1; exact h1
  | ok a1 st1 =>
    cases hm2 : m s2 with
    | err e2 st2 => rw [hm1, hm2] at h1; exact False.elim h1
    | ok a2 st2 =>
      rw [hm1, hm2] at h1
      rcases h1 with ⟨rfl, hag1, hpt1⟩
      dsimp only
      have h2 := hf a1 st1 st2 hag1
      cases hf1 : f a1 st1 with
      | err e1 st1' =>
        cases hf2 : f a1 st2 with
        | ok b2 st2' => rw [hf1, hf2] at h2; exact False.elim h2
        | err e2 st2' => rw [hf1, hf2] at h2; exact h2
      | ok b1 st1' =>
        cases hf2 : f a1 st2 with
        | err e2 st2' => rw [hf1, hf2] at h2; exact False.elim h2
        | ok b2 st2' =>
          rw [hf1, hf2] at h2
          rcases h2 with ⟨hb, hag2, hpt2⟩
          exact ⟨hb, hag2, fun x hx => hpt2 x (hpt1 x hx)⟩

theorem bind_union {α β : Type} {R1 R2 : UInt64 → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ReadsWithin R1 m) (hf : ∀ a, ReadsWithin R2 (f a)) :
    ReadsWithin (fun x => R1 x ∨ R2 x) (m >>= f) :=
  bind (weaken (fun _ h => Or.inl h) hm) (fun a => weaken (fun _ h => Or.inr h) (hf a))

theorem ite {α : Type} {R : UInt64 → Prop} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → ReadsWithin R t) (he : ¬ c → ReadsWithin R e) :
    ReadsWithin R (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem dite {α : Type} {R : UInt64 → Prop} (c : Prop) [Decidable c]
    {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, ReadsWithin R (t hc)) (he : ∀ hnc, ReadsWithin R (e hnc)) :
    ReadsWithin R (if hc : c then t hc else e hc) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem cond {α : Type} {R : UInt64 → Prop} (b : Bool) {t e : SolanaM α}
    (ht : b = true → ReadsWithin R t) (he : b = false → ReadsWithin R e) :
    ReadsWithin R (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

/-! #### Cross-Market Non-Interference Master Corollary -/

/-- **THEOREM (`cross_market_noninterference`, C2)**:
    If program `m` reads only within `R` (`ReadsWithin R m`) and writes only within `W`
    (`WritesWithin W m`), and `s2` differs from `s1` ONLY on bytes outside `R` (e.g., an
    unrelated market's accounts), then:
    1. `m s1 = .ok a s1'` implies `∃ s2', m s2 = .ok a s2'` with exact same return value `a`,
    2. `s1'` and `s2'` agree on every byte in `R` and all runtime metadata,
    3. `s2'` leaves every byte outside `W` untouched (`s2'.mem x = s2.mem x`)! -/
theorem cross_market_noninterference {α : Type} {R W : UInt64 → Prop} {m : SolanaM α}
    (hr : ReadsWithin R m) (hw : WritesWithin W m)
    {s1 s2 s1' : SvmState} {a : α}
    (hag : StateAgreeOn R s1 s2)
    (hok : m s1 = .ok a s1') :
    ∃ s2', m s2 = .ok a s2' ∧ StateAgreeOn R s1' s2' ∧ memEqOutside s2'.mem s2.mem W := by
  have hni := hr s1 s2 hag
  rw [hok] at hni
  cases hm2 : m s2 with
  | err e s2' => rw [hm2] at hni; exact False.elim hni
  | ok a2 s2' =>
    rw [hm2] at hni
    rcases hni with ⟨ha, hag', _⟩
    subst ha
    exact ⟨s2', rfl, hag', hw s2 a s2' hm2⟩

/-! #### Primitive `ReadsWithin` Instances -/

theorem rawLoadU8 (ptr : Ptr) : ReadsWithin (inSpan ptr 1) (rawLoadU8 ptr) := by
  intro s1 s2 hag
  have hp : inSpan ptr 1 ptr := by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega
  exact ⟨hag.mem_eq ptr hp, hag, fun _ hx => hx⟩

theorem rawLoadU16 (ptr : Ptr) (h : ptr.toNat + 2 ≤ 2 ^ 64) :
    ReadsWithin (inSpan ptr 2) (rawLoadU16 ptr) := by
  intro s1 s2 hag
  exact ⟨readU16_eq_of_memEqRange h (fun x hx => hag.mem_eq x hx), hag, fun _ hx => hx⟩

theorem rawLoadU32 (ptr : Ptr) (h : ptr.toNat + 4 ≤ 2 ^ 64) :
    ReadsWithin (inSpan ptr 4) (rawLoadU32 ptr) := by
  intro s1 s2 hag
  exact ⟨readU32_eq_of_memEqRange h (fun x hx => hag.mem_eq x hx), hag, fun _ hx => hx⟩

theorem rawLoadU64 (ptr : Ptr) (h : ptr.toNat + 8 ≤ 2 ^ 64) :
    ReadsWithin (inSpan ptr 8) (rawLoadU64 ptr) := by
  intro s1 s2 hag
  exact ⟨readU64_eq_of_memEqRange h (fun x hx => hag.mem_eq x hx), hag, fun _ hx => hx⟩

theorem loadU8 (ptr off : UInt64) : ReadsWithin (inSpan (ptr + off) 1) (loadU8 ptr off) :=
  rawLoadU8 (ptr + off)

theorem loadU16 (ptr off : UInt64) (h : (ptr + off).toNat + 2 ≤ 2 ^ 64) :
    ReadsWithin (inSpan (ptr + off) 2) (loadU16 ptr off) :=
  rawLoadU16 (ptr + off) h

theorem loadU32 (ptr off : UInt64) (h : (ptr + off).toNat + 4 ≤ 2 ^ 64) :
    ReadsWithin (inSpan (ptr + off) 4) (loadU32 ptr off) :=
  rawLoadU32 (ptr + off) h

theorem loadU64 (ptr off : UInt64) (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) :
    ReadsWithin (inSpan (ptr + off) 8) (loadU64 ptr off) :=
  rawLoadU64 (ptr + off) h

theorem rawStoreU8 (ptr : Ptr) (v : UInt8) :
    ReadsWithin (fun _ => False) (rawStoreU8 ptr v) :=
  fun s1 s2 hag => ⟨rfl, hag.writeU8 ptr v, fun x hx => writeU8_mem_eq_of_eq s1 s2 ptr x v hx⟩

theorem rawStoreU16 (ptr : Ptr) (v : UInt16) :
    ReadsWithin (fun _ => False) (rawStoreU16 ptr v) :=
  fun s1 s2 hag => ⟨rfl, hag.writeU16 ptr v, fun x hx => writeU16_mem_eq_of_eq s1 s2 ptr x v hx⟩

theorem rawStoreU32 (ptr : Ptr) (v : UInt32) :
    ReadsWithin (fun _ => False) (rawStoreU32 ptr v) :=
  fun s1 s2 hag => ⟨rfl, hag.writeU32 ptr v, fun x hx => writeU32_mem_eq_of_eq s1 s2 ptr x v hx⟩

theorem rawStoreU64 (ptr v : UInt64) :
    ReadsWithin (fun _ => False) (rawStoreU64 ptr v) :=
  fun s1 s2 hag => ⟨rfl, hag.writeU64 ptr v, fun x hx => writeU64_mem_eq_of_eq s1 s2 ptr x v hx⟩

theorem storeU8 (ptr off : UInt64) (v : UInt8) :
    ReadsWithin (fun _ => False) (storeU8 ptr off v) := rawStoreU8 (ptr + off) v

theorem storeU16 (ptr off : UInt64) (v : UInt16) :
    ReadsWithin (fun _ => False) (storeU16 ptr off v) := rawStoreU16 (ptr + off) v

theorem storeU32 (ptr off : UInt64) (v : UInt32) :
    ReadsWithin (fun _ => False) (storeU32 ptr off v) := rawStoreU32 (ptr + off) v

theorem storeU64 (ptr off v : UInt64) :
    ReadsWithin (fun _ => False) (storeU64 ptr off v) := rawStoreU64 (ptr + off) v

theorem checkedAdd64 (a b : UInt64) : ReadsWithin (fun _ => False) (checkedAdd64 a b) :=
  bind (require _ _ _) (fun _ => pure _ _)

theorem checkedSub64 (a b err : UInt64) : ReadsWithin (fun _ => False) (checkedSub64 a b err) :=
  bind (require _ _ _) (fun _ => pure _ _)

theorem checkedMul64 (a b : UInt64) : ReadsWithin (fun _ => False) (checkedMul64 a b) :=
  cond _ (fun _ => pure _ _) (fun _ => bind (require _ _ _) (fun _ => pure _ _))

theorem addU64At (ptr off delta : UInt64) (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) :
    ReadsWithin (inSpan (ptr + off) 8) (addU64At ptr off delta) :=
  bind (loadU64 ptr off h) fun _ =>
  bind (weaken (fun _ h => False.elim h) (checkedAdd64 _ _)) fun _ =>
  bind (weaken (fun _ h => False.elim h) (storeU64 ptr off _)) fun _ =>
  pure _ _

theorem subU64At (ptr off delta err : UInt64) (h : (ptr + off).toNat + 8 ≤ 2 ^ 64) :
    ReadsWithin (inSpan (ptr + off) 8) (subU64At ptr off delta err) :=
  bind (loadU64 ptr off h) fun _ =>
  bind (weaken (fun _ h => False.elim h) (checkedSub64 _ _ _)) fun _ =>
  bind (weaken (fun _ h => False.elim h) (storeU64 ptr off _)) fun _ =>
  pure _ _

theorem stackAlloc (size : UInt64) : ReadsWithin (fun _ => False) (LeanSVM.stackAlloc size) := by
  intro s1 s2 hag
  unfold LeanSVM.stackAlloc rawStackAlloc
  refine ⟨congrArg (· - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8)) hag.stackSp_eq,
    ⟨hag.mem_eq, congrArg (· - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8)) hag.stackSp_eq,
     hag.slot_eq, hag.epochStart_eq, hag.epoch_eq, hag.leaderEp_eq,
     hag.unixTs_eq, hag.rent_eq, hag.caller_eq, hag.txAlloc_eq, hag.cpi_eq⟩,
    fun _ hx => hx⟩

theorem pubkeyEq (p1 p2 : Ptr) (h1 : p1.toNat + 32 ≤ 2 ^ 64) (h2 : p2.toNat + 32 ≤ 2 ^ 64) :
    ReadsWithin (fun x => inSpan p1 32 x ∨ inSpan p2 32 x) (pubkeyEq p1 p2) := by
  intro s1 s2 hag
  have hp1 : readPubkey s1 p1 = readPubkey s2 p1 :=
    readPubkey_eq_of_memEqRange h1 (fun x hx => hag.mem_eq x (Or.inl hx))
  have hp2 : readPubkey s1 p2 = readPubkey s2 p2 :=
    readPubkey_eq_of_memEqRange h2 (fun x hx => hag.mem_eq x (Or.inr hx))
  have hok1 := (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s1 p1 = readPubkey s1 p2)) s1 s1).mpr ⟨rfl, rfl⟩
  have hok2 := (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s2 p1 = readPubkey s2 p2)) s2 s2).mpr ⟨rfl, rfl⟩
  rw [hok1, hok2, hp1, hp2]
  exact ⟨rfl, hag, fun _ hx => hx⟩

theorem requireSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) :
    ReadsWithin (inSpan (acc + ABI.accIsSignerOffset) 1) (LeanSVM.requireSigner acc err) :=
  bind (bind (rawLoadU8 _) (fun _ => pure _ _)) (fun _ => require _ _ _)

theorem requireWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    ReadsWithin (inSpan (acc + ABI.accIsWritableOffset) 1) (LeanSVM.requireWritable acc err) :=
  bind (bind (rawLoadU8 _) (fun _ => pure _ _)) (fun _ => require _ _ _)

theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64 := Err.invalidAccountData)
    (h1 : p1.toNat + 32 ≤ 2 ^ 64) (h2 : p2.toNat + 32 ≤ 2 ^ 64) :
    ReadsWithin (fun x => inSpan p1 32 x ∨ inSpan p2 32 x) (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2 h1 h2) (fun _ => require _ _ _)

theorem requireKeyNe (p1 p2 : Ptr) (err : UInt64 := Err.invalidAccountData)
    (h1 : p1.toNat + 32 ≤ 2 ^ 64) (h2 : p2.toNat + 32 ≤ 2 ^ 64) :
    ReadsWithin (fun x => inSpan p1 32 x ∨ inSpan p2 32 x) (LeanSVM.requireKeyNe p1 p2 err) :=
  bind (pubkeyEq p1 p2 h1 h2) (fun _ => require _ _ _)

end ReadsWithin

/-! ### 3. Generic Bounded-Loop Combinators & Invariant Rules (C6) -/

/-- Bounded ascending loop `for i ∈ [idx, idx + rem)` carrying accumulator `acc : α`. -/
def forRangeAux {α : Type} (body : Nat → α → SolanaM α) : Nat → Nat → α → SolanaM α
  | _, 0, acc => pure acc
  | idx, rem + 1, acc => do
      let acc' ← body idx acc
      forRangeAux body (idx + 1) rem acc'

/-- Bounded ascending loop `for i ∈ [0, n)` carrying accumulator `acc : α`. -/
def forRange {α : Type} (n : Nat) (body : Nat → α → SolanaM α) (init : α) : SolanaM α :=
  forRangeAux body 0 n init

/-- Bounded `UInt64` loop `for i ∈ [start, start + count)` carrying accumulator `acc : α`. -/
def forU64 {α : Type} (start count : UInt64) (body : UInt64 → α → SolanaM α) (init : α) :
    SolanaM α :=
  forRange count.toNat (fun i acc => body (start + UInt64.ofNat i) acc) init

/-- Generic invariant induction for `forRangeAux`. -/
theorem forRangeAux_invariant {α : Type}
    (body : Nat → α → SolanaM α)
    (Inv : Nat → α → SvmState → Prop)
    (idx rem : Nat) (init : α) (s : SvmState)
    (hInit : Inv idx init s)
    (hStep : ∀ i a st a' st', idx ≤ i → i < idx + rem →
      Inv i a st → body i a st = .ok a' st' → Inv (i + 1) a' st')
    {res : α} {s' : SvmState}
    (hok : forRangeAux body idx rem init s = .ok res s') :
    Inv (idx + rem) res s' := by
  induction rem generalizing idx init s with
  | zero =>
    unfold forRangeAux at hok
    rcases (pure_ok_iff init res s s').mp hok with ⟨rfl, rfl⟩
    exact hInit
  | succ k ih =>
    unfold forRangeAux at hok
    rcases (bind_ok_iff _ _ res s s').mp hok with ⟨a1, s1, hb, hrec⟩
    have hInv1 : Inv (idx + 1) a1 s1 := hStep idx init s a1 s1 (Nat.le_refl _) (by omega) hInit hb
    have hFin := ih (idx + 1) a1 s1 hInv1
      (fun i a st a' st' hlo hhi => hStep i a st a' st' (by omega) (by omega)) hrec
    rwa [show idx + 1 + k = idx + (k + 1) by omega] at hFin

/-- **THEOREM (`forRange_invariant`, C6)**:
    One-line invariant induction for bounded loops `for i ∈ [0, n)`. -/
theorem forRange_invariant {α : Type}
    (n : Nat) (body : Nat → α → SolanaM α) (init : α)
    (Inv : Nat → α → SvmState → Prop) (s : SvmState)
    (hInit : Inv 0 init s)
    (hStep : ∀ i a st a' st', i < n →
      Inv i a st → body i a st = .ok a' st' → Inv (i + 1) a' st')
    {res : α} {s' : SvmState}
    (hok : forRange n body init s = .ok res s') :
    Inv n res s' := by
  have h := forRangeAux_invariant body Inv 0 n init s hInit
    (fun i a st a' st' _ hhi => hStep i a st a' st' (by omega)) hok
  simpa using h

/-- **THEOREM (`forRange_triple`, C6 + `Std.Do`)**:
    Hoare-triple loop invariant rule for `forRange`, usable directly with `Std.Do`. -/
theorem forRange_triple {α : Type}
    (n : Nat) (body : Nat → α → SolanaM α) (init : α)
    (Inv : Nat → α → SvmState → Prop) (E : UInt64 → SvmState → Prop) :
    (∀ i a, i < n →
      ⦃fun s => ⌜Inv i a s⌝⦄
        body i a
      ⦃post⟨fun a' s' => ⌜Inv (i + 1) a' s'⌝, fun e s' => ⌜E e s'⌝⟩⦄) →
    ⦃fun s => ⌜Inv 0 init s⌝⦄
      forRange n body init
    ⦃post⟨fun r s' => ⌜Inv n r s'⌝, fun e s' => ⌜E e s'⌝⟩⦄ := by
  intro hBody
  suffices ∀ rem idx a, idx + rem ≤ n →
      ⦃fun s => ⌜Inv idx a s⌝⦄
        forRangeAux body idx rem a
      ⦃post⟨fun r s' => ⌜Inv (idx + rem) r s'⌝, fun e s' => ⌜E e s'⌝⟩⦄ by
    have h := this n 0 init (by omega)
    simpa [forRange] using h
  intro rem
  induction rem with
  | zero =>
    intro idx a _
    exact (triple_iff ..).mpr fun s hs => hs
  | succ k ih =>
    intro idx a hle
    refine (triple_iff ..).mpr fun s hs => ?_
    unfold forRangeAux
    change match SolanaM.bind (body idx a) (fun a' => forRangeAux body (idx + 1) k a') s with
      | .ok r s' => Inv (idx + (k + 1)) r s'
      | .err e s' => E e s'
    unfold SolanaM.bind
    have hb := (triple_iff ..).mp (hBody idx a (by omega)) s hs
    cases hbe : body idx a s with
    | err e s1 => rw [hbe] at hb; exact hb
    | ok a1 s1 =>
      rw [hbe] at hb
      have hrec := (triple_iff ..).mp (ih (idx + 1) a1 (by omega)) s1 hb
      rw [show idx + 1 + k = idx + (k + 1) by omega] at hrec
      exact hrec

theorem forRangeAux_pureM {α : Type} {body : Nat → α → SolanaM α}
    (hb : ∀ i a, PureM (body i a)) (idx rem : Nat) (init : α) :
    PureM (forRangeAux body idx rem init) := by
  induction rem generalizing idx init with
  | zero => exact PureM.pure init
  | succ k ih => exact PureM.bind (hb idx init) (fun a' => ih (idx + 1) a')

theorem forRange_pureM {α : Type} {n : Nat} {body : Nat → α → SolanaM α} {init : α}
    (hb : ∀ i a, PureM (body i a)) : PureM (forRange n body init) :=
  forRangeAux_pureM hb 0 n init

theorem forRangeAux_writesWithin {α : Type} {R : UInt64 → Prop} {body : Nat → α → SolanaM α}
    (hb : ∀ i a, WritesWithin R (body i a)) (idx rem : Nat) (init : α) :
    WritesWithin R (forRangeAux body idx rem init) := by
  induction rem generalizing idx init with
  | zero => exact WritesWithin.pure R init
  | succ k ih => exact WritesWithin.bind (hb idx init) (fun a' => ih (idx + 1) a')

theorem forRange_writesWithin {α : Type} {R : UInt64 → Prop} {n : Nat}
    {body : Nat → α → SolanaM α} {init : α}
    (hb : ∀ i a, WritesWithin R (body i a)) : WritesWithin R (forRange n body init) :=
  forRangeAux_writesWithin hb 0 n init

theorem forRangeAux_readsWithin {α : Type} {R : UInt64 → Prop} {body : Nat → α → SolanaM α}
    (hb : ∀ i a, ReadsWithin R (body i a)) (idx rem : Nat) (init : α) :
    ReadsWithin R (forRangeAux body idx rem init) := by
  induction rem generalizing idx init with
  | zero => exact ReadsWithin.pure R init
  | succ k ih => exact ReadsWithin.bind (hb idx init) (fun a' => ih (idx + 1) a')

theorem forRange_readsWithin {α : Type} {R : UInt64 → Prop} {n : Nat}
    {body : Nat → α → SolanaM α} {init : α}
    (hb : ∀ i a, ReadsWithin R (body i a)) : ReadsWithin R (forRange n body init) :=
  forRangeAux_readsWithin hb 0 n init

theorem forU64_invariant {α : Type}
    (start count : UInt64) (body : UInt64 → α → SolanaM α) (init : α)
    (Inv : Nat → α → SvmState → Prop) (s : SvmState)
    (hInit : Inv 0 init s)
    (hStep : ∀ i a st a' st', i < count.toNat →
      Inv i a st → body (start + UInt64.ofNat i) a st = .ok a' st' → Inv (i + 1) a' st')
    {res : α} {s' : SvmState}
    (hok : forU64 start count body init s = .ok res s') :
    Inv count.toNat res s' :=
  forRange_invariant count.toNat (fun i acc => body (start + UInt64.ofNat i) acc) init Inv s hInit hStep hok

theorem forU64_writesWithin {α : Type} {R : UInt64 → Prop}
    {start count : UInt64} {body : UInt64 → α → SolanaM α} {init : α}
    (hb : ∀ i a, WritesWithin R (body i a)) :
    WritesWithin R (forU64 start count body init) :=
  forRange_writesWithin (fun i a => hb (start + UInt64.ofNat i) a)

theorem forU64_readsWithin {α : Type} {R : UInt64 → Prop}
    {start count : UInt64} {body : UInt64 → α → SolanaM α} {init : α}
    (hb : ∀ i a, ReadsWithin R (body i a)) :
    ReadsWithin R (forU64 start count body init) :=
  forRange_readsWithin (fun i a => hb (start + UInt64.ofNat i) a)

/-- **THEOREM (`natCountdown_invariant`, C6)**:
    Generic strong-induction invariant rule for arbitrary `termination_by remaining`
    or `WellFounded.fix` loops in `SolanaM` (eliminates boilerplate recursive-loop proofs!). -/
theorem natCountdown_invariant {α β : Type}
    (loop : Nat → α → SolanaM β)
    (Inv : Nat → α → SvmState → Prop)
    (Post : β → SvmState → Prop)
    (hZero : ∀ a s r s', Inv 0 a s → loop 0 a s = .ok r s' → Post r s')
    (hSucc : ∀ k a s r s', Inv (k + 1) a s → loop (k + 1) a s = .ok r s' →
      Post r s' ∨ ∃ a1 s1, Inv k a1 s1 ∧ loop k a1 s1 = .ok r s') :
    ∀ n a s r s', Inv n a s → loop n a s = .ok r s' → Post r s' := by
  intro n
  induction n with
  | zero => exact hZero
  | succ k ih =>
    intro a s r s' hInv hok
    rcases hSucc k a s r s' hInv hok with hp | ⟨a1, s1, hInv1, hok1⟩
    · exact hp
    · exact ih a1 s1 r s' hInv1 hok1

end LeanSVM.Verify
