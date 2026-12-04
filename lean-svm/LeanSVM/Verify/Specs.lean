/-
  LeanSVM.Verify.Specs
  Complete bidirectional one-step specification library (`_ok_iff`, `_ok`, `_succeeds`) AND
  Lean 4.36 `Std.Do` / `mvcgen` Hoare-logic integration (`LawfulMonad SolanaM`,
  `WP SolanaM`, `WPMonad SolanaM`, `@[spec]` Hoare triples) for EVERY `SolanaM` primitive:
  - `SolanaM.pure`, `SolanaM.fail`, `SolanaM.require`, `SolanaM.bind`
  - `rawLoadU8/16/32/64`, `loadU8/16/32/64`, `rawStoreU8/16/32/64`, `storeU8/16/32/64`
  - `checkedAdd64`, `checkedSub64`, `checkedMul64`, `Math.mulDiv64`, `Math.mulDiv64Ceil`
  - `pubkeyEq`, `pubkeyCopy`, `requireSigner`, `requireWritable`, `requireKeyEq`, `requireKeyNe`,
    `requireNonDup`, `addU64At`, `subU64At`, `stackAlloc`, `getClock`, `getClockSlot`, `nextCursor`,
    and `AccountView.*` accessors.

  Pure Lean 4 kernel: 0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Std.Do
import Std.Tactic.Do
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.Verify.Memory
import LeanSVM.Verify.Pure

namespace LeanSVM.Verify

open LeanSVM Std.Do

/-! ### 1. `LawfulMonad SolanaM` & `Std.Do` `WPMonad` Integration (B1 / C4) -/

instance instLawfulMonadSolanaM : LawfulMonad SolanaM := LawfulMonad.mk'
  (id_map := fun x => by
    funext s
    change SolanaM.bind x (fun a => SolanaM.pure (id a)) s = x s
    unfold SolanaM.bind SolanaM.pure
    cases x s <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext s
    change SolanaM.bind (SolanaM.bind x f) g s = SolanaM.bind x (fun a => SolanaM.bind (f a) g) s
    unfold SolanaM.bind
    cases x s <;> rfl)

/-- Postcondition shape for `SolanaM`: exception `UInt64` over mutable state `SvmState`. -/
abbrev SolanaPS : PostShape := .except UInt64 (.arg SvmState .pure)

instance instWPSolanaM : WP SolanaM SolanaPS where
  wp x :=
    { trans := fun Q s =>
        match x s with
        | .ok a s' => Q.1 a s'
        | .err e s' => Q.2.1 e s'
      conjunctiveRaw := by
        intro Q₁ Q₂
        apply SPred.bientails.of_eq
        funext s
        cases hx : x s <;> simp [hx] }

instance instWPMonadSolanaM : WPMonad SolanaM SolanaPS where
  wp_pure _ := by
    apply PredTrans.ext; intro Q; funext s; rfl
  wp_bind x f := by
    apply PredTrans.ext; intro Q; funext s
    change (match SolanaM.bind x f s with | .ok a s' => Q.1 a s' | .err e s' => Q.2.1 e s') =
           (match x s with | .ok a s' => (wp (f a)).apply Q s' | .err e s' => Q.2.1 e s')
    unfold SolanaM.bind
    cases hx : x s <;> rfl

/-- Exact bridge between `Std.Do.Triple` (`⦃P⦄ m ⦃post⟨Qok, Qerr⟩⦄`) and raw `SvmStep` evaluation. -/
theorem triple_iff {α : Type} (m : SolanaM α) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop) :
    ⦃fun s => ⌜P s⌝⦄ m ⦃post⟨fun a s => ⌜Qok a s⌝, fun e s => ⌜Qerr e s⌝⟩⦄ ↔
      ∀ s, P s → match m s with | .ok a s' => Qok a s' | .err e s' => Qerr e s' := by
  constructor
  · intro h s hp
    have := h s hp
    cases hm : m s <;> simpa [WP.wp, instWPSolanaM, PredTrans.apply, hm] using this
  · intro h s hp
    have := h s hp
    cases hm : m s <;> simpa [WP.wp, instWPSolanaM, PredTrans.apply, hm] using this

/-- Extract `.ok` postcondition directly from a `Triple`. -/
theorem triple_ok {α : Type} {m : SolanaM α} {P : SvmState → Prop}
    {Qok : α → SvmState → Prop} {Qerr : UInt64 → SvmState → Prop}
    (hT : ⦃fun s => ⌜P s⌝⦄ m ⦃post⟨fun a s => ⌜Qok a s⌝, fun e s => ⌜Qerr e s⌝⟩⦄)
    {s s' : SvmState} {a : α} (hp : P s) (hok : m s = .ok a s') :
    Qok a s' := by
  have := (triple_iff m P Qok Qerr).mp hT s hp
  rwa [hok] at this

/-- Extract `.err` postcondition directly from a `Triple`. -/
theorem triple_err {α : Type} {m : SolanaM α} {P : SvmState → Prop}
    {Qok : α → SvmState → Prop} {Qerr : UInt64 → SvmState → Prop}
    (hT : ⦃fun s => ⌜P s⌝⦄ m ⦃post⟨fun a s => ⌜Qok a s⌝, fun e s => ⌜Qerr e s⌝⟩⦄)
    {s s' : SvmState} {e : UInt64} (hp : P s) (herr : m s = .err e s') :
    Qerr e s' := by
  have := (triple_iff m P Qok Qerr).mp hT s hp
  rwa [herr] at this

/-- Extract total liveness (`∃ a s', m s = .ok a s' ∧ Qok a s'`) from a `Triple` with `Qerr = False`. -/
theorem triple_succeeds {α : Type} {m : SolanaM α} {P : SvmState → Prop}
    {Qok : α → SvmState → Prop}
    (hT : ⦃fun s => ⌜P s⌝⦄ m ⦃post⟨fun a s => ⌜Qok a s⌝, fun _ _ => ⌜False⌝⟩⦄)
    {s : SvmState} (hp : P s) :
    ∃ a s', m s = .ok a s' ∧ Qok a s' := by
  have h := (triple_iff m P Qok (fun _ _ => False)).mp hT s hp
  cases hm : m s with
  | ok a s' => rw [hm] at h; exact ⟨a, s', rfl, h⟩
  | err e s' => rw [hm] at h; exact False.elim h

/-! ### 2. Bidirectional One-Step Lemmas (`_ok_iff`, `_ok`, `_succeeds`) (B2 / C5) -/

@[simp] theorem pure_ok_iff {α : Type} (a b : α) (s s' : SvmState) :
    (Pure.pure a : SolanaM α) s = .ok b s' ↔ b = a ∧ s' = s := by
  change SvmStep.ok a s = .ok b s' ↔ _
  exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

@[simp] theorem fail_ok_iff {α : Type} (code : UInt64) (a : α) (s s' : SvmState) :
    (SolanaM.fail code : SolanaM α) s = .ok a s' ↔ False := by
  change SvmStep.err code s = .ok a s' ↔ False
  constructor
  · intro h; cases h
  · exact False.elim

theorem bind_ok_iff {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (b : β) (s s' : SvmState) :
    (m >>= f) s = .ok b s' ↔ ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  change SolanaM.bind m f s = .ok b s' ↔ _
  unfold SolanaM.bind
  cases hm : m s with
  | err c st => simp
  | ok a s1 =>
    simp only [SvmStep.ok.injEq]
    constructor
    · intro hf; exact ⟨a, s1, ⟨rfl, rfl⟩, hf⟩
    · rintro ⟨a', s1', ⟨rfl, rfl⟩, hf⟩; exact hf

theorem require_ok_iff (cond : Bool) (code : UInt64) (u : Unit) (s s' : SvmState) :
    SolanaM.require cond code s = .ok u s' ↔ cond = true ∧ s' = s := by
  unfold SolanaM.require
  cases cond <;> simp [SolanaM.pure, SolanaM.fail, eq_comm]

theorem require_succeeds (cond : Bool) (code : UInt64) (s : SvmState) (h : cond = true) :
    SolanaM.require cond code s = .ok () s :=
  (require_ok_iff cond code () s s).mpr ⟨h, rfl⟩

-- Loads & stores
@[simp] theorem rawLoadU8_ok_iff (ptr : Ptr) (v : UInt8) (s s' : SvmState) :
    rawLoadU8 ptr s = .ok v s' ↔ v = s.readU8 ptr ∧ s' = s := by
  unfold rawLoadU8; exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

@[simp] theorem rawLoadU16_ok_iff (ptr : Ptr) (v : UInt16) (s s' : SvmState) :
    rawLoadU16 ptr s = .ok v s' ↔ v = s.readU16 ptr ∧ s' = s := by
  unfold rawLoadU16; exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

@[simp] theorem rawLoadU32_ok_iff (ptr : Ptr) (v : UInt32) (s s' : SvmState) :
    rawLoadU32 ptr s = .ok v s' ↔ v = s.readU32 ptr ∧ s' = s := by
  unfold rawLoadU32; exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

@[simp] theorem rawLoadU64_ok_iff (ptr : Ptr) (v : UInt64) (s s' : SvmState) :
    rawLoadU64 ptr s = .ok v s' ↔ v = s.readU64 ptr ∧ s' = s := by
  unfold rawLoadU64; exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

@[simp] theorem loadU8_ok_iff (ptr off : UInt64) (v : UInt8) (s s' : SvmState) :
    loadU8 ptr off s = .ok v s' ↔ v = s.readU8 (ptr + off) ∧ s' = s :=
  rawLoadU8_ok_iff (ptr + off) v s s'

@[simp] theorem loadU16_ok_iff (ptr off : UInt64) (v : UInt16) (s s' : SvmState) :
    loadU16 ptr off s = .ok v s' ↔ v = s.readU16 (ptr + off) ∧ s' = s :=
  rawLoadU16_ok_iff (ptr + off) v s s'

@[simp] theorem loadU32_ok_iff (ptr off : UInt64) (v : UInt32) (s s' : SvmState) :
    loadU32 ptr off s = .ok v s' ↔ v = s.readU32 (ptr + off) ∧ s' = s :=
  rawLoadU32_ok_iff (ptr + off) v s s'

@[simp] theorem loadU64_ok_iff (ptr off : UInt64) (v : UInt64) (s s' : SvmState) :
    loadU64 ptr off s = .ok v s' ↔ v = s.readU64 (ptr + off) ∧ s' = s :=
  rawLoadU64_ok_iff (ptr + off) v s s'

@[simp] theorem rawStoreU8_ok_iff (ptr : Ptr) (v : UInt8) (u : Unit) (s s' : SvmState) :
    rawStoreU8 ptr v s = .ok u s' ↔ s' = s.writeU8 ptr v := by
  unfold rawStoreU8; exact ⟨fun h => by cases h; rfl, fun h => by subst h; cases u; rfl⟩

@[simp] theorem rawStoreU16_ok_iff (ptr : Ptr) (v : UInt16) (u : Unit) (s s' : SvmState) :
    rawStoreU16 ptr v s = .ok u s' ↔ s' = s.writeU16 ptr v := by
  unfold rawStoreU16; exact ⟨fun h => by cases h; rfl, fun h => by subst h; cases u; rfl⟩

@[simp] theorem rawStoreU32_ok_iff (ptr : Ptr) (v : UInt32) (u : Unit) (s s' : SvmState) :
    rawStoreU32 ptr v s = .ok u s' ↔ s' = s.writeU32 ptr v := by
  unfold rawStoreU32; exact ⟨fun h => by cases h; rfl, fun h => by subst h; cases u; rfl⟩

@[simp] theorem rawStoreU64_ok_iff (ptr v : UInt64) (u : Unit) (s s' : SvmState) :
    rawStoreU64 ptr v s = .ok u s' ↔ s' = s.writeU64 ptr v := by
  unfold rawStoreU64; exact ⟨fun h => by cases h; rfl, fun h => by subst h; cases u; rfl⟩

@[simp] theorem storeU8_ok_iff (ptr off : UInt64) (v : UInt8) (u : Unit) (s s' : SvmState) :
    storeU8 ptr off v s = .ok u s' ↔ s' = s.writeU8 (ptr + off) v :=
  rawStoreU8_ok_iff (ptr + off) v u s s'

@[simp] theorem storeU16_ok_iff (ptr off : UInt64) (v : UInt16) (u : Unit) (s s' : SvmState) :
    storeU16 ptr off v s = .ok u s' ↔ s' = s.writeU16 (ptr + off) v :=
  rawStoreU16_ok_iff (ptr + off) v u s s'

@[simp] theorem storeU32_ok_iff (ptr off : UInt64) (v : UInt32) (u : Unit) (s s' : SvmState) :
    storeU32 ptr off v s = .ok u s' ↔ s' = s.writeU32 (ptr + off) v :=
  rawStoreU32_ok_iff (ptr + off) v u s s'

@[simp] theorem storeU64_ok_iff (ptr off v : UInt64) (u : Unit) (s s' : SvmState) :
    storeU64 ptr off v s = .ok u s' ↔ s' = s.writeU64 (ptr + off) v :=
  rawStoreU64_ok_iff (ptr + off) v u s s'

-- Checked arithmetic (C5)
theorem checkedAdd64_ok_iff (a b r : UInt64) (s s' : SvmState) :
    checkedAdd64 a b s = .ok r s' ↔
      a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat ∧ s' = s := by
  unfold checkedAdd64
  rw [bind_ok_iff]
  simp only [require_ok_iff, decide_eq_true_eq, pure_ok_iff, u64_add_ge_self_iff]
  constructor
  · rintro ⟨_, s1, ⟨hno, rfl⟩, rfl, rfl⟩
    exact ⟨hno, rfl, u64_add_toNat_noWrap hno, rfl⟩
  · rintro ⟨hno, rfl, _, rfl⟩
    exact ⟨(), s', ⟨hno, rfl⟩, rfl, rfl⟩

theorem checkedAdd64_succeeds (a b : UInt64) (s : SvmState) (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s :=
  (checkedAdd64_ok_iff a b (a + b) s s).mpr ⟨h, rfl, u64_add_toNat_noWrap h, rfl⟩

theorem checkedSub64_ok_iff (a b err r : UInt64) (s s' : SvmState) :
    checkedSub64 a b err s = .ok r s' ↔
      b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat ∧ s' = s := by
  unfold checkedSub64
  rw [bind_ok_iff]
  simp only [require_ok_iff, decide_eq_true_eq, pure_ok_iff]
  constructor
  · rintro ⟨_, s1, ⟨hle, rfl⟩, rfl, rfl⟩
    have hle' : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp hle
    exact ⟨hle', rfl, u64_sub_toNat_noWrap hle', rfl⟩
  · rintro ⟨hle', rfl, _, rfl⟩
    exact ⟨(), s', ⟨UInt64.le_iff_toNat_le.mpr hle', rfl⟩, rfl, rfl⟩

theorem checkedSub64_succeeds (a b err : UInt64) (s : SvmState) (h : b.toNat ≤ a.toNat) :
    checkedSub64 a b err s = .ok (a - b) s :=
  (checkedSub64_ok_iff a b err (a - b) s s).mpr ⟨h, rfl, u64_sub_toNat_noWrap h, rfl⟩

theorem checkedMul64_ok_iff (a b r : UInt64) (s s' : SvmState) :
    checkedMul64 a b s = .ok r s' ↔
      a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b ∧ r.toNat = a.toNat * b.toNat ∧ s' = s := by
  unfold checkedMul64
  by_cases ha : a = 0
  · subst ha
    simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff]
    have h0mul : (0 : UInt64) * b = 0 := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mul]; simp
    have h0toNat : (0 : UInt64).toNat = 0 := rfl
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by rw [h0toNat, Nat.zero_mul]; decide, h0mul.symm, by rw [h0toNat, Nat.zero_mul], rfl⟩
    · rintro ⟨_, rfl, _, rfl⟩
      exact ⟨h0mul, rfl⟩
  · have haF : (a == 0) = false := beq_false_of_ne ha
    have haPos : 0 < a.toNat := by
      have : a.toNat ≠ 0 := fun hz => ha (UInt64.toNat_inj.mp hz); omega
    simp only [haF, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, require_ok_iff, beq_iff_eq, pure_ok_iff]
    constructor
    · rintro ⟨_, s1, ⟨hdiv, rfl⟩, rfl, rfl⟩
      have hdivNat : (a * b).toNat / a.toNat = b.toNat := by
        have := congrArg UInt64.toNat hdiv
        rwa [UInt64.toNat_div] at this
      have hNoOv : a.toNat * b.toNat < 2 ^ 64 := by
        by_cases hlt : a.toNat * b.toNat < 2 ^ 64
        · exact hlt
        · exfalso
          have hge' : 2 ^ 64 ≤ a.toNat * b.toNat := Nat.le_of_not_lt hlt
          have hltMod : (a * b).toNat < a.toNat * b.toNat := by
            have := (a * b).toNat_lt; omega
          have hmulLe : a.toNat * b.toNat ≤ (a * b).toNat := by
            rw [← hdivNat]; exact Nat.mul_div_le (a * b).toNat a.toNat
          omega
      have hm : (a * b).toNat = a.toNat * b.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hNoOv]
      exact ⟨hNoOv, rfl, hm, rfl⟩
    · rintro ⟨hNoOv, rfl, hm, rfl⟩
      have hdiv : (a * b) / a = b := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_div, hm, Nat.mul_div_cancel_left _ haPos]
      exact ⟨(), s', ⟨hdiv, rfl⟩, rfl, rfl⟩

theorem checkedMul64_succeeds (a b : UInt64) (s : SvmState) (h : a.toNat * b.toNat < 2 ^ 64) :
    checkedMul64 a b s = .ok (a * b) s :=
  (checkedMul64_ok_iff a b (a * b) s s).mpr
    ⟨h, rfl, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h], rfl⟩

/-- **C5 (`mulDiv64` Bidirectional Exact Floor Spec)**:
    `∃ s', Math.mulDiv64 a b c s = .ok r s'` iff `c ≠ 0 ∧ a*b/c < 2^64 ∧ r.toNat = a*b/c`. -/
theorem mulDiv64_exists_ok_iff (a b c r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Math.mulDiv64 a b c s = .ok r s') ↔
      c ≠ 0 ∧ a.toNat * b.toNat / c.toNat < 2 ^ 64 ∧ r.toNat = a.toNat * b.toNat / c.toNat := by
  constructor
  · rintro ⟨s', hok⟩
    have ⟨hcPos, hr, _, _⟩ := Math.mulDiv64_ok_spec a b c r s s' hsp hok
    have hcNe : c ≠ 0 := fun hz => by subst hz; exact Nat.lt_irrefl 0 hcPos
    exact ⟨hcNe, by rw [← hr]; exact r.toNat_lt, hr⟩
  · rintro ⟨hcNe, hlt, hr⟩
    rcases Math.mulDiv64_succeeds a b c s hcNe hlt hsp with ⟨q, s', hok, hq, _, _⟩
    have hrq : q = r := UInt64.toNat_inj.mp (hq.trans hr.symm)
    subst hrq
    exact ⟨s', hok⟩

/-- **C5 (`mulDiv64Ceil` Bidirectional Exact Ceiling Spec)**. -/
theorem mulDiv64Ceil_exists_ok_iff (a b c r : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    (∃ s', Math.mulDiv64Ceil a b c s = .ok r s') ↔
      c ≠ 0 ∧ (a.toNat * b.toNat + c.toNat - 1) / c.toNat < 2 ^ 64 ∧
      r.toNat = (a.toNat * b.toNat + c.toNat - 1) / c.toNat := by
  constructor
  · rintro ⟨s', hok⟩
    have ⟨hcPos, hr, _, _⟩ := Math.mulDiv64Ceil_ok_spec a b c r s s' hsp hok
    have hcNe : c ≠ 0 := fun hz => by subst hz; exact Nat.lt_irrefl 0 hcPos
    exact ⟨hcNe, by rw [← hr]; exact r.toNat_lt, hr⟩
  · rintro ⟨hcNe, hlt, hr⟩
    rcases Math.mulDiv64Ceil_succeeds a b c s hcNe hlt hsp with ⟨q, s', hok, hq, _, _⟩
    have hrq : q = r := UInt64.toNat_inj.mp (hq.trans hr.symm)
    subst hrq
    exact ⟨s', hok⟩

-- Pubkey operations
theorem pubkeyEq_ok_iff (p1 p2 : Ptr) (b : Bool) (s s' : SvmState) :
    pubkeyEq p1 p2 s = .ok b s' ↔ b = decide (readPubkey s p1 = readPubkey s p2) ∧ s' = s := by
  unfold pubkeyEq readPubkey
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · by_cases h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24)
        · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64,
            h0, h1, h2, h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, SvmStep.ok.injEq, decide_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        · have hb3 : (s.readU64 (p1 + 24) == s.readU64 (p2 + 24)) = false := beq_false_of_ne h3
          simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64,
            h0, h1, h2, hb3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            SvmStep.ok.injEq, Pubkey.mk.injEq, h3, and_false, decide_false]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      · have hb2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true := bne_iff_ne.mpr h2
        simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64,
          h0, h1, hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          SvmStep.ok.injEq, Pubkey.mk.injEq, h2, false_and, and_false, decide_false]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · have hb1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true := bne_iff_ne.mpr h1
      simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64,
        h0, hb1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        SvmStep.ok.injEq, Pubkey.mk.injEq, h1, false_and, and_false, decide_false]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  · have hb0 : (s.readU64 p1 != s.readU64 p2) = true := bne_iff_ne.mpr h0
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64,
      hb0, ↓reduceIte, SvmStep.ok.injEq, Pubkey.mk.injEq, h0, false_and, decide_false]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

theorem pubkeyCopy_ok_iff (dst src : Ptr) (s s' : SvmState)
    (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) :
    pubkeyCopy dst src s = .ok () s' ↔ s' = writePubkey s dst (readPubkey s src) := by
  unfold pubkeyCopy writePubkey readPubkey
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hd8  : (dst + 8).toNat  = dst.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hd16 : (dst + 16).toNat = dst.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hs8  : (src + 8).toNat  = src.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hs16 : (src + 16).toNat = src.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hs24 : (src + 24).toNat = src.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have disjSub : ∀ (a b : UInt64),
      dst.toNat ≤ a.toNat → a.toNat + 8 ≤ dst.toNat + 32 →
      src.toNat ≤ b.toNat → b.toNat + 8 ≤ src.toNat + 32 →
      spansDisjoint a 8 b 8 := fun a b ha1 ha2 hb1 hb2 => by
    rcases hDisj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have r1 : (s.writeU64 dst (s.readU64 src)).readU64 (src + 8) = s.readU64 (src + 8) :=
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (disjSub dst (src + 8) (by omega) (by omega) (by omega) (by omega))
  have r2 : ((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).readU64 (src + 16) =
      s.readU64 (src + 16) := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (disjSub (dst + 8) (src + 16) (by omega) (by omega) (by omega) (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (disjSub dst (src + 16) (by omega) (by omega) (by omega) (by omega))]
  have r3 : (((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64 (dst + 16) (s.readU64 (src + 16))).readU64 (src + 24) =
      s.readU64 (src + 24) := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (disjSub (dst + 16) (src + 24) (by omega) (by omega) (by omega) (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (disjSub (dst + 8) (src + 24) (by omega) (by omega) (by omega) (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (disjSub dst (src + 24) (by omega) (by omega) (by omega) (by omega))]
  rw [r1, r2, r3]
  exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩

-- AccountView & require* checks
theorem requireSigner_ok_iff (acc : AccountView) (err : UInt64) (s s' : SvmState) :
    requireSigner acc err s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s' = s := by
  unfold requireSigner AccountView.requireSigner AccountView.isSigner
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, s1, ⟨_, s2, ⟨rfl, rfl⟩, rfl, rfl⟩, hne, rfl⟩
    exact ⟨bne_iff_ne.mp hne, rfl⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨_, s', ⟨_, s', ⟨rfl, rfl⟩, rfl, rfl⟩, bne_iff_ne.mpr hne, rfl⟩

theorem requireWritable_ok_iff (acc : AccountView) (err : UInt64) (s s' : SvmState) :
    requireWritable acc err s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s' = s := by
  unfold requireWritable AccountView.requireWritable AccountView.isWritable
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, s1, ⟨_, s2, ⟨rfl, rfl⟩, rfl, rfl⟩, hne, rfl⟩
    exact ⟨bne_iff_ne.mp hne, rfl⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨_, s', ⟨_, s', ⟨rfl, rfl⟩, rfl, rfl⟩, bne_iff_ne.mpr hne, rfl⟩

theorem requireNonDup_ok_iff (acc : AccountView) (err : UInt64) (s s' : SvmState) :
    requireNonDup acc err s = .ok () s' ↔
      s.mem acc = ABI.nonDupMarker ∧ s' = s :=
  AccountView.requireNonDup_ok_iff acc err s s'

theorem requireKeyEq_ok_iff (p1 p2 : Ptr) (err : UInt64) (s s' : SvmState) :
    requireKeyEq p1 p2 err s = .ok () s' ↔
      readPubkey s p1 = readPubkey s p2 ∧ s' = s := by
  unfold requireKeyEq
  rw [bind_ok_iff]
  simp only [pubkeyEq_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, s1, ⟨rfl, rfl⟩, heq, rfl⟩; exact ⟨of_decide_eq_true heq, rfl⟩
  · rintro ⟨heq, rfl⟩; exact ⟨true, s', ⟨by simp [heq], rfl⟩, rfl, rfl⟩

theorem requireKeyNe_ok_iff (p1 p2 : Ptr) (err : UInt64) (s s' : SvmState) :
    requireKeyNe p1 p2 err s = .ok () s' ↔
      readPubkey s p1 ≠ readPubkey s p2 ∧ s' = s := by
  unfold requireKeyNe
  rw [bind_ok_iff]
  simp only [pubkeyEq_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, s1, ⟨rfl, rfl⟩, hne, rfl⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    exact ⟨hne, rfl⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨false, s', ⟨by simp [hne], rfl⟩, rfl, rfl⟩

theorem addU64At_ok_iff (ptr off delta r : UInt64) (s s' : SvmState) :
    addU64At ptr off delta s = .ok r s' ↔
      (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64 ∧
      r = s.readU64 (ptr + off) + delta ∧
      r.toNat = (s.readU64 (ptr + off)).toNat + delta.toNat ∧
      s' = s.writeU64 (ptr + off) r := by
  unfold addU64At
  simp only [bind_ok_iff, loadU64_ok_iff, checkedAdd64_ok_iff, storeU64_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨cur, s1, ⟨rfl, rfl⟩, nxt, s2, ⟨hno, rfl, hnat, rfl⟩, _, s3, rfl, rfl, rfl⟩
    exact ⟨hno, rfl, hnat, rfl⟩
  · rintro ⟨hno, rfl, hnat, rfl⟩
    exact ⟨s.readU64 (ptr + off), s, ⟨rfl, rfl⟩, s.readU64 (ptr + off) + delta, s,
      ⟨hno, rfl, hnat, rfl⟩, (), s.writeU64 (ptr + off) _, rfl, rfl, rfl⟩

theorem subU64At_ok_iff (ptr off delta err r : UInt64) (s s' : SvmState) :
    subU64At ptr off delta err s = .ok r s' ↔
      delta.toNat ≤ (s.readU64 (ptr + off)).toNat ∧
      r = s.readU64 (ptr + off) - delta ∧
      r.toNat = (s.readU64 (ptr + off)).toNat - delta.toNat ∧
      s' = s.writeU64 (ptr + off) r := by
  unfold subU64At
  simp only [bind_ok_iff, loadU64_ok_iff, checkedSub64_ok_iff, storeU64_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨cur, s1, ⟨rfl, rfl⟩, nxt, s2, ⟨hle, rfl, hnat, rfl⟩, _, s3, rfl, rfl, rfl⟩
    exact ⟨hle, rfl, hnat, rfl⟩
  · rintro ⟨hle, rfl, hnat, rfl⟩
    exact ⟨s.readU64 (ptr + off), s, ⟨rfl, rfl⟩, s.readU64 (ptr + off) - delta, s,
      ⟨hle, rfl, hnat, rfl⟩, (), s.writeU64 (ptr + off) _, rfl, rfl, rfl⟩

@[simp] theorem stackAlloc_ok_iff (size p : UInt64) (s s' : SvmState) :
    stackAlloc size s = .ok p s' ↔
      p = s.stackSp - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem getClockSlot_ok_spec (slotOut : UInt64) (s s' : SvmState)
    (hSp : 40 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (h : getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧
    s'.stackSp = s.stackSp - 40 ∧
    ∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x := by
  unfold getClockSlot at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at h
  rcases h with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨hrc, rfl⟩, rfl, rfl⟩
  have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign] at hbuf
  subst hbuf
  unfold getClock sysGetClock at hclk
  have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hSpNe
  rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
  cases hclk
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_sub_toNat_noWrap (by rw [h40]; exact hSp), h40]
  have hLeD7 : s.stackSp - 40 ≤ 0xFFFFFFFFFFFFFFD7 := by
    apply UInt64.le_iff_toNat_le.mpr
    have : (0xFFFFFFFFFFFFFFD7 : UInt64).toNat = 2 ^ 64 - 41 := by decide
    have := s.stackSp.toNat_lt
    omega
  rcases (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hSpNe hLeD7 with
    ⟨sClk, hClkEq, hSlot, _, _, _, _⟩
  unfold sysGetClock at hClkEq; rw [hne] at hClkEq; simp only [Bool.false_eq_true, ↓reduceIte] at hClkEq
  cases hClkEq
  refine ⟨hSlot, rfl, ?_⟩
  intro x hx
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hb := s.stackSp.toNat_lt
  have hOff : ∀ c : UInt64, c.toNat ≤ 32 → (s.stackSp - 40 + c).toNat = (s.stackSp - 40).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hOut : ∀ c : UInt64, c.toNat ≤ 32 → ¬ inSpan (s.stackSp - 40 + c) 8 x := by
    intro c hc hin
    apply hx; unfold inSpan at hin ⊢; rw [hOff c hc] at hin; omega
  rw [mem_writeU64_outside_span _ _ _ _ (by rw [hOff 32 (by decide)]; omega) (hOut 32 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by rw [hOff 24 (by decide)]; omega) (hOut 24 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by rw [hOff 16 (by decide)]; omega) (hOut 16 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by rw [hOff 8  (by decide)]; omega) (hOut 8  (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (by intro hin; apply hx; unfold inSpan at hin ⊢; omega)]

theorem getClockSlot_succeeds (s : SvmState)
    (hSp : 40 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0) :
    ∃ s', getClockSlot s = .ok s.slot s' ∧
      s'.stackSp = s.stackSp - 40 ∧
      ∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x := by
  have hEx : ∃ slotOut s', getClockSlot s = .ok slotOut s' := by
    unfold getClockSlot stackAlloc rawStackAlloc getClock sysGetClock rawLoadU64 SolanaM.require
    have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hSpNe
    simp only [Bind.bind, SolanaM.bind, SolanaM.pure, hAlign, hne,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact ⟨_, _, rfl⟩
  rcases hEx with ⟨slotOut, s', hok⟩
  have ⟨hEq, hSp', hFrame⟩ := getClockSlot_ok_spec slotOut s s' hSp hSpNe hok
  subst hEq
  exact ⟨s', hok, hSp', hFrame⟩

theorem nextCursor_ok_iff (acc next : AccountView) (s s' : SvmState) :
    AccountView.nextCursor acc s = .ok next s' ↔
      s' = s ∧
      next = (if s.readU8 acc == ABI.nonDupMarker then
                acc + ((s.readU64 (acc + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
              else
                acc + 8) := by
  unfold AccountView.nextCursor
  simp only [Bind.bind, Pure.pure, SolanaM.bind, rawLoadU8]
  cases h : (s.readU8 acc == ABI.nonDupMarker)
  · simp only [SolanaM.pure, SvmStep.ok.injEq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
  · simp only [SolanaM.bind, SolanaM.pure, rawLoadU64, SvmStep.ok.injEq, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩

/-! ### 3. `@[spec]` Hoare Triples for `Std.Do` / `mvcgen` (C4 / B1) -/

@[spec]
theorem require_spec (cond : Bool) (code : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      SolanaM.require cond code
    ⦃post⟨fun _ s => ⌜cond = true ∧ s = s0⌝, fun e s => ⌜cond = false ∧ e = code ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs; unfold SolanaM.require; cases cond <;> simp [SolanaM.pure, SolanaM.fail]

@[spec]
theorem loadU8_spec (ptr off : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ loadU8 ptr off
    ⦃post⟨fun r s => ⌜r = s0.readU8 (ptr + off) ∧ s = s0⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; exact ⟨rfl, rfl⟩

@[spec]
theorem loadU16_spec (ptr off : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ loadU16 ptr off
    ⦃post⟨fun r s => ⌜r = s0.readU16 (ptr + off) ∧ s = s0⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; exact ⟨rfl, rfl⟩

@[spec]
theorem loadU32_spec (ptr off : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ loadU32 ptr off
    ⦃post⟨fun r s => ⌜r = s0.readU32 (ptr + off) ∧ s = s0⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; exact ⟨rfl, rfl⟩

@[spec]
theorem loadU64_spec (ptr off : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ loadU64 ptr off
    ⦃post⟨fun r s => ⌜r = s0.readU64 (ptr + off) ∧ s = s0⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; exact ⟨rfl, rfl⟩

@[spec]
theorem storeU8_spec (ptr off : UInt64) (v : UInt8) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ storeU8 ptr off v
    ⦃post⟨fun _ s => ⌜s = s0.writeU8 (ptr + off) v⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; rfl

@[spec]
theorem storeU16_spec (ptr off : UInt64) (v : UInt16) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ storeU16 ptr off v
    ⦃post⟨fun _ s => ⌜s = s0.writeU16 (ptr + off) v⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; rfl

@[spec]
theorem storeU32_spec (ptr off : UInt64) (v : UInt32) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ storeU32 ptr off v
    ⦃post⟨fun _ s => ⌜s = s0.writeU32 (ptr + off) v⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; rfl

@[spec]
theorem storeU64_spec (ptr off v : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ storeU64 ptr off v
    ⦃post⟨fun _ s => ⌜s = s0.writeU64 (ptr + off) v⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; rfl

@[spec]
theorem checkedAdd64_spec (a b : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ checkedAdd64 a b
    ⦃post⟨fun r s => ⌜a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat ∧ s = s0⌝,
          fun e s => ⌜2 ^ 64 ≤ a.toNat + b.toNat ∧ e = Err.arithmeticOverflow ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs; unfold checkedAdd64 SolanaM.require
    dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail]
    by_cases h : a.toNat + b.toNat < 2 ^ 64
    · have hge : a + b ≥ a := (u64_add_ge_self_iff a b).mpr h
      simp [hge, SolanaM.pure, h, u64_add_toNat_noWrap h]
    · have hge : ¬ (a + b ≥ a) := fun hc => h ((u64_add_ge_self_iff a b).mp hc)
      simp [hge, SolanaM.fail]; omega

@[spec]
theorem checkedSub64_spec (a b err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ checkedSub64 a b err
    ⦃post⟨fun r s => ⌜b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat ∧ s = s0⌝,
          fun e s => ⌜a.toNat < b.toNat ∧ e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs; unfold checkedSub64 SolanaM.require
    dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail]
    by_cases h : b.toNat ≤ a.toNat
    · have hge : a ≥ b := UInt64.le_iff_toNat_le.mpr h
      simp [hge, SolanaM.pure, h, u64_sub_toNat_noWrap h]
    · have hge : ¬ (a ≥ b) := fun hc => h (UInt64.le_iff_toNat_le.mp hc)
      simp [hge, SolanaM.fail]; omega

@[spec]
theorem checkedMul64_spec (a b : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ checkedMul64 a b
    ⦃post⟨fun r s => ⌜a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b ∧ r.toNat = a.toNat * b.toNat ∧ s = s0⌝,
          fun e s => ⌜2 ^ 64 ≤ a.toNat * b.toNat ∧ e = Err.arithmeticOverflow ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    cases hm : checkedMul64 a b s with
    | ok r s' => exact (checkedMul64_ok_iff a b r s s').mp hm
    | err e s' =>
      have hne : ¬ a.toNat * b.toNat < 2 ^ 64 := fun hlt => by
        have hok := checkedMul64_succeeds a b s hlt; rw [hok] at hm; cases hm
      unfold checkedMul64 at hm
      by_cases ha : a = 0
      · subst ha; simp [Pure.pure, SolanaM.pure] at hm
      · have haF : (a == 0) = false := beq_false_of_ne ha
        simp only [haF, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure, SolanaM.bind,
          SolanaM.require, SolanaM.pure] at hm
        split at hm
        · cases hm
        · rename_i heq
          cases hm
          split at heq
          · cases heq
          · unfold SolanaM.fail at heq; cases heq
            exact ⟨Nat.le_of_not_lt hne, rfl, rfl⟩

@[spec]
theorem mulDiv64_spec (a b denom : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ 8 ≤ s0.stackSp.toNat⌝⦄ Math.mulDiv64 a b denom
    ⦃post⟨fun r s => ⌜0 < denom.toNat ∧ r.toNat = a.toNat * b.toNat / denom.toNat ∧
                      (s.stackSp = s0.stackSp ∨ s.stackSp = s0.stackSp - 8) ∧
                      ∀ x, (x < s0.stackSp - 8 ∨ s0.stackSp ≤ x) → s.mem x = s0.mem x⌝,
          fun _ _ => ⌜denom = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / denom.toNat⌝⟩⦄ :=
  (triple_iff ..).mpr fun s ⟨hs, hsp⟩ => by
    subst hs
    cases hm : Math.mulDiv64 a b denom s with
    | ok r s' => exact Math.mulDiv64_ok_spec a b denom r s s' hsp hm
    | err e s' =>
      by_cases hd : denom = 0
      · exact Or.inl hd
      · right
        by_cases hge : 2 ^ 64 ≤ a.toNat * b.toNat / denom.toNat
        · exact hge
        · exfalso
          rcases Math.mulDiv64_succeeds a b denom s hd (Nat.lt_of_not_le hge) hsp with ⟨_, _, hok, _⟩
          rw [hok] at hm; cases hm

@[spec]
theorem mulDiv64Ceil_spec (a b denom : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ 8 ≤ s0.stackSp.toNat⌝⦄ Math.mulDiv64Ceil a b denom
    ⦃post⟨fun r s => ⌜0 < denom.toNat ∧ r.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat ∧
                      (s.stackSp = s0.stackSp ∨ s.stackSp = s0.stackSp - 8) ∧
                      ∀ x, (x < s0.stackSp - 8 ∨ s0.stackSp ≤ x) → s.mem x = s0.mem x⌝,
          fun _ _ => ⌜denom = 0 ∨ 2 ^ 64 ≤ (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat⌝⟩⦄ :=
  (triple_iff ..).mpr fun s ⟨hs, hsp⟩ => by
    subst hs
    cases hm : Math.mulDiv64Ceil a b denom s with
    | ok r s' => exact Math.mulDiv64Ceil_ok_spec a b denom r s s' hsp hm
    | err e s' =>
      by_cases hd : denom = 0
      · exact Or.inl hd
      · right
        by_cases hge : 2 ^ 64 ≤ (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat
        · exact hge
        · exfalso
          rcases Math.mulDiv64Ceil_succeeds a b denom s hd (Nat.lt_of_not_le hge) hsp with ⟨_, _, hok, _⟩
          rw [hok] at hm; cases hm

@[spec]
theorem pubkeyEq_spec (p1 p2 : Ptr) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ pubkeyEq p1 p2
    ⦃post⟨fun b s => ⌜b = decide (readPubkey s0 p1 = readPubkey s0 p2) ∧ s = s0⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    cases hm : pubkeyEq p1 p2 s with
    | ok b s' => exact (pubkeyEq_ok_iff p1 p2 b s s').mp hm
    | err _ _ =>
      have hok := (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s p1 = readPubkey s p2)) s s).mpr ⟨rfl, rfl⟩
      rw [hok] at hm; cases hm

@[spec]
theorem pubkeyCopy_spec (dst src : Ptr) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ spansDisjoint dst 32 src 32 ∧ dst.toNat + 32 ≤ 2 ^ 64 ∧ src.toNat + 32 ≤ 2 ^ 64⌝⦄
      pubkeyCopy dst src
    ⦃post⟨fun _ s => ⌜s = writePubkey s0 dst (readPubkey s0 src)⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s ⟨hs, hdisj, hd, hsrc⟩ => by
    subst hs
    have hok := (pubkeyCopy_ok_iff dst src s (writePubkey s dst (readPubkey s src)) hdisj hd hsrc).mpr rfl
    rw [hok]

@[spec]
theorem requireSigner_spec (acc : AccountView) (err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ requireSigner acc err
    ⦃post⟨fun _ s => ⌜s0.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s = s0⌝,
          fun e s => ⌜s0.readU8 (acc + ABI.accIsSignerOffset) = 0 ∧ e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs; unfold requireSigner AccountView.requireSigner AccountView.isSigner rawLoadU8 SolanaM.require
    dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail]
    by_cases h : s.readU8 (acc + ABI.accIsSignerOffset) = 0 <;> simp [h, SolanaM.pure, SolanaM.fail]

@[spec]
theorem requireWritable_spec (acc : AccountView) (err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ requireWritable acc err
    ⦃post⟨fun _ s => ⌜s0.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s = s0⌝,
          fun e s => ⌜s0.readU8 (acc + ABI.accIsWritableOffset) = 0 ∧ e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs; unfold requireWritable AccountView.requireWritable AccountView.isWritable rawLoadU8 SolanaM.require
    dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail]
    by_cases h : s.readU8 (acc + ABI.accIsWritableOffset) = 0 <;> simp [h, SolanaM.pure, SolanaM.fail]

@[spec]
theorem requireNonDup_spec (acc : AccountView) (err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ requireNonDup acc err
    ⦃post⟨fun _ s => ⌜s0.mem acc = ABI.nonDupMarker ∧ s = s0⌝,
          fun e s => ⌜s0.mem acc ≠ ABI.nonDupMarker ∧ e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs; unfold requireNonDup AccountView.requireNonDup rawLoadU8 SolanaM.require
    dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail, SvmState.readU8]
    by_cases h : s.mem acc = ABI.nonDupMarker <;> simp [h, SolanaM.pure, SolanaM.fail]

@[spec]
theorem requireKeyEq_spec (p1 p2 : Ptr) (err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ requireKeyEq p1 p2 err
    ⦃post⟨fun _ s => ⌜readPubkey s0 p1 = readPubkey s0 p2 ∧ s = s0⌝,
          fun e s => ⌜readPubkey s0 p1 ≠ readPubkey s0 p2 ∧ e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    have hpe := (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s p1 = readPubkey s p2)) s s).mpr ⟨rfl, rfl⟩
    unfold requireKeyEq
    simp only [Bind.bind, SolanaM.bind, hpe, SolanaM.require]
    by_cases h : readPubkey s p1 = readPubkey s p2 <;> simp [h, SolanaM.pure, SolanaM.fail]

@[spec]
theorem requireKeyNe_spec (p1 p2 : Ptr) (err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ requireKeyNe p1 p2 err
    ⦃post⟨fun _ s => ⌜readPubkey s0 p1 ≠ readPubkey s0 p2 ∧ s = s0⌝,
          fun e s => ⌜readPubkey s0 p1 = readPubkey s0 p2 ∧ e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    have hpe := (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s p1 = readPubkey s p2)) s s).mpr ⟨rfl, rfl⟩
    unfold requireKeyNe
    simp only [Bind.bind, SolanaM.bind, hpe, SolanaM.require]
    by_cases h : readPubkey s p1 = readPubkey s p2 <;> simp [h, SolanaM.pure, SolanaM.fail]

@[spec]
theorem addU64At_spec (ptr off delta : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ addU64At ptr off delta
    ⦃post⟨fun r s => ⌜(s0.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64 ∧
                      r = s0.readU64 (ptr + off) + delta ∧
                      r.toNat = (s0.readU64 (ptr + off)).toNat + delta.toNat ∧
                      s = s0.writeU64 (ptr + off) r⌝,
          fun e s => ⌜2 ^ 64 ≤ (s0.readU64 (ptr + off)).toNat + delta.toNat ∧
                      e = Err.arithmeticOverflow ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    cases hm : addU64At ptr off delta s with
    | ok r s' => exact (addU64At_ok_iff ptr off delta r s s').mp hm
    | err e s' =>
      by_cases h : (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64
      · have hok := (addU64At_ok_iff ptr off delta (s.readU64 (ptr + off) + delta) s
          (s.writeU64 (ptr + off) (s.readU64 (ptr + off) + delta))).mpr ⟨h, rfl, u64_add_toNat_noWrap h, rfl⟩
        rw [hok] at hm; cases hm
      · unfold addU64At loadU64 rawLoadU64 checkedAdd64 SolanaM.require at hm
        have hge : ¬ (s.readU64 (ptr + off) + delta ≥ s.readU64 (ptr + off)) :=
          fun hc => h ((u64_add_ge_self_iff _ _).mp hc)
        simp only [Bind.bind, SolanaM.bind, hge, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hm
        cases hm
        exact ⟨Nat.le_of_not_lt h, rfl, rfl⟩

@[spec]
theorem subU64At_spec (ptr off delta err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ subU64At ptr off delta err
    ⦃post⟨fun r s => ⌜delta.toNat ≤ (s0.readU64 (ptr + off)).toNat ∧
                      r = s0.readU64 (ptr + off) - delta ∧
                      r.toNat = (s0.readU64 (ptr + off)).toNat - delta.toNat ∧
                      s = s0.writeU64 (ptr + off) r⌝,
          fun e s => ⌜(s0.readU64 (ptr + off)).toNat < delta.toNat ∧
                      e = err ∧ s = s0⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    cases hm : subU64At ptr off delta err s with
    | ok r s' => exact (subU64At_ok_iff ptr off delta err r s s').mp hm
    | err e s' =>
      by_cases h : delta.toNat ≤ (s.readU64 (ptr + off)).toNat
      · have hok := (subU64At_ok_iff ptr off delta err (s.readU64 (ptr + off) - delta) s
          (s.writeU64 (ptr + off) (s.readU64 (ptr + off) - delta))).mpr ⟨h, rfl, u64_sub_toNat_noWrap h, rfl⟩
        rw [hok] at hm; cases hm
      · unfold subU64At loadU64 rawLoadU64 checkedSub64 SolanaM.require at hm
        have hge : ¬ (s.readU64 (ptr + off) ≥ delta) := fun hc => h (UInt64.le_iff_toNat_le.mp hc)
        simp only [Bind.bind, SolanaM.bind, hge, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hm
        cases hm
        exact ⟨Nat.lt_of_not_le h, rfl, rfl⟩

@[spec]
theorem stackAlloc_spec (size : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ stackAlloc size
    ⦃post⟨fun p s => ⌜p = s0.stackSp - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧ s = { s0 with stackSp := p }⌝,
          fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; exact ⟨rfl, rfl⟩

@[spec]
theorem getClockSlot_spec (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ 40 ≤ s0.stackSp.toNat ∧ s0.stackSp - 40 ≠ 0⌝⦄ getClockSlot
    ⦃post⟨fun slotOut s => ⌜slotOut = s0.slot ∧ s.stackSp = s0.stackSp - 40 ∧
                            ∀ x, ¬ inSpan (s0.stackSp - 40) 40 x → s.mem x = s0.mem x⌝,
          fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s ⟨hs, hsp, hne⟩ => by
    subst hs
    rcases getClockSlot_succeeds s hsp hne with ⟨s', hok, hsp', hfr⟩
    rw [hok]; exact ⟨rfl, hsp', hfr⟩

@[spec]
theorem nextCursor_spec (acc : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ AccountView.nextCursor acc
    ⦃post⟨fun next s => ⌜s = s0 ∧
                         next = (if s0.readU8 acc == ABI.nonDupMarker then
                                   acc + ((s0.readU64 (acc + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
                                 else acc + 8)⌝,
          fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by
    subst hs
    have hok := (nextCursor_ok_iff acc _ s s).mpr ⟨rfl, rfl⟩
    rw [hok]; exact ⟨rfl, rfl⟩

@[spec]
theorem readDataU64_spec (acc : AccountView) (off : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ AccountView.readDataU64 acc off
    ⦃post⟨fun r s => ⌜r = s0.readU64 (acc + (ABI.accDataOffset + off)) ∧ s = s0⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; exact ⟨rfl, rfl⟩

@[spec]
theorem writeDataU64_spec (acc : AccountView) (off v : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ AccountView.writeDataU64 acc off v
    ⦃post⟨fun _ s => ⌜s = s0.writeU64 (acc + (ABI.accDataOffset + off)) v⌝, fun _ _ => ⌜False⌝⟩⦄ :=
  (triple_iff ..).mpr fun s hs => by subst hs; rfl

/-! ### 4. Concrete Non-Vacuous `mvcgen` End-to-End Verification Tests -/

/-- Sample multi-step `SolanaM` handler: signer + writable checks + load + checkedAdd + store. -/
private def sampleSignedAdd (acc : AccountView) (delta : UInt64) : SolanaM UInt64 := do
  requireSigner acc
  requireWritable acc
  let cur ← loadU64 acc 88
  let nxt ← checkedAdd64 cur delta
  storeU64 acc 88 nxt
  return nxt

set_option linter.deprecated.syntax false in
/-- Proves full safety & state-transition spec for a 5-step `SolanaM` handler in 3 lines via `mvcgen`! -/
theorem mvcgen_demo_signed_add (acc : AccountView) (delta : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      sampleSignedAdd acc delta
    ⦃post⟨fun r s => ⌜s0.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧
                      s0.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
                      r.toNat = (s0.readU64 (acc + 88)).toNat + delta.toNat ∧
                      s = s0.writeU64 (acc + 88) r⌝,
          fun _ s => ⌜s = s0⌝⟩⦄ := by
  unfold sampleSignedAdd
  mvcgen
  all_goals simp_all [ExceptConds.entails, SPred.entails]

/-- Sample DeFi handler combining `requireKeyEq` + `Math.mulDiv64` + `addU64At` in one `do` block. -/
private def sampleFeeCredit (authAcc vaultAcc : AccountView) (expectedAuth : Ptr)
    (amt feeBps : UInt64) : SolanaM UInt64 := do
  requireSigner authAcc
  requireKeyEq (AccountView.keyPtr authAcc) expectedAuth
  let fee ← Math.mulDiv64 amt feeBps 10000
  let total ← addU64At vaultAcc 88 fee
  return total

set_option linter.deprecated.syntax false in
/-- Proves safety, fee computation, exact `old + fee` vault total, AND memory frame for a DeFi handler via `mvcgen`! -/
theorem mvcgen_demo_fee_credit (authAcc vaultAcc : AccountView) (expectedAuth amt feeBps : UInt64)
    (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ 8 ≤ s0.stackSp.toNat ∧
               s0.stackSp.toNat ≤ (vaultAcc + 88).toNat ∧
               (vaultAcc + 88).toNat + 8 ≤ 2 ^ 64⌝⦄
      sampleFeeCredit authAcc vaultAcc expectedAuth amt feeBps
    ⦃post⟨fun r s => ⌜s0.readU8 (authAcc + ABI.accIsSignerOffset) ≠ 0 ∧
                      readPubkey s0 (AccountView.keyPtr authAcc) = readPubkey s0 expectedAuth ∧
                      (∃ fee : UInt64, fee.toNat = amt.toNat * feeBps.toNat / 10000 ∧
                        r.toNat = (s0.readU64 (vaultAcc + 88)).toNat + fee.toNat ∧
                        r = s.readU64 (vaultAcc + 88) ∧
                        (∀ x, (x < s0.stackSp - 8 ∨ s0.stackSp ≤ x) → ¬ inSpan (vaultAcc + 88) 8 x →
                          s.mem x = s0.mem x))⌝,
          fun _ _ => ⌜True⌝⟩⦄ := by
  unfold sampleFeeCredit
  mvcgen
  all_goals simp_all
  intro _ _ _
  rename_i fee s1 _ _ hPre _ _ hMd hAdd _ _
  have hNoWrap : (vaultAcc + 88).toNat + 8 ≤ 2 ^ 64 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [UInt64.toNat_add, h88]; omega
  have hOldEq : s1.readU64 (vaultAcc + 88) = s0.readU64 (vaultAcc + 88) := by
    apply readU64_eq_of_memEqRange hNoWrap
    intro x hx
    apply hMd.2.2 x
    right
    exact UInt64.le_iff_toNat_le.mpr (by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      unfold inSpan at hx; rw [UInt64.toNat_add, h88] at hx; omega)
  refine ⟨fee, hMd.1, ?_, fun x hxsp hxout => ?_⟩
  · rw [Nat.mod_eq_of_lt hAdd, hOldEq, hMd.1]
  · rw [mem_writeU64_outside_span _ _ x _ hNoWrap hxout]
    exact hMd.2.2 x hxsp

end LeanSVM.Verify
