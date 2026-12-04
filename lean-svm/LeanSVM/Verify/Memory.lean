/-
  LeanSVM.Verify.Memory
  Shared Solana verification types (`Pubkey`, SPL Token v1 offsets, stack/account region bounds),
  no-wrap `UInt64` address algebra, memory-frame predicates (`inSpan`, `spansDisjoint`,
  `memEqRange`, `memEqOutside`), kernel-clean read-over-write lemmas (0 `bv_decide`),
  and stack-vs-account memory isolation lemmas.

  Pure Lean 4 kernel: 0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Shared Solana Types & SPL Token v1 Layout Constants (B6) -/

/-- Canonical 32-byte Solana public key stored as 4 little-endian `UInt64` words. -/
structure Pubkey where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, BEq, Inhabited

/-- All-zero 32-byte Pubkey (also canonical System Program ID `11111111111111111111111111111111`). -/
def Pubkey.zero : Pubkey := ⟨0, 0, 0, 0⟩

/-- Canonical System Program ID (`11111111111111111111111111111111`). -/
def systemProgId : Pubkey := Pubkey.zero

/-- Canonical SPL Token v1 Program ID (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`). -/
def splTokenProgId : Pubkey :=
  ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩

/-- Canonical SPL Token-2022 Program ID (`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`). -/
def splToken2022ProgId : Pubkey :=
  ⟨CPI.TOKEN_2022_W0, CPI.TOKEN_2022_W1, CPI.TOKEN_2022_W2, CPI.TOKEN_2022_W3⟩

/-- Standard SPL Token v1 account layout constants (165 bytes). -/
abbrev SPL_TOKEN_SIZE             : UInt64 := 165
abbrev SPL_MINT_SIZE              : UInt64 := 82
abbrev SPL_TOKEN_MINT_OFF         : UInt64 := 0
abbrev SPL_TOKEN_OWNER_OFF        : UInt64 := 32
abbrev SPL_TOKEN_AMOUNT_OFF       : UInt64 := 64
abbrev SPL_TOKEN_DELEGATE_OPT_OFF : UInt64 := 72
abbrev SPL_TOKEN_DELEGATE_OFF     : UInt64 := 76
abbrev SPL_TOKEN_STATE_OFF        : UInt64 := 108
abbrev SPL_TOKEN_IS_NATIVE_OFF    : UInt64 := 109
abbrev SPL_TOKEN_DELEGATED_AMT_OFF: UInt64 := 121
abbrev SPL_TOKEN_CLOSE_OPT_OFF    : UInt64 := 129
abbrev SPL_TOKEN_CLOSE_AUTH_OFF   : UInt64 := 133

/-- Solana sBPF virtual memory region boundaries. -/
abbrev STACK_MEM_LO : UInt64 := 0x200000000
abbrev STACK_MEM_HI : UInt64 := 0x300000000
abbrev ACC_MEM_LO   : UInt64 := 0x400000000

/-- Read a 32-byte `Pubkey` at `ptr` from `s`. -/
def readPubkey (s : SvmState) (ptr : Ptr) : Pubkey :=
  ⟨s.readU64 ptr, s.readU64 (ptr + 8), s.readU64 (ptr + 16), s.readU64 (ptr + 24)⟩

/-- Write a 32-byte `Pubkey` `k` at `ptr` into `s`. -/
def writePubkey (s : SvmState) (ptr : Ptr) (k : Pubkey) : SvmState :=
  (((s.writeU64 ptr k.w0).writeU64 (ptr + 8) k.w1).writeU64 (ptr + 16) k.w2).writeU64 (ptr + 24) k.w3

/-- Read the 32-byte account key of `acc` (`acc + 8`). -/
def accKey (s : SvmState) (acc : AccountView) : Pubkey :=
  readPubkey s (AccountView.keyPtr acc)

/-- Read the 32-byte owner pubkey of `acc` (`acc + 40`). -/
def accOwner (s : SvmState) (acc : AccountView) : Pubkey :=
  readPubkey s (AccountView.ownerPtr acc)

/-- Read the SPL Token v1 `amount` field (`[tokAcc + 88 + 64]`). -/
def splBalance (s : SvmState) (tokAcc : AccountView) : UInt64 :=
  s.readU64 (AccountView.dataPtr tokAcc + SPL_TOKEN_AMOUNT_OFF)

/-- Read the SPL Token v1 `mint` pubkey (`[tokAcc + 88 + 0]`). -/
def splMint (s : SvmState) (tokAcc : AccountView) : Pubkey :=
  readPubkey s (AccountView.dataPtr tokAcc + SPL_TOKEN_MINT_OFF)

/-- Read the SPL Token v1 `owner` pubkey (`[tokAcc + 88 + 32]`). -/
def splOwner (s : SvmState) (tokAcc : AccountView) : Pubkey :=
  readPubkey s (AccountView.dataPtr tokAcc + SPL_TOKEN_OWNER_OFF)

/-- Read the SPL Token v1 `state` byte (`[tokAcc + 88 + 108]`: 0=Uninit, 1=Init, 2=Frozen). -/
def splState (s : SvmState) (tokAcc : AccountView) : UInt8 :=
  s.readU8 (AccountView.dataPtr tokAcc + SPL_TOKEN_STATE_OFF)

/-! ### 2. No-Wrap `UInt64` Arithmetic Algebra (B3) -/

theorem u64_add_toNat_noWrap {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u64_sub_toNat_noWrap {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem u64_add_le_iff_noWrap {a b c : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    a + b ≤ c ↔ a.toNat + b.toNat ≤ c.toNat := by
  rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap h]

theorem u64_le_add_iff_noWrap {a b c : UInt64} (h : b.toNat + c.toNat < 2 ^ 64) :
    a ≤ b + c ↔ a.toNat ≤ b.toNat + c.toNat := by
  rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap h]

theorem u64_add_lt_iff_noWrap {a b c : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    a + b < c ↔ a.toNat + b.toNat < c.toNat := by
  rw [UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap h]

theorem u64_add_0 (a : UInt64) : a + 0 = a := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero a.toBitVec

theorem u64_add_assoc (a b c : UInt64) : a + b + c = a + (b + c) := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec

theorem u64_add_ge_self_iff (a b : UInt64) :
    a + b ≥ a ↔ a.toNat + b.toNat < 2 ^ 64 := by
  constructor
  · intro hge
    have hle := UInt64.le_iff_toNat_le.mp hge
    have ha := a.toNat_lt; have hb := b.toNat_lt
    rw [UInt64.toNat_add] at hle
    by_cases hlt : a.toNat + b.toNat < 2 ^ 64
    · exact hlt
    · exfalso
      have hge64 : 2 ^ 64 ≤ a.toNat + b.toNat := Nat.le_of_not_lt hlt
      have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hge64, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro hlt
    exact UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hlt]; omega)

theorem u64_add_ofNat_toNat_noWrap {a : UInt64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + UInt64.ofNat k).toNat = a.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by rw [hk]; exact h), hk]

/-! ### 3. Memory-Frame Predicates & Algebra (B3) -/

/-- Address `x` lies in the half-open byte span `[base, base + len)` (in exact `Nat` arithmetic). -/
def inSpan (base len x : UInt64) : Prop :=
  base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + len.toNat

/-- Address `x` lies in the half-open byte span `[base, base + len)` with `len : Nat`. -/
def inSpanNat (base : UInt64) (len : Nat) (x : UInt64) : Prop :=
  base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + len

/-- Two byte spans `[b1, b1 + l1)` and `[b2, b2 + l2)` are disjoint (in exact `Nat` arithmetic). -/
def spansDisjoint (b1 l1 b2 l2 : UInt64) : Prop :=
  b1.toNat + l1.toNat ≤ b2.toNat ∨ b2.toNat + l2.toNat ≤ b1.toNat

/-- Two raw memory maps agree on every byte in `[base, base + len)`. -/
def memEqRange (m1 m2 : UInt64 → UInt8) (base len : UInt64) : Prop :=
  ∀ x : UInt64, inSpan base len x → m1 x = m2 x

/-- Two raw memory maps agree on every byte outside the region predicate `R`. -/
def memEqOutside (m1 m2 : UInt64 → UInt8) (R : UInt64 → Prop) : Prop :=
  ∀ x : UInt64, ¬ R x → m1 x = m2 x

theorem spansDisjoint_symm {b1 l1 b2 l2 : UInt64}
    (h : spansDisjoint b1 l1 b2 l2) : spansDisjoint b2 l2 b1 l1 :=
  h.symm

theorem not_inSpan_of_spansDisjoint {b1 l1 b2 l2 x : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (hx : inSpan b2 l2 x) : ¬ inSpan b1 l1 x := by
  intro hx1
  unfold inSpan at hx hx1
  rcases hd with h12 | h21 <;> omega

theorem inSpan_mono {b1 l1 b2 l2 x : UInt64}
    (hlo : b2.toNat ≤ b1.toNat) (hhi : b1.toNat + l1.toNat ≤ b2.toNat + l2.toNat)
    (hx : inSpan b1 l1 x) : inSpan b2 l2 x := by
  unfold inSpan at hx ⊢
  exact ⟨by omega, by omega⟩

theorem inSpan_sub_offset {base off subLen totalLen x : UInt64}
    (hNoWrap : base.toNat + off.toNat < 2 ^ 64)
    (hSub : off.toNat + subLen.toNat ≤ totalLen.toNat)
    (hx : inSpan (base + off) subLen x) : inSpan base totalLen x := by
  unfold inSpan at hx ⊢
  rw [u64_add_toNat_noWrap hNoWrap] at hx
  omega

theorem memEqRange_refl (m : UInt64 → UInt8) (base len : UInt64) :
    memEqRange m m base len := fun _ _ => rfl

theorem memEqRange_symm {m1 m2 : UInt64 → UInt8} {base len : UInt64}
    (h : memEqRange m1 m2 base len) : memEqRange m2 m1 base len :=
  fun x hx => (h x hx).symm

theorem memEqRange_trans {m1 m2 m3 : UInt64 → UInt8} {base len : UInt64}
    (h12 : memEqRange m1 m2 base len) (h23 : memEqRange m2 m3 base len) :
    memEqRange m1 m3 base len :=
  fun x hx => (h12 x hx).trans (h23 x hx)

theorem memEqRange_sub {m1 m2 : UInt64 → UInt8} {b1 l1 b2 l2 : UInt64}
    (h : memEqRange m1 m2 b2 l2)
    (hlo : b2.toNat ≤ b1.toNat) (hhi : b1.toNat + l1.toNat ≤ b2.toNat + l2.toNat) :
    memEqRange m1 m2 b1 l1 :=
  fun x hx => h x (inSpan_mono hlo hhi hx)

theorem memEqOutside_refl (m : UInt64 → UInt8) (R : UInt64 → Prop) :
    memEqOutside m m R := fun _ _ => rfl

theorem memEqOutside_symm {m1 m2 : UInt64 → UInt8} {R : UInt64 → Prop}
    (h : memEqOutside m1 m2 R) : memEqOutside m2 m1 R :=
  fun x hx => (h x hx).symm

theorem memEqOutside_trans {m1 m2 m3 : UInt64 → UInt8} {R : UInt64 → Prop}
    (h12 : memEqOutside m1 m2 R) (h23 : memEqOutside m2 m3 R) :
    memEqOutside m1 m3 R :=
  fun x hx => (h12 x hx).trans (h23 x hx)

theorem memEqOutside_weaken {m1 m2 : UInt64 → UInt8} {R1 R2 : UInt64 → Prop}
    (h : memEqOutside m1 m2 R1) (hSub : ∀ x, R1 x → R2 x) :
    memEqOutside m1 m2 R2 :=
  fun x hx => h x (fun hr1 => hx (hSub x hr1))

theorem memEqRange_of_memEqOutside {m1 m2 : UInt64 → UInt8} {R : UInt64 → Prop}
    {base len : UInt64} (hOut : memEqOutside m1 m2 R)
    (hDisj : ∀ x, inSpan base len x → ¬ R x) :
    memEqRange m1 m2 base len :=
  fun x hx => hOut x (hDisj x hx)

theorem memEqRange_of_memEqOutside_span {m1 m2 : UInt64 → UInt8}
    {wBase wLen rBase rLen : UInt64}
    (hOut : memEqOutside m1 m2 (inSpan wBase wLen))
    (hDisj : spansDisjoint wBase wLen rBase rLen) :
    memEqRange m1 m2 rBase rLen :=
  memEqRange_of_memEqOutside hOut (fun _ hx => not_inSpan_of_spansDisjoint hDisj hx)

/-! ### 4. Kernel-Clean Read-Over-Write & Read-Over-Range Lemmas (Zero `bv_decide`!) -/

theorem mem_writeU8_same (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).mem a = v := by
  simp [SvmState.writeU8]

theorem mem_writeU8_ne (s : SvmState) (a x : UInt64) (v : UInt8) (h : x ≠ a) :
    (s.writeU8 a v).mem x = s.mem x := by
  simp [SvmState.writeU8, h]

theorem mem_writeU8_outside (s : SvmState) (a x : UInt64) (v : UInt8)
    (h : ¬ inSpan a 1 x) : (s.writeU8 a v).mem x = s.mem x := by
  apply mem_writeU8_ne
  intro heq; subst heq
  apply h; unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega

theorem mem_writeU16_outside (s : SvmState) (a x : UInt64) (v : UInt16)
    (hNoWrap : a.toNat + 2 ≤ 2 ^ 64) (h : ¬ inSpan a 2 x) :
    (s.writeU16 a v).mem x = s.mem x := by
  unfold SvmState.writeU16 SvmState.writeU8
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hx0 : x ≠ a := fun heq => h (by subst heq; unfold inSpan; omega)
  have hx1 : x ≠ a + 1 := by
    intro heq
    have : x.toNat = a.toNat + 1 := by
      rw [heq, u64_add_toNat_noWrap (by omega), h1]
    exact h (by unfold inSpan; omega)
  simp [hx0, hx1]

theorem mem_writeU32_outside (s : SvmState) (a x : UInt64) (v : UInt32)
    (hNoWrap : a.toNat + 4 ≤ 2 ^ 64) (h : ¬ inSpan a 4 x) :
    (s.writeU32 a v).mem x = s.mem x := by
  unfold SvmState.writeU32
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have ha2 : (a + 2).toNat = a.toNat + 2 := by rw [u64_add_toNat_noWrap (by omega), h2]
  rw [mem_writeU16_outside _ (a + 2) x _ (by omega) (by
    intro hx; unfold inSpan at hx; rw [ha2] at hx; exact h (by unfold inSpan; omega))]
  exact mem_writeU16_outside s a x _ (by omega) (by
    intro hx; unfold inSpan at hx; exact h (by unfold inSpan; omega))

theorem mem_writeU64_outside_span (s : SvmState) (a x v : UInt64)
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64) (h : ¬ inSpan a 8 x) :
    (s.writeU64 a v).mem x = s.mem x := by
  unfold SvmState.writeU64
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have ha4 : (a + 4).toNat = a.toNat + 4 := by rw [u64_add_toNat_noWrap (by omega), h4]
  rw [mem_writeU32_outside _ (a + 4) x _ (by omega) (by
    intro hx; unfold inSpan at hx; rw [ha4] at hx; exact h (by unfold inSpan; omega))]
  exact mem_writeU32_outside s a x _ (by omega) (by
    intro hx; unfold inSpan at hx; exact h (by unfold inSpan; omega))

theorem mem_writePubkey_outside_span (s : SvmState) (a x : UInt64) (k : Pubkey)
    (hNoWrap : a.toNat + 32 ≤ 2 ^ 64) (h : ¬ inSpan a 32 x) :
    (writePubkey s a k).mem x = s.mem x := by
  unfold writePubkey
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have ha24 : (a + 24).toNat = a.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have ha16 : (a + 16).toNat = a.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have ha8  : (a + 8).toNat  = a.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  rw [mem_writeU64_outside_span _ (a + 24) x _ (by omega) (by intro hx; unfold inSpan at hx; rw [ha24] at hx; exact h (by unfold inSpan; omega)),
      mem_writeU64_outside_span _ (a + 16) x _ (by omega) (by intro hx; unfold inSpan at hx; rw [ha16] at hx; exact h (by unfold inSpan; omega)),
      mem_writeU64_outside_span _ (a + 8)  x _ (by omega) (by intro hx; unfold inSpan at hx; rw [ha8]  at hx; exact h (by unfold inSpan; omega)),
      mem_writeU64_outside_span _ a        x _ (by omega) (by intro hx; unfold inSpan at hx; exact h (by unfold inSpan; omega))]

/-- Read-over-`memEqRange` lemmas for all scalar widths + `Pubkey`. -/
theorem readU8_eq_of_memEqRange {s1 s2 : SvmState} {a : UInt64}
    (h : memEqRange s1.mem s2.mem a 1) : s1.readU8 a = s2.readU8 a :=
  h a ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩

theorem readU16_eq_of_memEqRange {s1 s2 : SvmState} {a : UInt64}
    (hNoWrap : a.toNat + 2 ≤ 2 ^ 64) (h : memEqRange s1.mem s2.mem a 2) :
    s1.readU16 a = s2.readU16 a := by
  unfold SvmState.readU16
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have e0 : s1.mem a = s2.mem a := h a ⟨Nat.le_refl _, by omega⟩
  have e1 : s1.mem (a + 1) = s2.mem (a + 1) :=
    h (a + 1) (by unfold inSpan; rw [u64_add_toNat_noWrap (by omega), h1]; omega)
  rw [e0, e1]

theorem readU32_eq_of_memEqRange {s1 s2 : SvmState} {a : UInt64}
    (hNoWrap : a.toNat + 4 ≤ 2 ^ 64) (h : memEqRange s1.mem s2.mem a 4) :
    s1.readU32 a = s2.readU32 a := by
  unfold SvmState.readU32
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hAt : ∀ k : UInt64, k.toNat < 4 → s1.mem (a + k) = s2.mem (a + k) := fun k hk =>
    h (a + k) (by unfold inSpan; rw [u64_add_toNat_noWrap (by omega)]; omega)
  have e0 : s1.mem a = s2.mem a := h a ⟨Nat.le_refl _, by omega⟩
  have e1 := hAt 1 (by decide)
  have e2 := hAt 2 (by decide)
  have e3 := hAt 3 (by decide)
  rw [e0, e1, e2, e3]

theorem readU64_eq_of_memEqRange {s1 s2 : SvmState} {a : UInt64}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64) (h : memEqRange s1.mem s2.mem a 8) :
    s1.readU64 a = s2.readU64 a := by
  unfold SvmState.readU64
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have ha4 : (a + 4).toNat = a.toNat + 4 := by rw [u64_add_toNat_noWrap (by omega), h4]
  have eLo : s1.readU32 a = s2.readU32 a :=
    readU32_eq_of_memEqRange (by omega) (memEqRange_sub h (Nat.le_refl _) (by omega))
  have eHi : s1.readU32 (a + 4) = s2.readU32 (a + 4) :=
    readU32_eq_of_memEqRange (by omega) (memEqRange_sub h (by omega) (by omega))
  rw [eLo, eHi]

theorem readPubkey_eq_of_memEqRange {s1 s2 : SvmState} {a : UInt64}
    (hNoWrap : a.toNat + 32 ≤ 2 ^ 64) (h : memEqRange s1.mem s2.mem a 32) :
    readPubkey s1 a = readPubkey s2 a := by
  unfold readPubkey
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have ha8  : (a + 8).toNat  = a.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have ha16 : (a + 16).toNat = a.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have ha24 : (a + 24).toNat = a.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  congr 1
  · exact readU64_eq_of_memEqRange (by omega) (memEqRange_sub h (Nat.le_refl _) (by omega))
  · exact readU64_eq_of_memEqRange (by omega) (memEqRange_sub h (by omega) (by omega))
  · exact readU64_eq_of_memEqRange (by omega) (memEqRange_sub h (by omega) (by omega))
  · exact readU64_eq_of_memEqRange (by omega) (memEqRange_sub h (by omega) (by omega))

/-- Same-offset read-over-write lemmas for `UInt8`, `UInt16`, `UInt32`, `UInt64`, and `Pubkey`. -/
@[simp] theorem readU8_writeU8_same (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).readU8 a = v := by
  simp [SvmState.readU8, SvmState.writeU8]

theorem readU8_writeU8_ne (s : SvmState) (a b : UInt64) (v : UInt8) (h : b ≠ a) :
    (s.writeU8 a v).readU8 b = s.readU8 b :=
  mem_writeU8_ne s a b v h

@[simp] theorem readU16_writeU16_same (s : SvmState) (a : UInt64) (v : UInt16) :
    (s.writeU16 a v).readU16 a = v := by
  unfold SvmState.readU16 SvmState.writeU16 SvmState.writeU8
  have hne : a ≠ a + 1 := by
    intro h
    have hnat := congrArg UInt64.toNat h
    rw [UInt64.toNat_add] at hnat
    have : (1 : UInt64).toNat = 1 := rfl
    have ha := a.toNat_lt
    omega
  simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
  apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [hi, h8]
  · simp [hi, h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

@[simp] theorem readU32_writeU32_same (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).readU32 a = v := by
  have hne : ∀ k c : UInt64, k ≠ c → a + k ≠ a + c := fun k c hkc heq => hkc (by
    have hnat := congrArg UInt64.toNat heq
    rw [UInt64.toNat_add, UInt64.toNat_add] at hnat
    have hk := k.toNat_lt; have hc := c.toNat_lt
    exact UInt64.toNat_inj.mp (by omega))
  unfold SvmState.readU32 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  have p21 : a + 2 + 1 = a + 3 := u64_add_assoc a 2 1
  have p0  : a + 0 = a := u64_add_0 a
  have ne03 : a ≠ a + 3 := by simp
  have ne02 : a ≠ a + 2 := by simp
  have ne01 : a ≠ a + 1 := by simp
  have ne13 : a + 1 ≠ a + 3 := hne 1 3 (by decide)
  have ne12 : a + 1 ≠ a + 2 := hne 1 2 (by decide)
  have ne23 : a + 2 ≠ a + 3 := hne 2 3 (by decide)
  simp only [p21, beq_self_eq_true, ↓reduceIte,
    beq_false_of_ne ne03, beq_false_of_ne ne02, beq_false_of_ne ne01,
    beq_false_of_ne ne13, beq_false_of_ne ne12, beq_false_of_ne ne23,
    Bool.false_eq_true]
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
    UInt32.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have hlt : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hlt with h | h | h | h
  · simp [hi, h, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show ¬ (i < 8) by omega, show i - 8 < 8 by omega, show i < 16 by omega,
          show i < 24 by omega, show 8 + (i - 8) = i by omega]
  · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i < 16) by omega,
          show i - 16 < 8 by omega, show i < 24 by omega, show 16 + (i - 16) = i by omega]
  · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i < 16) by omega,
          show ¬ (i - 16 < 8) by omega, show ¬ (i < 24) by omega, show i - 24 < 8 by omega,
          show 8 + (i - 24) < 16 by omega, show 16 + (8 + (i - 24)) = i by omega]

@[simp] theorem readU64_writeU64_same' (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).readU64 a = v :=
  SvmState.readU64_writeU64_same s a v

theorem readU64_writeU64_disjoint_span (s : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : spansDisjoint a 8 b 8) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span (fun x hx => mem_writeU64_outside_span s a x v ha hx) hd)

theorem readPubkey_writePubkey_same (s : SvmState) (a : UInt64) (k : Pubkey)
    (ha : a.toNat + 32 ≤ 2 ^ 64) :
    readPubkey (writePubkey s a k) a = k := by
  unfold readPubkey writePubkey
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have ha8  : (a + 8).toNat  = a.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have ha16 : (a + 16).toNat = a.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have ha24 : (a + 24).toNat = a.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have d01 : spansDisjoint (a + 8)  8 a 8 := Or.inr (by omega)
  have d02 : spansDisjoint (a + 16) 8 a 8 := Or.inr (by omega)
  have d03 : spansDisjoint (a + 24) 8 a 8 := Or.inr (by omega)
  have d12 : spansDisjoint (a + 16) 8 (a + 8) 8 := Or.inr (by omega)
  have d13 : spansDisjoint (a + 24) 8 (a + 8) 8 := Or.inr (by omega)
  have d23 : spansDisjoint (a + 24) 8 (a + 16) 8 := Or.inr (by omega)
  cases k with
  | mk w0 w1 w2 w3 =>
    congr 1
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d03,
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d02,
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d01,
          SvmState.readU64_writeU64_same]
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d13,
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d12,
          SvmState.readU64_writeU64_same]
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) d23,
          SvmState.readU64_writeU64_same]
    · exact SvmState.readU64_writeU64_same _ _ _

theorem readPubkey_writePubkey_disjoint (s : SvmState) (a b : UInt64) (k : Pubkey)
    (ha : a.toNat + 32 ≤ 2 ^ 64) (hb : b.toNat + 32 ≤ 2 ^ 64)
    (hd : spansDisjoint a 32 b 32) :
    readPubkey (writePubkey s a k) b = readPubkey s b :=
  readPubkey_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span (fun x hx => mem_writePubkey_outside_span s a x k ha hx) hd)

/-! ### 5. Stack & Metadata Preservation Discipline (B4) -/

@[simp] theorem writeU8_stackSp (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).stackSp = s.stackSp := rfl
@[simp] theorem writeU16_stackSp (s : SvmState) (a : UInt64) (v : UInt16) :
    (s.writeU16 a v).stackSp = s.stackSp := rfl
@[simp] theorem writeU32_stackSp (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).stackSp = s.stackSp := rfl
@[simp] theorem writeU64_stackSp (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).stackSp = s.stackSp := rfl
@[simp] theorem writePubkey_stackSp (s : SvmState) (a : UInt64) (k : Pubkey) :
    (writePubkey s a k).stackSp = s.stackSp := rfl

@[simp] theorem writeU8_slot (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).slot = s.slot := rfl
@[simp] theorem writeU16_slot (s : SvmState) (a : UInt64) (v : UInt16) :
    (s.writeU16 a v).slot = s.slot := rfl
@[simp] theorem writeU32_slot (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).slot = s.slot := rfl
@[simp] theorem writeU64_slot (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).slot = s.slot := rfl
@[simp] theorem writePubkey_slot (s : SvmState) (a : UInt64) (k : Pubkey) :
    (writePubkey s a k).slot = s.slot := rfl

@[simp] theorem writeU8_cpiHandler (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writeU16_cpiHandler (s : SvmState) (a : UInt64) (v : UInt16) :
    (s.writeU16 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writeU32_cpiHandler (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writeU64_cpiHandler (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).cpiHandler = s.cpiHandler := rfl
@[simp] theorem writePubkey_cpiHandler (s : SvmState) (a : UInt64) (k : Pubkey) :
    (writePubkey s a k).cpiHandler = s.cpiHandler := rfl

/-- Any write span below `STACK_MEM_HI` (`0x300000000`) is disjoint from every account address
    `accAddr ≥ ACC_MEM_LO` (`0x400000000`). -/
theorem stack_span_disjoint_account {addr len x : UInt64}
    (hStack : addr.toNat + len.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc : ACC_MEM_LO.toNat ≤ x.toNat) :
    ¬ inSpan addr len x := by
  intro hx
  have h1 : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h2 : ACC_MEM_LO.toNat = 0x400000000 := by decide
  unfold inSpan at hx
  omega

/-- A `writeU64` in stack memory (`addr + 8 ≤ STACK_MEM_HI`) never touches any account byte (`x ≥ ACC_MEM_LO`). -/
theorem writeU64_stack_preserves_acc_mem (s : SvmState) (addr v x : UInt64)
    (hStack : addr.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hAcc : ACC_MEM_LO.toNat ≤ x.toNat) :
    (s.writeU64 addr v).mem x = s.mem x := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span s addr x v (by omega)
    (stack_span_disjoint_account (by rw [h8]; exact hStack) hAcc)

/-- A `writeBytes` in stack memory (`addr + bs.length ≤ STACK_MEM_HI`) never touches any account byte (`x ≥ ACC_MEM_LO`). -/
theorem writeBytes_stack_preserves_acc_mem (s : SvmState) (addr : UInt64) (bs : List UInt8) (x : UInt64)
    (hStack : addr.toNat + bs.length ≤ STACK_MEM_HI.toNat)
    (hAcc : ACC_MEM_LO.toNat ≤ x.toNat) :
    (s.writeBytes addr bs).mem x = s.mem x := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := by decide
  exact SvmState.writeBytes_mem_outside s addr bs x (by omega) (Or.inr (by omega))

end LeanSVM.Verify
