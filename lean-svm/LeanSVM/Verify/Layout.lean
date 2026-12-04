/-
  LeanSVM.Verify.Layout
  Generic Solana sBPF v1 serialized input buffer layout (`ValidSerializedInput`,
  `parseAccounts_spec`, pairwise account disjointness & stack separation, C7) AND
  declarative struct-field layout disjointness (`FieldSpan`, `StructLayout`,
  `decide`-powered read-over-write lemmas, C8).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Footprint

namespace LeanSVM.Verify

/-! ### 1. Exact 8-Byte Alignment & Solana Account Stride Algebra -/

/-- Exact arithmetic identity for 8-byte alignment mask `0xFFFFFFFFFFFFFFF8`:
    `(x &&& ABI.align8Mask).toNat = (x.toNat / 8) * 8`. -/
theorem align8Mask_toNat (x : UInt64) :
    (x &&& ABI.align8Mask).toNat = (x.toNat / 8) * 8 := by
  have hEq : x &&& ABI.align8Mask = (x >>> 3) <<< 3 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_and]
    have hMask : ∀ j : Nat, j < 64 →
        (ABI.align8Mask.toBitVec.getLsbD j = decide (3 ≤ j)) := fun j hj => by
      have hm : ABI.align8Mask.toBitVec = BitVec.ofNat 64 0xFFFFFFFFFFFFFFF8 := rfl
      rw [hm]
      have h3 : j = 0 ∨ j = 1 ∨ j = 2 ∨ (3 ≤ j ∧ j < 64) := by omega
      rcases h3 with rfl | rfl | rfl | ⟨hge, hlt⟩
      · decide
      · decide
      · decide
      · simp only [hge, decide_true]
        rw [BitVec.getLsbD_ofNat]
        have hlt2 : 2 ^ j ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
        have h8 : 8 ∣ 2 ^ j := by
          have : 2 ^ j = 2 ^ 3 * 2 ^ (j - 3) := by rw [← Nat.pow_add]; congr 1; omega
          rw [this]; exact Nat.dvd_mul_right 8 _
        have hdiv : 0xFFFFFFFFFFFFFFF8 / 2 ^ j = 2 ^ (64 - j) - 1 := by
          have hdecomp : 0xFFFFFFFFFFFFFFF8 = 2 ^ j * (2 ^ (64 - j) - 1) + (2 ^ j - 8) := by
            have hpow : 2 ^ j * 2 ^ (64 - j) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
            have hge8 : 8 ≤ 2 ^ j := Nat.le_of_dvd (Nat.pow_pos (by decide)) h8
            have hpos1 : 1 ≤ 2 ^ (64 - j) := Nat.pow_pos (by decide)
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
            change 18446744073709551616 - 8 = 18446744073709551616 - 2 ^ j + (2 ^ j - 8)
            have hle64 : 2 ^ j ≤ 18446744073709551616 := by
              have : 2 ^ 63 ≤ 18446744073709551616 := by decide
              omega
            omega
          rw [hdecomp, Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt (by have hge8 : 8 ≤ 2 ^ j := Nat.le_of_dvd (Nat.pow_pos (by decide)) h8; omega),
            Nat.add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        have hpos2 : 2 ≤ 2 ^ (64 - j) := by
          have : 1 ≤ 64 - j := by omega
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (64 - j) := Nat.pow_le_pow_right (by decide) this
        have heven : 2 ∣ 2 ^ (64 - j) := by
          have : 2 ^ (64 - j) = 2 * 2 ^ (64 - j - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact Nat.dvd_mul_right 2 _
        rcases heven with ⟨q, hq⟩
        have hqpos : 1 ≤ q := by omega
        have hmod : (2 ^ (64 - j) - 1) % 2 = 1 := by rw [hq]; omega
        simp [hj, hmod]
    rw [hMask i hi]
    have hlt : i < 3 ∨ (3 ≤ i ∧ i < 64) := by omega
    rcases hlt with h | h
    · simp [hi, h, show ¬ (3 ≤ i) by omega]
    · simp [hi, h.1, show ¬ (i < 3) by omega, show 3 + (i - 3) = i by omega]
  rw [hEq]
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have hsr : (x >>> 3).toNat = x.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, h3]
    change x.toNat >>> 3 = x.toNat / 8
    rw [Nat.shiftRight_eq_div_pow]
  have hlt : (x >>> 3).toNat * 8 < 2 ^ 64 := by
    rw [hsr]; have := x.toNat_lt; omega
  rw [UInt64.toNat_shiftLeft, h3]
  change ((x >>> 3).toNat <<< 3) % 2 ^ 64 = (x.toNat / 8) * 8
  rw [Nat.shiftLeft_eq]
  change ((x >>> 3).toNat * 8) % 2 ^ 64 = (x.toNat / 8) * 8
  rw [Nat.mod_eq_of_lt hlt, hsr]

/-- Exact bounds for a non-duplicate account's serialized stride:
    `88 + dataLen + 10240 + 8 ≤ stride ≤ dataLen + 10343` (zero wraparound!). -/
theorem accStride_bounds (dataLen : UInt64)
    (hNoWrap : dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64) :
    let stride := (dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
    88 + dataLen.toNat + ABI.maxPermittedDataIncrease.toNat + 8 ≤ stride.toNat ∧
    stride.toNat ≤ dataLen.toNat + ABI.accStrideRoundAdd.toNat := by
  dsimp only
  rw [align8Mask_toNat, u64_add_toNat_noWrap hNoWrap]
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [hR, hM]
  omega

/-! ### 2. Generic Solana Serialized Input Layout (`ValidSerializedInput`, C7) -/

/-- Specification of one serialized account entry in Solana's sBPF v1 input buffer. -/
structure SerializedAccSpec where
  isDup        : Bool := false
  dupIdx       : UInt8 := ABI.nonDupMarker
  isSigner     : UInt8 := 0
  isWritable   : UInt8 := 0
  isExecutable : UInt8 := 0
  key          : Pubkey := Pubkey.zero
  owner        : Pubkey := Pubkey.zero
  lamports     : UInt64 := 0
  dataLen      : UInt64 := 0
  deriving DecidableEq, Repr

/-- Exact serialized byte stride of an account entry (`8` for dup, aligned `dataLen + 10336` for non-dup). -/
def SerializedAccSpec.stride (a : SerializedAccSpec) : UInt64 :=
  if a.isDup then 8 else (a.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask

/-- Cumulative byte offset (as `Nat`) of account index `k` from `firstAccount input` (`input + 8`). -/
def accOffsetNat : List SerializedAccSpec → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | a :: rest, k + 1 => a.stride.toNat + accOffsetNat rest k

/-- Total byte size (as `Nat`) of all serialized account entries. -/
def totalAccsBytes (accs : List SerializedAccSpec) : Nat :=
  accOffsetNat accs accs.length

/-- Exact pointer to account index `k` (or `afterAccounts` when `k = accs.length`). -/
def accPtr (input : Ptr) (accs : List SerializedAccSpec) (k : Nat) : Ptr :=
  input + 8 + UInt64.ofNat (accOffsetNat accs k)

/-- Exact pointer right after all serialized accounts (`&ix_data_len`). -/
def afterAccsPtr (input : Ptr) (accs : List SerializedAccSpec) : Ptr :=
  accPtr input accs accs.length

theorem accOffsetNat_succ {accs : List SerializedAccSpec} {k : Nat} (hk : k < accs.length) :
    accOffsetNat accs (k + 1) = accOffsetNat accs k + (accs[k]'hk).stride.toNat := by
  induction accs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => cases rest <;> simp [accOffsetNat]
    | succ j =>
      have hj : j < rest.length := by simpa using hk
      simp only [accOffsetNat, List.getElem_cons_succ]
      rw [ih hj]; omega

theorem accOffsetNat_mono {accs : List SerializedAccSpec} {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ accs.length) :
    accOffsetNat accs i ≤ accOffsetNat accs j := by
  induction accs generalizing i j with
  | nil => simp [accOffsetNat]
  | cons a rest ih =>
    cases i with
    | zero => simp [accOffsetNat]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [accOffsetNat]
        have := ih (i := i') (j := j') (by omega) (by simpa using hj)
        omega

theorem accOffsetNat_le_total {accs : List SerializedAccSpec} {k : Nat} (hk : k ≤ accs.length) :
    accOffsetNat accs k ≤ totalAccsBytes accs :=
  accOffsetNat_mono hk (Nat.le_refl _)

theorem accOffsetNat_add_stride_le_total {accs : List SerializedAccSpec} {k : Nat}
    (hk : k < accs.length) :
    accOffsetNat accs k + (accs[k]'hk).stride.toNat ≤ totalAccsBytes accs := by
  rw [← accOffsetNat_succ hk]
  exact accOffsetNat_le_total (by omega)

/-- Per-account memory validity predicate at address `p`. -/
def ValidAccSlot (s : SvmState) (p : Ptr) (spec : SerializedAccSpec) : Prop :=
  if spec.isDup then
    s.readU8 p = spec.dupIdx ∧ spec.dupIdx ≠ ABI.nonDupMarker
  else
    s.readU8 p = ABI.nonDupMarker ∧
    s.readU8 (p + ABI.accIsSignerOffset) = spec.isSigner ∧
    s.readU8 (p + ABI.accIsWritableOffset) = spec.isWritable ∧
    s.readU8 (p + ABI.accIsExecutableOffset) = spec.isExecutable ∧
    readPubkey s (AccountView.keyPtr p) = spec.key ∧
    readPubkey s (AccountView.ownerPtr p) = spec.owner ∧
    s.readU64 (p + ABI.accLamportsOffset) = spec.lamports ∧
    s.readU64 (p + ABI.accDataLenOffset) = spec.dataLen ∧
    spec.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64

/-- **`ValidSerializedInput` (C7)**:
    Complete Solana sBPF v1 input-buffer validity predicate for an arbitrary list of accounts `accs`
    and instruction data length `ixLen`. Captures:
    1. Input buffer resides in account memory (`ACC_MEM_LO ≤ input`) with zero 64-bit address wrap.
    2. `[input]` holds `accs.length`.
    3. Every account slot `k < accs.length` matches `ValidAccSlot` at `accPtr input accs k`.
    4. `[afterAccsPtr input accs]` holds `ixLen` followed by `ixLen` bytes and 32-byte `program_id`. -/
structure ValidSerializedInput (s : SvmState) (input : Ptr)
    (accs : List SerializedAccSpec) (ixLen : UInt64) : Prop where
  aboveAccLo   : ACC_MEM_LO.toNat ≤ input.toNat
  noWrap       : input.toNat + 8 + totalAccsBytes accs + 8 + ixLen.toNat + 32 < 2 ^ 64
  lenLt64      : accs.length < 2 ^ 64
  numAccsEq    : s.readU64 input = UInt64.ofNat accs.length
  slotsValid   : ∀ (k : Nat) (hk : k < accs.length),
                   ValidAccSlot s (accPtr input accs k) (accs[k]'hk)
  ixLenEq      : s.readU64 (afterAccsPtr input accs) = ixLen

/-- Exact `toNat` value of `accPtr input accs k` under `ValidSerializedInput` (zero wrap!). -/
theorem ValidSerializedInput.accPtr_toNat {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {k : Nat} (hk : k ≤ accs.length) :
    (accPtr input accs k).toNat = input.toNat + 8 + accOffsetNat accs k := by
  unfold accPtr
  have hle := accOffsetNat_le_total hk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hno := hv.noWrap
  have hi8 : (input + 8).toNat = input.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  rw [u64_add_ofNat_toNat_noWrap (by rw [hi8]; omega), hi8]

/-- Stepping `nextCursor` from account `k` lands at `accPtr input accs (k + 1)` with unchanged state! -/
theorem ValidSerializedInput.nextCursor_at {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {k : Nat} (hk : k < accs.length) :
    AccountView.nextCursor (accPtr input accs k) s = .ok (accPtr input accs (k + 1)) s := by
  rw [nextCursor_ok_iff]
  refine ⟨rfl, ?_⟩
  have hslot := hv.slotsValid k hk
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hpk1 := hv.accPtr_toNat (Nat.succ_le_of_lt hk)
  have hOffSucc := accOffsetNat_succ hk
  have hleTot := accOffsetNat_add_stride_le_total hk
  have hno := hv.noWrap
  unfold ValidAccSlot at hslot
  cases hdup : (accs[k]'hk).isDup with
  | true =>
    simp only [hdup, ↓reduceIte] at hslot
    rcases hslot with ⟨hm, hne⟩
    have hbf : (s.readU8 (accPtr input accs k) == ABI.nonDupMarker) = false := by
      rw [hm]; exact beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    have hStride : (accs[k]'hk).stride = 8 := by simp [SerializedAccSpec.stride, hdup]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hpk1, hOffSucc, hStride, u64_add_toNat_noWrap (by rw [hpk, h8]; rw [hStride, h8] at hleTot; omega), hpk, h8]
    omega
  | false =>
    simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hslot
    rcases hslot with ⟨hm, _, _, _, _, _, _, hdlen, _⟩
    have hbt : (s.readU8 (accPtr input accs k) == ABI.nonDupMarker) = true := by
      rw [hm]; rfl
    simp only [hbt, ↓reduceIte, hdlen]
    apply UInt64.toNat_inj.mp
    have hStride : (accs[k]'hk).stride = ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hdup]
    rw [hpk1, hOffSucc, ← hStride, u64_add_toNat_noWrap (by rw [hpk]; omega), hpk]
    omega

/-- Generic cursor walker: steps `nextCursor` `k` times from `Input.firstAccount input`. -/
def cursorAtAux (cursor : AccountView) : Nat → SolanaM AccountView
  | 0 => pure cursor
  | k + 1 => do
      let next ← AccountView.nextCursor cursor
      cursorAtAux next k

/-- Generic cursor walker returning account `k` starting from `input`. -/
def cursorAt (input : Ptr) (k : Nat) : SolanaM AccountView :=
  cursorAtAux (Input.firstAccount input) k

/-- **`cursorAt_valid` (C7)**:
    Under `ValidSerializedInput`, walking `k ≤ accs.length` accounts lands at exact `accPtr input accs k`. -/
theorem ValidSerializedInput.cursorAt_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) :
    ∀ k, k ≤ accs.length → cursorAt input k s = .ok (accPtr input accs k) s := by
  have hAux : ∀ rem idx, idx + rem ≤ accs.length →
      cursorAtAux (accPtr input accs idx) rem s = .ok (accPtr input accs (idx + rem)) s := by
    intro rem
    induction rem with
    | zero => intro idx _; rfl
    | succ r ih =>
      intro idx hle
      unfold cursorAtAux
      rw [bind_ok_iff]
      refine ⟨accPtr input accs (idx + 1), s, hv.nextCursor_at (by omega), ?_⟩
      have hrec := ih (idx + 1) (by omega)
      rwa [show idx + 1 + r = idx + (r + 1) by omega] at hrec
  intro k hk
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  have h := hAux k 0 (by omega)
  simpa [cursorAt, h0] using h

/-- **`skipAccounts_valid` (C7)**:
    Under `ValidSerializedInput`, `Input.skipAccounts` from account `k` over the remaining
    `accs.length - k` accounts lands at exact `afterAccsPtr input accs` with unchanged state! -/
theorem ValidSerializedInput.skipAccounts_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) :
    ∀ k, k ≤ accs.length →
      Input.skipAccounts (accPtr input accs k) (UInt64.ofNat (accs.length - k)) s =
        .ok (afterAccsPtr input accs) s := by
  suffices ∀ rem k, k + rem = accs.length →
      Input.skipAccounts (accPtr input accs k) (UInt64.ofNat rem) s =
        .ok (afterAccsPtr input accs) s by
    intro k hk
    exact this (accs.length - k) k (by omega)
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hkl : k = accs.length := by omega
    subst hkl
    unfold Input.skipAccounts
    have h0 : UInt64.ofNat 0 = 0 := rfl
    simp only [h0, ↓reduceDIte, Pure.pure, SolanaM.pure, afterAccsPtr]
  | succ r ih =>
    intro k hk
    have hlt64 : r + 1 < 2 ^ 64 := by have := hv.lenLt64; omega
    have hne : UInt64.ofNat (r + 1) ≠ 0 := fun h0 => by
      have ht := congrArg UInt64.toNat h0
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at ht
      simp at ht
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    rw [bind_ok_iff]
    refine ⟨accPtr input accs (k + 1), s, hv.nextCursor_at (by omega), ?_⟩
    have hsub : UInt64.ofNat (r + 1) - 1 = UInt64.ofNat r := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h1]
      · omega
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64, h1]; omega
    rw [hsub]
    exact ih (k + 1) (by omega)

/-- **THEOREM (`parseAccounts_slots_disjoint`, C7)**:
    For ANY two distinct accounts `i ≠ j` in a `ValidSerializedInput`, their entire serialized
    byte spans `[accPtr i, accPtr i + stride_i)` and `[accPtr j, accPtr j + stride_j)` are
    strictly `spansDisjoint`! -/
theorem ValidSerializedInput.slots_disjoint {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {i j : Nat} (hi : i < accs.length) (hj : j < accs.length) (hne : i ≠ j) :
    spansDisjoint (accPtr input accs i) (accs[i]'hi).stride
                  (accPtr input accs j) (accs[j]'hj).stride := by
  have hpi := hv.accPtr_toNat (Nat.le_of_lt hi)
  have hpj := hv.accPtr_toNat (Nat.le_of_lt hj)
  unfold spansDisjoint
  by_cases hij : i < j
  · left
    have hle : accOffsetNat accs (i + 1) ≤ accOffsetNat accs j :=
      accOffsetNat_mono (Nat.succ_le_of_lt hij) (Nat.le_of_lt hj)
    rw [accOffsetNat_succ hi] at hle
    omega
  · right
    have hji : j < i := by omega
    have hle : accOffsetNat accs (j + 1) ≤ accOffsetNat accs i :=
      accOffsetNat_mono (Nat.succ_le_of_lt hji) (Nat.le_of_lt hi)
    rw [accOffsetNat_succ hj] at hle
    omega

/-- **THEOREM (`parseAccounts_data_disjoint`, C7)**:
    For ANY two distinct non-duplicate accounts `i ≠ j` in a `ValidSerializedInput`, their
    full data + 10240-byte realloc spans `[dataPtr i, dataPtr i + dataLen_i + 10240)` and
    `[dataPtr j, dataPtr j + dataLen_j + 10240)` are strictly `spansDisjoint` with ZERO wrap! -/
theorem ValidSerializedInput.data_disjoint {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {i j : Nat} (hi : i < accs.length) (hj : j < accs.length) (hne : i ≠ j)
    (hni : (accs[i]'hi).isDup = false) (hnj : (accs[j]'hj).isDup = false) :
    let pi := accPtr input accs i
    let pj := accPtr input accs j
    let di := (accs[i]'hi).dataLen
    let dj := (accs[j]'hj).dataLen
    spansDisjoint (AccountView.dataPtr pi) (di + ABI.maxPermittedDataIncrease)
                  (AccountView.dataPtr pj) (dj + ABI.maxPermittedDataIncrease) ∧
    (AccountView.dataPtr pi).toNat + (di + ABI.maxPermittedDataIncrease).toNat < 2 ^ 64 ∧
    (AccountView.dataPtr pj).toNat + (dj + ABI.maxPermittedDataIncrease).toNat < 2 ^ 64 := by
  have hsi := hv.slotsValid i hi
  have hsj := hv.slotsValid j hj
  unfold ValidAccSlot at hsi hsj
  simp only [hni, hnj, Bool.false_eq_true, ↓reduceIte] at hsi hsj
  have hbi := accStride_bounds (accs[i]'hi).dataLen hsi.2.2.2.2.2.2.2.2
  have hbj := accStride_bounds (accs[j]'hj).dataLen hsj.2.2.2.2.2.2.2.2
  have hStrI : (accs[i]'hi).stride = ((accs[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hni]
  have hStrJ : (accs[j]'hj).stride = ((accs[j]'hj).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hnj]
  rw [← hStrI] at hbi
  rw [← hStrJ] at hbj
  have hDisjSlot := hv.slots_disjoint hi hj hne
  have hpi := hv.accPtr_toNat (Nat.le_of_lt hi)
  have hpj := hv.accPtr_toNat (Nat.le_of_lt hj)
  have hTotI := accOffsetNat_add_stride_le_total hi
  have hTotJ := accOffsetNat_add_stride_le_total hj
  have hno := hv.noWrap
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hdpi : (AccountView.dataPtr (accPtr input accs i)).toNat = (accPtr input accs i).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by rw [h88]; omega), h88]
  have hdpj : (AccountView.dataPtr (accPtr input accs j)).toNat = (accPtr input accs j).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by rw [h88]; omega), h88]
  have hdli : ((accs[i]'hi).dataLen + ABI.maxPermittedDataIncrease).toNat = (accs[i]'hi).dataLen.toNat + 10240 := by
    rw [u64_add_toNat_noWrap (by rw [h10k]; rw [hR] at hsi; omega), h10k]
  have hdlj : ((accs[j]'hj).dataLen + ABI.maxPermittedDataIncrease).toNat = (accs[j]'hj).dataLen.toNat + 10240 := by
    rw [u64_add_toNat_noWrap (by rw [h10k]; rw [hR] at hsj; omega), h10k]
  refine ⟨?_, by rw [hdpi, hdli]; omega, by rw [hdpj, hdlj]; omega⟩
  unfold spansDisjoint at hDisjSlot ⊢
  rw [hdpi, hdpj, hdli, hdlj]
  rcases hDisjSlot with h12 | h21
  · left; omega
  · right; omega

/-- **THEOREM (`parseAccounts_above_stack`, C7)**:
    Every byte inside account slot `k` lies at `≥ ACC_MEM_LO > STACK_MEM_HI`, strictly
    disjoint from the entire sBPF call stack `[0, STACK_MEM_HI)`! -/
theorem ValidSerializedInput.slot_above_stack {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {k : Nat} (hk : k < accs.length) {x : UInt64}
    (hx : inSpan (accPtr input accs k) (accs[k]'hk).stride x) :
    STACK_MEM_HI.toNat ≤ x.toNat := by
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hlo := hv.aboveAccLo
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold inSpan at hx
  omega

/-- **THEOREM (`parse1_valid`, C7)**:
    One-call spec for `Input.parse1` under `ValidSerializedInput`: returns exact `acc0`,
    `ixSlice`, and `progIdPtr` with zero state mutation! -/
theorem ValidSerializedInput.parse1_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h1 : 1 ≤ accs.length) :
    Input.parse1 input s =
      .ok (accPtr input accs 0,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  unfold Input.parse1 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  have hge1 : UInt64.ofNat accs.length ≥ 1 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]; exact h1
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  have hSub : UInt64.ofNat accs.length - 1 = UInt64.ofNat (accs.length - 1) := by
    apply UInt64.toNat_inj.mp
    have h1n : (1 : UInt64).toNat = 1 := rfl
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hv.lenLt64; omega), h1n]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, h1n]; omega
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simp [hge1], rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [hSub]; exact hv.skipAccounts_valid 1 h1,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- **THEOREM (`parse2_valid`, C7)**:
    One-call spec for `Input.parse2` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse2_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h2 : 2 ≤ accs.length) :
    Input.parse2 input s =
      .ok (accPtr input accs 0, accPtr input accs 1,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  unfold Input.parse2 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  have hge2 : UInt64.ofNat accs.length ≥ 2 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]; exact h2
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  have hSub : UInt64.ofNat accs.length - 2 = UInt64.ofNat (accs.length - 2) := by
    apply UInt64.toNat_inj.mp
    have h2n : (2 : UInt64).toNat = 2 := rfl
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hv.lenLt64; omega), h2n]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, h2n]; omega
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simp [hge2], rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [hSub]; exact hv.skipAccounts_valid 2 h2,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- **THEOREM (`parse3_valid`, C7)**:
    One-call spec for `Input.parse3` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse3_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h3 : 3 ≤ accs.length) :
    Input.parse3 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  unfold Input.parse3 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  have hge3 : UInt64.ofNat accs.length ≥ 3 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]; exact h3
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  have hSub : UInt64.ofNat accs.length - 3 = UInt64.ofNat (accs.length - 3) := by
    apply UInt64.toNat_inj.mp
    have h3n : (3 : UInt64).toNat = 3 := rfl
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hv.lenLt64; omega), h3n]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, h3n]; omega
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simp [hge3], rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [hSub]; exact hv.skipAccounts_valid 3 h3,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- **THEOREM (`parse4_valid`, C7)**:
    One-call spec for `Input.parse4` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse4_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h4 : 4 ≤ accs.length) :
    Input.parse4 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2, accPtr input accs 3,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  unfold Input.parse4 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  have hge4 : UInt64.ofNat accs.length ≥ 4 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]; exact h4
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  have hSub : UInt64.ofNat accs.length - 4 = UInt64.ofNat (accs.length - 4) := by
    apply UInt64.toNat_inj.mp
    have h4n : (4 : UInt64).toNat = 4 := rfl
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hv.lenLt64; omega), h4n]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, h4n]; omega
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simp [hge4], rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    accPtr input accs 4, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [hSub]; exact hv.skipAccounts_valid 4 h4,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

private theorem ValidSerializedInput.parse_helpers {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {k : Nat} (hk : k ≤ accs.length) :
    UInt64.ofNat accs.length ≥ UInt64.ofNat k ∧
    accPtr input accs 0 = Input.firstAccount input ∧
    UInt64.ofNat accs.length - UInt64.ofNat k = UInt64.ofNat (accs.length - k) := by
  have hlt := hv.lenLt64
  have hge : UInt64.ofNat accs.length ≥ UInt64.ofNat k := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    exact hk
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  have hSub : UInt64.ofNat accs.length - UInt64.ofNat k = UInt64.ofNat (accs.length - k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    exact hk
  exact ⟨hge, h0, hSub⟩

/-- **THEOREM (`parse5_valid`, C7)**:
    One-call spec for `Input.parse5` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse5_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h5 : 5 ≤ accs.length) :
    Input.parse5 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2, accPtr input accs 3,
           accPtr input accs 4,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have ⟨hge, h0, hSub⟩ := hv.parse_helpers h5
  unfold Input.parse5 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simpa using hge, rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    accPtr input accs 4, s, hv.nextCursor_at (by omega),
    accPtr input accs 5, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl, hSub]; exact hv.skipAccounts_valid 5 h5,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- **THEOREM (`parse6_valid`, C7)**:
    One-call spec for `Input.parse6` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse6_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h6 : 6 ≤ accs.length) :
    Input.parse6 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2, accPtr input accs 3,
           accPtr input accs 4, accPtr input accs 5,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have ⟨hge, h0, hSub⟩ := hv.parse_helpers h6
  unfold Input.parse6 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simpa using hge, rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    accPtr input accs 4, s, hv.nextCursor_at (by omega),
    accPtr input accs 5, s, hv.nextCursor_at (by omega),
    accPtr input accs 6, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, hSub]; exact hv.skipAccounts_valid 6 h6,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- **THEOREM (`parse7_valid`, C7)**:
    One-call spec for `Input.parse7` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse7_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h7 : 7 ≤ accs.length) :
    Input.parse7 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2, accPtr input accs 3,
           accPtr input accs 4, accPtr input accs 5, accPtr input accs 6,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have ⟨hge, h0, hSub⟩ := hv.parse_helpers h7
  unfold Input.parse7 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simpa using hge, rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    accPtr input accs 4, s, hv.nextCursor_at (by omega),
    accPtr input accs 5, s, hv.nextCursor_at (by omega),
    accPtr input accs 6, s, hv.nextCursor_at (by omega),
    accPtr input accs 7, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [show (7 : UInt64) = UInt64.ofNat 7 from rfl, hSub]; exact hv.skipAccounts_valid 7 h7,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- **THEOREM (`parse8_valid`, C7)**:
    One-call spec for `Input.parse8` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parse8_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h8 : 8 ≤ accs.length) :
    Input.parse8 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2, accPtr input accs 3,
           accPtr input accs 4, accPtr input accs 5, accPtr input accs 6, accPtr input accs 7,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have ⟨hge, h0, hSub⟩ := hv.parse_helpers h8
  unfold Input.parse8 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simpa using hge, rfl⟩,
    accPtr input accs 1, s, by rw [← h0]; exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    accPtr input accs 4, s, hv.nextCursor_at (by omega),
    accPtr input accs 5, s, hv.nextCursor_at (by omega),
    accPtr input accs 6, s, hv.nextCursor_at (by omega),
    accPtr input accs 7, s, hv.nextCursor_at (by omega),
    accPtr input accs 8, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hSub]; exact hv.skipAccounts_valid 8 h8,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- Helper: under `ValidSerializedInput`, every non-duplicate slot `k` satisfies `AccountView.requireNonDup`. -/
theorem ValidSerializedInput.requireNonDup_at {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {k : Nat} (hk : k < accs.length)
    (hNonDup : (accs[k]'hk).isDup = false) (err : UInt64 := Err.invalidAccountData) :
    AccountView.requireNonDup (accPtr input accs k) err s = .ok () s := by
  have hslot := hv.slotsValid k hk
  unfold ValidAccSlot at hslot
  simp only [hNonDup, Bool.false_eq_true, ↓reduceIte] at hslot
  exact (AccountView.requireNonDup_ok_iff _ err s s).mpr ⟨hslot.1, rfl⟩

/-! ### 3. Declarative Struct-Field Layout & `decide`-Powered Disjointness (C8) -/

/-- A struct field located at byte offset `off` with byte width `size`. -/
structure FieldSpan where
  off  : UInt64
  size : UInt64
  deriving DecidableEq, Repr

/-- Exclusive byte end of a `FieldSpan` in exact `Nat` arithmetic. -/
def FieldSpan.endNat (f : FieldSpan) : Nat := f.off.toNat + f.size.toNat

/-- Decidable disjointness test for two struct fields relative to any common base pointer. -/
def FieldSpan.disjoint (f1 f2 : FieldSpan) : Bool :=
  decide (f1.off.toNat + f1.size.toNat ≤ f2.off.toNat) ||
  decide (f2.off.toNat + f2.size.toNat ≤ f1.off.toNat)

/-- Soundness of `FieldSpan.disjoint`: for ANY base pointer with no wrap past either field offset,
    `f1.disjoint f2 = true` implies `spansDisjoint (base + f1.off) f1.size (base + f2.off) f2.size`! -/
theorem FieldSpan.disjoint_sound {f1 f2 : FieldSpan} {base : Ptr}
    (hd : f1.disjoint f2 = true)
    (h1o : base.toNat + f1.off.toNat < 2 ^ 64)
    (h2o : base.toNat + f2.off.toNat < 2 ^ 64) :
    spansDisjoint (base + f1.off) f1.size (base + f2.off) f2.size := by
  unfold FieldSpan.disjoint at hd
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hd
  unfold spansDisjoint
  rw [u64_add_toNat_noWrap h1o, u64_add_toNat_noWrap h2o]
  rcases hd with h12 | h21
  · left; omega
  · right; omega

/-- Decidable check that all fields in a struct layout are mutually pairwise disjoint. -/
def StructLayout.pairwiseDisjoint : List FieldSpan → Bool
  | [] => true
  | f :: rest => rest.all (FieldSpan.disjoint f) && StructLayout.pairwiseDisjoint rest

/-- Maximum end offset (`Nat`) across all fields in a struct layout. -/
def StructLayout.maxEnd : List FieldSpan → Nat
  | [] => 0
  | f :: rest => max f.endNat (StructLayout.maxEnd rest)

theorem StructLayout.endNat_le_maxEnd :
    ∀ {fields : List FieldSpan} {i : Nat} (hi : i < fields.length),
      (fields[i]'hi).endNat ≤ StructLayout.maxEnd fields := by
  intro fields
  induction fields with
  | nil => intro i hi; simp at hi
  | cons f rest ih =>
    intro i hi
    cases i with
    | zero => exact Nat.le_max_left _ _
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hrec := ih hj
      simp only [List.getElem_cons_succ, StructLayout.maxEnd]
      omega

theorem StructLayout.pairwiseDisjoint_getElem :
    ∀ {fields : List FieldSpan}, StructLayout.pairwiseDisjoint fields = true →
      ∀ {i j : Nat} (hi : i < fields.length) (hj : j < fields.length), i ≠ j →
        (fields[i]'hi).disjoint (fields[j]'hj) = true := by
  intro fields
  induction fields with
  | nil => intro _ i _ hi; simp at hi
  | cons f rest ih =>
    intro hpd i j hi hj hne
    unfold StructLayout.pairwiseDisjoint at hpd
    rw [Bool.and_eq_true] at hpd
    rcases hpd with ⟨hall, hrest⟩
    have hDisjSymm : ∀ a b : FieldSpan, a.disjoint b = true → b.disjoint a = true := by
      intro a b hab
      unfold FieldSpan.disjoint at hab ⊢
      rw [Bool.or_eq_true] at hab ⊢
      exact hab.symm
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact List.all_eq_true.mp hall (rest[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.length := by simpa using hi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hDisjSymm _ _ (List.all_eq_true.mp hall (rest[i']'hi') (List.getElem_mem hi'))
      | succ j' =>
        have hi' : i' < rest.length := by simpa using hi
        have hj' : j' < rest.length := by simpa using hj
        simp only [List.getElem_cons_succ]
        exact ih hrest hi' hj' (fun h => hne (congrArg Nat.succ h))

/-- **THEOREM (`StructLayout.pairwiseDisjoint_sound`, C8)**:
    One `by decide` on `StructLayout.pairwiseDisjoint fields = true` immediately gives
    `spansDisjoint` for EVERY pair `i ≠ j` of fields at any non-wrapping base pointer! -/
theorem StructLayout.pairwiseDisjoint_sound {fields : List FieldSpan}
    (hpd : StructLayout.pairwiseDisjoint fields = true)
    {base : Ptr} (hNoWrap : base.toNat + StructLayout.maxEnd fields < 2 ^ 64)
    {i j : Nat} (hi : i < fields.length) (hj : j < fields.length) (hne : i ≠ j) :
    spansDisjoint (base + (fields[i]'hi).off) (fields[i]'hi).size
                  (base + (fields[j]'hj).off) (fields[j]'hj).size := by
  have hiEnd := StructLayout.endNat_le_maxEnd hi
  have hjEnd := StructLayout.endNat_le_maxEnd hj
  unfold FieldSpan.endNat at hiEnd hjEnd
  exact FieldSpan.disjoint_sound (StructLayout.pairwiseDisjoint_getElem hpd hi hj hne)
    (by omega) (by omega)

/-! #### One-Liner `decide`-Powered Read-Over-Write Field Preservation Lemmas (C8) -/

theorem readU64_writeU64_field_disj (s : SvmState) (base offR offW v : UInt64)
    (hd : FieldSpan.disjoint ⟨offR, 8⟩ ⟨offW, 8⟩ = true)
    (hR : base.toNat + offR.toNat + 8 ≤ 2 ^ 64)
    (hW : base.toNat + offW.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 (base + offW) v).readU64 (base + offR) = s.readU64 (base + offR) := by
  have hRo : (base + offR).toNat = base.toNat + offR.toNat := u64_add_toNat_noWrap (by omega)
  have hWo : (base + offW).toNat = base.toNat + offW.toNat := u64_add_toNat_noWrap (by omega)
  have hsd : spansDisjoint (base + offR) 8 (base + offW) 8 :=
    FieldSpan.disjoint_sound (f1 := ⟨offR, 8⟩) (f2 := ⟨offW, 8⟩) (base := base) hd (by dsimp only; omega) (by dsimp only; omega)
  exact readU64_writeU64_disjoint_span s (base + offW) (base + offR) v
    (by rw [hWo]; omega) (by rw [hRo]; omega) (spansDisjoint_symm hsd)

theorem readU64_writeU8_field_disj (s : SvmState) (base offR offW : UInt64) (v : UInt8)
    (hd : FieldSpan.disjoint ⟨offR, 8⟩ ⟨offW, 1⟩ = true)
    (hR : base.toNat + offR.toNat + 8 ≤ 2 ^ 64)
    (hW : base.toNat + offW.toNat + 1 ≤ 2 ^ 64) :
    (s.writeU8 (base + offW) v).readU64 (base + offR) = s.readU64 (base + offR) := by
  have hRo : (base + offR).toNat = base.toNat + offR.toNat := u64_add_toNat_noWrap (by omega)
  have hsd : spansDisjoint (base + offR) 8 (base + offW) 1 :=
    FieldSpan.disjoint_sound (f1 := ⟨offR, 8⟩) (f2 := ⟨offW, 1⟩) (base := base) hd (by dsimp only; omega) (by dsimp only; omega)
  apply readU64_eq_of_memEqRange (by rw [hRo]; omega)
  intro x hx
  exact mem_writeU8_outside s (base + offW) x v (not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx)

theorem readU64_writePubkey_field_disj (s : SvmState) (base offR offW : UInt64) (pk : Pubkey)
    (hd : FieldSpan.disjoint ⟨offR, 8⟩ ⟨offW, 32⟩ = true)
    (hR : base.toNat + offR.toNat + 8 ≤ 2 ^ 64)
    (hW : base.toNat + offW.toNat + 32 ≤ 2 ^ 64) :
    (writePubkey s (base + offW) pk).readU64 (base + offR) = s.readU64 (base + offR) := by
  have hRo : (base + offR).toNat = base.toNat + offR.toNat := u64_add_toNat_noWrap (by omega)
  have hWo : (base + offW).toNat = base.toNat + offW.toNat := u64_add_toNat_noWrap (by omega)
  have hsd : spansDisjoint (base + offR) 8 (base + offW) 32 :=
    FieldSpan.disjoint_sound (f1 := ⟨offR, 8⟩) (f2 := ⟨offW, 32⟩) (base := base) hd (by dsimp only; omega) (by dsimp only; omega)
  apply readU64_eq_of_memEqRange (by rw [hRo]; omega)
  intro x hx
  exact mem_writePubkey_outside_span s (base + offW) x pk (by rw [hWo]; omega)
    (not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx)

theorem readPubkey_writeU64_field_disj (s : SvmState) (base offR offW v : UInt64)
    (hd : FieldSpan.disjoint ⟨offR, 32⟩ ⟨offW, 8⟩ = true)
    (hR : base.toNat + offR.toNat + 32 ≤ 2 ^ 64)
    (hW : base.toNat + offW.toNat + 8 ≤ 2 ^ 64) :
    readPubkey (s.writeU64 (base + offW) v) (base + offR) = readPubkey s (base + offR) := by
  have hRo : (base + offR).toNat = base.toNat + offR.toNat := u64_add_toNat_noWrap (by omega)
  have hWo : (base + offW).toNat = base.toNat + offW.toNat := u64_add_toNat_noWrap (by omega)
  have hsd : spansDisjoint (base + offR) 32 (base + offW) 8 :=
    FieldSpan.disjoint_sound (f1 := ⟨offR, 32⟩) (f2 := ⟨offW, 8⟩) (base := base) hd (by dsimp only; omega) (by dsimp only; omega)
  apply readPubkey_eq_of_memEqRange (by rw [hRo]; omega)
  intro x hx
  exact mem_writeU64_outside_span s (base + offW) x v (by rw [hWo]; omega)
    (not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx)

theorem readPubkey_writePubkey_field_disj (s : SvmState) (base offR offW : UInt64) (pk : Pubkey)
    (hd : FieldSpan.disjoint ⟨offR, 32⟩ ⟨offW, 32⟩ = true)
    (hR : base.toNat + offR.toNat + 32 ≤ 2 ^ 64)
    (hW : base.toNat + offW.toNat + 32 ≤ 2 ^ 64) :
    readPubkey (writePubkey s (base + offW) pk) (base + offR) = readPubkey s (base + offR) := by
  have hRo : (base + offR).toNat = base.toNat + offR.toNat := u64_add_toNat_noWrap (by omega)
  have hWo : (base + offW).toNat = base.toNat + offW.toNat := u64_add_toNat_noWrap (by omega)
  have hsd : spansDisjoint (base + offR) 32 (base + offW) 32 :=
    FieldSpan.disjoint_sound (f1 := ⟨offR, 32⟩) (f2 := ⟨offW, 32⟩) (base := base) hd (by dsimp only; omega) (by dsimp only; omega)
  apply readPubkey_eq_of_memEqRange (by rw [hRo]; omega)
  intro x hx
  exact mem_writePubkey_outside_span s (base + offW) x pk (by rw [hWo]; omega)
    (not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx)

theorem readU8_writeU64_field_disj (s : SvmState) (base offR offW v : UInt64)
    (hd : FieldSpan.disjoint ⟨offR, 1⟩ ⟨offW, 8⟩ = true)
    (hR : base.toNat + offR.toNat + 1 ≤ 2 ^ 64)
    (hW : base.toNat + offW.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 (base + offW) v).readU8 (base + offR) = s.readU8 (base + offR) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hWo : (base + offW).toNat = base.toNat + offW.toNat := u64_add_toNat_noWrap (by omega)
  have hsd : spansDisjoint (base + offR) 1 (base + offW) 8 :=
    FieldSpan.disjoint_sound (f1 := ⟨offR, 1⟩) (f2 := ⟨offW, 8⟩) (base := base) hd (by dsimp only; omega) (by dsimp only; omega)
  exact mem_writeU64_outside_span s (base + offW) (base + offR) v (by rw [hWo]; omega)
    (not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd)
      (by unfold inSpan; rw [h1]; omega))

/-- Concrete non-vacuous C8 test: 6-field SPL Token v1 account layout verified pairwise disjoint in 1 line! -/
def splTokenV1Layout : List FieldSpan :=
  [ ⟨SPL_TOKEN_MINT_OFF, 32⟩,
    ⟨SPL_TOKEN_OWNER_OFF, 32⟩,
    ⟨SPL_TOKEN_AMOUNT_OFF, 8⟩,
    ⟨SPL_TOKEN_DELEGATE_OPT_OFF, 4⟩,
    ⟨SPL_TOKEN_DELEGATE_OFF, 32⟩,
    ⟨SPL_TOKEN_STATE_OFF, 1⟩ ]

theorem splTokenV1Layout_disjoint : StructLayout.pairwiseDisjoint splTokenV1Layout = true := by
  decide

end LeanSVM.Verify
