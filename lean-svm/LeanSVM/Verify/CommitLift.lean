/-
  LeanSVM.Verify.CommitLift
  Generic Per-Instruction `WritesWithin` → `commitTx` Lifting Toolkit (W6):

  Eliminates per-program `serializeTx` / `commitTx` slot geometry, readback, and frame
  boilerplate so every `lean-svm` program gets single-line `SvmState → Chain` lifting:
    1. `AgaveTxBounds` & Uniform Slot Geometry (`serializeTx_slot_info`,
       `serializeTx_nonDup_disj_slots`, `serializeTx_progId_eq`,
       `serializeTx_slot_readU8/U16/U32/U64/Pubkey`, `commitTx_skips_dup_slots`,
       `commitTx_writable_slot`, `commitTx_writable_slot_read`,
       `commitTx_data_unchanged_of_mem_agree`, `commitTx_acct_unchanged_of_mem_agree`).
    2. HEADLINE #1 — `commitTx_preserves_acct_outside_written_slots`,
       `commitTx_preserves_acct_outside_dirty_slots`, & `commitTx_writesWithin_untouched_acct`.
    3. HEADLINE #2 — `commitTx_preserves_frozen_bytes_of_mem_agree` &
       `commitTx_preserves_frozen_bytes_of_writesWithin`.
    4. HEADLINE #3 — `commitTx_preserves_universal_acct_pred` &
       `commitTx_preserves_universal_acct_pred_of_writesWithin`.
    5. HEADLINE #4 — `commitTx_spl_nonNative_credit_preserves` &
       `commitTx_spl_nonNative_credit_of_writesWithin`.
    6. Generic Trace Lift Combinators (`extendedChainTrace_lift_of_writesWithin`,
       `extendedChainTrace_untouched_acct_of_writesWithin`,
       `extendedChainTrace_universal_acct_pred_of_writesWithin`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.ChainExt

namespace LeanSVM.Verify

/-! ### 1. `AgaveTxBounds`, `ByteArray` Readback, & `txAccSpecs` Slot Geometry -/

/-- Exact Agave sBPF v1 transaction input-buffer serialization bounds (the 3 hypotheses of
    `serializeTx_valid_input`: ≤ 255 accounts, no per-account stride wrap, no total buffer wrap). -/
def AgaveTxBounds (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop :=
  metas.length ≤ 255 ∧
  (∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64) ∧
  ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64

/-- Default empty System-owned `ChainAcct` for key `k` with `lam` lamports. -/
def emptyChainAcct (k : Pubkey) (lam : UInt64 := 0) : ChainAcct :=
  { key := k, owner := Pubkey.zero, lamports := lam, data := ByteArray.empty, executable := false }

theorem chainAcct_ext {a b : ChainAcct}
    (hk : a.key = b.key) (ho : a.owner = b.owner) (hl : a.lamports = b.lamports)
    (hd : a.data = b.data) (he : a.executable = b.executable) : a = b := by
  cases a; cases b; dsimp only at hk ho hl hd he; subst hk ho hl hd he; rfl

theorem readByteArray_size (s : SvmState) (base : Ptr) (n : Nat) :
    (readByteArray s base n).size = n := by
  unfold readByteArray ByteArray.size; exact Array.size_ofFn

private theorem ptr_add_ofNat_add (base : Ptr) (off k : Nat)
    (hNW : base.toNat + off + k < 2 ^ 64) :
    base + UInt64.ofNat off + UInt64.ofNat k = base + UInt64.ofNat (off + k) := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
      u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem dataPtr_toNat_of_lt {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  unfold AccountView.dataPtr
  exact u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)

theorem keyPtr_toNat_of_lt {a : AccountView} (h : a.toNat + 8 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + 8 := by
  unfold AccountView.keyPtr
  exact u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)

theorem ownerPtr_toNat_of_lt {a : AccountView} (h : a.toNat + 40 < 2 ^ 64) :
    (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
  unfold AccountView.ownerPtr
  exact u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)

theorem byteArrayReadU16_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hfit : off + 2 ≤ len) (hNW : base.toNat + len < 2 ^ 64) :
    byteArrayReadU16 (readByteArray s base len) off = s.readU16 (base + UInt64.ofNat off) := by
  unfold byteArrayReadU16 SvmState.readU16
  have e1 : base + UInt64.ofNat off + 1 = base + UInt64.ofNat (off + 1) := ptr_add_ofNat_add base off 1 (by omega)
  rw [byteArrayRead_readByteArray s base len off (by omega),
      byteArrayRead_readByteArray s base len (off + 1) (by omega), e1]

theorem byteArrayReadU32_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hfit : off + 4 ≤ len) (hNW : base.toNat + len < 2 ^ 64) :
    byteArrayReadU32 (readByteArray s base len) off = s.readU32 (base + UInt64.ofNat off) := by
  unfold byteArrayReadU32 SvmState.readU32
  have e1 : base + UInt64.ofNat off + 1 = base + UInt64.ofNat (off + 1) := ptr_add_ofNat_add base off 1 (by omega)
  have e2 : base + UInt64.ofNat off + 2 = base + UInt64.ofNat (off + 2) := ptr_add_ofNat_add base off 2 (by omega)
  have e3 : base + UInt64.ofNat off + 3 = base + UInt64.ofNat (off + 3) := ptr_add_ofNat_add base off 3 (by omega)
  rw [byteArrayRead_readByteArray s base len off (by omega),
      byteArrayRead_readByteArray s base len (off + 1) (by omega),
      byteArrayRead_readByteArray s base len (off + 2) (by omega),
      byteArrayRead_readByteArray s base len (off + 3) (by omega), e1, e2, e3]

theorem byteArrayReadPubkey_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hfit : off + 32 ≤ len) (hNW : base.toNat + len < 2 ^ 64) :
    byteArrayReadPubkey (readByteArray s base len) off = readPubkey s (base + UInt64.ofNat off) := by
  unfold byteArrayReadPubkey readPubkey
  have e8  : base + UInt64.ofNat off + 8  = base + UInt64.ofNat (off + 8)  := ptr_add_ofNat_add base off 8  (by omega)
  have e16 : base + UInt64.ofNat off + 16 = base + UInt64.ofNat (off + 16) := ptr_add_ofNat_add base off 16 (by omega)
  have e24 : base + UInt64.ofNat off + 24 = base + UInt64.ofNat (off + 24) := ptr_add_ofNat_add base off 24 (by omega)
  rw [byteArrayReadU64_readByteArray s base len off (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 8) (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 16) (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 24) (by omega) (by omega), e8, e16, e24]

theorem byteArray_ext_of_read_eq {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i : Nat, i < a.size → byteArrayRead a i = byteArrayRead b i) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1; apply Array.ext hsz
  intro i hi1 hi2
  have hEq := h i hi1; unfold byteArrayRead at hEq
  change (if h1 : i < da.size then da[i]'h1 else 0) = (if h2 : i < db.size then db[i]'h2 else 0) at hEq
  simpa [hi1, hi2] using hEq

theorem byteArrayReadU16_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i : Nat, i < 2 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU16 a off = byteArrayReadU16 b off := by
  unfold byteArrayReadU16
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide)]

theorem byteArrayReadU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i : Nat, i < 4 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem byteArrayReadU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i : Nat, i < 8 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have hLo : byteArrayReadU32 a off = byteArrayReadU32 b off :=
    byteArrayReadU32_eq_of_bytes (fun i hi => h i (by omega))
  have hHi : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) :=
    byteArrayReadU32_eq_of_bytes (fun i hi => by rw [Nat.add_assoc]; exact h (4 + i) (by omega))
  rw [hLo, hHi]

theorem byteArrayReadPubkey_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i : Nat, i < 32 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have h0 : byteArrayReadU64 a off = byteArrayReadU64 b off :=
    byteArrayReadU64_eq_of_bytes (fun i hi => h i (by omega))
  have h1 : byteArrayReadU64 a (off + 8) = byteArrayReadU64 b (off + 8) :=
    byteArrayReadU64_eq_of_bytes (fun i hi => by rw [Nat.add_assoc]; exact h (8 + i) (by omega))
  have h2 : byteArrayReadU64 a (off + 16) = byteArrayReadU64 b (off + 16) :=
    byteArrayReadU64_eq_of_bytes (fun i hi => by rw [Nat.add_assoc]; exact h (16 + i) (by omega))
  have h3 : byteArrayReadU64 a (off + 24) = byteArrayReadU64 b (off + 24) :=
    byteArrayReadU64_eq_of_bytes (fun i hi => by rw [Nat.add_assoc]; exact h (24 + i) (by omega))
  rw [h0, h1, h2, h3]

/-! #### 1.1 `txAccSpecs` Uniqueness & `commitTx` Writable/Duplicate Characterization -/

private theorem findKeyIdx_none_iff {k : Pubkey} {xs : List Pubkey} :
    findKeyIdx k xs = none ↔ k ∉ xs := by
  induction xs with
  | nil => simp [findKeyIdx]
  | cons x rest ih =>
    unfold findKeyIdx
    by_cases hx : x = k
    · subst hx; simp
    · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff, ih,
        List.mem_cons, not_or]
      exact ⟨fun h => ⟨Ne.symm hx, h⟩, fun h => h.2⟩

private theorem txAccSpecsAux_nonDup_all (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) (j : Nat) (hj : j < ms.length),
      let specs := txAccSpecsAux c allMetas signers seenRev ms
      let spec := specs[j]'(by rw [txAccSpecsAux_length c allMetas signers ms seenRev]; exact hj)
      spec.isDup = false →
        (ms[j]'hj).key ∉ seenRev ∧
        (∀ i : Nat, (hi : i < j) → (ms[i]'(Nat.lt_trans hi hj)).key ≠ (ms[j]'hj).key) ∧
        spec.key = (ms[j]'hj).key ∧
        spec.owner = (c.acctOrEmpty (ms[j]'hj).key).owner ∧
        spec.lamports = (c.acctOrEmpty (ms[j]'hj).key).lamports ∧
        spec.isSigner = (if signers.contains (ms[j]'hj).key then 1 else 0) ∧
        spec.isWritable = (if metaIsWritable allMetas (ms[j]'hj).key then 1 else 0) ∧
        spec.isExecutable = (if (c.acctOrEmpty (ms[j]'hj).key).executable then 1 else 0) ∧
        spec.dataLen = UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro j hj; simp at hj
  | cons m rest ih =>
    intro j hj
    cases j with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      cases hf : findKeyIdx m.key seenRev.reverse with
      | some _ => intro h; cases h
      | none =>
        intro _
        have hNotRev := findKeyIdx_none_iff.mp hf
        exact ⟨fun hm => hNotRev (List.mem_reverse.mpr hm),
          fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      dsimp only [txAccSpecsAux, List.getElem_cons_succ]
      intro hnd
      have hRec := ih (m.key :: seenRev) j' hj' hnd
      refine ⟨fun hm => hRec.1 (List.mem_cons_of_mem m.key hm), ?_, hRec.2.2⟩
      intro i hi
      cases i with
      | zero => intro heq; exact hRec.1 (List.mem_cons.mpr (Or.inl heq.symm))
      | succ i' => exact hRec.2.1 i' (Nat.lt_of_succ_lt_succ hi)

/-- Exact serialized fields of any non-duplicate slot `j < metas.length` in `txAccSpecs`. -/
theorem txAccSpecs_nonDup_fields (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let spec := (txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)
    let acct := c.acctOrEmpty (metas[j]'hj).key
    spec.key = (metas[j]'hj).key ∧ spec.owner = acct.owner ∧ spec.lamports = acct.lamports ∧
    spec.isSigner = (if signers.contains (metas[j]'hj).key then 1 else 0) ∧
    spec.isWritable = (if metaIsWritable metas (metas[j]'hj).key then 1 else 0) ∧
    spec.isExecutable = (if acct.executable then 1 else 0) ∧
    spec.dataLen = UInt64.ofNat acct.data.size :=
  (txAccSpecsAux_nonDup_all c metas signers [] metas j hj hnd).2.2

/-- Distinct non-duplicate indices in `txAccSpecs` always have strictly distinct keys. -/
theorem txAccSpecs_nonDup_key_ne (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (metas[i]'hi).key ≠ (metas[j]'hj).key := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (txAccSpecsAux_nonDup_all c metas signers [] metas j hj hndj).2.1 i hlt
  · exact Ne.symm ((txAccSpecsAux_nonDup_all c metas signers [] metas i hi hndi).2.1 j hgt)

/-- Two non-duplicate slots with the same key must have the exact same slot index. -/
theorem txAccSpecs_nonDup_unique (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hEq : (metas[i]'hi).key = (metas[j]'hj).key) : i = j :=
  if hij : i = j then hij else absurd hEq (txAccSpecs_nonDup_key_ne c metas signers hi hj hij hndi hndj)

private theorem txAccSpecsAux_exists_first (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey)
    (k : Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta), k ∉ seenRev → (∃ m ∈ ms, m.key = k) →
      ∃ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k ∧
        ((txAccSpecsAux c allMetas signers seenRev ms)[j]'(by rw [txAccSpecsAux_length]; exact hj)).isDup = false := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro _ ⟨_, hm, _⟩; cases hm
  | cons m rest ih =>
    intro hNotSeen hEx
    by_cases hmk : m.key = k
    · refine ⟨0, Nat.zero_lt_succ _, hmk, ?_⟩
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      rw [findKeyIdx_none_iff.mpr (fun hm => hNotSeen (hmk ▸ List.mem_reverse.mp hm))]; rfl
    · have hExRest : ∃ m' ∈ rest, m'.key = k := by
        obtain ⟨m', hm', hk⟩ := hEx
        rcases List.mem_cons.mp hm' with rfl | hmem
        · exact absurd hk hmk
        · exact ⟨m', hmem, hk⟩
      have hNotSeen' : k ∉ m.key :: seenRev := fun hm => by
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact hmk hEq.symm
        · exact hNotSeen hIn
      obtain ⟨j', hj', hkj', hnd'⟩ := ih (m.key :: seenRev) hNotSeen' hExRest
      exact ⟨j' + 1, Nat.succ_lt_succ hj', hkj', hnd'⟩

/-- Every key appearing in `metas` has a unique first non-duplicate slot `j < metas.length`. -/
theorem txAccSpecs_exists_nonDup_of_mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {k : Pubkey} (hEx : ∃ m ∈ metas, m.key = k) :
    ∃ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false :=
  txAccSpecsAux_exists_first c metas signers k [] metas (by simp) hEx

/-- `commitAcctsGo` skips every duplicate slot: if all occurrences of `k` in `(ms, ss)` have
    `isDup = true`, then `commitAcctsGo` leaves `acc k` untouched. -/
theorem commitTx_skips_dup_slots (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct) (hlen : ms.length = ss.length),
      (∀ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k → (ss[j]'(by omega)).isDup = true) →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = acc k := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro ss acc _ _; rfl
  | cons m ms' ih =>
    intro ss acc hlen hall
    cases ss with
    | nil => simp at hlen
    | cons sp ss' =>
      unfold commitAcctsGo
      rw [ih (idx + 1) ss' _ (by simpa using hlen) (fun j hj hk => hall (j + 1) (Nat.succ_lt_succ hj) hk)]
      by_cases hkm : k = m.key
      · subst hkm
        have hdup : sp.isDup = true := hall 0 (Nat.zero_lt_succ _) rfl
        simp [hdup]
      · split
        · dsimp only; simp [beq_false_of_ne hkm]
        · rfl

private theorem commitAcctsGo_writable_at (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) (hw : metaIsWritable allMetas k = true) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct) (j : Nat) (hj : j < ms.length) (hlen : ms.length = ss.length),
      (ms[j]'hj).key = k → (ss[j]'(by omega)).isDup = false →
      (∀ (i : Nat) (hi : i < ms.length), i ≠ j → (ms[i]'hi).key = k → (ss[i]'(by omega)).isDup = true) →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k =
        some (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO allSpecs (idx + j))
          ((ss[j]'(by omega)).isExecutable != 0)) := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro _ _ j hj; simp at hj
  | cons m ms' ih =>
    intro ss acc j hj hlen hkj hndj hall
    cases ss with
    | nil => simp at hlen
    | cons sp ss' =>
      have hlen' : ms'.length = ss'.length := by simpa using hlen
      let acc' : Pubkey → Option ChainAcct :=
        if metaIsWritable allMetas m.key && !sp.isDup then
          fun k' => if k' == m.key then
            some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx) (sp.isExecutable != 0))
          else acc k'
        else acc
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hkj hndj ⊢; subst hkj; unfold commitAcctsGo
        rw [commitTx_skips_dup_slots allMetas allSpecs sPost m.key (idx + 1) ms' ss' acc' hlen'
          (fun i hi hki => hall (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i) hki)]
        simp [acc', hw, hndj]
      | succ j' =>
        unfold commitAcctsGo
        have hRec := ih (idx + 1) ss' acc' j' (Nat.lt_of_succ_lt_succ hj) hlen' hkj hndj
          (fun i hi hne hki => hall (i + 1) (Nat.succ_lt_succ hi) (fun h => hne (Nat.succ.inj h)) hki)
        rwa [show idx + 1 + j' = idx + (j' + 1) by omega] at hRec

/-- **WRITABLE COMMIT CHARACTERIZATION (`commitTx_writable_slot`)**:
    For ANY writable account `k` (`metaIsWritable metas k = true`), there is a unique first
    non-duplicate slot `j < metas.length` with `(metas[j]).key = k`, and `commitTx` writes
    `readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty k).executable`. -/
theorem commitTx_writable_slot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} (hw : metaIsWritable metas k = true) :
    ∃ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      (commitTx c metas signers sPost).accts k =
        some (readChainAcctFromSlot sPost k
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable) := by
  have hEx : ∃ m ∈ metas, m.key = k := by
    rcases List.any_eq_true.mp hw with ⟨m, hm, hc⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨m, hm, hc.1⟩
  obtain ⟨j, hj, hkj, hndj⟩ := txAccSpecs_exists_nonDup_of_mem c metas signers hEx
  have hLenEq : metas.length = (txAccSpecs c metas signers).length := (txAccSpecs_length c metas signers).symm
  have hOtherDup : ∀ (i : Nat) (hi : i < metas.length), i ≠ j → (metas[i]'hi).key = k →
      ((txAccSpecs c metas signers)[i]'(by omega)).isDup = true := fun i hi hne hki => by
    cases hdi : ((txAccSpecs c metas signers)[i]'(by omega)).isDup with
    | true => rfl
    | false => exact absurd (hki.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hi hj hne hdi hndj)
  have hExec : (((txAccSpecs c metas signers)[j]'(by omega)).isExecutable != 0) = (c.acctOrEmpty k).executable := by
    have hF := (txAccSpecs_nonDup_fields c metas signers hj hndj).2.2.2.2.2.1
    rw [hkj] at hF; rw [hF]; cases (c.acctOrEmpty k).executable <;> rfl
  refine ⟨j, hj, hkj, hndj, ?_⟩
  unfold commitTx; dsimp only
  simpa [Nat.zero_add, hExec] using commitAcctsGo_writable_at metas (txAccSpecs c metas signers) sPost k hw 0
    metas (txAccSpecs c metas signers) c.accts j hj hLenEq hkj hndj hOtherDup

/-- Direct writable commit lookup when the caller already has the specific non-dup slot `j`. -/
theorem commitTx_writable_at_slot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} (hw : metaIsWritable metas k = true)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (commitTx c metas signers sPost).accts k =
      some (readChainAcctFromSlot sPost k
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable) := by
  obtain ⟨j', hj', hkj', hnd', hCommit⟩ := commitTx_writable_slot c metas signers sPost hw
  have hjj : j' = j := txAccSpecs_nonDup_unique c metas signers hj' hj hnd' hnd (hkj'.trans hkj.symm)
  subst hjj; exact hCommit

/-! #### 1.2 `serializeTx` / `serializeTxWithCpi` Uniform Slot Geometry & Readback -/

theorem serializeTxWithCpi_mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix progId hCpi).mem =
      (serializeTx c metas signers ix progId).mem := rfl

theorem splBalance_with_cpi (s : SvmState) (hCpi : VerifyCpiHandler) (p : AccountView) :
    splBalance { s with cpiHandler := hCpi } p = splBalance s p := rfl

theorem ValidSerializedInput.with_cpiHandler {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (hCpi : VerifyCpiHandler) :
    ValidSerializedInput { s with cpiHandler := hCpi } input accs ixLen :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩

theorem splBalance_serializeTxWithCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : AccountView) :
    splBalance (serializeTxWithCpi c metas signers ix progId hCpi) p =
      splBalance (serializeTx c metas signers ix progId) p :=
  splBalance_with_cpi (serializeTx c metas signers ix progId) hCpi p

theorem serializeTx_valid_input_of_bounds (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix) :
    ValidSerializedInput (serializeTx c metas signers ix progId)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2

theorem serializeTxWithCpi_valid_input_of_bounds (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (hB : AgaveTxBounds c metas signers ix) :
    ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  (serializeTx_valid_input_of_bounds c metas signers ix progId hB).with_cpiHandler hCpi

private theorem accOffsetNat_add_stride_le_of_lt :
    ∀ {specs : List SerializedAccSpec} {i j : Nat} (hlt : i < j) (hj : j < specs.length),
      accOffsetNat specs i + (specs[i]'(Nat.lt_trans hlt hj)).stride.toNat ≤ accOffsetNat specs j
  | [], _, _, _, hj => by simp at hj
  | _ :: _, 0, _ + 1, _, _ => by
    simp only [accOffsetNat, List.getElem_cons_zero, Nat.zero_add]; exact Nat.le_add_right _ _
  | _ :: rest, i + 1, j + 1, hlt, hj => by
    simp only [accOffsetNat, List.getElem_cons_succ]
    have ih := accOffsetNat_add_stride_le_of_lt (specs := rest) (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hj)
    omega

/-- Shared stride lower bound for any non-duplicate slot `j`: `88 + size + 10240 + 8 ≤ stride`. -/
private theorem nonDup_stride_ge
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).stride.toNat := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hS
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride =
      (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hS.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  omega

/-- **Uniform Non-Duplicate Slot Geometry & Initial Readback (`serializeTx_slot_info`)**:
    Gives bounds (including `+10240` realloc padding), header fields (`nonDupMarker`, `key`,
    `owner`, `lamports`, `dataLen`, `isSigner`, `isWritable`), and exact data bytes in one call. -/
theorem serializeTx_slot_info
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let sPre := serializeTx c metas signers ix progId
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    let acct := c.acctOrEmpty (metas[j]'hj).key
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + acct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    sPre.mem p = ABI.nonDupMarker ∧
    readPubkey sPre (AccountView.keyPtr p) = (metas[j]'hj).key ∧
    readPubkey sPre (AccountView.ownerPtr p) = acct.owner ∧
    sPre.readU64 (p + ABI.accLamportsOffset) = acct.lamports ∧
    sPre.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat acct.data.size ∧
    (sPre.mem (p + ABI.accIsSignerOffset) ≠ 0 ↔ (metas[j]'hj).key ∈ signers) ∧
    (sPre.mem (p + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas (metas[j]'hj).key = true) ∧
    (∀ i : Nat, i < acct.data.size →
      sPre.mem (AccountView.dataPtr p + UInt64.ofNat i) = byteArrayRead acct.data i) := by
  intro sPre specs p acct
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hj' : j < specs.length := by rw [txAccSpecs_length]; exact hj
  have hp : p.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hslot := hv.slotsValid j hj'; unfold ValidAccSlot at hslot; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hFlds := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hGe : 88 + acct.data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤ (specs[j]'hj').stride.toNat :=
    nonDup_stride_ge c metas signers ix progId hB hj hnd
  have hno : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 := hB.2.2
  have hWrtIff : sPre.mem (p + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas (metas[j]'hj).key = true := by
    have hwRead : sPre.mem (p + ABI.accIsWritableOffset) =
        if metaIsWritable metas (metas[j]'hj).key then 1 else 0 := hslot.2.2.1.trans hFlds.2.2.2.2.1
    rw [hwRead]; cases metaIsWritable metas (metas[j]'hj).key <;> simp
  refine ⟨by omega, by omega, hslot.1, hslot.2.2.2.2.1.trans hFlds.1,
    hslot.2.2.2.2.2.1.trans hFlds.2.1, hslot.2.2.2.2.2.2.1.trans hFlds.2.2.1,
    hslot.2.2.2.2.2.2.2.1.trans hFlds.2.2.2.2.2.2,
    serializeTx_isSigner_iff c metas signers ix progId hB.1 hB.2.1 hB.2.2 hj hnd, hWrtIff,
    fun i hi => serializeTx_data_byte c metas signers ix progId hB.2.1 hB.2.2 hj hnd hi⟩

/-- Non-zero serialized `isWritable` byte implies `metaIsWritable metas k = true`. -/
theorem metaIsWritable_of_slot_writable
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hW : (serializeTx c metas signers ix progId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0) :
    metaIsWritable metas (metas[j]'hj).key = true :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.2.2.2.1.mp hW

/-- **Full-Slot Disjointness Including `+10240` Realloc Padding (`serializeTx_nonDup_disj_slots`)**:
    Any two distinct non-duplicate slots `i ≠ j` are strictly separated even including their
    full `88 + data.size + 10240` realloc buffers. -/
theorem serializeTx_nonDup_disj_slots
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let pi := accPtr ACC_MEM_LO specs i
    let pj := accPtr ACC_MEM_LO specs j
    pi.toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ pj.toNat ∨
    pj.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ pi.toNat := by
  intro specs pi pj
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hi' : i < specs.length := by rw [txAccSpecs_length]; exact hi
  have hj' : j < specs.length := by rw [txAccSpecs_length]; exact hj
  have hpi : pi.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i := hv.accPtr_toNat (Nat.le_of_lt hi')
  have hpj : pj.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j := hv.accPtr_toNat (Nat.le_of_lt hj')
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hLe := accOffsetNat_add_stride_le_of_lt hlt hj'
    have hGe : 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
        (specs[i]'hi').stride.toNat := nonDup_stride_ge c metas signers ix progId hB hi hndi
    omega
  · right
    have hLe := accOffsetNat_add_stride_le_of_lt hgt hi'
    have hGe : 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
        (specs[j]'hj').stride.toNat := nonDup_stride_ge c metas signers ix progId hB hj hndj
    omega

/-- Every non-duplicate slot (including its `+10240` realloc buffer) ends at or before `progIdPtr`. -/
theorem serializeTx_nonDup_disj_progId
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    let progPtr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
    p.toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ progPtr.toNat ∧
    progPtr.toNat + 32 < 2 ^ 64 := by
  intro specs p progPtr
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hj' : j < specs.length := by rw [txAccSpecs_length]; exact hj
  have hp : p.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  have hno : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size + 32 < 2 ^ 64 := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP1 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAft, h8]; omega), hAft, h8]
  have hProg : progPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ix.size := by
    unfold progPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hP1]; omega), hP1]
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hGe : 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      (specs[j]'hj').stride.toNat := nonDup_stride_ge c metas signers ix progId hB hj hnd
  exact ⟨by omega, by omega⟩

private theorem u64_reconstruct_from_bytes' (w : UInt64) :
    (((u64Byte w 0).toUInt32 ||| (u64Byte w 1).toUInt32 <<< 8 |||
      (u64Byte w 2).toUInt32 <<< 16 ||| (u64Byte w 3).toUInt32 <<< 24).toUInt64 |||
     ((u64Byte w 4).toUInt32 ||| (u64Byte w 5).toUInt32 <<< 8 |||
      (u64Byte w 6).toUInt32 <<< 16 ||| (u64Byte w 7).toUInt32 <<< 24).toUInt64 <<< 32) = w := by
  unfold u64Byte
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h8 : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · simp [h, hk, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega]
  · simp [show ¬ (k < 8) by omega, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega,
          show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega, hk]
  · simp [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega, show k < 24 by omega, show k < 32 by omega,
          show ¬ (k - 8 < 8) by omega, show k - 16 < 8 by omega, show 16 + (k - 16) = k by omega, hk]
  · simp [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show k < 32 by omega,
          show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega, show k - 24 < 8 by omega,
          show 24 + (k - 24) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show k - 32 < 8 by omega, show k - 32 < 16 by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show k - 32 < 16 by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show k - 32 - 8 < 8 by omega,
          show 40 + (k - 32 - 8) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 < 16) by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show ¬ (k - 32 - 8 < 8) by omega,
          show k - 32 - 16 < 8 by omega, show 48 + (k - 32 - 16) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 < 16) by omega,
          show ¬ (k - 32 < 24) by omega, show k - 32 < 32 by omega, show ¬ (k - 32 - 8 < 8) by omega,
          show ¬ (k - 32 - 16 < 8) by omega, show k - 32 - 24 < 8 by omega,
          show 56 + (k - 32 - 24) = k by omega, hk]

/-- `progIdPtr` of `serializeTx` holds the exact `progId` pubkey. -/
theorem serializeTx_progId_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix) :
    let specs := txAccSpecs c metas signers
    let sPre := serializeTx c metas signers ix progId
    readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = progId := by
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  have hno := hB.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAft, h8]; omega), hAft, h8]
  let p := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size
  have hpVal : p.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := by
    unfold p; rw [u64_add_ofNat_toNat_noWrap (by rw [hIx8]; omega), hIx8]
  have hByte : ∀ k : Nat, k < 32 →
      (serializeTx c metas signers ix progId).mem (p + UInt64.ofNat k) = pubkeyByte progId k := by
    intro k hk
    have hpk : (p + UInt64.ofNat k).toNat = p.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    unfold serializeTx serializeMem; dsimp only
    have hGe : ¬ ((p + UInt64.ofNat k).toNat < ACC_MEM_LO.toNat) := by omega
    have hr : (p + UInt64.ofNat k).toNat - ACC_MEM_LO.toNat =
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k := by omega
    simp only [hGe, ↓reduceIte, hr,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k < 8) by omega,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers)) by omega,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8) by omega,
      show ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size) by omega,
      show 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k <
        8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 by omega,
      show 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + k -
        (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size) = k by omega]
  have hWord : ∀ (off : Nat) (w : UInt64), off + 8 ≤ 32 →
      (∀ i < 8, pubkeyByte progId (off + i) = u64Byte w i) →
      (serializeTx c metas signers ix progId).readU64 (p + UInt64.ofNat off) = w := by
    intro off w hoff hw
    have ha : ∀ i : Nat, i < 8 → p + UInt64.ofNat off + UInt64.ofNat i = p + UInt64.ofNat (off + i) :=
      fun i hi => ptr_add_ofNat_add p off i (by omega)
    unfold SvmState.readU64 SvmState.readU32
    rw [show p + UInt64.ofNat off + 4 + 1 = p + UInt64.ofNat off + UInt64.ofNat 5 by rw [u64_add_assoc]; rfl,
        show p + UInt64.ofNat off + 4 + 2 = p + UInt64.ofNat off + UInt64.ofNat 6 by rw [u64_add_assoc]; rfl,
        show p + UInt64.ofNat off + 4 + 3 = p + UInt64.ofNat off + UInt64.ofNat 7 by rw [u64_add_assoc]; rfl,
        show p + UInt64.ofNat off + 1 = p + UInt64.ofNat off + UInt64.ofNat 1 from rfl,
        show p + UInt64.ofNat off + 2 = p + UInt64.ofNat off + UInt64.ofNat 2 from rfl,
        show p + UInt64.ofNat off + 3 = p + UInt64.ofNat off + UInt64.ofNat 3 from rfl,
        show p + UInt64.ofNat off + 4 = p + UInt64.ofNat off + UInt64.ofNat 4 from rfl,
        ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
        ha 5 (by decide), ha 6 (by decide), ha 7 (by decide),
        hByte off (by omega), hByte (off + 1) (by omega), hByte (off + 2) (by omega), hByte (off + 3) (by omega),
        hByte (off + 4) (by omega), hByte (off + 5) (by omega), hByte (off + 6) (by omega), hByte (off + 7) (by omega),
        show pubkeyByte progId off = u64Byte w 0 from hw 0 (by decide),
        hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
        hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]
    exact u64_reconstruct_from_bytes' w
  change readPubkey (serializeTx c metas signers ix progId) p = progId
  unfold readPubkey; rcases progId with ⟨w0, w1, w2, w3⟩
  have h0 := hWord 0 w0 (by decide) (fun i hi => by unfold pubkeyByte; simp [hi])
  have h1 := hWord 8 w1 (by decide) (fun i hi => by unfold pubkeyByte; simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega])
  have h2 := hWord 16 w2 (by decide) (fun i hi => by unfold pubkeyByte; simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega])
  have h3 := hWord 24 w3 (by decide) (fun i hi => by unfold pubkeyByte; simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega])
  rw [show p + UInt64.ofNat 0 = p from u64_add_0 p] at h0
  rw [show p + 8 = p + UInt64.ofNat 8 from rfl, show p + 16 = p + UInt64.ofNat 16 from rfl,
      show p + 24 = p + UInt64.ofNat 24 from rfl, h0, h1, h2, h3]

/-- Exact `UInt8` readback from a non-duplicate slot in `serializeTx`. -/
theorem serializeTx_slot_readU8
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : Nat) (hfit : off < (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas signers ix progId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data off :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.2.2.2.2 off hfit

/-- Exact `UInt16` readback from a non-duplicate slot in `serializeTx`. -/
theorem serializeTx_slot_readU16
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : Nat) (hfit : off + 2 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas signers ix progId).readU16
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayReadU16 (c.acctOrEmpty (metas[j]'hj).key).data off := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have e1 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 1 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add _ off 1 (by omega)
  unfold SvmState.readU16 byteArrayReadU16
  rw [e1, hI.2.2.2.2.2.2.2.2.2 off (by omega), hI.2.2.2.2.2.2.2.2.2 (off + 1) (by omega)]

/-- Exact `UInt32` readback from a non-duplicate slot in `serializeTx`. -/
theorem serializeTx_slot_readU32
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : Nat) (hfit : off + 4 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas signers ix progId).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayReadU32 (c.acctOrEmpty (metas[j]'hj).key).data off := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have e1 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 1 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add _ off 1 (by omega)
  have e2 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 2 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 2) :=
    ptr_add_ofNat_add _ off 2 (by omega)
  have e3 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 3 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 3) :=
    ptr_add_ofNat_add _ off 3 (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  rw [e1, e2, e3,
      hI.2.2.2.2.2.2.2.2.2 off (by omega), hI.2.2.2.2.2.2.2.2.2 (off + 1) (by omega),
      hI.2.2.2.2.2.2.2.2.2 (off + 2) (by omega), hI.2.2.2.2.2.2.2.2.2 (off + 3) (by omega)]

/-- Exact `UInt64` readback from a non-duplicate slot in `serializeTx`. -/
theorem serializeTx_slot_readU64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : Nat) (hfit : off + 8 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas signers ix progId).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (metas[j]'hj).key).data off := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have e4 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 4 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 4) :=
    ptr_add_ofNat_add _ off 4 (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  rw [e4,
      serializeTx_slot_readU32 c metas signers ix progId hB hj hnd off (by omega),
      serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off + 4) (by omega)]

/-- Exact 32-byte `Pubkey` readback from a non-duplicate slot in `serializeTx`. -/
theorem serializeTx_slot_readPubkey
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : Nat) (hfit : off + 32 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    readPubkey (serializeTx c metas signers ix progId)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data off := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have e8 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 8 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 8) :=
    ptr_add_ofNat_add _ off 8 (by omega)
  have e16 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 16 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 16) :=
    ptr_add_ofNat_add _ off 16 (by omega)
  have e24 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off + 24 =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + 24) :=
    ptr_add_ofNat_add _ off 24 (by omega)
  unfold readPubkey byteArrayReadPubkey
  rw [e8, e16, e24,
      serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off (by omega),
      serializeTx_slot_readU64 c metas signers ix progId hB hj hnd (off + 8) (by omega),
      serializeTx_slot_readU64 c metas signers ix progId hB hj hnd (off + 16) (by omega),
      serializeTx_slot_readU64 c metas signers ix progId hB hj hnd (off + 24) (by omega)]

/-! #### 1.3 Exact `readChainAcctFromSlot` & `commitTx` Readback Lemmas -/

theorem readChainAcctFromSlot_owner (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool) :
    (readChainAcctFromSlot s k p exec).owner = readPubkey s (AccountView.ownerPtr p) := rfl

theorem readChainAcctFromSlot_lamports (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool) :
    (readChainAcctFromSlot s k p exec).lamports = s.readU64 (p + ABI.accLamportsOffset) := rfl

theorem readChainAcctFromSlot_readU16 (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool)
    (off : Nat) (hfit : off + 2 ≤ (s.readU64 (p + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr p).toNat + (s.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    byteArrayReadU16 (readChainAcctFromSlot s k p exec).data off =
      s.readU16 (AccountView.dataPtr p + UInt64.ofNat off) :=
  byteArrayReadU16_readByteArray s (AccountView.dataPtr p) _ off hfit hNW

theorem readChainAcctFromSlot_readU32 (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool)
    (off : Nat) (hfit : off + 4 ≤ (s.readU64 (p + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr p).toNat + (s.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    byteArrayReadU32 (readChainAcctFromSlot s k p exec).data off =
      s.readU32 (AccountView.dataPtr p + UInt64.ofNat off) :=
  byteArrayReadU32_readByteArray s (AccountView.dataPtr p) _ off hfit hNW

theorem readChainAcctFromSlot_readU64 (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool)
    (off : Nat) (hfit : off + 8 ≤ (s.readU64 (p + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr p).toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadU64 (readChainAcctFromSlot s k p exec).data off =
      s.readU64 (AccountView.dataPtr p + UInt64.ofNat off) :=
  byteArrayReadU64_readByteArray s (AccountView.dataPtr p) _ off hfit hNW

theorem readChainAcctFromSlot_readPubkey (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool)
    (off : Nat) (hfit : off + 32 ≤ (s.readU64 (p + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr p).toNat + (s.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    byteArrayReadPubkey (readChainAcctFromSlot s k p exec).data off =
      readPubkey s (AccountView.dataPtr p + UInt64.ofNat off) :=
  byteArrayReadPubkey_readByteArray s (AccountView.dataPtr p) _ off hfit hNW

private theorem readPubkey_eq_of_inSpanNat {s1 s2 : SvmState} {p : Ptr}
    (hHi : p.toNat + 32 ≤ 2 ^ 64) (hEq : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hHi fun x hx =>
    hEq x (by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega)

private theorem readU64_eq_of_inSpanNat {s1 s2 : SvmState} {p : Ptr}
    (hHi : p.toNat + 8 ≤ 2 ^ 64) (hEq : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hHi fun x hx =>
    hEq x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- Shared header readback: when `owner[+40..+72)` and `dataLen[+80..+88)` agree at non-dup slot `j`,
    `sPost` reads back exact `owner` and `data.size` of `c.acctOrEmpty k`. -/
private theorem slot_owner_len_of_mem_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOwnUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hLenUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    readPubkey sPost (AccountView.ownerPtr p) = (c.acctOrEmpty k).owner ∧
    (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k).data.size := by
  intro p
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPHi : p.toNat + 88 + (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← hkj]; exact hI.2.1
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hP80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hOwnEq : readPubkey sPost (AccountView.ownerPtr p) = (c.acctOrEmpty k).owner := by
    have hOwP : AccountView.ownerPtr p = p + 40 := rfl
    have h1 := readPubkey_eq_of_inSpanNat (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
      (p := p + 40) (by rw [hP40]; omega) hOwnUnch
    rw [hOwP, h1, ← hOwP, hI.2.2.2.2.1, hkj]
  have hLenEq : sPost.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty k).data.size := by
    have h1 := readU64_eq_of_inSpanNat (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
      (p := p + ABI.accDataLenOffset) (by rw [hP80]; omega) hLenUnch
    rw [h1, hI.2.2.2.2.2.2.1, hkj]
  have hSizeLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj); rw [hkj] at hSizeLt
  exact ⟨hOwnEq, by
    rw [hLenEq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]⟩

/-- **WRITABLE-SLOT `commitTx` READBACK (`commitTx_writable_slot_read`)**:
    When `k` is writable at non-duplicate slot `j` and `sPost` preserves `owner[+40..+72)` and
    `dataLen[+80..+88)`, `commitTx` commits `a'` with identical `owner`, `data.size`, and
    `executable`, and EVERY `byteArrayRead*` on `a'.data` matches `sPost` verbatim. -/
theorem commitTx_writable_slot_read
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (j : Nat) (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hOwnUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hLenUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      (∀ i : Nat, i < oldAcct.data.size → byteArrayRead a'.data i = sPost.mem (AccountView.dataPtr p + UInt64.ofNat i)) ∧
      (∀ off : Nat, off + 2 ≤ oldAcct.data.size → byteArrayReadU16 a'.data off = sPost.readU16 (AccountView.dataPtr p + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 4 ≤ oldAcct.data.size → byteArrayReadU32 a'.data off = sPost.readU32 (AccountView.dataPtr p + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 8 ≤ oldAcct.data.size → byteArrayReadU64 a'.data off = sPost.readU64 (AccountView.dataPtr p + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 32 ≤ oldAcct.data.size → byteArrayReadPubkey a'.data off = readPubkey sPost (AccountView.dataPtr p + UInt64.ofNat off)) := by
  intro p
  have hCommit := commitTx_writable_at_slot c metas signers sPost hWrt hj hkj hnd
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOrK : c.acctOrEmpty k = oldAcct := by unfold Chain.acctOrEmpty; rw [hOld]
  have hOwnEq : readPubkey sPost (AccountView.ownerPtr p) = oldAcct.owner := by
    rw [← hOrK]; exact (slot_owner_len_of_mem_agree c metas signers ix progId sPost k hB hj hkj hnd hOwnUnch hLenUnch).1
  have hLenNat : (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = oldAcct.data.size := by
    rw [← hOrK]; exact (slot_owner_len_of_mem_agree c metas signers ix progId sPost k hB hj hkj hnd hOwnUnch hLenUnch).2
  have hPHi : p.toNat + 88 + oldAcct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← hOrK, ← hkj]; exact hI.2.1
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hDNW : (AccountView.dataPtr p).toNat + oldAcct.data.size < 2 ^ 64 := by rw [hPD]; omega
  refine ⟨readChainAcctFromSlot sPost k p (c.acctOrEmpty k).executable, hCommit, hOwnEq,
    by rw [readChainAcctFromSlot_size, hLenNat], by unfold readChainAcctFromSlot; rw [hOrK],
    fun i hi => by rw [readChainAcctFromSlot_byte sPost k p _ i (by rw [hLenNat]; exact hi)],
    fun off hfit => readChainAcctFromSlot_readU16 sPost k p _ off (by rw [hLenNat]; exact hfit) (by rw [hLenNat]; exact hDNW),
    fun off hfit => readChainAcctFromSlot_readU32 sPost k p _ off (by rw [hLenNat]; exact hfit) (by rw [hLenNat]; exact hDNW),
    fun off hfit => readChainAcctFromSlot_readU64 sPost k p _ off (by rw [hLenNat]; exact hfit) (by omega),
    fun off hfit => readChainAcctFromSlot_readPubkey sPost k p _ off (by rw [hLenNat]; exact hfit) (by rw [hLenNat]; exact hDNW)⟩

private theorem readChainAcctFromSlot_eq_acctOrEmpty_data
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOwnUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hLenUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hDataUnch : ∀ x : UInt64,
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty k).data.size x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    let a' := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable
    a'.owner = (c.acctOrEmpty k).owner ∧ a'.data = (c.acctOrEmpty k).data ∧ a'.executable = (c.acctOrEmpty k).executable := by
  intro a'
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty k).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hkj]; exact hI.2.1
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have ⟨hOwnEq, hLenNat⟩ := slot_owner_len_of_mem_agree c metas signers ix progId sPost k hB hj hkj hnd hOwnUnch hLenUnch
  have hDataEq : a'.data = (c.acctOrEmpty k).data := by
    unfold a' readChainAcctFromSlot; dsimp only; rw [hLenNat]
    apply byteArray_ext_of_read_eq (readByteArray_size sPost _ _)
    intro i hi
    have hi' : i < (c.acctOrEmpty k).data.size := by rw [readByteArray_size] at hi; exact hi
    rw [byteArrayRead_readByteArray sPost _ (c.acctOrEmpty k).data.size i hi']
    have hAddr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
      (k := i) (by rw [hPD]; omega)
    rw [hDataUnch _ ⟨by omega, by omega⟩]
    have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hkj]; exact hi'); rw [hkj] at hb; exact hb
  exact ⟨hOwnEq, hDataEq, rfl⟩

/-- **DATA-ONLY `commitTx` PRESERVATION (`commitTx_data_unchanged_of_mem_agree`)**:
    Even if `sPost` modifies `lamports[+72..+80)`, if `sPost` agrees with `sPre` on
    `owner[+40..+72)`, `dataLen[+80..+88)`, and `data` at any non-dup slot matching `k`,
    then `commitTx` preserves `owner`, `data`, and `executable` verbatim. -/
theorem commitTx_data_unchanged_of_mem_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (hUnch : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x : UInt64, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x : UInt64, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x : UInt64, inSpanNat (AccountView.dataPtr p) oldAcct.data.size x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data = oldAcct.data ∧ a'.executable = oldAcct.executable := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have hOrK : c.acctOrEmpty k = oldAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have ⟨hOwn, hLen, hData⟩ := hUnch j hj hkj hnd
    have hEq := readChainAcctFromSlot_eq_acctOrEmpty_data c metas signers ix progId sPost k hB hj hkj hnd
      hOwn hLen (by rw [hOrK]; exact hData)
    rw [hOrK] at hCommit hEq
    exact ⟨_, hCommit, hEq⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨oldAcct, by rw [hRO, hOld], rfl, rfl, rfl⟩

/-- **FULL-ACCOUNT `commitTx` PRESERVATION (`commitTx_acct_unchanged_of_mem_agree`)**:
    When `sPost` also agrees with `sPre` on `lamports[+72..+80)`, `(commitTx ...).accts k = some oldAcct`. -/
theorem commitTx_acct_unchanged_of_mem_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (hUnch : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64, inSpanNat (p + 40) (48 + oldAcct.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (commitTx c metas signers sPost).accts k = some oldAcct := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOrK : c.acctOrEmpty k = oldAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hPHi : p.toNat + 88 + oldAcct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hOrK, ← hkj]; exact hI.2.1
    have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hP72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have hP80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
    have hAll := hUnch j hj hkj hnd
    have ⟨hO, hD, hE⟩ := readChainAcctFromSlot_eq_acctOrEmpty_data c metas signers ix progId sPost k hB hj hkj hnd
      (fun x hx => hAll x (by unfold inSpanNat at hx ⊢; omega))
      (fun x hx => hAll x (by unfold inSpanNat at hx ⊢; rw [hP80] at hx; rw [hP40]; omega))
      (fun x hx => hAll x (by unfold inSpanNat at hx ⊢; rw [hOrK] at hx; rw [hPD] at hx; rw [hP40]; omega))
    have hLamEq : sPost.readU64 (p + ABI.accLamportsOffset) = oldAcct.lamports := by
      have h1 := readU64_eq_of_inSpanNat (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
        (p := p + ABI.accLamportsOffset) (by rw [hP72]; omega)
        (fun x hx => hAll x (by unfold inSpanNat at hx ⊢; rw [hP72] at hx; rw [hP40]; omega))
      rw [h1, hI.2.2.2.2.2.1, hkj, hOrK]
    rw [hCommit]; congr 1
    exact chainAcct_ext (c.keysConsistent k oldAcct hOld).symm (hO.trans (congrArg ChainAcct.owner hOrK))
      hLamEq (hD.trans (congrArg ChainAcct.data hOrK)) (hE.trans (congrArg ChainAcct.executable hOrK))
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld]

/-! ### 2. Slot Footprint Predicates & HEADLINE W6 THEOREM #1 -/

/-- `owner[+40..+72)` and `dataLen[+80..+88)` header spans (excluding `lamports[+72..+80)`). -/
def inSlotOwnerDataLen (p : Ptr) (x : UInt64) : Prop :=
  inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x

/-- `owner[+40..+72)`, `dataLen[+80..+88)`, and `data[+88..+88+dataSize)` (excluding `lamports`). -/
def inSlotHeaderOrData (p : Ptr) (dataSize : Nat) (x : UInt64) : Prop :=
  inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (AccountView.dataPtr p) dataSize x

/-- Full serialized memory extent of a non-dup slot including `+10240` realloc padding. -/
def inSlotFull (p : Ptr) (dataSize : Nat) (x : UInt64) : Prop :=
  inSpanNat p (88 + dataSize + ABI.maxPermittedDataIncrease.toNat) x

theorem inSlotOwnerDataLen_sub_inSlotHeaderOrData {p : Ptr} {dataSize : Nat} {x : UInt64}
    (h : inSlotOwnerDataLen p x) : inSlotHeaderOrData p dataSize x :=
  h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))

theorem inSlotHeaderOrData_sub_inSlotFull {p : Ptr} {dataSize : Nat} {x : UInt64}
    (hNW : p.toNat + 88 + dataSize + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (h : inSlotHeaderOrData p dataSize x) : inSlotFull p dataSize x := by
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hP80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  unfold inSlotFull inSpanNat
  rcases h with h1 | h2 | h3
  · unfold inSpanNat at h1; rw [hP40] at h1; omega
  · unfold inSpanNat at h2; rw [hP80] at h2; omega
  · unfold inSpanNat at h3; rw [hPD] at h3; omega

theorem inSlotHeaderOrData_ge_accLo {p : Ptr} {dataSize : Nat} {x : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat)
    (hNW : p.toNat + 88 + dataSize + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (h : inSlotHeaderOrData p dataSize x) : ACC_MEM_LO.toNat ≤ x.toNat := by
  have hf := inSlotHeaderOrData_sub_inSlotFull hNW h; unfold inSlotFull inSpanNat at hf; omega

theorem inSlotFull_disjoint_of_ne
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {x : UInt64}
    (hx : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  intro hxi
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndi hndj
  unfold inSlotFull inSpanNat at hx hxi
  rcases hD with h1 | h2 <;> omega

/-- **HEADLINE W6 THEOREM #1 (`commitTx_preserves_acct_outside_written_slots`)**:
    Given ANY handler transition from `sPre := serializeTxWithCpi c metas signers ix progId hCpi`
    to `sPost` with write footprint `W` above `ACC_MEM_LO`: if every non-dup slot `j` matching `k`
    has `inSlotHeaderOrData` disjoint from `W`, then `commitTx` preserves `owner`, `data`, and
    `executable` verbatim (permitting lamport changes). -/
theorem commitTx_preserves_acct_outside_written_slots
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (W : UInt64 → Prop) (k : Pubkey) (a : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) a.data.size x → ¬ W x) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable := by
  apply commitTx_data_unchanged_of_mem_agree c metas signers ix progId sPost k a hB hOld
  intro j hj hkj hnd
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
  have hD := hDisj j hj hnd hkj
  exact ⟨fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hI.1 hNW (Or.inl hx)) (hD x (Or.inl hx)),
    fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hI.1 hNW (Or.inr (Or.inl hx))) (hD x (Or.inr (Or.inl hx))),
    fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hI.1 hNW (Or.inr (Or.inr hx))) (hD x (Or.inr (Or.inr hx)))⟩

/-- **Slot-Index Corollary (`commitTx_preserves_acct_outside_dirty_slots`)**:
    When a handler only mutates slots in `DirtySlots : Nat → Prop` (inside each dirty slot's
    full `88 + size + 10240` buffer), ANY account `k` whose non-dup slot is not in `DirtySlots`
    preserves `owner`, `data`, and `executable` across `commitTx`. -/
theorem commitTx_preserves_acct_outside_dirty_slots
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (DirtySlots : Nat → Prop) (k : Pubkey) (a : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtySlots i →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hClean : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k → ¬ DirtySlots j) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable := by
  let W : UInt64 → Prop := fun x =>
    ∃ (i : Nat) (hi : i < metas.length),
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
      DirtySlots i ∧
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x
  refine commitTx_preserves_acct_outside_written_slots c metas signers ix progId hCpi sPost W k a hB hOld
    (fun x hx hNotW => hMem x hx fun i hi hndi hDirty hIn => hNotW ⟨i, hi, hndi, hDirty, hIn⟩) ?_
  intro j hj hndj hkj x hx ⟨i, hi, hndi, hDirty, hInI⟩
  have hne : i ≠ j := fun hEq => hClean j hj hndj hkj (hEq ▸ hDirty)
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rw [hOr]; exact inSlotHeaderOrData_sub_inSlotFull (by rw [← hOr]; exact hI.2.1) hx
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj hne hndi hndj hFullJ hInI

/-- **Direct `WritesWithin` Specialization (`commitTx_writesWithin_untouched_acct`)**:
    If `WritesWithin W m`, `m sPre = .ok () sPost`, and `W` is disjoint from every non-dup slot
    matching `k`'s `owner`, `dataLen`, and `data`, then `k`'s `owner`, `data`, and `executable`
    are 100% preserved in `commitTx`. -/
theorem commitTx_writesWithin_untouched_acct
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    (k : Pubkey) (a : ChainAcct) (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) a.data.size x → ¬ W x) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable :=
  commitTx_preserves_acct_outside_written_slots c metas signers ix progId hCpi sPost W k a hB hOld
    (fun x _ hNotW => hw _ () sPost hOk x hNotW) hDisj

/-! ### 3. HEADLINE W6 THEOREM #2 — Frozen-Bytes Preservation -/

/-- **General Footprint Frozen-Bytes Preservation (`commitTx_preserves_frozen_bytes_of_mem_agree`)**:
    For ANY account `k` (`c.accts k = some a`) and ANY offset predicate `FrozenOff : Nat → Prop`:
    if every non-dup slot `j` matching `k` has `owner`, `dataLen`, and every frozen byte
    `dataPtr(slot_j) + i` (`i < a.data.size`, `FrozenOff i`) outside `W`, then `commitTx`
    preserves `owner`, `data.size`, `executable`, and `byteArrayRead a'.data i = byteArrayRead a.data i`
    for ALL `i` with `FrozenOff i`. -/
theorem commitTx_preserves_frozen_bytes_of_mem_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (W : UInt64 → Prop) (k : Pubkey) (a : ChainAcct) (FrozenOff : Nat → Prop)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x : UInt64, inSlotOwnerDataLen p x → ¬ W x) ∧
      (∀ i : Nat, i < a.data.size → FrozenOff i → ¬ W (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ a'.executable = a.executable ∧
      (∀ i : Nat, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i) := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
    have hNW : p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hOr]; exact hI.2.1
    have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
    have ⟨hDisjMeta, hDisjFrozen⟩ := hDisj j hj hnd hkj
    obtain ⟨a', hCommit, hOwn', hSz', hExec', hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost k a hB hOld j hj hkj hnd hWrt
        (fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hPLo hNW (Or.inl hx)) (hDisjMeta x (Or.inl hx)))
        (fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hPLo hNW (Or.inr (Or.inl hx))) (hDisjMeta x (Or.inr hx)))
    refine ⟨a', hCommit, hOwn', hSz', hExec', fun i hF => ?_⟩
    by_cases hi : i < a.data.size
    · rw [hByte' i hi]
      have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i).toNat =
          p.toNat + 88 + i := by
        change (AccountView.dataPtr p + UInt64.ofNat i).toNat = p.toNat + 88 + i
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPD]; omega), hPD]
      rw [hMem _ (by omega) (hDisjFrozen i hi hF)]
      have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
    · unfold byteArrayRead
      have hi' : ¬ (i < a'.data.size) := by rw [hSz']; exact hi
      simp only [hi, hi', ↓reduceDIte]
  · exact ⟨a, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld],
      rfl, rfl, rfl, fun _ _ => rfl⟩

/-- **HEADLINE W6 THEOREM #2 (`commitTx_preserves_frozen_bytes_of_writesWithin`)**:
    Direct `WritesWithin W m` lift: if `W` is disjoint from every non-dup slot matching `k`'s
    `owner`, `dataLen`, and every frozen byte `dataPtr(slot_j) + i` with `FrozenOff i`, then
    `commitTx` preserves `owner`, `data.size`, `executable`, and all `FrozenOff` bytes. -/
theorem commitTx_preserves_frozen_bytes_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    (k : Pubkey) (a : ChainAcct) (FrozenOff : Nat → Prop)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x : UInt64, inSlotOwnerDataLen p x → ¬ W x) ∧
      (∀ i : Nat, i < a.data.size → FrozenOff i → ¬ W (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ a'.executable = a.executable ∧
      (∀ i : Nat, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i) :=
  commitTx_preserves_frozen_bytes_of_mem_agree c metas signers ix progId hCpi sPost W k a FrozenOff hB hOld
    (fun x _ hNotW => hw _ () sPost hOk x hNotW) hDisj

theorem frozen_bytes_preserve_u16 {a a' : ChainAcct} {FrozenOff : Nat → Prop} {off : Nat}
    (hF : ∀ i, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i)
    (hCov : ∀ i, i < 2 → FrozenOff (off + i)) :
    byteArrayReadU16 a'.data off = byteArrayReadU16 a.data off :=
  byteArrayReadU16_eq_of_bytes (fun i hi => hF (off + i) (hCov i hi))

theorem frozen_bytes_preserve_u32 {a a' : ChainAcct} {FrozenOff : Nat → Prop} {off : Nat}
    (hF : ∀ i, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i)
    (hCov : ∀ i, i < 4 → FrozenOff (off + i)) :
    byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off :=
  byteArrayReadU32_eq_of_bytes (fun i hi => hF (off + i) (hCov i hi))

theorem frozen_bytes_preserve_u64 {a a' : ChainAcct} {FrozenOff : Nat → Prop} {off : Nat}
    (hF : ∀ i, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i)
    (hCov : ∀ i, i < 8 → FrozenOff (off + i)) :
    byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off :=
  byteArrayReadU64_eq_of_bytes (fun i hi => hF (off + i) (hCov i hi))

theorem frozen_bytes_preserve_pubkey {a a' : ChainAcct} {FrozenOff : Nat → Prop} {off : Nat}
    (hF : ∀ i, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i)
    (hCov : ∀ i, i < 32 → FrozenOff (off + i)) :
    byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off :=
  byteArrayReadPubkey_eq_of_bytes (fun i hi => hF (off + i) (hCov i hi))

/-! ### 4. HEADLINE W6 THEOREM #3 — Universal Account Invariant Lift -/

/-- Slot-by-slot lift for any universal account predicate `∀ k a, c.accts k = some a → Inv k a`. -/
theorem commitTx_preserves_universal_acct_pred_of_slots
    (Inv : Pubkey → ChainAcct → Prop)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    (hOld : ∀ k a, c.accts k = some a → Inv k a)
    (hSlot : ∀ (k : Pubkey) (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas k = true →
      Inv k (readChainAcctFromSlot sPost k
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable)) :
    ∀ k a', (commitTx c metas signers sPost).accts k = some a' → Inv k a' := by
  intro k a' hA'
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    rw [hCommit] at hA'; cases hA'; exact hSlot k j hj hkj hnd hWrt
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)] at hA'
    exact hOld k a' hA'

/-- **HEADLINE W6 THEOREM #3 (`commitTx_preserves_universal_acct_pred`)**:
    Lifts ANY lamport-independent universal account invariant `∀ k a, c.accts k = some a → Inv k a`
    across `commitTx`: only writable non-duplicate slots ACTUALLY TOUCHED by `W` need a proof
    obligation; EVERY untouched account on `Chain` preserves `Inv` automatically. -/
theorem commitTx_preserves_universal_acct_pred
    (Inv : Pubkey → ChainAcct → Prop)
    (hLamIndep : ∀ k a lam', Inv k a → Inv k { a with lamports := lam' })
    (hEmpty : ∀ k lam', Inv k (emptyChainAcct k lam'))
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) (W : UInt64 → Prop)
    (hB : AgaveTxBounds c metas signers ix) (hOld : ∀ k a, c.accts k = some a → Inv k a)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
      sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x)
    (hTouched : ∀ (k : Pubkey) (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas k = true →
      (∃ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty k).data.size x ∧ W x) →
      Inv k (readChainAcctFromSlot sPost k
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable)) :
    ∀ k a', (commitTx c metas signers sPost).accts k = some a' → Inv k a' := by
  apply commitTx_preserves_universal_acct_pred_of_slots Inv c metas signers sPost hOld
  intro k j hj hkj hnd hWrt
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  by_cases hHit : ∃ x : UInt64, inSlotHeaderOrData p (c.acctOrEmpty k).data.size x ∧ W x
  · exact hTouched k j hj hkj hnd hWrt hHit
  · have hDisj : ∀ x : UInt64, inSlotHeaderOrData p (c.acctOrEmpty k).data.size x → ¬ W x :=
      fun x hx hW => hHit ⟨x, hx, hW⟩
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hNW : p.toNat + 88 + (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hkj]; exact hI.2.1
    have ⟨hO, hD, hE⟩ := readChainAcctFromSlot_eq_acctOrEmpty_data c metas signers ix progId sPost k hB hj hkj hnd
      (fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hI.1 hNW (Or.inl hx)) (hDisj x (Or.inl hx)))
      (fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hI.1 hNW (Or.inr (Or.inl hx))) (hDisj x (Or.inr (Or.inl hx))))
      (fun x hx => hMem x (inSlotHeaderOrData_ge_accLo hI.1 hNW (Or.inr (Or.inr hx))) (hDisj x (Or.inr (Or.inr hx))))
    let a' := readChainAcctFromSlot sPost k p (c.acctOrEmpty k).executable
    cases hC : c.accts k with
    | some old =>
      have hOrK : c.acctOrEmpty k = old := by unfold Chain.acctOrEmpty; rw [hC]
      have hEqRec : a' = { old with lamports := a'.lamports } :=
        chainAcct_ext (c.keysConsistent k old hC).symm (by rw [hO, hOrK]) rfl
          (by rw [hD, hOrK]) (by rw [hE, hOrK])
      change Inv k a'; rw [hEqRec]; exact hLamIndep k old a'.lamports (hOld k old hC)
    | none =>
      have hOrK : c.acctOrEmpty k = emptyChainAcct k 0 := by unfold Chain.acctOrEmpty emptyChainAcct; rw [hC]
      have hEqRec : a' = emptyChainAcct k a'.lamports :=
        chainAcct_ext rfl (by rw [hO, hOrK]; rfl) rfl
          (by rw [hD, hOrK]; rfl) (by rw [hE, hOrK]; rfl)
      change Inv k a'; rw [hEqRec]; exact hEmpty k a'.lamports

/-- Direct `WritesWithin W m` specialization of `commitTx_preserves_universal_acct_pred`. -/
theorem commitTx_preserves_universal_acct_pred_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (Inv : Pubkey → ChainAcct → Prop)
    (hLamIndep : ∀ k a lam', Inv k a → Inv k { a with lamports := lam' })
    (hEmpty : ∀ k lam', Inv k (emptyChainAcct k lam'))
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    (hB : AgaveTxBounds c metas signers ix) (hOld : ∀ k a, c.accts k = some a → Inv k a)
    (hTouched : ∀ (k : Pubkey) (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas k = true →
      (∃ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty k).data.size x ∧ W x) →
      Inv k (readChainAcctFromSlot sPost k
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable)) :
    ∀ k a', (commitTx c metas signers sPost).accts k = some a' → Inv k a' :=
  commitTx_preserves_universal_acct_pred Inv hLamIndep hEmpty c metas signers ix progId hCpi sPost W hB hOld
    (fun x _ hNotW => hw _ () sPost hOk x hNotW) hTouched

/-! ### 5. HEADLINE W6 THEOREM #4 — SPL Token v1 Non-Native Credit Lift -/

/-- Byte offsets of a 165-byte SPL Token v1 account outside the 8-byte `amount` field `[64..72)`. -/
def SplNonAmountOff (i : Nat) : Prop := i < 64 ∨ 72 ≤ i

/-- **HEADLINE W6 THEOREM #4 (`commitTx_spl_nonNative_credit_preserves`)**:
    Generic SPL Token v1 non-native credit lift across `commitTx`: if `oldAcct` is an initialized
    non-native SPL Token v1 account (`splIsNative = 0`), and at every non-dup slot `j` matching `k`,
    `owner`, `dataLen`, and non-amount bytes `[0..64) ∪ [72..165)` are unchanged while
    `(splBalance sPre p).toNat ≤ (splBalance sPost p).toNat`, then `isInitSplTokenV1`, `splMint`,
    `splOwner`, `splDelegateOpt`, `splDelegate`, `splIsNative = 0`, and `splAmount ≤ splAmount'`
    all hold on `commitTx`. -/
theorem commitTx_spl_nonNative_credit_preserves
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (hInit : oldAcct.isInitSplTokenV1) (hNonNative : oldAcct.splIsNative = 0)
    (hCredit : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (splBalance (serializeTx c metas signers ix progId) p).toNat ≤ (splBalance sPost p).toNat ∧
      (∀ x : UInt64, inSlotOwnerDataLen p x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ i : Nat, i < 165 → SplNonAmountOff i →
        sPost.mem (AccountView.dataPtr p + UInt64.ofNat i) =
          (serializeTx c metas signers ix progId).mem (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.isInitSplTokenV1 ∧ a'.splMint = oldAcct.splMint ∧ a'.splOwner = oldAcct.splOwner ∧
      a'.splDelegateOpt = oldAcct.splDelegateOpt ∧ a'.splDelegate = oldAcct.splDelegate ∧
      a'.splIsNative = 0 ∧ oldAcct.splAmount.toNat ≤ a'.splAmount.toNat := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have ⟨hBalLe, hMetaEq, hNonAmtEq⟩ := hCredit j hj hkj hnd
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hSz165 : oldAcct.data.size = 165 := hInit.2.1
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    obtain ⟨a', hCommit, hOwn', hSz', _, hByte', _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost k oldAcct hB hOld j hj hkj hnd hWrt
        (fun x hx => hMetaEq x (Or.inl hx)) (fun x hx => hMetaEq x (Or.inr hx))
    have hByteUnch : ∀ i : Nat, i < 165 → SplNonAmountOff i →
        byteArrayRead a'.data i = byteArrayRead oldAcct.data i := fun i hi hNA => by
      rw [hByte' i (by omega), hNonAmtEq i hi hNA]
      have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr, hSz165]; exact hi); rw [hOr] at hb; exact hb
    have hMintEq : a'.splMint = oldAcct.splMint :=
      byteArrayReadPubkey_eq_of_bytes fun i hi => by simpa using hByteUnch i (by omega) (Or.inl (by omega))
    have hSplOwnEq : a'.splOwner = oldAcct.splOwner :=
      byteArrayReadPubkey_eq_of_bytes fun i hi => hByteUnch (32 + i) (by omega) (Or.inl (by omega))
    have hDelOptEq : a'.splDelegateOpt = oldAcct.splDelegateOpt :=
      byteArrayReadU32_eq_of_bytes fun i hi => hByteUnch (72 + i) (by omega) (Or.inr (by omega))
    have hDelEq : a'.splDelegate = oldAcct.splDelegate :=
      byteArrayReadPubkey_eq_of_bytes fun i hi => hByteUnch (76 + i) (by omega) (Or.inr (by omega))
    have hStateEq : a'.splState = oldAcct.splState := hByteUnch 108 (by decide) (Or.inr (by decide))
    have hNatEq : a'.splIsNative = oldAcct.splIsNative :=
      byteArrayReadU32_eq_of_bytes fun i hi => hByteUnch (109 + i) (by omega) (Or.inr (by omega))
    have hAmtPre : (splBalance (serializeTx c metas signers ix progId) p).toNat = oldAcct.splAmount.toNat := by
      unfold splBalance SPL_TOKEN_AMOUNT_OFF ChainAcct.splAmount
      have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd 64 (by rw [hOr, hSz165]; decide)
      rw [hOr] at hR; exact congrArg UInt64.toNat hR
    have hAmtPost : a'.splAmount.toNat = (splBalance sPost p).toNat := by
      unfold splBalance SPL_TOKEN_AMOUNT_OFF ChainAcct.splAmount
      exact congrArg UInt64.toNat (hU64' 64 (by omega))
    exact ⟨a', hCommit, ⟨hOwn'.trans hInit.1, hSz'.trans hSz165, hStateEq.trans hInit.2.2⟩,
      hMintEq, hSplOwnEq, hDelOptEq, hDelEq, hNatEq.trans hNonNative, by rw [hAmtPost, ← hAmtPre]; exact hBalLe⟩
  · exact ⟨oldAcct, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld],
      hInit, rfl, rfl, rfl, rfl, hNonNative, Nat.le_refl _⟩

/-- Direct `WritesWithin W m` specialization of `commitTx_spl_nonNative_credit_preserves`. -/
theorem commitTx_spl_nonNative_credit_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (hInit : oldAcct.isInitSplTokenV1) (hNonNative : oldAcct.splIsNative = 0)
    (hCredit : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (splBalance (serializeTxWithCpi c metas signers ix progId hCpi) p).toNat ≤ (splBalance sPost p).toNat ∧
      (∀ x : UInt64, inSlotOwnerDataLen p x → ¬ W x) ∧
      (∀ i : Nat, i < 165 → SplNonAmountOff i → ¬ W (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.isInitSplTokenV1 ∧ a'.splMint = oldAcct.splMint ∧ a'.splOwner = oldAcct.splOwner ∧
      a'.splDelegateOpt = oldAcct.splDelegateOpt ∧ a'.splDelegate = oldAcct.splDelegate ∧
      a'.splIsNative = 0 ∧ oldAcct.splAmount.toNat ≤ a'.splAmount.toNat :=
  commitTx_spl_nonNative_credit_preserves c metas signers ix progId sPost k oldAcct hB hOld hInit hNonNative
    fun j hj hkj hnd => by
      obtain ⟨hBal, hMeta, hNA⟩ := hCredit j hj hkj hnd
      rw [splBalance_serializeTxWithCpi] at hBal
      exact ⟨hBal, fun x hx => hw _ () sPost hOk x (hMeta x hx),
        fun i hi hOff => hw _ () sPost hOk _ (hNA i hi hOff)⟩

/-! ### 6. Generic Trace Lift Combinators (`ExtendedChainTrace`) -/

/-- **GENERIC TRACE LIFT COMBINATOR (`extendedChainTrace_lift_of_writesWithin`)**:
    Plugs `commitTx_preserves_frozen_bytes_of_mem_agree` directly into
    `extendedChainTrace_preserves_of_handler` (via `frozenFields_preserved_over_extendedChainTrace`):
    if every succeeding `entrypoint` execution has a write footprint `W` above `ACC_MEM_LO`
    disjoint from `acctKey`'s `owner`, `dataLen`, and `frozenOffs` bytes, then across ANY
    `ExtendedChainTrace`, `acctKey` stays valid (`acctPred`) and every `frozenOffs` byte is frozen. -/
theorem extendedChainTrace_lift_of_writesWithin
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    (acctKey : Pubkey) (frozenOffs : Nat → Prop) (acctPred : ChainAcct → Prop)
    (hPredOwner : ∀ a, acctPred a → a.owner = progId)
    (hPredLamIndep : ∀ a lam', acctPred a → acctPred { a with lamports := lam' })
    (hPredFrozenDet : ∀ a a',
      acctPred a → a'.owner = a.owner → a'.data.size = a.data.size → a'.executable = a.executable →
      (∀ i, frozenOffs i → byteArrayRead a'.data i = byteArrayRead a.data i) → acctPred a')
    (hHandlerFootprint : ∀ c metas signers ix hCpi sPost a,
      c.accts acctKey = some a → acctPred a →
      CpiPolicy progId hCpi →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      AgaveTxBounds c metas signers ix ∧
      ∃ W : UInt64 → Prop,
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
          sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x) ∧
        (∀ (j : Nat) (hj : j < metas.length),
          ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
          (metas[j]'hj).key = acctKey →
          let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
          (∀ x : UInt64, inSlotOwnerDataLen p x → ¬ W x) ∧
          (∀ i : Nat, i < a.data.size → frozenOffs i → ¬ W (AccountView.dataPtr p + UInt64.ofNat i))))
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hStart : c0.accts acctKey = some a0) (hStartPred : acctPred a0) :
    ∃ aN, cN.accts acctKey = some aN ∧ acctPred aN ∧
      (∀ i : Nat, frozenOffs i → byteArrayRead aN.data i = byteArrayRead a0.data i) :=
  frozenFields_preserved_over_extendedChainTrace acctKey frozenOffs acctPred hPredOwner hPredLamIndep
    (fun c metas signers ix hCpi sPost a hGet hP hPol hSig hOk => by
      obtain ⟨hB, W, hMem, hDisj⟩ := hHandlerFootprint c metas signers ix hCpi sPost a hGet hP hPol hSig hOk
      obtain ⟨a', hGet', hOwn', hSz', hExec', hBytes'⟩ :=
        commitTx_preserves_frozen_bytes_of_mem_agree c metas signers ix progId hCpi sPost W
          acctKey a frozenOffs hB hGet hMem hDisj
      exact ⟨a', hGet', hPredFrozenDet a a' hP hOwn' hSz' hExec' hBytes', hBytes'⟩)
    hTr hStart hStartPred

/-- **UNTOUCHED-ACCOUNT TRACE LIFT (`extendedChainTrace_untouched_acct_of_writesWithin`)**:
    Plugs `commitTx_preserves_acct_outside_written_slots` directly into
    `extendedChainTrace_preserves_of_handler`: preserves `owner`, `data`, and `executable`
    of `acctKey` across any `ExtendedChainTrace`. -/
theorem extendedChainTrace_untouched_acct_of_writesWithin
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    (acctKey : Pubkey)
    (hHandlerFootprint : ∀ c metas signers ix hCpi sPost a,
      c.accts acctKey = some a → a.owner = progId →
      CpiPolicy progId hCpi →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      AgaveTxBounds c metas signers ix ∧
      ∃ W : UInt64 → Prop,
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
          sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x) ∧
        (∀ (j : Nat) (hj : j < metas.length),
          ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
          (metas[j]'hj).key = acctKey →
          ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) a.data.size x → ¬ W x))
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hStart : c0.accts acctKey = some a0) (hStartOwner : a0.owner = progId) :
    ∃ aN, cN.accts acctKey = some aN ∧
      aN.owner = a0.owner ∧ aN.data = a0.data ∧ aN.executable = a0.executable := by
  let Inv : Chain → Prop := fun c =>
    ∃ a, c.accts acctKey = some a ∧ a.owner = a0.owner ∧ a.data = a0.data ∧ a.executable = a0.executable
  exact extendedChainTrace_preserves_of_handler (Inv := Inv)
    (fun c metas signers ix hCpi sPost ⟨a, hGet, hOwn, hData, hExec⟩ hPol hSig hOk => by
      obtain ⟨hB, W, hMem, hDisj⟩ :=
        hHandlerFootprint c metas signers ix hCpi sPost a hGet (hOwn.trans hStartOwner) hPol hSig hOk
      obtain ⟨a', hGet', hOwn', hData', hExec'⟩ :=
        commitTx_preserves_acct_outside_written_slots c metas signers ix progId hCpi sPost W
          acctKey a hB hGet hMem hDisj
      exact ⟨a', hGet', hOwn'.trans hOwn, hData'.trans hData, hExec'.trans hExec⟩)
    (fun _ _ ⟨a, hGet, hOwn, hData, hExec⟩ _ hAccts => ⟨a, by rw [hAccts]; exact hGet, hOwn, hData, hExec⟩)
    (fun _ _ ⟨a, hGet, hOwn, hData, hExec⟩ hProgOwned _ _ _ => by
      obtain ⟨lam', _, hGet'⟩ := hProgOwned acctKey a hGet (hOwn.trans hStartOwner)
      exact ⟨{ a with lamports := lam' }, hGet', hOwn, hData, hExec⟩)
    hTr ⟨a0, hStart, rfl, rfl, rfl⟩

/-- **UNIVERSAL ACCOUNT-INVARIANT TRACE LIFT (`extendedChainTrace_universal_acct_pred_of_writesWithin`)**:
    Plugs `commitTx_preserves_universal_acct_pred` directly into `extendedChainTrace_preserves_of_handler`. -/
theorem extendedChainTrace_universal_acct_pred_of_writesWithin
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    (Inv : Pubkey → ChainAcct → Prop)
    (hLamIndep : ∀ k a lam', Inv k a → Inv k { a with lamports := lam' })
    (hEmpty : ∀ k lam', Inv k (emptyChainAcct k lam'))
    (hHandler : ∀ c metas signers ix hCpi sPost,
      (∀ k a, c.accts k = some a → Inv k a) →
      CpiPolicy progId hCpi →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      AgaveTxBounds c metas signers ix ∧
      ∃ W : UInt64 → Prop,
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x →
          sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x) ∧
        (∀ (k : Pubkey) (j : Nat) (hj : j < metas.length),
          (metas[j]'hj).key = k →
          ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
          metaIsWritable metas k = true →
          (∃ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty k).data.size x ∧ W x) →
          Inv k (readChainAcctFromSlot sPost k
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable)))
    (hExt : ∀ (c c' : Chain), (∀ k a, c.accts k = some a → Inv k a) →
      (∀ k a, c.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }) →
      (∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) →
      (∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat) →
      c.slot.toNat ≤ c'.slot.toNat →
      ∀ k a', c'.accts k = some a' → Inv k a')
    {c0 cN : Chain}
    (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hInit : ∀ k a, c0.accts k = some a → Inv k a) :
    ∀ k a, cN.accts k = some a → Inv k a :=
  extendedChainTrace_preserves_of_handler (Inv := fun c => ∀ k a, c.accts k = some a → Inv k a)
    (fun c metas signers ix hCpi sPost hInv hPol hSig hOk => by
      obtain ⟨hB, W, hMem, hTouched⟩ := hHandler c metas signers ix hCpi sPost hInv hPol hSig hOk
      exact commitTx_preserves_universal_acct_pred Inv hLamIndep hEmpty c metas signers ix progId hCpi sPost W
        hB hInv hMem hTouched)
    (fun _ _ hInv _ hAccts k a hGet => hInv k a (by rw [← hAccts]; exact hGet))
    hExt hTr hInit

end LeanSVM.Verify
