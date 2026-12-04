/-
  LeanSVM.Verify.InputCpiSpecs
  Generic `Input.*`, `AccountView`, `serializeTx`/`commitTx`, `CPI.*`, `defaultCpiHandler`,
  and `CpiPolicy` specification library (W7 + W8) in unified `LeanSVM.Verify` vocabulary:
    1. `Input.*` & `AccountView` cursor/dup-stub specs:
       - `validSerializedInput_of_mem_eq`, `nonDup_of_marker_on_validInput`
       - `requireNonDup_rejects_dup_preserves_state`, `resolveDup_rejects_wrong_idx_preserves_state`
       - `parseIxOnly_ok_elim`
       - `ValidSerializedInput.parseStrict1_ok` .. `ValidSerializedInput.parseStrict8_ok`
         (pure state, `isDup = false`, exact `accPtr` & `ixSlice` & `progIdPtr` extraction!)
    2. `AgaveTxBounds`, `serializeTx` signer/writable/read bridges, & `commitTx` slot disjointness
       (building on `LeanSVM.Verify.CommitLift`):
       - `AgaveTxBounds.valid_input`, `AgaveTxBounds.valid_input_withCpi`, `serializeTx_isWritable_iff`
       - `requireSigner_mem_signers_of_serializeTx`, `requireSigner_mem_signers_of_marker`
       - `requireWritable_metaIsWritable_of_serializeTx`, `requireWritable_metaIsWritable_of_marker`
       - `commitTx_committed_slot_disjoint`
    3. `CPI.*` & `defaultCpiHandler` specs (SPL Token v1 & System Program — ZERO assumed CPI laws!):
       - `isSplTokenV1Inv_iff_readPubkey`, `isSystemProgInv_iff_readPubkey`, `isProgInv_iff_readPubkey`
       - `sysInvokeSignedC_ok0_elim`, `sysInvokeSignedC_swap_handler`, `sysInvokeSignedC_mem_eq_of_proposed_eq`
       - `cpiMetaAllowsWrite_of_calleeWritable`, `cpiAddrWritable_of_owned_data`, `cpiAddrWritable_of_owned_dataLen`
       - `writeMeta_ok_spec`, `writeInstruction_ok_spec`, `writeAccountInfo_ok_spec` (+ `WritesWithin`)
       - `defaultCpiHandler_splTransfer_ok` (op 3), `defaultCpiHandler_splTransferChecked_delZero_frame`,
         `defaultCpiHandler_splTransferChecked_general_frame`, `defaultCpiHandler_splInitializeAccount3_frame_ok`
       - Unauthorized / off-curve PDA transfer failure (`defaultCpiHandler_splTransfer_fails_no_pda_auth`,
         `defaultCpiHandler_splTransferChecked_fails_no_pda_auth`,
         `defaultCpiHandler_splTransferChecked_fails_offCurve_no_seeds`)
       - System Program exact frame specs (`defaultCpiHandler_systemTransfer_frame_ok`,
         `defaultCpiHandler_systemAllocate_frame_ok`, `defaultCpiHandler_systemAssign_exact_ok`)
    4. Generic `CpiPolicy` zero-signer & single-writable-callee isolation (W2/W7):
       - `defaultCpiHandler_fails_no_signer_non_assign`
       - `cpiPolicy_single_writable_no_signer_frame`

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps.
-/
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.CommitLift

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: GENERIC `Input.*` & `AccountView` CURSOR / NON-DUP SPECS (W7)
    =========================================================================== -/

/-- Transfer `ValidSerializedInput` across any two states with identical `mem`
    (e.g., `serializeTx` ↔ `serializeTxWithCpi`). -/
theorem validSerializedInput_of_mem_eq {s1 s2 : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hMem : s2.mem = s1.mem) (hv : ValidSerializedInput s1 input specs ixLen) :
    ValidSerializedInput s2 input specs ixLen := by
  have hR8 : ∀ p, s2.readU8 p = s1.readU8 p := fun p => congrFun hMem p
  have hR64 : ∀ p, s2.readU64 p = s1.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp only [hMem]
  have hPk : ∀ p, readPubkey s2 p = readPubkey s1 p := fun p => by
    unfold readPubkey; simp only [hR64]
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, (hR64 _).trans hv.numAccsEq, fun k hk => ?_,
    (hR64 _).trans hv.ixLenEq⟩
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs ⊢
  cases hDup : (specs[k]'hk).isDup <;> simp only [hDup, ↓reduceIte, Bool.false_eq_true] at hs ⊢
  · exact ⟨(hR8 _).trans hs.1, (hR8 _).trans hs.2.1, (hR8 _).trans hs.2.2.1, (hR8 _).trans hs.2.2.2.1,
      (hPk _).trans hs.2.2.2.2.1, (hPk _).trans hs.2.2.2.2.2.1, (hR64 _).trans hs.2.2.2.2.2.2.1,
      (hR64 _).trans hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  · exact ⟨(hR8 _).trans hs.1, hs.2⟩

/-- **Generic Dup-Stub Rejection Lemma (`nonDup_of_marker_on_validInput`)**:
    Under ANY `ValidSerializedInput s input specs ixLen`, if slot `k`'s leading marker byte is
    `ABI.nonDupMarker` (`0xFF`), then `(specs[k]'hk).isDup = false`! -/
theorem nonDup_of_marker_on_validInput {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {k : Nat} (hk : k < specs.length)
    (hMark : s.mem (accPtr input specs k) = ABI.nonDupMarker) :
    (specs[k]'hk).isDup = false := by
  have hSlot := hv.slotsValid k hk; unfold ValidAccSlot at hSlot
  cases hDup : (specs[k]'hk).isDup with
  | false => rfl
  | true =>
    simp only [hDup, ↓reduceIte] at hSlot
    change s.mem (accPtr input specs k) = _ ∧ _ at hSlot
    rw [hMark] at hSlot; exact absurd hSlot.1.symm hSlot.2

/-- If `AccountView.requireNonDup` sees a dup stub (`s.mem acc ≠ 0xFF`), it fails preserving `s`. -/
theorem requireNonDup_rejects_dup_preserves_state (acc : AccountView) (err : UInt64) (s : SvmState)
    (hdup : s.mem acc ≠ ABI.nonDupMarker) :
    AccountView.requireNonDup acc err s = .err err s := by
  unfold AccountView.requireNonDup rawLoadU8 SolanaM.require
  dsimp only [Bind.bind, SolanaM.bind, SolanaM.fail, SvmState.readU8]
  simp [beq_false_of_ne hdup, SolanaM.fail]

/-- If `AccountView.resolveDup` sees a dup stub whose index is NOT `prevIdx`, it fails preserving `s`. -/
theorem resolveDup_rejects_wrong_idx_preserves_state
    (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView) (err : UInt64) (s : SvmState)
    (hdup : s.mem acc ≠ ABI.nonDupMarker) (hbad : s.mem acc ≠ prevIdx) :
    AccountView.resolveDup acc prevIdx prevAcc err s = .err err s := by
  unfold AccountView.resolveDup rawLoadU8 SolanaM.require
  dsimp only [Bind.bind, SolanaM.bind, SolanaM.fail, SvmState.readU8]
  simp [beq_false_of_ne hdup, beq_false_of_ne hbad, SolanaM.bind, SolanaM.fail]

/-- Exact elimination for `Input.parseIxOnly` (works on ANY `SvmState`, no layout preconditions). -/
theorem parseIxOnly_ok_elim (input : Ptr) (s s' : SvmState)
    (r : UInt64 × AccountView × ByteSlice × Ptr)
    (h : Input.parseIxOnly input s = .ok r s') :
    s' = s ∧ r.1 = s.readU64 input ∧ r.2.1 = Input.firstAccount input := by
  unfold Input.parseIxOnly Input.numAccounts rawLoadU64 at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases hsk : Input.skipAccounts (Input.firstAccount input) (s.readU64 input) s with
  | err _ _ => rw [hsk] at h; cases h
  | ok p s₁ => rw [hsk] at h; cases h; exact ⟨Input.skipAccounts_preserves_state _ _ _ _ _ hsk, rfl, rfl⟩

private theorem ValidSerializedInput.length_ge_of_readU64_ge {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {k : Nat} (hk64 : k < 2 ^ 64)
    (hge : s.readU64 input ≥ UInt64.ofNat k) :
    k ≤ specs.length := by
  rw [hv.numAccsEq] at hge
  have h := UInt64.le_iff_toNat_le.mp hge
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, Nat.mod_eq_of_lt hk64] at h
  exact h

private theorem step_requireNonDup_ok {α : Type} {acc : AccountView} {err : UInt64}
    {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (AccountView.requireNonDup acc err >>= k) s = .ok r s') :
    k () s = .ok r s' := by
  rcases (bind_ok_iff _ k r s s').mp h with ⟨_, s1, hr, hk⟩
  rw [(AccountView.requireNonDup_ok_iff acc err s s1).mp hr |>.2] at hk
  exact hk

/-- `Input.parseStrict1` on `ValidSerializedInput`: pure state, `1 ≤ specs.length`,
    exact `accPtr 0`/`ixSlice`/`progIdPtr`, and `isDup = false` on slot `0`. -/
theorem ValidSerializedInput.parseStrict1_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict1 input dupErr s = .ok (a0, ix, pid) s') :
    s' = s ∧ ∃ _ : 1 ≤ specs.length,
      a0 = accPtr input specs 0 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0⟩ := Input.parseStrict1_sound input dupErr s s' a0 ix pid h; subst s'
  have h1 : 1 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 1) (by decide) hge
  unfold Input.parseStrict1 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _⟩, _, hp, hrest⟩
  rw [hv.parse1_valid h1] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok hrest
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h1, rfl, rfl, rfl, nonDup_of_marker_on_validInput hv (by omega) m0⟩

/-- `Input.parseStrict2` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict2_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict2 input dupErr s = .ok (a0, a1, ix, pid) s') :
    s' = s ∧ ∃ _ : 2 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1⟩ := Input.parseStrict2_sound input dupErr s s' a0 a1 ix pid h; subst s'
  have h2 : 2 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 2) (by decide) hge
  unfold Input.parseStrict2 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse2_valid h2] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok (step_requireNonDup_ok hrest)
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h2, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1⟩

/-- `Input.parseStrict3` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict3_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict3 input dupErr s = .ok (a0, a1, a2, ix, pid) s') :
    s' = s ∧ ∃ _ : 3 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧ a2 = accPtr input specs 2 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1, m2⟩ := Input.parseStrict3_sound input dupErr s s' a0 a1 a2 ix pid h; subst s'
  have h3 : 3 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 3) (by decide) hge
  unfold Input.parseStrict3 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse3_valid h3] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok hrest))
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1,
    nonDup_of_marker_on_validInput hv (by omega) m2⟩

/-- `Input.parseStrict4` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict4_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict4 input dupErr s = .ok (a0, a1, a2, a3, ix, pid) s') :
    s' = s ∧ ∃ _ : 4 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧
      a2 = accPtr input specs 2 ∧ a3 = accPtr input specs 3 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1, m2, m3⟩ := Input.parseStrict4_sound input dupErr s s' a0 a1 a2 a3 ix pid h; subst s'
  have h4 : 4 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 4) (by decide) hge
  unfold Input.parseStrict4 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse4_valid h4] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok
    (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok hrest)))
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h4, rfl, rfl, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1,
    nonDup_of_marker_on_validInput hv (by omega) m2, nonDup_of_marker_on_validInput hv (by omega) m3⟩

/-- `Input.parseStrict5` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict5_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict5 input dupErr s = .ok (a0, a1, a2, a3, a4, ix, pid) s') :
    s' = s ∧ ∃ _ : 5 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧ a2 = accPtr input specs 2 ∧
      a3 = accPtr input specs 3 ∧ a4 = accPtr input specs 4 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1, m2, m3, m4⟩ :=
    Input.parseStrict5_sound input dupErr s s' a0 a1 a2 a3 a4 ix pid h; subst s'
  have h5 : 5 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 5) (by decide) hge
  unfold Input.parseStrict5 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse5_valid h5] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok
    (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok hrest))))
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h5, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1,
    nonDup_of_marker_on_validInput hv (by omega) m2, nonDup_of_marker_on_validInput hv (by omega) m3,
    nonDup_of_marker_on_validInput hv (by omega) m4⟩

/-- `Input.parseStrict6` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict6_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 a5 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict6 input dupErr s = .ok (a0, a1, a2, a3, a4, a5, ix, pid) s') :
    s' = s ∧ ∃ _ : 6 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧ a2 = accPtr input specs 2 ∧
      a3 = accPtr input specs 3 ∧ a4 = accPtr input specs 4 ∧ a5 = accPtr input specs 5 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1, m2, m3, m4, m5⟩ :=
    Input.parseStrict6_sound input dupErr s s' a0 a1 a2 a3 a4 a5 ix pid h; subst s'
  have h6 : 6 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 6) (by decide) hge
  unfold Input.parseStrict6 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _, _, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse6_valid h6] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok (step_requireNonDup_ok
    (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok hrest)))))
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1,
    nonDup_of_marker_on_validInput hv (by omega) m2, nonDup_of_marker_on_validInput hv (by omega) m3,
    nonDup_of_marker_on_validInput hv (by omega) m4, nonDup_of_marker_on_validInput hv (by omega) m5⟩

/-- `Input.parseStrict7` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict7_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict7 input dupErr s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, pid) s') :
    s' = s ∧ ∃ _ : 7 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧ a2 = accPtr input specs 2 ∧
      a3 = accPtr input specs 3 ∧ a4 = accPtr input specs 4 ∧ a5 = accPtr input specs 5 ∧
      a6 = accPtr input specs 6 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      (specs[6]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1, m2, m3, m4, m5, m6⟩ :=
    Input.parseStrict7_sound input dupErr s s' a0 a1 a2 a3 a4 a5 a6 ix pid h; subst s'
  have h7 : 7 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 7) (by decide) hge
  unfold Input.parseStrict7 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse7_valid h7] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok
    (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok hrest))))))
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1,
    nonDup_of_marker_on_validInput hv (by omega) m2, nonDup_of_marker_on_validInput hv (by omega) m3,
    nonDup_of_marker_on_validInput hv (by omega) m4, nonDup_of_marker_on_validInput hv (by omega) m5,
    nonDup_of_marker_on_validInput hv (by omega) m6⟩

/-- `Input.parseStrict8` on `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict8_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : Input.parseStrict8 input dupErr s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, pid) s') :
    s' = s ∧ ∃ _ : 8 ≤ specs.length,
      a0 = accPtr input specs 0 ∧ a1 = accPtr input specs 1 ∧ a2 = accPtr input specs 2 ∧
      a3 = accPtr input specs 3 ∧ a4 = accPtr input specs 4 ∧ a5 = accPtr input specs 5 ∧
      a6 = accPtr input specs 6 ∧ a7 = accPtr input specs 7 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      (specs[6]'(by omega)).isDup = false ∧ (specs[7]'(by omega)).isDup = false := by
  have ⟨hs', hge, m0, m1, m2, m3, m4, m5, m6, m7⟩ :=
    Input.parseStrict8_sound input dupErr s s' a0 a1 a2 a3 a4 a5 a6 a7 ix pid h; subst s'
  have h8 : 8 ≤ specs.length := hv.length_ge_of_readU64_ge (k := 8) (by decide) hge
  unfold Input.parseStrict8 at h
  rcases (bind_ok_iff _ _ _ s s).mp h with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, hp, hrest⟩
  rw [hv.parse8_valid h8] at hp; cases hp; dsimp only at hrest
  have hret := step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok
    (step_requireNonDup_ok (step_requireNonDup_ok (step_requireNonDup_ok
      (step_requireNonDup_ok (step_requireNonDup_ok hrest)))))))
  rw [pure_ok_iff] at hret
  rcases hret with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, _⟩
  exact ⟨rfl, h8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    nonDup_of_marker_on_validInput hv (by omega) m0, nonDup_of_marker_on_validInput hv (by omega) m1,
    nonDup_of_marker_on_validInput hv (by omega) m2, nonDup_of_marker_on_validInput hv (by omega) m3,
    nonDup_of_marker_on_validInput hv (by omega) m4, nonDup_of_marker_on_validInput hv (by omega) m5,
    nonDup_of_marker_on_validInput hv (by omega) m6, nonDup_of_marker_on_validInput hv (by omega) m7⟩

/-! ===========================================================================
    SECTION 2: `AgaveTxBounds`, `serializeTx` CHECKS, & `commitTx` SLOT DISJOINTNESS
    =========================================================================== -/

theorem AgaveTxBounds.valid_input {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :
    ValidSerializedInput (serializeTx c metas signers ix progId)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2

theorem AgaveTxBounds.valid_input_withCpi {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix)
    (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  validSerializedInput_of_mem_eq (s1 := serializeTx c metas signers ix progId)
    (s2 := serializeTxWithCpi c metas signers ix progId hCpi) rfl (hB.valid_input progId)

/-- **Exact Writability Characterization (`serializeTx_isWritable_iff`)**:
    For ANY non-dup slot `k` in `serializeTx`, `isWritable ≠ 0 ↔ metaIsWritable metas (metas[k]).key = true`. -/
theorem serializeTx_isWritable_iff (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Nat} (hk : k < metas.length)
    (hNonDup : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false) :
    (serializeTx c metas signers ix progId).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsWritableOffset) ≠ 0 ↔
      metaIsWritable metas (metas[k]'hk).key = true := by
  have hv := hB.valid_input progId
  have hslot := hv.slotsValid k (by rw [txAccSpecs_length]; exact hk)
  unfold ValidAccSlot at hslot; simp only [hNonDup, Bool.false_eq_true, ↓reduceIte] at hslot
  rw [hslot.2.2.1, (txAccSpecs_nonDup_fields c metas signers hk hNonDup).2.2.2.2.1]
  cases metaIsWritable metas (metas[k]'hk).key <;> simp

/-- **Generic `requireSigner` → `key ∈ signers` on `serializeTx` / `serializeTxWithCpi`**. -/
theorem requireSigner_mem_signers_of_serializeTx
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    {k : Nat} (hk : k < metas.length)
    (hNonDup : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {err : UInt64}
    (hReq : requireSigner (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) err s = .ok () s') :
    (metas[k]'hk).key ∈ signers ∧ s' = s := by
  rcases (requireSigner_ok_iff _ err s s').mp hReq with ⟨hne, hs'⟩
  have hEq : s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) =
      (serializeTx c metas signers ix progId).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) := congrFun hMem _
  rw [hEq] at hne
  exact ⟨(serializeTx_isSigner_iff c metas signers ix progId hB.1 hB.2.1 hB.2.2 hk hNonDup).mp hne, hs'⟩

/-- Variant of `requireSigner_mem_signers_of_serializeTx` deriving `isDup = false` from `nonDupMarker`. -/
theorem requireSigner_mem_signers_of_marker
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    {k : Nat} (hk : k < metas.length)
    (hMark : s.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) = ABI.nonDupMarker)
    {err : UInt64}
    (hReq : requireSigner (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) err s = .ok () s') :
    (metas[k]'hk).key ∈ signers ∧ s' = s :=
  requireSigner_mem_signers_of_serializeTx hB hMem hk
    (nonDup_of_marker_on_validInput (validSerializedInput_of_mem_eq hMem (hB.valid_input progId))
      (by rw [txAccSpecs_length]; exact hk) hMark) hReq

/-- **Generic `requireWritable` → `metaIsWritable metas key = true` on `serializeTx` / `serializeTxWithCpi`**. -/
theorem requireWritable_metaIsWritable_of_serializeTx
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    {k : Nat} (hk : k < metas.length)
    (hNonDup : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {err : UInt64}
    (hReq : requireWritable (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) err s = .ok () s') :
    metaIsWritable metas (metas[k]'hk).key = true ∧ s' = s := by
  rcases (requireWritable_ok_iff _ err s s').mp hReq with ⟨hne, hs'⟩
  have hEq : s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsWritableOffset) =
      (serializeTx c metas signers ix progId).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsWritableOffset) := congrFun hMem _
  rw [hEq] at hne
  exact ⟨(serializeTx_isWritable_iff c metas signers ix progId hB hk hNonDup).mp hne, hs'⟩

/-- Variant of `requireWritable_metaIsWritable_of_serializeTx` deriving `isDup = false` from `nonDupMarker`. -/
theorem requireWritable_metaIsWritable_of_marker
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    {k : Nat} (hk : k < metas.length)
    (hMark : s.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) = ABI.nonDupMarker)
    {err : UInt64}
    (hReq : requireWritable (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) err s = .ok () s') :
    metaIsWritable metas (metas[k]'hk).key = true ∧ s' = s :=
  requireWritable_metaIsWritable_of_serializeTx hB hMem hk
    (nonDup_of_marker_on_validInput (validSerializedInput_of_mem_eq hMem (hB.valid_input progId))
      (by rw [txAccSpecs_length]; exact hk) hMark) hReq

/-- **`commitTx_committed_slot_disjoint` (Generic)**:
    ANY two distinct non-duplicate slots `j ≠ i` under `AgaveTxBounds` have strictly distinct
    pubkeys AND strictly disjoint serialized memory slots (`spansDisjoint`, including realloc padding)! -/
theorem commitTx_committed_slot_disjoint
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : j ≠ i)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    (metas[j]'hj).key ≠ (metas[i]'hi).key ∧
    spansDisjoint
      (accPtr ACC_MEM_LO specs j) (specs[j]'(by rw [txAccSpecs_length]; exact hj)).stride
      (accPtr ACC_MEM_LO specs i) (specs[i]'(by rw [txAccSpecs_length]; exact hi)).stride := by
  have hv := hB.valid_input progId
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  exact ⟨txAccSpecs_nonDup_key_ne c metas signers hj hi hne hndj hndi,
    hv.slots_disjoint (hLenS ▸ hj) (hLenS ▸ hi) hne⟩

/-! ===========================================================================
    SECTION 3: GENERIC `CPI.*` & `defaultCpiHandler` SPECS (W7)
    =========================================================================== -/

theorem isSplTokenV1Inv_iff_readPubkey (s : SvmState) (inv : CpiInvocation) :
    isSplTokenV1Inv s.mem inv ↔ readPubkey s inv.progKeyPtr = splTokenProgId := by
  unfold isSplTokenV1Inv readPubkey splTokenProgId
  simp only [memReadU64_eq_readU64, Pubkey.mk.injEq]

theorem isSystemProgInv_iff_readPubkey (s : SvmState) (inv : CpiInvocation) :
    isSystemProgInv s.mem inv ↔ readPubkey s inv.progKeyPtr = systemProgId :=
  memIsZero32_iff_readPubkey s inv.progKeyPtr

theorem isProgInv_iff_readPubkey (progId : Pubkey) (s : SvmState) (inv : CpiInvocation) :
    isProgInv progId s.mem inv ↔ readPubkey s inv.progKeyPtr = progId := by
  rcases progId with ⟨w0, w1, w2, w3⟩
  unfold isProgInv readPubkey
  simp only [memReadU64_eq_readU64, Pubkey.mk.injEq]

theorem u32_byte0 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24).toUInt8 = b0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

/-- Exact unpack of `sysInvokeSignedC ... s = .ok 0 s'`. -/
theorem sysInvokeSignedC_ok0_elim
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    ixPtr ≠ 0 ∧ infosLen ≤ 255 ∧ cpiPrivilegesValid s.mem inv = true ∧
    ∃ proposedMem : UInt64 → UInt8,
      s.cpiHandler s.mem inv = (0, proposedMem) ∧
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable s.mem proposedMem inv a then proposedMem a else s.mem a) := by
  unfold sysInvokeSignedC at h
  by_cases hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = true
  · simp -zeta only [hBad, ↓reduceIte] at h; cases h
  · simp -zeta only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBad
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    by_cases hPriv : (!cpiPrivilegesValid s.mem inv) = true
    · simp only [inv, hPriv, ↓reduceIte] at h; cases h
    · simp only [inv, hPriv, Bool.false_eq_true, ↓reduceIte] at h
      have hPrivT : cpiPrivilegesValid s.mem inv = true := by
        cases hpv : cpiPrivilegesValid s.mem inv <;> simp [hpv] at hPriv ⊢
      cases hCall : s.cpiHandler s.mem inv with
      | mk rc proposedMem =>
        simp only [inv, hCall] at h
        by_cases hRcNe : (rc != 0) = true
        · simp only [hRcNe, ↓reduceIte] at h; injection h with hRc0 _; rw [hRc0] at hRcNe; cases hRcNe
        · simp only [hRcNe, Bool.false_eq_true, ↓reduceIte] at h
          have hRc0 : rc = 0 := by
            by_cases hr : rc = 0
            · exact hr
            · exact absurd (by simp [bne_iff_ne, hr]) hRcNe
          subst hRc0
          by_cases hOv : (s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos < s.txDataAllocated ||
              s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos > MAX_TX_DATA_ALLOC) = true
          · simp only [inv, hOv, ↓reduceIte] at h; cases h
          · simp only [inv, hOv, Bool.false_eq_true, ↓reduceIte] at h
            injection h with _ hs'
            refine ⟨hBad.1.1, UInt64.not_lt.mp hBad.2, hPrivT, proposedMem, hCall,
              by rw [← hs'], by rw [← hs'], by rw [← hs'], by rw [← hs'], fun a => ?_⟩
            rw [← hs']; dsimp only; rw [filterMap_any_contains_eq_cpiAddrWritable]; rfl

/-- Universal frame lift through `sysInvokeSignedC`: if `proposedMem x = s.mem x`, then `s'.mem x = s.mem x`. -/
theorem sysInvokeSignedC_mem_eq_of_proposed_eq
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    {x : UInt64}
    (hProp : ∀ proposedMem,
      s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated) = (0, proposedMem) →
      proposedMem x = s.mem x) :
    s'.mem x = s.mem x := by
  obtain ⟨_, _, _, proposedMem, hCall, _, _, _, _, hMem⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen s s' h
  rw [hMem x]; split
  · exact hProp proposedMem hCall
  · rfl

/-- Handler-swap lemma for `sysInvokeSignedC`. -/
theorem sysInvokeSignedC_swap_handler
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (h2 : VerifyCpiHandler)
    (hAgree : s.cpiHandler s.mem
        (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated) =
      h2 s.mem
        (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated))
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen { s with cpiHandler := h2 } =
      .ok rc { s' with cpiHandler := h2 } := by
  unfold sysInvokeSignedC at h ⊢
  by_cases hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = true
  · simp only [hBad, ↓reduceIte] at h ⊢; cases h; rfl
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    by_cases hPriv : (!cpiPrivilegesValid s.mem inv) = true
    · simp only [inv, hPriv, ↓reduceIte] at h ⊢; cases h; rfl
    · simp only [inv, hPriv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hCall : s.cpiHandler s.mem inv with
      | mk rc0 proposedMem =>
        have hCall2 : h2 s.mem inv = (rc0, proposedMem) := hAgree.symm.trans hCall
        simp only [inv, hCall, hCall2] at h ⊢
        by_cases hRcNe : (rc0 != 0) = true
        · simp only [hRcNe, ↓reduceIte] at h ⊢; cases h; rfl
        · simp only [hRcNe, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hOv : (s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos < s.txDataAllocated ||
              s.txDataAllocated + cpiTotalDataIncrease s.mem proposedMem inv inv.infos > MAX_TX_DATA_ALLOC) = true
          · simp only [inv, hOv, ↓reduceIte] at h ⊢; cases h; rfl
          · simp only [inv, hOv, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; rfl

theorem cpiMetaAllowsWrite_of_calleeWritable (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (idx : Nat) (info : CpiAccountInfo)
    (h : cpiCalleeIsWritable mem inv idx info = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at h; unfold cpiMetaAllowsWrite
  split at h
  · cases h
  · rename_i hok; simp only [hok, Bool.false_eq_true, ↓reduceIte]
    cases hm : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => rw [hm] at h; cases h
    | some m => rw [hm] at h; exact List.any_eq_true.mpr ⟨m, List.mem_of_getElem? hm, h⟩

theorem cpiAddrWritable_of_owned_data (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ inv.infos) (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true)
    (hNWLen : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hIn : a - info.dataPtr < info.dataLen) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf
  simp only [hWrt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwn, CpiWriteWindow.contains]
  have hLe : info.dataLen ≤
      (if memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen then
        if memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
          memReadU64 proposedMem (info.infoPtr + 16)
        else info.dataLen + MAX_PERMITTED_DATA_INCREASE
      else info.dataLen) := by
    split
    · rename_i hgt; split
      · exact UInt64.le_of_lt hgt
      · exact UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hNWLen]; omega)
    · exact UInt64.le_refl _
  simp [UInt64.lt_of_lt_of_le hIn hLe]

theorem cpiAddrWritable_of_owned_dataLen (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (a : UInt64)
    (hMem : info ∈ inv.infos) (hWrt : cpiMetaAllowsWrite origMem inv info = true)
    (hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr = true)
    (hIn : a - (info.lamportsPtr + 8) < 8) :
    cpiAddrWritable origMem proposedMem inv a = true := by
  unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf; simp [hWrt, hOwn, CpiWriteWindow.contains, hIn]

/-- Exact spec & 10-byte write footprint of `CPI.writeMeta`. -/
theorem writeMeta_ok_spec (metaPtr : Ptr) (acc : AccountView) (w sg : UInt8) (s s' : SvmState)
    (hNW : metaPtr.toNat + 16 ≤ 2 ^ 64) (h : CPI.writeMeta metaPtr acc w sg s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 metaPtr = AccountView.keyPtr acc ∧ s'.mem (metaPtr + 8) = w ∧ s'.mem (metaPtr + 9) = sg ∧
    (∀ x : UInt64, ¬ inSpanNat metaPtr 10 x → s'.mem x = s.mem x) := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h9 : (9 : UInt64).toNat = 9 := rfl
  have hp8 : (metaPtr + 8).toNat = metaPtr.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp9 : (metaPtr + 9).toNat = metaPtr.toNat + 9 := by rw [u64_add_toNat_noWrap (by omega), h9]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hR : (((s.writeU64 (metaPtr + 0) acc.keyPtr).writeU8 (metaPtr + 8) w).writeU8 (metaPtr + 9) sg).readU64 metaPtr =
        (s.writeU64 (metaPtr + 0) acc.keyPtr).readU64 metaPtr :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        rw [mem_writeU8_ne _ _ _ _ (fun heq => by subst heq; omega),
            mem_writeU8_ne _ _ _ _ (fun heq => by subst heq; omega)]
    rw [hR, u64_add_0, SvmState.readU64_writeU64_same]
  · rw [mem_writeU8_ne _ _ _ _ (fun heq => by have := congrArg UInt64.toNat heq; omega), mem_writeU8_same]
  · exact mem_writeU8_same _ _ _
  · intro x hx
    rw [mem_writeU8_ne _ _ _ _ (fun heq => hx ⟨by rw [heq, hp9]; omega, by rw [heq, hp9]; omega⟩),
        mem_writeU8_ne _ _ _ _ (fun heq => hx ⟨by rw [heq, hp8]; omega, by rw [heq, hp8]; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [u64_add_0]; omega)
          (fun hin => by rw [u64_add_0] at hin; exact hx ⟨hin.1, by have := hin.2; omega⟩)]

/-- Exact spec & 40-byte write footprint of `CPI.writeInstruction`. -/
theorem writeInstruction_ok_spec (ixPtr pk mp nm dp dl : UInt64) (s s' : SvmState)
    (hNW : ixPtr.toNat + 40 ≤ 2 ^ 64) (h : CPI.writeInstruction ixPtr pk mp nm dp dl s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 ixPtr = pk ∧ s'.readU64 (ixPtr + 8) = mp ∧ s'.readU64 (ixPtr + 16) = nm ∧
    s'.readU64 (ixPtr + 24) = dp ∧ s'.readU64 (ixPtr + 32) = dl ∧
    (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → s'.mem x = s.mem x) := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hp8  : (ixPtr + 8).toNat  = ixPtr.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp16 : (ixPtr + 16).toNat = ixPtr.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hp24 : (ixPtr + 24).toNat = ixPtr.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have hp32 : (ixPtr + 32).toNat = ixPtr.toNat + 32 := by rw [u64_add_toNat_noWrap (by omega), h32]
  have hD : ∀ a b : UInt64, a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat → spansDisjoint a 8 b 8 :=
    fun a b hab => by unfold spansDisjoint; rw [h8]; exact hab
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        u64_add_0, SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD _ _ (by omega)),
        SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
  · intro x hx
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; omega⟩),
        mem_writeU64_outside_span _ _ _ _ (by rw [u64_add_0]; omega)
          (fun hin => by rw [u64_add_0] at hin; exact hx ⟨hin.1, by have := hin.2; omega⟩)]

/-- Exact spec & 51-byte write footprint of `CPI.writeAccountInfo`. -/
theorem writeAccountInfo_ok_spec (infoPtr : Ptr) (acc : AccountView) (s s' : SvmState)
    (hNW : infoPtr.toNat + 56 ≤ 2 ^ 64) (h : CPI.writeAccountInfo infoPtr acc s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.readU64 infoPtr = AccountView.keyPtr acc ∧
    s'.readU64 (infoPtr + 8) = acc + ABI.accLamportsOffset ∧
    s'.readU64 (infoPtr + 16) = s.readU64 (acc + ABI.accDataLenOffset) ∧
    s'.readU64 (infoPtr + 24) = AccountView.dataPtr acc ∧
    s'.readU64 (infoPtr + 32) = AccountView.ownerPtr acc ∧
    s'.mem (infoPtr + 48) = s.mem (acc + ABI.accIsSignerOffset) ∧
    s'.mem (infoPtr + 49) = s.mem (acc + ABI.accIsWritableOffset) ∧
    (∀ x : UInt64, ¬ inSpanNat infoPtr 51 x → s'.mem x = s.mem x) := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h
  have hP : ∀ c : UInt64, c.toNat ≤ 50 → (infoPtr + c).toNat = infoPtr.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hU8 : ∀ (st : SvmState) (p q : UInt64) (v : UInt8), p.toNat + 8 ≤ 2 ^ 64 →
      (q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) → (st.writeU8 q v).readU64 p = st.readU64 p :=
    fun st p q v hp hne => readU64_eq_of_memEqRange hp fun x hx =>
      mem_writeU8_ne st q x v (fun heq => by subst heq; unfold inSpan at hx; omega)
  have hU64 : ∀ (st : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st.writeU64 q v).readU64 p = st.readU64 p :=
    fun st p q v hp hq hd => readU64_writeU64_disjoint_span st q p v hq hp (by unfold spansDisjoint; rw [h8]; exact hd.symm)
  have hF8 : ∀ (st : SvmState) (c : UInt64) (v : UInt8) (x : UInt64), c.toNat < 51 →
      ¬ inSpanNat infoPtr 51 x → (st.writeU8 (infoPtr + c) v).mem x = st.mem x :=
    fun st c v x hc hx => mem_writeU8_ne st _ x v fun heq => hx ⟨by rw [heq, hP c (by omega)]; omega, by rw [heq, hP c (by omega)]; omega⟩
  have hF64 : ∀ (st : SvmState) (c v x : UInt64), c.toNat + 8 ≤ 51 →
      ¬ inSpanNat infoPtr 51 x → (st.writeU64 (infoPtr + c) v).mem x = st.mem x :=
    fun st c v x hc hx => mem_writeU64_outside_span st _ x v (by rw [hP c (by omega)]; omega)
      fun hin => hx ⟨by have := hin.1; rw [hP c (by omega)] at this; omega, by have := hin.2; rw [hP c (by omega)] at this; omega⟩
  have h48 := hP 48 (by decide); have h49 := hP 49 (by decide); have h50 := hP 50 (by decide)
  have h40 := hP 40 (by decide); have h32 := hP 32 (by decide); have h24 := hP 24 (by decide)
  have h16 := hP 16 (by decide); have hp8 := hP 8 (by decide)
  have c8 : (8 : UInt64).toNat = 8 := rfl; have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl; have c32 : (32 : UInt64).toNat = 32 := rfl
  have c40 : (40 : UInt64).toNat = 40 := rfl; have c48 : (48 : UInt64).toNat = 48 := rfl
  have c49 : (49 : UInt64).toNat = 49 := rfl; have c50 : (50 : UInt64).toNat = 50 := rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), hU64 _ _ _ _ (by omega) (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), hU64 _ _ _ _ (by omega) (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), u64_add_0, SvmState.readU64_writeU64_same]
  · rw [hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), hU64 _ _ _ _ (by omega) (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), hU64 _ _ _ _ (by omega) (by omega) (by omega),
        SvmState.readU64_writeU64_same]
  · rw [hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), hU64 _ _ _ _ (by omega) (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), hU64 _ _ _ _ (by omega) (by omega) (by omega),
        SvmState.readU64_writeU64_same]
  · rw [hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega), hU8 _ _ _ _ (by omega) (by omega),
        hU64 _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [mem_writeU8_ne _ _ _ _ (fun heq => by have := congrArg UInt64.toNat heq; omega),
        mem_writeU8_ne _ _ _ _ (fun heq => by have := congrArg UInt64.toNat heq; omega), mem_writeU8_same]; rfl
  · rw [mem_writeU8_ne _ _ _ _ (fun heq => by have := congrArg UInt64.toNat heq; omega), mem_writeU8_same]; rfl
  · intro x hx
    rw [hF8 _ 50 _ x (by decide) hx, hF8 _ 49 _ x (by decide) hx, hF8 _ 48 _ x (by decide) hx,
        hF64 _ 40 _ x (by decide) hx, hF64 _ 32 _ x (by decide) hx, hF64 _ 24 _ x (by decide) hx,
        hF64 _ 16 _ x (by decide) hx, hF64 _ 8 _ x (by decide) hx, hF64 _ 0 _ x (by decide) hx]

theorem WritesWithin.cpiWriteMeta (metaPtr : Ptr) (acc : AccountView) (w sg : UInt8)
    (hNW : metaPtr.toNat + 16 ≤ 2 ^ 64) :
    WritesWithin (inSpanNat metaPtr 10) (CPI.writeMeta metaPtr acc w sg) :=
  fun s u s' h => by cases u; exact (writeMeta_ok_spec metaPtr acc w sg s s' hNW h).2.2.2.2.2.2.2

theorem WritesWithin.cpiWriteInstruction (ixPtr pk mp nm dp dl : UInt64)
    (hNW : ixPtr.toNat + 40 ≤ 2 ^ 64) :
    WritesWithin (inSpanNat ixPtr 40) (CPI.writeInstruction ixPtr pk mp nm dp dl) :=
  fun s u s' h => by cases u; exact (writeInstruction_ok_spec ixPtr pk mp nm dp dl s s' hNW h).2.2.2.2.2.2.2.2.2

theorem WritesWithin.cpiWriteAccountInfo (infoPtr : Ptr) (acc : AccountView)
    (hNW : infoPtr.toNat + 56 ≤ 2 ^ 64) :
    WritesWithin (inSpanNat infoPtr 51) (CPI.writeAccountInfo infoPtr acc) :=
  fun s u s' h => by cases u; exact (writeAccountInfo_ok_spec infoPtr acc s s' hNW h).2.2.2.2.2.2.2.2.2.2.2

/-! #### Shared SPL Token v1 Transfer Core (`splTransferStep` — unified for Op 3 & Op 12!) -/

private theorem isSplTokenV1Inv_flags {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isSplTokenV1Inv mem inv) :
    ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false ∧
    (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
     memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
     memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
     memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩; rw [hw0, hw1, hw2, hw3]; exact ⟨by decide, by decide⟩

/-- Definitionally identical to `execSplTransfer` inside `defaultCpiHandler`. -/
private def splTransferStep (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst auth : CpiAccountInfo) (srcIdx dstIdx authIdx : Nat) (amt : UInt64) :
    UInt64 × (UInt64 → UInt8) :=
  let validAccs :=
    cpiCalleeIsWritable mem inv srcIdx src && cpiCalleeIsWritable mem inv dstIdx dst &&
    cpiCalleeIsSigner mem inv authIdx auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
    memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
    mem (src.dataPtr + 108) == 1 && mem (dst.dataPtr + 108) == 1 && memEq32 mem src.dataPtr dst.dataPtr
  if !validAccs then (1, mem)
  else
    let srcIsNative := memReadU32 mem (src.dataPtr + 109) != 0
    let dstIsNative := memReadU32 mem (dst.dataPtr + 109) != 0
    if srcIsNative != dstIsNative then (1, mem)
    else
      let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
      let delOpt := memReadU32 mem (src.dataPtr + 72)
      let delAmt := memReadU64 mem (src.dataPtr + 121)
      let isDelegate := !isOwner && delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && delAmt ≥ amt
      if !isOwner && !isDelegate then (1, mem)
      else
        let srcAmt := memReadU64 mem (src.dataPtr + 64)
        if srcAmt < amt then (1, mem)
        else if memEq32 mem src.keyPtr dst.keyPtr then (0, mem)
        else
          let m0 :=
            if isDelegate then
              let newDel := delAmt - amt
              let md := memWriteU64 mem (src.dataPtr + 121) newDel
              if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
            else mem
          let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
          let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
          if dstAmt + amt < dstAmt then (1, mem)
          else
            let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
            if srcIsNative then
              let srcLam := memReadU64 m2 src.lamportsPtr
              let dstLam := memReadU64 m2 dst.lamportsPtr
              if srcLam < amt || dstLam + amt < dstLam then (1, mem)
              else
                let m3 := memWriteU64 m2 src.lamportsPtr (srcLam - amt)
                (0, memWriteU64 m3 dst.lamportsPtr (dstLam + amt))
            else (0, m2)

private theorem splTransferStep_ok
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src dst auth : CpiAccountInfo} {srcIdx dstIdx authIdx : Nat} {amt : UInt64}
    (hOk : splTransferStep mem inv src dst auth srcIdx dstIdx authIdx amt = (0, mem')) :
    cpiCalleeIsWritable mem inv srcIdx src = true ∧
    cpiCalleeIsWritable mem inv dstIdx dst = true ∧
    cpiCalleeIsSigner mem inv authIdx auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    memEq32 mem src.dataPtr dst.dataPtr = true ∧
    ((memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0)) ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memEq32 mem src.keyPtr dst.keyPtr = true → mem' = mem) ∧
    ((src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      src.lamportsPtr.toNat + 8 ≤ 2 ^ 64 → dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 → memReadU32 mem (src.dataPtr + 109) = 0 →
      (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        mem' x = mem x) ∧
    (memEq32 mem src.keyPtr dst.keyPtr = false → memReadU32 mem (src.dataPtr + 109) = 0 →
      spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 →
      (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        mem' x = mem x) := by
  unfold splTransferStep at hOk; dsimp only at hOk
  by_cases hVABad : (!(cpiCalleeIsWritable mem inv srcIdx src && cpiCalleeIsWritable mem inv dstIdx dst &&
      cpiCalleeIsSigner mem inv authIdx auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
      (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
      memEq32 mem src.dataPtr dst.dataPtr)) = true
  · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
  · simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
    have hVA : (cpiCalleeIsWritable mem inv srcIdx src && cpiCalleeIsWritable mem inv dstIdx dst &&
        cpiCalleeIsSigner mem inv authIdx auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
        memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
        (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
        memEq32 mem src.dataPtr dst.dataPtr) = true := by
      cases hq : (cpiCalleeIsWritable mem inv srcIdx src && cpiCalleeIsWritable mem inv dstIdx dst &&
          cpiCalleeIsSigner mem inv authIdx auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr) <;> simp [hq] at hVABad ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hVA
    rcases hVA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hWS, hWD⟩, hSA⟩, hSrcOwn⟩, hDstOwn⟩, hSrcSz⟩, hDstSz⟩, hSrcSt⟩, hDstSt⟩, hMintEq⟩
    by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
    · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
    · simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
      have hNatEq : (memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0) := by
        cases ha : (memReadU32 mem (src.dataPtr + 109) != 0) <;>
        cases hb : (memReadU32 mem (dst.dataPtr + 109) != 0) <;> simp [ha, hb] at hNatMis ⊢
      by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
          !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
            memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt))) = true
      · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
      · simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
        have hAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1 := by
          by_cases ho : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
          · exact Or.inl ho
          · right
            have hoF : memEq32 mem (src.dataPtr + 32) auth.keyPtr = false := by
              cases hq : memEq32 mem (src.dataPtr + 32) auth.keyPtr <;> simp [hq] at ho ⊢
            simp only [hoF, Bool.not_false, Bool.true_and, Bool.not_eq_true'] at hNoAuth
            have hDelT : ((memReadU32 mem (src.dataPtr + 72) == 1) &&
                memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)) = true := by
              cases hd : ((memReadU32 mem (src.dataPtr + 72) == 1) &&
                  memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt))
              · exact absurd hd hNoAuth
              · rfl
            simp only [Bool.and_eq_true] at hDelT; exact beq_iff_eq.mp hDelT.1.1
        by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < amt
        · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
        · simp only [hLowBal, ↓reduceIte] at hOk
          have hBalLe : amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat :=
            UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hLowBal)
          refine ⟨hWS, hWD, hSA, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hSrcSt, hDstSt, hMintEq, hNatEq, hAuth, hBalLe,
            ?_, ?_, ?_, ?_⟩
          · intro hSelf; simp only [hSelf, ↓reduceIte] at hOk; cases hOk; rfl
          · intro hSrcDNW hDstDNW hSrcLNW hDstLNW
            by_cases hSelf : memEq32 mem src.keyPtr dst.keyPtr = true
            · simp only [hSelf, ↓reduceIte] at hOk; cases hOk; intro _ _ _ _ _; rfl
            · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hOk
              have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl
              have h65 : (65 : UInt64).toNat = 65 := rfl
              have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
              have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
              have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
                rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
              have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by
                rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]; omega
              let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
                (memReadU32 mem (src.dataPtr + 72) == 1) &&
                memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
              let m0 := if isDel then
                  let newDel := memReadU64 mem (src.dataPtr + 121) - amt
                  let md := memWriteU64 mem (src.dataPtr + 121) newDel
                  if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
                else mem
              let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
              let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
              let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
              change (if dstAmt + amt < dstAmt then (1, mem)
                else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
                  if (decide (memReadU64 m2 src.lamportsPtr < amt) ||
                      decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
                  else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt))
                    dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
                else (0, m2)) = (0, mem') at hOk
              by_cases hOv : dstAmt + amt < dstAmt
              · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
              · simp -zeta only [hOv, ↓reduceIte] at hOk
                have hM2Frame : ∀ x, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x → m2 x = mem x := by
                  intro x hxS hxD
                  have hx8 : ¬ inSpan (src.dataPtr + 64) 8 x := fun hin => hxS <| by unfold inSpan at hin ⊢; omega
                  dsimp only [m2, m1]
                  rw [memWriteU64_outside _ (dst.dataPtr + 64) x _ hDstDNW hxD,
                      memWriteU64_outside _ (src.dataPtr + 64) x _ (by omega) hx8]
                  dsimp only [m0]; split
                  · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hxS <| by
                      unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
                    have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => hxS <| by
                      unfold inSpanNat at hin; unfold inSpan; rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin; omega
                    split
                    · rw [memZeroBytes_outside _ _ x 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
                    · exact memWriteU64_outside mem _ x _ h121NW hx121
                  · rfl
                by_cases hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true
                · simp -zeta only [hNat, ↓reduceIte] at hOk
                  by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
                      decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
                  · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
                  · simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with _ hm; subst hm
                    intro x hxS hxD hxSL hxDL
                    rw [memWriteU64_outside _ dst.lamportsPtr x _ hDstLNW hxDL,
                        memWriteU64_outside _ src.lamportsPtr x _ hSrcLNW hxSL]
                    exact hM2Frame x hxS hxD
                · simp -zeta only [hNat, Bool.false_eq_true, ↓reduceIte] at hOk
                  injection hOk with _ hm; subst hm
                  intro x hxS hxD _ _; exact hM2Frame x hxS hxD
          · intro hDel0 hNonNat hSrcNW hDstNW
            have hOwnT : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true := by
              rcases hAuth with ho | hd
              · exact ho
              · rw [hDel0] at hd; cases hd
            refine ⟨hOwnT, ?_⟩
            have hNatF : (memReadU32 mem (src.dataPtr + 109) != 0) = false := by rw [hNonNat]; rfl
            simp only [hDel0, hNatF, show ((0 : UInt32) == 1) = false by decide,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hSelf : memEq32 mem src.keyPtr dst.keyPtr = true
            · simp only [hSelf, ↓reduceIte] at hOk; cases hOk; intro _ _ _; rfl
            · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases hOv : memReadU64 (memWriteU64 mem (src.dataPtr + 64)
                  (memReadU64 mem (src.dataPtr + 64) - amt)) (dst.dataPtr + 64) + amt <
                  memReadU64 (memWriteU64 mem (src.dataPtr + 64)
                    (memReadU64 mem (src.dataPtr + 64) - amt)) (dst.dataPtr + 64)
              · simp only [hOv, ↓reduceIte] at hOk; cases hOk
              · simp only [hOv, ↓reduceIte] at hOk; injection hOk with _ hm; subst hm
                intro x hxS hxD
                rw [memWriteU64_outside _ (dst.dataPtr + 64) x _ hDstNW hxD,
                    memWriteU64_outside mem (src.dataPtr + 64) x _ hSrcNW hxS]
          · intro hNotSelf hNonNat hDisj hSrcNW hDstNW
            have hNatF : (memReadU32 mem (src.dataPtr + 109) != 0) = false := by rw [hNonNat]; rfl
            simp only [hNotSelf, hNatF, Bool.false_eq_true, ↓reduceIte] at hOk
            let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
              (memReadU32 mem (src.dataPtr + 72) == 1) &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
            let m0 := if isDel then
                let newDel := memReadU64 mem (src.dataPtr + 121) - amt
                let md := memWriteU64 mem (src.dataPtr + 121) newDel
                if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
              else mem
            let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
            change (if memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64) then (1, mem)
              else (0, memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt))) = (0, mem') at hOk
            by_cases hOv : memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64)
            · simp only [hOv, ↓reduceIte] at hOk; cases hOk
            · simp only [hOv, ↓reduceIte] at hOk; injection hOk with _ hm; subst hm
              have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl
              have h65 : (65 : UInt64).toNat = 65 := rfl
              have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
              have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
              have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by
                rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]; omega
              have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
                rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
              have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := by
                intro x hx; dsimp only [m0]; split
                · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hx <| by
                    unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
                  have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => hx <| by
                    unfold inSpanNat at hin; unfold inSpan; rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin; omega
                  split
                  · rw [memZeroBytes_outside _ _ _ 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
                  · exact memWriteU64_outside mem _ x _ h121NW hx121
                · rfl
              have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
                unfold spansDisjoint at hDisj ⊢
                rcases hDisj with h12 | h21
                · left; omega
                · right; omega
              have hDstEq : memReadU64 m1 (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) := by
                rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstNW hSubDisj]
                exact readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m0 })
                  (s2 := { SvmState.empty with mem := mem }) hDstNW
                  (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisj hx))
              refine ⟨by rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv),
                by rw [memReadU64_writeU64_disjoint m1 (dst.dataPtr + 64) (src.dataPtr + 64) _
                        hDstNW (by omega) (spansDisjoint_symm hSubDisj), memReadU64_writeU64_same],
                by rw [memReadU64_writeU64_same, hDstEq], fun x hxSrc hxDst => ?_⟩
              have hxSrc8 : ¬ inSpan (src.dataPtr + 64) 8 x := fun hin => hxSrc <| by unfold inSpan at hin ⊢; omega
              rw [memWriteU64_outside m1 (dst.dataPtr + 64) x _ hDstNW hxDst]
              dsimp only [m1]
              rw [memWriteU64_outside m0 (src.dataPtr + 64) x _ (by omega) hxSrc8, hm0_out x hxSrc]

theorem cpiSignedBySeeds_eq_false_of_zero (mem : UInt64 → UInt8) (callerProgId : List UInt8)
    (keyPtr seedsPtr : UInt64) :
    cpiSignedBySeeds mem callerProgId keyPtr seedsPtr 0 = false := by
  unfold cpiSignedBySeeds; simp

theorem cpiCalleeIsSigner_eq_false_of_no_auth (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (idx : Nat) (info : CpiAccountInfo)
    (hNoSig : info.isSigner = false)
    (hNoSeeds : cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = false) :
    cpiCalleeIsSigner mem inv idx info = false := by
  unfold cpiCalleeIsSigner; split
  · rfl
  · simp only [hNoSig, hNoSeeds, Bool.or_self]
    cases (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? <;> simp

theorem cpiCalleeIsSigner_eq_false_of_metas_no_signer (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNoMetaSig : ∀ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat, m.isSigner = false) :
    ∀ idx info, cpiCalleeIsSigner mem inv idx info = false := by
  intro idx info; unfold cpiCalleeIsSigner; split
  · rfl
  · cases hm : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => rfl
    | some m => simp [hNoMetaSig m (List.mem_of_getElem? hm)]

private theorem splTransferStep_fails_no_pda_auth
    {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src dst auth : CpiAccountInfo} {srcIdx dstIdx authIdx : Nat} {amt : UInt64}
    (hDel0 : memReadU32 mem (src.dataPtr + 72) = 0)
    (hNoAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true →
      auth.isSigner = false ∧
      (inv.seedsLen = 0 ∨ cpiSignedBySeeds mem inv.callerProgramId auth.keyPtr inv.seedsPtr inv.seedsLen = false)) :
    splTransferStep mem inv src dst auth srcIdx dstIdx authIdx amt = (1, mem) := by
  unfold splTransferStep; dsimp only
  by_cases hOwn : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true
  · rcases hNoAuth hOwn with ⟨hNS, hSeeds⟩
    have hSeedF : cpiSignedBySeeds mem inv.callerProgramId auth.keyPtr inv.seedsPtr inv.seedsLen = false := by
      rcases hSeeds with h0 | hF
      · rw [h0]; exact cpiSignedBySeeds_eq_false_of_zero ..
      · exact hF
    simp [cpiCalleeIsSigner_eq_false_of_no_auth mem inv authIdx auth hNS hSeedF]
  · have hOwnF : memEq32 mem (src.dataPtr + 32) auth.keyPtr = false := by
      cases hq : memEq32 mem (src.dataPtr + 32) auth.keyPtr <;> simp [hq] at hOwn ⊢
    simp [hOwnF, hDel0]

private theorem defaultCpiHandler_splTransfer_eq_step
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {src dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 9) (hOp : mem inv.dataPtr = 3)
    (hInfos : inv.infos = src :: dst :: auth :: rest) :
    defaultCpiHandler mem inv = splTransferStep mem inv src dst auth 0 1 2 (memReadU64 mem (inv.dataPtr + 1)) := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1Inv_flags hProg
  have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (9 : UInt64).toNat = 9 := rfl; omega
  have hLen9 : ¬ (inv.dataLen < 9) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler splTransferStep
  simp only [hNotSys, hIsTok, hLen1, hLen9, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((3 : UInt8) == 3) = true by decide]

private theorem defaultCpiHandler_splTransferChecked_elim_step
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    splTransferStep mem inv src dst auth 0 2 3 (memReadU64 mem (inv.dataPtr + 1)) = (0, mem') := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1Inv_flags hProg
  have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk; exact hOk

/-! #### Public SPL Token v1 `defaultCpiHandler` Specs (Op 3, Op 12, Op 18, Unauthorized/PDA) -/

/-- **Exact SPL Token v1 `Transfer` (op = 3) Spec under `defaultCpiHandler`**:
    Non-native debit/credit, self-transfer 0-mutation, delegate-zero tight 8B frame, and
    general frame leaving every byte outside `src.data[64..129)` & `dst.data[64..72)` untouched. -/
theorem defaultCpiHandler_splTransfer_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 9) (hOp : mem inv.dataPtr = 3)
    (hInfos : inv.infos = src :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 1 dst = true ∧
    cpiCalleeIsSigner mem inv 2 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    memEq32 mem src.dataPtr dst.dataPtr = true ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memEq32 mem src.keyPtr dst.keyPtr = true → mem' = mem) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 → memReadU32 mem (src.dataPtr + 109) = 0 →
      (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x → mem' x = mem x) ∧
    (memEq32 mem src.keyPtr dst.keyPtr = false → memReadU32 mem (src.dataPtr + 109) = 0 →
      spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 →
      (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x → mem' x = mem x) := by
  rw [defaultCpiHandler_splTransfer_eq_step hProg hLen hOp hInfos] at hOk
  rcases splTransferStep_ok hOk with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h11, h12, h13, _, h14, h15⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- **Tight Non-Native `delOpt = 0` Frame for SPL `TransferChecked` (op = 12)**. -/
theorem defaultCpiHandler_splTransferChecked_delZero_frame
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hDel0 : memReadU32 mem (src.dataPtr + 72) = 0)
    (hNonNat : memReadU32 mem (src.dataPtr + 109) = 0)
    (hSrcNW : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hDstNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64) :
    memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x → mem' x = mem x) :=
  (splTransferStep_ok (defaultCpiHandler_splTransferChecked_elim_step hProg hLen hOp hInfos hOk)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hDel0 hNonNat hSrcNW hDstNW

/-- **General Frame for SPL `TransferChecked` (op = 12)** (valid even for native wSOL & delegated transfers!). -/
theorem defaultCpiHandler_splTransferChecked_general_frame
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    ((memReadU32 mem (src.dataPtr + 109) != 0) = (memReadU32 mem (dst.dataPtr + 109) != 0)) ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hs := splTransferStep_ok (defaultCpiHandler_splTransferChecked_elim_step hProg hLen hOp hInfos hOk)
  exact ⟨hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSrcDNW hDstDNW hSrcLNW hDstLNW⟩

/-- **Exact `memEqOutside` Frame Corollary for SPL `InitializeAccount3` (op = 18)**. -/
theorem defaultCpiHandler_splInitializeAccount3_frame_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 33) (hOp : mem inv.dataPtr = 18)
    (hInfos : inv.infos = acc :: mint :: rest) (hNW : acc.dataPtr.toNat + 165 ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    cpiCalleeIsWritable mem inv 0 acc = true ∧
    memEq32 mem acc.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
    acc.dataLen = 165 ∧ mint.dataLen = 82 ∧
    mem (acc.dataPtr + 108) = 0 ∧ mem (mint.dataPtr + 45) = 1 ∧ mem' (acc.dataPtr + 108) = 1 ∧
    memReadU64 mem' (acc.dataPtr + 64) = 0 ∧ memReadU32 mem' (acc.dataPtr + 72) = 0 ∧
    memReadU32 mem' (acc.dataPtr + 109) = 0 ∧ memEqOutside mem' mem (inSpanNat acc.dataPtr 165) := by
  rcases defaultCpiHandler_splInitializeAccount3_ok mem mem' inv acc mint rest hProg hLen hOp hInfos hOk with
    ⟨hW, hAO, hMO, hAS, hMS, hASt, hMIn, hASt', hRest⟩
  rcases hRest hNW with ⟨hAmt, hDel, hNat, _, _, _, hFr⟩
  exact ⟨hW, hAO, hMO, hAS, hMS, hASt, hMIn, hASt', hAmt, hDel, hNat, hFr⟩

/-- **Unauthorized / Unmatched-PDA Protection for SPL `Transfer` (op = 3)**. -/
theorem defaultCpiHandler_splTransfer_fails_no_pda_auth
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hOp : mem inv.dataPtr = 3)
    (hInfos : inv.infos = src :: dst :: auth :: rest)
    (hDel0 : memReadU32 mem (src.dataPtr + 72) = 0)
    (hNoAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true →
      auth.isSigner = false ∧
      (inv.seedsLen = 0 ∨ cpiSignedBySeeds mem inv.callerProgramId auth.keyPtr inv.seedsPtr inv.seedsLen = false)) :
    defaultCpiHandler mem inv = (1, mem) := by
  by_cases hL9 : inv.dataLen ≥ 9
  · rw [defaultCpiHandler_splTransfer_eq_step hProg hL9 hOp hInfos]
    exact splTransferStep_fails_no_pda_auth hDel0 hNoAuth
  · have ⟨hNotSys, hIsTok⟩ := isSplTokenV1Inv_flags hProg
    have hLt9 : inv.dataLen < 9 := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le fun h => hL9 (UInt64.le_iff_toNat_le.mpr h))
    unfold defaultCpiHandler
    simp only [hNotSys, hIsTok, hOp, hLt9, Bool.false_eq_true, ↓reduceIte,
      show ((3 : UInt8) == 3) = true by decide]
    split <;> rfl

/-- **Unauthorized / Unmatched-PDA Protection for SPL `TransferChecked` (op = 12)**. -/
theorem defaultCpiHandler_splTransferChecked_fails_no_pda_auth
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hDel0 : memReadU32 mem (src.dataPtr + 72) = 0)
    (hNoAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true →
      auth.isSigner = false ∧
      (inv.seedsLen = 0 ∨ cpiSignedBySeeds mem inv.callerProgramId auth.keyPtr inv.seedsPtr inv.seedsLen = false)) :
    defaultCpiHandler mem inv = (1, mem) := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1Inv_flags hProg
  unfold defaultCpiHandler
  simp only [hNotSys, hIsTok, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide]
  by_cases hL1 : inv.dataLen < 1
  · simp [hL1]
  · simp only [hL1, ↓reduceIte]
    by_cases hL10 : inv.dataLen < 10
    · simp [hL10]
    · simp only [hL10, ↓reduceIte]
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp [hMintBad]
      · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte]
        exact splTransferStep_fails_no_pda_auth hDel0 hNoAuth

/-- **Ed25519 Off-Curve PDA Protection Corollary (`defaultCpiHandler_splTransferChecked_fails_offCurve_no_seeds`)**:
    If `src.splOwner` is off-curve (`isOffCurve`), all caller signers are on-curve, `delOpt = 0`,
    and `seedsLen = 0` (or `cpiSignedBySeeds = false`), then SPL `TransferChecked` FAILS! -/
theorem defaultCpiHandler_splTransferChecked_fails_offCurve_no_seeds
    (isOffCurve : IsOffCurvePda) (s : SvmState) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv s.mem inv) (hOp : s.mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hDel0 : memReadU32 s.mem (src.dataPtr + 72) = 0)
    (hOff : isOffCurve (readPubkey s (src.dataPtr + 32)))
    (hOnCurveSigners : auth.isSigner = true → ¬ isOffCurve (readPubkey s auth.keyPtr))
    (hSeeds : inv.seedsLen = 0 ∨
      cpiSignedBySeeds s.mem inv.callerProgramId auth.keyPtr inv.seedsPtr inv.seedsLen = false) :
    defaultCpiHandler s.mem inv = (1, s.mem) :=
  defaultCpiHandler_splTransferChecked_fails_no_pda_auth s.mem inv src mint dst auth rest
    hProg hOp hInfos hDel0 fun hEq => by
      have hPkEq := (memEq32_iff_readPubkey s (src.dataPtr + 32) auth.keyPtr).mp hEq
      have hNotSig : auth.isSigner = false := by
        cases hs : auth.isSigner
        · rfl
        · exact absurd (hPkEq ▸ hOff) (hOnCurveSigners hs)
      exact ⟨hNotSig, hSeeds⟩

/-! #### System Program `defaultCpiHandler` Exact Frame Specs (Op 2, Op 8, Op 1) -/

/-- **Exact `memEqOutside` Frame Spec for `SystemProgram::Transfer` (op = 2)**. -/
theorem defaultCpiHandler_systemTransfer_frame_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv) (hLen : inv.dataLen ≥ 12) (hOp : memReadU32 mem inv.dataPtr = 2)
    (hInfos : inv.infos = src :: dst :: rest)
    (hDisj : spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8)
    (hSrcNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 4)
    cpiCalleeIsSigner mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 1 dst = true ∧ src.dataLen = 0 ∧ memIsZero32 mem src.ownerPtr = true ∧
    amt.toNat ≤ (memReadU64 mem src.lamportsPtr).toNat ∧
    (memReadU64 mem dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' src.lamportsPtr = memReadU64 mem src.lamportsPtr - amt ∧
    memReadU64 mem' dst.lamportsPtr = memReadU64 mem dst.lamportsPtr + amt ∧
    memEqOutside mem' mem (fun x => inSpan src.lamportsPtr 8 x ∨ inSpan dst.lamportsPtr 8 x) := by
  rcases defaultCpiHandler_systemTransfer_ok mem mem' inv src dst rest hProg hLen hOp hInfos hOk with
    ⟨hS0, hW0, hW1, hDL, hOwn, hBal, hRest⟩
  rcases hRest hDisj hSrcNW hDstNW with ⟨hOv, hSrc', hDst', hFr⟩
  exact ⟨hS0, hW0, hW1, hDL, hOwn, hBal, hOv, hSrc', hDst', fun x hx =>
    hFr x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2))⟩

/-- **Exact Frame & Signer/Owner Spec for `SystemProgram::Allocate` (op = 8)**. -/
theorem defaultCpiHandler_systemAllocate_frame_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv) (hLen : inv.dataLen ≥ 12) (hOp : memReadU32 mem inv.dataPtr = 8)
    (hInfos : inv.infos = acc :: rest)
    (hInfoNW : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64)
    (hLamNW : (acc.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (hDataNW : acc.dataPtr.toNat + (memReadU64 mem (inv.dataPtr + 4)).toNat ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let space := memReadU64 mem (inv.dataPtr + 4)
    cpiCalleeIsSigner mem inv 0 acc = true ∧ cpiCalleeIsWritable mem inv 0 acc = true ∧
    acc.dataLen = 0 ∧ memIsZero32 mem acc.ownerPtr = true ∧
    space ≤ MAX_PERMITTED_DATA_INCREASE ∧
    inv.txDataAllocated.toNat + space.toNat ≤ MAX_TX_DATA_ALLOC.toNat ∧
    (∀ x, inSpanNat acc.dataPtr space.toNat x → mem' x = 0) ∧
    memEqOutside mem' mem (fun x =>
      inSpan (acc.infoPtr + 16) 8 x ∨ inSpan (acc.lamportsPtr + 8) 8 x ∨ inSpanNat acc.dataPtr space.toNat x) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen12, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hOk
  split at hOk
  · cases hOk
  · rename_i hPre; cases hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, not_or] at hPre
    rcases hPre with ⟨⟨⟨⟨⟨⟨hS0, hW0⟩, hDlen⟩, hOwn⟩, hSpLe⟩, hNoOv⟩, hTxLe⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by cases b <;> simp_all
    have hNoOvNat := (u64_add_ge_self_iff inv.txDataAllocated (memReadU64 mem (inv.dataPtr + 4))).mp (UInt64.not_lt.mp hNoOv)
    have hTxNat : (inv.txDataAllocated + memReadU64 mem (inv.dataPtr + 4)).toNat ≤ MAX_TX_DATA_ALLOC.toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hTxLe)
    rw [u64_add_toNat_noWrap hNoOvNat] at hTxNat
    refine ⟨hBoolT _ hS0, hBoolT _ hW0, Classical.byContradiction hDlen, hBoolT _ hOwn,
      UInt64.not_lt.mp hSpLe, hTxNat, fun x hx => memZeroBytes_inside _ acc.dataPtr x _ hx, fun x hx => ?_⟩
    rw [memZeroBytes_outside _ acc.dataPtr x _ hDataNW (fun h => hx (Or.inr (Or.inr h))),
        memWriteU64_outside _ (acc.lamportsPtr + 8) x _ hLamNW (fun h => hx (Or.inr (Or.inl h))),
        memWriteU64_outside mem (acc.infoPtr + 16) x _ hInfoNW (fun h => hx (Or.inl h))]

/-- **Exact Frame & Signer/Owner Spec for `SystemProgram::Assign` (op = 1)**. -/
theorem defaultCpiHandler_systemAssign_exact_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv) (hLen : inv.dataLen ≥ 36) (hOp : memReadU32 mem inv.dataPtr = 1)
    (hInfos : inv.infos = acc :: rest) (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true ∧ mem' = mem) ∨
    (cpiCalleeIsSigner mem inv 0 acc = true ∧ cpiCalleeIsWritable mem inv 0 acc = true ∧
     memIsZero32 mem acc.ownerPtr = true ∧ memAllZero mem acc.dataPtr acc.dataLen.toNat = true ∧
     (acc.ownerPtr.toNat + 32 ≤ 2 ^ 64 → memEqOutside mem' mem (inSpanNat acc.ownerPtr 32))) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (36 : UInt64).toNat = 36 := rfl; omega
  have hLen36 : ¬ (inv.dataLen < 36) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen36, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide] at hOk
  split at hOk
  · rename_i hSame; cases hOk; exact Or.inl ⟨hSame, rfl⟩
  · split at hOk
    · cases hOk
    · rename_i hPre; cases hOk
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hPre
      rcases hPre with ⟨⟨⟨hS0, hW0⟩, hOwn⟩, hZero⟩
      have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by cases b <;> simp_all
      exact Or.inr ⟨hBoolT _ hS0, hBoolT _ hW0, hBoolT _ hOwn, hBoolT _ hZero,
        fun hNW x hx => memCopyBytes_outside mem acc.ownerPtr (inv.dataPtr + 4) x 32 hNW hx⟩

/-! ===========================================================================
    SECTION 4: GENERIC `CpiPolicy` ZERO-SIGNER & SINGLE-WRITABLE ISOLATION (W2/W7)
    =========================================================================== -/

/-- **THEOREM (`defaultCpiHandler_fails_no_signer_non_assign`)**:
    Under `defaultCpiHandler`, if `mem inv.dataPtr ≠ 1` (not System `Assign` no-op),
    `mem inv.dataPtr ≠ 18` (not SPL `InitializeAccount3` 0-signer op), AND
    `∀ idx info, cpiCalleeIsSigner mem inv idx info = false`, then `defaultCpiHandler mem inv = (1, mem)`! -/
theorem defaultCpiHandler_fails_no_signer_non_assign
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNe1 : mem inv.dataPtr ≠ 1) (hNe18 : mem inv.dataPtr ≠ 18)
    (hNoSig : ∀ idx info, cpiCalleeIsSigner mem inv idx info = false) :
    defaultCpiHandler mem inv = (1, mem) := by
  have hByte0 : (memReadU32 mem inv.dataPtr).toUInt8 = mem inv.dataPtr := by
    unfold memReadU32; exact u32_byte0 _ _ _ _
  have hOpSysNe1 : (memReadU32 mem inv.dataPtr == 1) = false := beq_false_of_ne fun heq => by
    have := congrArg UInt32.toUInt8 heq; rw [hByte0] at this; exact hNe1 this
  have hOpSplNe18 : (mem inv.dataPtr == 18) = false := beq_false_of_ne hNe18
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
  have hExecFail : ∀ src dst auth sI dI aI amt, execSplTransfer src dst auth sI dI aI amt = (1, mem) :=
    fun src dst auth sI dI aI amt => by dsimp only [execSplTransfer]; simp [hNoSig aI auth]
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    cases isSplTokenV1
    · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    · simp -zeta only [↓reduceIte]
      by_cases hLen : inv.dataLen < 1
      · simp -zeta only [hLen, ↓reduceIte]
      · simp -zeta only [hLen, ↓reduceIte]
        by_cases h3 : (opSpl == 3) = true
        · simp -zeta only [h3, ↓reduceIte]
          split
          · rfl
          · cases inv.infos with
            | nil => rfl
            | cons s0 r0 => cases r0 with
              | nil => rfl
              | cons s1 r1 => cases r1 with
                | nil => rfl
                | cons s2 _ => exact hExecFail s0 s1 s2 0 1 2 _
        · simp -zeta only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h12 : (opSpl == 12) = true
          · simp -zeta only [h12, ↓reduceIte]
            split
            · rfl
            · cases inv.infos with
              | nil => rfl
              | cons s0 r0 => cases r0 with
                | nil => rfl
                | cons s1 r1 => cases r1 with
                  | nil => rfl
                  | cons s2 r2 => cases r2 with
                    | nil => rfl
                    | cons s3 _ =>
                      dsimp only; split
                      · rfl
                      · exact hExecFail s0 s2 s3 0 2 3 _
          · simp -zeta only [h12, Bool.false_eq_true, ↓reduceIte]
            by_cases h7 : (opSpl == 7) = true
            · simp -zeta only [h7, ↓reduceIte]
              split
              · rfl
              · cases inv.infos with
                | nil => rfl
                | cons _ r0 => cases r0 with
                  | nil => rfl
                  | cons _ r1 => cases r1 with
                    | nil => rfl
                    | cons s2 _ => simp [hNoSig 2 s2]
            · simp -zeta only [h7, Bool.false_eq_true, ↓reduceIte]
              by_cases h8 : (opSpl == 8) = true
              · simp -zeta only [h8, ↓reduceIte]
                split
                · rfl
                · cases inv.infos with
                  | nil => rfl
                  | cons _ r0 => cases r0 with
                    | nil => rfl
                    | cons _ r1 => cases r1 with
                      | nil => rfl
                      | cons s2 _ => simp [hNoSig 2 s2]
              · simp -zeta only [h8, Bool.false_eq_true, ↓reduceIte]
                have h18 : (opSpl == 18) = false := hOpSplNe18
                simp -zeta only [h18, Bool.false_eq_true, ↓reduceIte]
  · simp -zeta only [↓reduceIte]
    by_cases hLen : inv.dataLen < 4
    · simp -zeta only [hLen, ↓reduceIte]
    · simp -zeta only [hLen, ↓reduceIte]
      by_cases h2 : (opSys == 2) = true
      · simp -zeta only [h2, ↓reduceIte]
        split
        · rfl
        · cases inv.infos with
          | nil => rfl
          | cons s0 r0 => cases r0 with
            | nil => rfl
            | cons _ _ => simp [hNoSig 0 s0]
      · simp -zeta only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h8 : (opSys == 8) = true
        · simp -zeta only [h8, ↓reduceIte]
          split
          · rfl
          · cases inv.infos with
            | nil => rfl
            | cons s0 _ => simp [hNoSig 0 s0]
        · simp -zeta only [h8, Bool.false_eq_true, ↓reduceIte]
          have h1 : (opSys == 1) = false := hOpSysNe1
          simp -zeta only [h1, Bool.false_eq_true, ↓reduceIte]

/-- **MASTER REUSABLE THEOREM (`cpiPolicy_single_writable_no_signer_frame`, W2/W7)**:
    Combines `defaultCpiHandler_fails_no_signer_non_assign` + `cpiPolicy_single_writable_isolation`
    + `sysInvokeSignedC_ok0_elim` into ONE reusable theorem!
    ANY 0-signer external CPI under `CpiPolicy progId h` with 1 writable callee-owned account `acc0`
    and arbitrary read-only accounts proves `calleeProg ≠ splTokenProgId`, `calleeProg ≠ systemProgId`,
    caller stack preserved, and EVERY byte `≥ ACC_MEM_LO` outside `[acc0 + 72, acc0 + 88 + dlen + 10240)`
    is bit-identical! -/
theorem cpiPolicy_single_writable_no_signer_frame
    {progId : Pubkey} {h : VerifyCpiHandler} (hp : CpiPolicy progId h)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {sPre s' : SvmState}
    {calleeProgKeyPtr callerStackHi : Ptr} {acc0 : AccountView} {info0 : CpiAccountInfo}
    (hCpi : sPre.cpiHandler = h)
    (hSys : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen sPre = .ok 0 s')
    (hProgPtr : (decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      sPre.callerProgramId sPre.txDataAllocated).progKeyPtr = calleeProgKeyPtr)
    (hNe1 : sPre.mem (decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      sPre.callerProgramId sPre.txDataAllocated).dataPtr ≠ 1)
    (hNe18 : sPre.mem (decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      sPre.callerProgramId sPre.txDataAllocated).dataPtr ≠ 18)
    (hNoSig : ∀ idx info, cpiCalleeIsSigner sPre.mem
      (decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        sPre.callerProgramId sPre.txDataAllocated) idx info = false)
    (hNotSelf : readPubkey sPre calleeProgKeyPtr ≠ progId)
    (hOnlyWrt : ∀ info ∈ (decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      sPre.callerProgramId sPre.txDataAllocated).infos,
      cpiCalleeIsWritable sPre.mem (decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        sPre.callerProgramId sPre.txDataAllocated) 0 info = true → info = info0)
    (hInfo0Lam : info0.lamportsPtr = acc0 + ABI.accLamportsOffset)
    (hInfo0Dlen : info0.dataLen = sPre.readU64 (acc0 + ABI.accDataLenOffset))
    (hInfo0Data : info0.dataPtr = AccountView.dataPtr acc0)
    (hInfo0Stack : info0.infoPtr.toNat + 24 ≤ callerStackHi.toNat)
    (hStackLo : callerStackHi.toNat ≤ ACC_MEM_LO.toNat)
    (hAcc0Lo : ACC_MEM_LO.toNat ≤ acc0.toNat)
    (hAcc0NW : acc0.toNat + 88 + (sPre.readU64 (acc0 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64) :
    readPubkey sPre calleeProgKeyPtr ≠ splTokenProgId ∧
    readPubkey sPre calleeProgKeyPtr ≠ systemProgId ∧
    s'.stackSp = sPre.stackSp ∧
    (∀ a : UInt64, callerStackHi.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = sPre.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ (acc0.toNat + 72 ≤ a.toNat ∧
         a.toNat < acc0.toNat + 88 + (sPre.readU64 (acc0 + ABI.accDataLenOffset)).toNat + 10240) →
      s'.mem a = sPre.mem a) := by
  let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    sPre.callerProgramId sPre.txDataAllocated
  obtain ⟨_, _, _, proposedMem, hHandOk, hSpS', _, _, _, hMemS'⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen sPre s' hSys
  rw [hCpi] at hHandOk
  have hDefFail : defaultCpiHandler sPre.mem inv = (1, sPre.mem) :=
    defaultCpiHandler_fails_no_signer_non_assign sPre.mem inv hNe1 hNe18 hNoSig
  have hNotSpl : ¬ isSplTokenV1Inv sPre.mem inv := fun hSpl => by
    have hEq := (hp.1 sPre.mem inv (Or.inl hSpl)).symm.trans hHandOk; rw [hDefFail] at hEq; cases hEq
  have hNotSys : ¬ isSystemProgInv sPre.mem inv := fun hSysInv => by
    have hEq := (hp.1 sPre.mem inv (Or.inr hSysInv)).symm.trans hHandOk; rw [hDefFail] at hEq; cases hEq
  have hNotSelfInv : ¬ isProgInv progId sPre.mem inv := fun hSelf =>
    hNotSelf (by rw [← hProgPtr]; exact (isProgInv_iff_readPubkey progId sPre inv).mp hSelf)
  have hIso := cpiPolicy_single_writable_isolation hp hNotSpl hNotSys hNotSelfInv hOnlyWrt hHandOk
  have hEqOf : ∀ a : UInt64,
      ¬ inSpanNat info0.dataPtr (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) a →
      ¬ inSpan info0.lamportsPtr 8 a → ¬ inSpan (info0.lamportsPtr + 8) 8 a →
      ¬ inSpan (info0.infoPtr + 16) 8 a → s'.mem a = sPre.mem a := fun a h1 h2 h3 h4 => by
    rw [hMemS' a]
    split
    · exact hIso a h1 h2 h3 h4
    · rfl
  have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have hLamN : info0.lamportsPtr.toNat = acc0.toNat + 72 := by
    rw [hInfo0Lam]; have : ABI.accLamportsOffset.toNat = 72 := rfl; exact u64_add_toNat_noWrap (by omega)
  have hDlenN : (info0.lamportsPtr + 8).toNat = acc0.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLamN]; omega
  have hDataN : info0.dataPtr.toNat = acc0.toNat + 88 := by
    rw [hInfo0Data]; unfold AccountView.dataPtr
    have : ABI.accDataOffset.toNat = 88 := rfl; exact u64_add_toNat_noWrap (by omega)
  have hInfo16N : (info0.infoPtr + 16).toNat = info0.infoPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  refine ⟨fun hEq => hNotSpl ((isSplTokenV1Inv_iff_readPubkey sPre inv).mpr (by rw [hProgPtr]; exact hEq)),
    fun hEq => hNotSys ((isSystemProgInv_iff_readPubkey sPre inv).mpr (by rw [hProgPtr]; exact hEq)),
    hSpS', ?_, ?_⟩
  · intro a hLo hHi
    exact hEqOf a (fun hin => by unfold inSpanNat at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
  · intro a hLo hOut
    exact hEqOf a (fun hin => hOut (by unfold inSpanNat at hin; rw [hDataN, hInfo0Dlen, hMaxInc] at hin; omega))
      (fun hin => hOut (by unfold inSpan at hin; omega)) (fun hin => hOut (by unfold inSpan at hin; omega))
      (fun hin => by unfold inSpan at hin; omega)

end LeanSVM.Verify
