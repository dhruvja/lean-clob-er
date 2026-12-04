/-
  LeanSVM.Verify.ChainExt
  High-leverage Account-Database `Chain` extensions & generic step-to-trace lifts:
    1. `byteArrayReadU16`, `ValidSerializedInput.parseIxOnly_valid`, and `commitTx`
       slot characterization (`commitTx_accts_cases`, `readChainAcctFromSlot_byte`, `readChainAcctFromSlot_size`).
    2. `CpiPolicy (progId : Pubkey) (h : VerifyCpiHandler) : Prop`:
       - Agrees identically with `defaultCpiHandler` on SPL Token v1 & System Program calls.
       - For ANY external callee (e.g., custom AMM matchers, third-party protocols), enforces
         Agave's real CPI isolation (caller frame preserved, foreign/non-writable/caller-owned
         accounts untouched).
       - `defaultCpiHandler_satisfies_cpiPolicy` proves `defaultCpiHandler` is a trivial instance.
    3. `ExtendedChainStep` & `ExtendedChainTrace` extending `ChainStep` with:
       - `targetTx` parameterized by ANY `hCpi` satisfying `CpiPolicy progId hCpi` (covering
         real arbitrary external callees/matchers instead of rejecting them!), AND
       - `inboundCpi`: external programs (e.g., `oracle_adapter`, `reward_module`, `vault`)
         invoking `entrypoint` with authorized off-curve caller PDAs `allowedInboundPdas`
         (so mark prices & adapter/vault flows actually execute at chain level!).
       - `ChainStep.toExtended` & `ChainTrace.toExtended` (100% backwards-compatible).
    4. Generic Step-to-Trace Lifts:
       - `extendedChainTrace_preserves_of_handler`: single-obligation lift from per-tx handler
         preservation (uniform across `targetTx` & `inboundCpi`!) to `ExtendedChainTrace`.
       - `frozenFields_preserved_over_extendedChainTrace`: ONE generic theorem proving any
         immutable byte span of an initialized `progId`-owned account NEVER changes across
         `ExtendedChainTrace` (discharges admin-immutability Z1 & chain-byte `DeploymentFacts`!).
       - `signerGatedField_preserved_over_extendedChainTrace`: ONE generic theorem lifting any
         owner-signer-gated monotonic/preserved field on `progId`-owned accounts to `ExtendedChainTrace`.
    5. `CpiFreeSpec`: reusable combinator library for CPI-independent `SolanaM` helpers.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.World

namespace LeanSVM.Verify

/-! ### 1. `ByteArray`, `ValidSerializedInput`, & `commitTx` Slot Characterization -/

/-- Little-endian `UInt16` read from a `ByteArray` at byte offset `off`. -/
def byteArrayReadU16 (ba : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead ba off).toUInt16 ||| ((byteArrayRead ba (off + 1)).toUInt16 <<< 8)

/-- Type alias for `SvmState.cpiHandler` (collision-free with downstream `CpiHandler` aliases). -/
abbrev VerifyCpiHandler := (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)

/-- Under `ValidSerializedInput`, `Input.parseIxOnly` succeeds with exact `(n, acc0, ixSlice, progId)`. -/
theorem ValidSerializedInput.parseIxOnly_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) :
    Input.parseIxOnly input s =
      .ok (UInt64.ofNat accs.length,
           accPtr input accs 0,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  unfold Input.parseIxOnly Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, pure_ok_iff]
  have h0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    afterAccsPtr input accs, s, by rw [← h0]; simpa using hv.skipAccounts_valid 0 (Nat.zero_le _),
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- `commitTx` leaves `c.accts k` completely unchanged if `k` is not writable in `metas`. -/
theorem commitTx_not_writable_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} (hRO : metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).accts k = c.accts k :=
  commitTx_readOnly_eq c metas signers sPost hRO

/-- Helper: `commitAcctsGo` either leaves `acc k` untouched OR commits `readChainAcctFromSlot`
    from some writable non-duplicate slot `j` matching `k`. -/
theorem commitAcctsGo_lookup (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
    (acc : Pubkey → Option ChainAcct) (k : Pubkey) :
    (commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = acc k) ∨
    (∃ (j : Nat) (hj1 : j < ms.length) (hj2 : j < ss.length),
      (ms[j]'hj1).key = k ∧
      metaIsWritable allMetas k = true ∧
      (ss[j]'hj2).isDup = false ∧
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k =
        some (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO allSpecs (idx + j))
          ((ss[j]'hj2).isExecutable != 0))) := by
  induction ms generalizing idx ss acc with
  | nil => exact Or.inl rfl
  | cons m ms' ih =>
    cases ss with
    | nil => exact Or.inl rfl
    | cons sp ss' =>
      unfold commitAcctsGo
      by_cases hcond : (metaIsWritable allMetas m.key && !sp.isDup) = true
      · simp only [hcond, ↓reduceIte]
        let acc1 : Pubkey → Option ChainAcct := fun x =>
          if x == m.key then
            some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx) (sp.isExecutable != 0))
          else acc x
        have hrec := ih (idx + 1) ss' acc1
        rcases hrec with hEq | ⟨j', hj1, hj2, hKey, hW, hND, hVal⟩
        · by_cases hkm : k = m.key
          · subst hkm
            right
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, hcond.1, hcond.2, ?_⟩
            simpa only [acc1, beq_self_eq_true, ↓reduceIte, Nat.add_zero, List.getElem_cons_zero] using hEq
          · left
            simpa only [acc1, beq_iff_eq, hkm, ↓reduceIte] using hEq
        · right
          refine ⟨j' + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hKey, hW, hND, ?_⟩
          rw [show idx + (j' + 1) = idx + 1 + j' by omega]
          exact hVal
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rcases ih (idx + 1) ss' acc with hEq | ⟨j', hj1, hj2, hKey, hW, hND, hVal⟩
        · exact Or.inl hEq
        · right
          refine ⟨j' + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hKey, hW, hND, ?_⟩
          rw [show idx + (j' + 1) = idx + 1 + j' by omega]
          exact hVal

/-- **Master `commitTx` Slot Characterization (`commitTx_accts_cases`)**:
    For ANY account `k`, `(commitTx c metas signers sPost).accts k` is EITHER unchanged (`c.accts k`),
    OR equals `some (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ...)`
    at a writable non-duplicate slot `j < metas.length` with `(metas[j]).key = k`! -/
theorem commitTx_accts_cases (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (k : Pubkey) :
    (commitTx c metas signers sPost).accts k = c.accts k ∨
    (∃ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k ∧
      metaIsWritable metas k = true ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      (commitTx c metas signers sPost).accts k =
        some (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isExecutable != 0))) := by
  unfold commitTx
  dsimp only
  rcases commitAcctsGo_lookup metas (txAccSpecs c metas signers) sPost 0 metas
      (txAccSpecs c metas signers) c.accts k with hEq | ⟨j, hj1, hj2, hKey, hW, hND, hVal⟩
  · exact Or.inl hEq
  · right
    refine ⟨j, hj1, hKey, hW, hND, ?_⟩
    simpa [Nat.zero_add] using hVal

/-- Read a single byte from `readChainAcctFromSlot`: for `i < dataLen`, reads `s.mem (dataPtr + i)`. -/
theorem readChainAcctFromSlot_byte (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool)
    (i : Nat) (hi : i < (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat) :
    byteArrayRead (readChainAcctFromSlot s k slotPtr exec).data i =
      s.mem (AccountView.dataPtr slotPtr + UInt64.ofNat i) := by
  unfold readChainAcctFromSlot byteArrayRead readByteArray
  dsimp only
  have hSz : (ByteArray.mk (Array.ofFn (fun idx : Fin (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat =>
      s.mem (AccountView.dataPtr slotPtr + UInt64.ofNat idx.val)))).size =
      (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat := by
    simp [ByteArray.size]
  simp only [hi, hSz, ↓reduceDIte]
  exact Array.getElem_ofFn (f := fun idx : Fin (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat =>
      s.mem (AccountView.dataPtr slotPtr + UInt64.ofNat idx.val)) (i := i) (h := by simp [hi])

/-- `readChainAcctFromSlot` data size equals `(s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat`. -/
theorem readChainAcctFromSlot_size (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool) :
    (readChainAcctFromSlot s k slotPtr exec).data.size =
      (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat := by
  unfold readChainAcctFromSlot readByteArray
  simp [ByteArray.size]

/-! ### 2. General Agave `CpiPolicy` (SPL/System + Arbitrary Isolated External Callees!) -/

/-- Helper predicate: `inv.progKeyPtr` holds `progId`. -/
def isProgInv (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  memReadU64 mem inv.progKeyPtr = progId.w0 ∧
  memReadU64 mem (inv.progKeyPtr + 8) = progId.w1 ∧
  memReadU64 mem (inv.progKeyPtr + 16) = progId.w2 ∧
  memReadU64 mem (inv.progKeyPtr + 24) = progId.w3

/-- **General Agave CPI Runtime Policy (`CpiPolicy progId h`)**:
    Models ANY Agave-valid CPI handler `h : CpiHandler` executed inside `progId`:
    1. **Canonical SPL Token v1 & System Program:** agrees identically with `defaultCpiHandler`
       (so ALL `defaultCpiHandler_*_ok` specs hold automatically with ZERO assumed SPL laws!).
    2. **Arbitrary External Callees (e.g., custom AMM matchers, third-party protocols):**
       When `inv` targets any external program (`¬ isSplTokenV1Inv mem inv ∧ ¬ isSystemProgInv mem inv ∧
       ¬ isProgInv progId mem inv`; note self-CPI `isProgInv progId` is unconstrained because callers
       like Percolator never self-invoke), `h` may run ANY arbitrary code, constrained ONLY by
       Agave's exact runtime isolation rules:
       - Read-only infos (`cpiCalleeIsWritable = false`): **ZERO** mutations (neither data, nor
         lamports, nor dataLen)!
       - Writable non-callee-owned infos: **ZERO** data or dataLen mutations; lamports may ONLY
         increase (cannot debit non-owned accounts).
       - Writable callee-owned infos (`cpiCalleeIsWritable = true ∧ ownerPtr = progKeyPtr`):
         may modify own data + realloc (`[dataPtr .. dataPtr + dataLen + 10240)`), own lamports
         (`lamportsPtr .. +8`), and own dataLen (`lamportsPtr + 8 .. +8` and `infoPtr + 16 .. +8`).
       - Caller stack frames (`< ACC_MEM_LO`) outside writable callee-owned `infoPtr + 16 .. +8`
         (the callee `AccountInfo.dataLen` slot inside the CPI scratch frame) are untouched! -/
def CpiPolicy (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  (∀ mem inv, (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) →
    h mem inv = defaultCpiHandler mem inv) ∧
  (∀ mem mem' inv,
    ¬ isSplTokenV1Inv mem inv →
    ¬ isSystemProgInv mem inv →
    ¬ isProgInv progId mem inv →
    h mem inv = (0, mem') →
    (∀ x : UInt64,
      (∀ info ∈ inv.infos,
        cpiCalleeIsWritable mem inv 0 info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      (∀ info ∈ inv.infos,
        cpiCalleeIsWritable mem inv 0 info = true →
        ¬ inSpan info.lamportsPtr 8 x) →
      (∀ info ∈ inv.infos,
        cpiCalleeIsWritable mem inv 0 info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x) →
      mem' x = mem x) ∧
    (∀ info ∈ inv.infos,
      cpiCalleeIsWritable mem inv 0 info = true →
      memEq32 mem info.ownerPtr inv.progKeyPtr = false →
      (∀ info' ∈ inv.infos,
        cpiCalleeIsWritable mem inv 0 info' = true →
        memEq32 mem info'.ownerPtr inv.progKeyPtr = true →
        ∀ k : Nat, k < 8 →
          ¬ inSpanNat info'.dataPtr (info'.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
              (info.lamportsPtr + UInt64.ofNat k)) →
      (memReadU64 mem info.lamportsPtr).toNat ≤ (memReadU64 mem' info.lamportsPtr).toNat) ∧
    ((∀ info ∈ inv.infos,
        ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧
        ACC_MEM_LO.toNat ≤ info.dataPtr.toNat) →
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
        (∀ info ∈ inv.infos,
          cpiCalleeIsWritable mem inv 0 info = true →
          memEq32 mem info.ownerPtr inv.progKeyPtr = true →
          ¬ inSpan (info.infoPtr + 16) 8 x) →
        mem' x = mem x))

/-- **Generic Single-Writable-Callee CPI Isolation (Derived Directly from `CpiPolicy`!)**:
    For ANY CPI invocation under `CpiPolicy progId h` targeting a non-SPL, non-System,
    non-self callee where ONLY `info0` is writable (and all other passed infos are read-only),
    EVERY byte outside `info0`'s own `[lamports, dataLen, data + realloc)` region and
    `info0.infoPtr + 16 .. +24` is unconditionally preserved (`mem' x = mem x`)! -/
theorem cpiPolicy_single_writable_isolation {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicy progId h)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {info0 : CpiAccountInfo}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv)
    (hNotSelf : ¬ isProgInv progId mem inv)
    (hOnlyWrt : ∀ info ∈ inv.infos, cpiCalleeIsWritable mem inv 0 info = true → info = info0)
    (hOk : h mem inv = (0, mem')) :
    ∀ x : UInt64,
      ¬ inSpanNat info0.dataPtr (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x →
      ¬ inSpan info0.lamportsPtr 8 x →
      ¬ inSpan (info0.lamportsPtr + 8) 8 x →
      ¬ inSpan (info0.infoPtr + 16) 8 x →
      mem' x = mem x := by
  intro x hND hNL hNDL hNI
  have hMain := (hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk).1
  exact hMain x
    (fun info hIn hW _ => by rw [hOnlyWrt info hIn hW]; exact hND)
    (fun info hIn hW => by rw [hOnlyWrt info hIn hW]; exact hNL)
    (fun info hIn hW _ => by rw [hOnlyWrt info hIn hW]; exact ⟨hNI, hNDL⟩)

/-- **Concrete 0-Hypothesis Succeeding External CPI Handler (`mkSingleWritableWriterCpi`)**:
    Delegates SPL Token v1 & System Program calls to `defaultCpiHandler`, and for any external
    callee whose first info `info0` is writable and owned by the callee (`memEq32 ownerPtr progKeyPtr`),
    writes a concrete `UInt64` value `val` at `info0.dataPtr + off` (within `info0.dataLen`) and
    returns `(0, mem')`! Proves `CpiPolicy` is 100% NON-VACUOUS for succeeding external callees! -/
def mkSingleWritableWriterCpi (off val : UInt64) : VerifyCpiHandler := fun mem inv =>
  if memIsZero32 mem inv.progKeyPtr then defaultCpiHandler mem inv
  else if (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
           memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
           memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
           memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) then defaultCpiHandler mem inv
  else
    match inv.infos with
    | info0 :: _ =>
      if cpiCalleeIsWritable mem inv 0 info0 &&
         memEq32 mem info0.ownerPtr inv.progKeyPtr &&
         decide (info0.dataPtr.toNat + off.toNat + 8 ≤ info0.dataPtr.toNat + info0.dataLen.toNat) &&
         decide (info0.dataPtr.toNat + info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) then
        (0, memWriteU64 mem (info0.dataPtr + off) val)
      else (1, mem)
    | [] => (1, mem)

private theorem memWriteU64_eq_of_not_inSpanNat (mem : UInt64 → UInt8) (base off val x : UInt64)
    (len : Nat)
    (hFit : base.toNat + off.toNat + 8 ≤ base.toNat + len)
    (hNW : base.toNat + len < 2 ^ 64)
    (hOut : ¬ inSpanNat base len x) :
    memWriteU64 mem (base + off) val x = mem x := by
  have hbo : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hNe : ∀ k : Nat, k < 8 → x ≠ base + off + UInt64.ofNat k := fun k hk heq => by
    apply hOut; unfold inSpanNat
    have hpk : (base + off + UInt64.ofNat k).toNat = base.toNat + off.toNat + k := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hbo]; omega), hbo]
    rw [heq, hpk]; omega
  unfold memWriteU64 memWriteU8
  have h0 : x ≠ base + off := by simpa [u64_add_0] using hNe 0 (by decide)
  have h1 : x ≠ base + off + 1 := hNe 1 (by decide)
  have h2 : x ≠ base + off + 2 := hNe 2 (by decide)
  have h3 : x ≠ base + off + 3 := hNe 3 (by decide)
  have h4 : x ≠ base + off + 4 := hNe 4 (by decide)
  have h5 : x ≠ base + off + 5 := hNe 5 (by decide)
  have h6 : x ≠ base + off + 6 := hNe 6 (by decide)
  have h7 : x ≠ base + off + 7 := hNe 7 (by decide)
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **0-Hypothesis Non-Vacuity Theorem**: `mkSingleWritableWriterCpi` satisfies `CpiPolicy progId`! -/
theorem mkSingleWritableWriterCpi_satisfies_cpiPolicy (progId : Pubkey) (off val : UInt64) :
    CpiPolicy progId (mkSingleWritableWriterCpi off val) := by
  constructor
  · intro mem inv hSysOrSpl
    unfold mkSingleWritableWriterCpi
    rcases hSysOrSpl with hSpl | hSys
    · by_cases hz : memIsZero32 mem inv.progKeyPtr = true
      · simp [hz]
      · have ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
            memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
            memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
            memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = true := by
          simp [isSplTokenV1Inv] at hSpl; simp [hSpl]
        simp [hz, ht]
    · unfold isSystemProgInv at hSys; simp [hSys]
  · intro mem mem' inv hNotSpl hNotSys _ hOk
    unfold mkSingleWritableWriterCpi at hOk
    have hSysF : memIsZero32 mem inv.progKeyPtr = false := by
      cases hz : memIsZero32 mem inv.progKeyPtr
      · rfl
      · exact absurd hz hNotSys
    have hTokF : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
        memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
        memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
        memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
      cases ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
          memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
          memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
          memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)
      · rfl
      · exfalso; apply hNotSpl; simp only [Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
    simp only [hSysF, hTokF, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hInfos : inv.infos with
    | nil => rw [hInfos] at hOk; cases hOk
    | cons info0 rest =>
      rw [hInfos] at hOk
      by_cases hCond : (cpiCalleeIsWritable mem inv 0 info0 &&
          memEq32 mem info0.ownerPtr inv.progKeyPtr &&
          decide (info0.dataPtr.toNat + off.toNat + 8 ≤ info0.dataPtr.toNat + info0.dataLen.toNat) &&
          decide (info0.dataPtr.toNat + info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)) = true
      · simp only [hCond, ↓reduceIte, Prod.mk.injEq] at hOk
        obtain ⟨_, rfl⟩ := hOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        obtain ⟨⟨⟨hW0, hO0⟩, hFit⟩, hNW⟩ := hCond
        have hIn0 : info0 ∈ info0 :: rest := List.mem_cons_self
        have hFit' : info0.dataPtr.toNat + off.toNat + 8 ≤
            info0.dataPtr.toNat + (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) :=
          Nat.le_trans hFit (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        have hNW' : info0.dataPtr.toNat + (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) < 2 ^ 64 := by
          rw [← Nat.add_assoc]; exact hNW
        refine ⟨fun x hND _ _ => ?_, fun info _ _ _ hDisj => ?_, fun hAccLo x hxLt _ => ?_⟩
        · exact memWriteU64_eq_of_not_inSpanNat mem info0.dataPtr off val x
            (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
            hFit' hNW' (hND info0 hIn0 hW0 hO0)
        · have hB : ∀ k : Nat, k < 8 →
              memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + UInt64.ofNat k) =
                mem (info.lamportsPtr + UInt64.ofNat k) := fun k hk =>
            memWriteU64_eq_of_not_inSpanNat mem info0.dataPtr off val (info.lamportsPtr + UInt64.ofNat k)
              (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
              hFit' hNW' (hDisj info0 hIn0 hW0 hO0 k hk)
          have h0 : memWriteU64 mem (info0.dataPtr + off) val info.lamportsPtr = mem info.lamportsPtr := by
            simpa [u64_add_0] using hB 0 (by decide)
          have h1 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 1) = mem (info.lamportsPtr + 1) := hB 1 (by decide)
          have h2 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 2) = mem (info.lamportsPtr + 2) := hB 2 (by decide)
          have h3 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 3) = mem (info.lamportsPtr + 3) := hB 3 (by decide)
          have h4 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 4) = mem (info.lamportsPtr + 4) := hB 4 (by decide)
          have h5 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 4 + 1) = mem (info.lamportsPtr + 4 + 1) := by
            rw [u64_add_assoc]; exact hB 5 (by decide)
          have h6 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 4 + 2) = mem (info.lamportsPtr + 4 + 2) := by
            rw [u64_add_assoc]; exact hB 6 (by decide)
          have h7 : memWriteU64 mem (info0.dataPtr + off) val (info.lamportsPtr + 4 + 3) = mem (info.lamportsPtr + 4 + 3) := by
            rw [u64_add_assoc]; exact hB 7 (by decide)
          have hEq : memReadU64 (memWriteU64 mem (info0.dataPtr + off) val) info.lamportsPtr =
              memReadU64 mem info.lamportsPtr := by
            unfold memReadU64 memReadU32; rw [h0, h1, h2, h3, h4, h5, h6, h7]
          rw [hEq]; exact Nat.le_refl _
        · exact memWriteU64_eq_of_not_inSpanNat mem info0.dataPtr off val x
            (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
            hFit' hNW' (fun hin => by
              have hLo0 := (hAccLo info0 hIn0).2
              unfold inSpanNat at hin; omega)
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

/-- **0-Hypothesis Succeeding External CPI Witness**:
    When `inv` targets a non-System, non-SPL external callee with writable callee-owned `info0`
    and in-bounds `off`, `mkSingleWritableWriterCpi off val` SUCCEEDS (`ret = 0`) and writes `val`! -/
theorem mkSingleWritableWriterCpi_succeeds (off val : UInt64)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (info0 : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hInfos : inv.infos = info0 :: rest)
    (hW0 : cpiCalleeIsWritable mem inv 0 info0 = true)
    (hO0 : memEq32 mem info0.ownerPtr inv.progKeyPtr = true)
    (hFit : info0.dataPtr.toNat + off.toNat + 8 ≤ info0.dataPtr.toNat + info0.dataLen.toNat)
    (hNW : info0.dataPtr.toNat + info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    mkSingleWritableWriterCpi off val mem inv = (0, memWriteU64 mem (info0.dataPtr + off) val) := by
  unfold mkSingleWritableWriterCpi
  have hSysF : memIsZero32 mem inv.progKeyPtr = false := by
    cases hz : memIsZero32 mem inv.progKeyPtr
    · rfl
    · exact absurd hz hNotSys
  have hTokF : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
    cases ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
        memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
        memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
        memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)
    · rfl
    · exfalso; apply hNotSpl; simp only [Bool.and_eq_true, beq_iff_eq] at ht
      exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
  simp [hSysF, hTokF, hInfos, hW0, hO0, hFit, hNW]

/-- `defaultCpiHandler` trivially satisfies `CpiPolicy progId` (it rejects external callees with `err ≠ 0`). -/
theorem defaultCpiHandler_satisfies_cpiPolicy (progId : Pubkey) :
    CpiPolicy progId defaultCpiHandler := by
  refine ⟨fun _ _ _ => rfl, fun mem mem' inv hNotSpl hNotSys _ hOk => ?_⟩
  exfalso
  unfold defaultCpiHandler at hOk
  have hSysF : memIsZero32 mem inv.progKeyPtr = false := by
    cases hz : memIsZero32 mem inv.progKeyPtr
    · rfl
    · exact absurd hz hNotSys
  have hTokF : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
    cases ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
        memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
        memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
        memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)
    · rfl
    · exfalso; apply hNotSpl
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
  have hSysF' : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := hSysF
  have hTokF' : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := hTokF
  simp only [hSysF', hTokF', Bool.false_eq_true, ↓reduceIte] at hOk
  cases hOk

/-- Lift SPL Token v1 `TransferChecked` directly to ANY `CpiPolicy progId h`! -/
theorem cpiPolicy_splTransferChecked_ok {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicy progId h)
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isSplTokenV1Inv mem inv)
    (hOk : h mem inv = (0, mem')) :
    defaultCpiHandler mem inv = (0, mem') := by
  rw [← hp.1 mem inv (Or.inl hProg)]; exact hOk

/-- Lift SPL Token v1 `InitializeAccount3` directly to ANY `CpiPolicy progId h`! -/
theorem cpiPolicy_splInitializeAccount3_ok {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicy progId h)
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isSplTokenV1Inv mem inv)
    (hOk : h mem inv = (0, mem')) :
    defaultCpiHandler mem inv = (0, mem') := by
  rw [← hp.1 mem inv (Or.inl hProg)]; exact hOk

/-! ### 3. Extended Account-Database World (`ExtendedChainStep` / `ExtendedChainTrace`) -/

/-- Serialize transaction `(c, metas, signers, ix)` with an explicit `CpiPolicy`-compliant
    CPI handler `hCpi`. When `hCpi = defaultCpiHandler`, identical to `serializeTx`. -/
def serializeTxWithCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) : SvmState :=
  { serializeTx c metas signers ix progId with cpiHandler := hCpi }

theorem serializeTxWithCpi_default (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) :
    serializeTxWithCpi c metas signers ix progId defaultCpiHandler =
      serializeTx c metas signers ix progId := by
  unfold serializeTxWithCpi
  have h := (serializeTx_resets_runtime c metas signers ix progId).2.2.1
  cases hs : serializeTx c metas signers ix progId
  rw [hs] at h; dsimp only at h; subst h; rfl

/-- Execute one transaction against `entrypoint` with CPI handler `hCpi`, committing writable
    accounts on `.ok () sPost` and reverting atomically on `.err`. -/
def executeChainTxnWithCpi (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) : Chain :=
  let sPre := serializeTxWithCpi c metas signers ix progId hCpi
  match entrypoint ACC_MEM_LO sPre with
  | .ok () sPost => commitTx c metas signers sPost
  | .err _ _     => c

theorem executeChainTxnWithCpi_default (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    executeChainTxnWithCpi c progId entrypoint metas signers ix defaultCpiHandler =
      executeChainTxn c progId entrypoint metas signers ix := by
  unfold executeChainTxnWithCpi executeChainTxn
  rw [serializeTxWithCpi_default]
  rfl

theorem executeChainTxnWithCpi_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {Inv : Chain → Prop} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hInv : Inv c)
    (hOk : ∀ sPost, entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      Inv (commitTx c metas signers sPost)) :
    Inv (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi; dsimp only
  cases h : entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact hInv
  | ok u sPost => cases u; exact hOk sPost h

/-- Signer validity predicate covering BOTH top-level transactions AND inbound CPIs from
    authorized external program PDAs (`allowedInboundPdas`, disjoint from on-curve user keys
    and from `progId`'s own vault PDAs):
    - On-curve keys must belong to `allowedSigners`,
    - Off-curve keys may ONLY belong to `allowedInboundPdas` (external program PDAs like
      `oracle_adapter`, `reward_module`, or `percolator_vault` invoking `progId` via `invoke_signed`). -/
def ExtendedSignerOk (isOffCurve : IsOffCurvePda) (allowedSigners : Pubkey → Prop)
    (allowedInboundPdas : Pubkey → Prop) (signers : List Pubkey) : Prop :=
  ∀ k ∈ signers, (allowedSigners k ∧ ¬ isOffCurve k) ∨ (allowedInboundPdas k ∧ isOffCurve k)

/-- **Extended Account-Database Solana World (`ExtendedChainStep`)**:
    Fixes BOTH chain-level limitations:
    1. `targetTx`: top-level call with unforgeable on-curve `signers` AND ANY `hCpi` satisfying
       `CpiPolicy progId hCpi` (so custom matchers & arbitrary external callees ACTUALLY RUN!).
    2. `inboundCpi`: external program invokes `entrypoint` via CPI with `signers` satisfying
       `ExtendedSignerOk` (so `oracle_adapter` CAN update mark prices via CPI into `UpdateOracle`,
       and `reward_module` / `percolator_vault` CPIs actually run at chain level!).
    3. `tick`: arbitrary non-decreasing slot advance.
    4. `externalTx`: arbitrary external transaction obeying Agave ownership + SPL Token v1 rules. -/
inductive ExtendedChainStep (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop)
    (allowedSigners : Pubkey → Prop) (allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | targetTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hPol  : CpiPolicy progId hCpi)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
      ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
        c (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi)
  | inboundCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hPol  : CpiPolicy progId hCpi)
      (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
      ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
        c (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi)
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c c'
  | externalTx {c c' : Chain}
      (hProgOwned : ∀ k a, c.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
      (hNoFakeProgAcct : ∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSplAuth : ∀ k a, c.accts k = some a →
        a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        ∃ a', c'.accts k = some a' ∧
          a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) :
      ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c c'

/-- Multi-transaction trace over `ExtendedChainStep`. -/
inductive ExtendedChainTrace (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop)
    (allowedSigners : Pubkey → Prop) (allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | refl (c : Chain) :
      ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c c
  | step {c0 c1 c2 : Chain}
      (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c1)
      (hS  : ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c1 c2) :
      ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c2

/-- Backwards-compatible embedding: every original `ChainStep` is an `ExtendedChainStep`! -/
theorem ChainStep.toExtended {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c c' : Chain}
    (h : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c') :
    ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c c' := by
  cases h with
  | targetTx metas signers ix hSign =>
    rw [← executeChainTxnWithCpi_default]
    exact ExtendedChainStep.targetTx c metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicy progId) hSign
  | tick hSlot hAccts => exact ExtendedChainStep.tick hSlot hAccts
  | externalTx h1 h2 h3 h4 => exact ExtendedChainStep.externalTx h1 h2 h3 h4

/-- Backwards-compatible embedding: every original `ChainTrace` is an `ExtendedChainTrace`! -/
theorem ChainTrace.toExtended {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain}
    (h : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN := by
  induction h with
  | refl => exact ExtendedChainTrace.refl _
  | step _ hs ih => exact ExtendedChainTrace.step ih hs.toExtended

/-! ### 4. Generic Step-to-Trace Lifts (Master, Frozen Fields, Signer-Gated Fields) -/

/-- **Master Extended-Trace Preservation (`extendedChainTrace_preserves_of_handler`)**:
    ONE generic theorem lifting per-transaction `entrypoint` preservation (covering BOTH
    `targetTx` AND `inboundCpi` uniformly for ANY `CpiPolicy` handler!) + `tick` + `externalTx`
    to `ExtendedChainTrace`. -/
theorem extendedChainTrace_preserves_of_handler
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {Inv : Chain → Prop}
    (hHandler : ∀ c metas signers ix hCpi sPost,
      Inv c →
      CpiPolicy progId hCpi →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      Inv (commitTx c metas signers sPost))
    (hTick : ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c')
    (hExt : ∀ c c', Inv c →
      (∀ k a, c.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }) →
      (∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) →
      (∀ k a, c.accts k = some a →
        a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        ∃ a', c'.accts k = some a' ∧
          a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat) →
      c.slot.toNat ≤ c'.slot.toNat →
      Inv c')
    {c0 cN : Chain}
    (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hInit : Inv c0) :
    Inv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hS ih =>
    cases hS with
    | targetTx metas signers ix hCpi hPol hSign =>
      exact executeChainTxnWithCpi_preserves ih (fun sPost hok =>
        hHandler _ metas signers ix hCpi sPost ih hPol (fun k hk => Or.inl (hSign k hk)) hok)
    | inboundCpi metas signers ix hCpi hPol hSign =>
      exact executeChainTxnWithCpi_preserves ih (fun sPost hok =>
        hHandler _ metas signers ix hCpi sPost ih hPol hSign hok)
    | tick hSlot hAccts => exact hTick _ _ ih hSlot hAccts
    | externalTx h1 h2 h3 h4 => exact hExt _ _ ih h1 h2 h3 h4

/-- **GENERIC FROZEN-FIELDS TRACE THEOREM (`frozenFields_preserved_over_extendedChainTrace`)**:
    Suppose a `progId`-owned account `acctKey` starts in state `c0` with `initPred a0`.
    If every succeeding `entrypoint` execution preserves `initPred` AND leaves every byte
    index `i ∈ frozenOffs` of `acctKey` unchanged, then across ANY `ExtendedChainTrace`
    (arbitrary `targetTx`, `inboundCpi`, `CpiPolicy` matchers, `tick`, and `externalTx`):
    `acctKey` stays initialized AND every byte `i ∈ frozenOffs` is PERMANENTLY UNCHANGED! -/
theorem frozenFields_preserved_over_extendedChainTrace
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    (acctKey : Pubkey) (frozenOffs : Nat → Prop)
    (initPred : ChainAcct → Prop)
    (hInitOwner : ∀ a, initPred a → a.owner = progId)
    (hInitLamIndep : ∀ a lam', initPred a → initPred { a with lamports := lam' })
    (hHandlerFrozen : ∀ c metas signers ix hCpi sPost a,
      c.accts acctKey = some a →
      initPred a →
      CpiPolicy progId hCpi →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      ∃ a', (commitTx c metas signers sPost).accts acctKey = some a' ∧
        initPred a' ∧
        (∀ i, frozenOffs i → byteArrayRead a'.data i = byteArrayRead a.data i))
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hStart : c0.accts acctKey = some a0)
    (hStartInit : initPred a0) :
    ∃ aN, cN.accts acctKey = some aN ∧
      initPred aN ∧
      (∀ i, frozenOffs i → byteArrayRead aN.data i = byteArrayRead a0.data i) := by
  let Inv : Chain → Prop := fun c =>
    ∃ a, c.accts acctKey = some a ∧ initPred a ∧
      (∀ i, frozenOffs i → byteArrayRead a.data i = byteArrayRead a0.data i)
  have hInit : Inv c0 := ⟨a0, hStart, hStartInit, fun _ _ => rfl⟩
  exact extendedChainTrace_preserves_of_handler (Inv := Inv)
    (fun c metas signers ix hCpi sPost ⟨a, hGet, hIP, hBytes⟩ hPol hSig hOk => by
      obtain ⟨a', hGet', hIP', hBytes'⟩ := hHandlerFrozen c metas signers ix hCpi sPost a hGet hIP hPol hSig hOk
      exact ⟨a', hGet', hIP', fun i hi => (hBytes' i hi).trans (hBytes i hi)⟩)
    (fun _ _ ⟨a, hGet, hIP, hBytes⟩ _ hAccts => ⟨a, by rw [hAccts]; exact hGet, hIP, hBytes⟩)
    (fun c c' ⟨a, hGet, hIP, hBytes⟩ hProgOwned _ _ _ => by
      obtain ⟨lam', _, hGet'⟩ := hProgOwned acctKey a hGet (hInitOwner a hIP)
      exact ⟨{ a with lamports := lam' }, hGet', hInitLamIndep a lam' hIP, hBytes⟩)
    hTr hInit

/-- **GENERIC SIGNER-GATED MONOTONICITY / PRESERVATION TRACE THEOREM**:
    If `u` is an on-curve non-signing user (`¬ allowedSigners u ∧ ¬ isOffCurve u`), and
    every succeeding `entrypoint` execution where `u ∉ signers` preserves `acctPred` on
    `progId`-owned account `acctKey` and never decreases `metric : ChainAcct → Nat`, then
    across ANY `ExtendedChainTrace` (even with `inboundCpi` from `allowedInboundPdas`!),
    `acctPred` holds and `metric a0 ≤ metric aN`! -/
theorem signerGatedField_preserved_over_extendedChainTrace
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    (u acctKey : Pubkey)
    (hUserOnCurve : ¬ isOffCurve u)
    (hUserNoSign  : ¬ allowedSigners u)
    (acctPred : ChainAcct → Prop)
    (metric : ChainAcct → Nat)
    (hPredOwner : ∀ a, acctPred a → a.owner = progId)
    (hPredLamIndep : ∀ a lam', acctPred a → acctPred { a with lamports := lam' })
    (hMetricLamIndep : ∀ a lam', metric { a with lamports := lam' } = metric a)
    (hHandlerMono : ∀ c metas signers ix hCpi sPost a,
      c.accts acctKey = some a →
      acctPred a →
      u ∉ signers →
      CpiPolicy progId hCpi →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      ∃ a', (commitTx c metas signers sPost).accts acctKey = some a' ∧
        acctPred a' ∧ metric a ≤ metric a')
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hStart : c0.accts acctKey = some a0)
    (hStartPred : acctPred a0) :
    ∃ aN, cN.accts acctKey = some aN ∧ acctPred aN ∧ metric a0 ≤ metric aN := by
  let Inv : Chain → Prop := fun c =>
    ∃ a, c.accts acctKey = some a ∧ acctPred a ∧ metric a0 ≤ metric a
  have hInit : Inv c0 := ⟨a0, hStart, hStartPred, Nat.le_refl _⟩
  exact extendedChainTrace_preserves_of_handler (Inv := Inv)
    (fun c metas signers ix hCpi sPost ⟨a, hGet, hP, hLe⟩ hPol hSig hOk => by
      have huNotIn : u ∉ signers := by
        intro huIn
        rcases hSig u huIn with ⟨hAlw, _⟩ | ⟨_, hOff⟩
        · exact hUserNoSign hAlw
        · exact hUserOnCurve hOff
      obtain ⟨a', hGet', hP', hStepLe⟩ := hHandlerMono c metas signers ix hCpi sPost a hGet hP huNotIn hPol hSig hOk
      exact ⟨a', hGet', hP', Nat.le_trans hLe hStepLe⟩)
    (fun _ _ ⟨a, hGet, hP, hLe⟩ _ hAccts => ⟨a, by rw [hAccts]; exact hGet, hP, hLe⟩)
    (fun c c' ⟨a, hGet, hP, hLe⟩ hProgOwned _ _ _ => by
      obtain ⟨lam', _, hGet'⟩ := hProgOwned acctKey a hGet (hPredOwner a hP)
      exact ⟨{ a with lamports := lam' }, hGet', hPredLamIndep a lam' hP,
        by rw [hMetricLamIndep a lam']; exact hLe⟩)
    hTr hInit

/-! ### 5. Generic `CpiHandlerFreeSpec` Combinator Library (Reusable Across All Programs) -/

/-- A `SolanaM` computation is `CpiHandlerFree` if its `.ok` behavior is invariant under replacing
    `s.cpiHandler` with any other handler `h2`. -/
def CpiHandlerFree {α : Type} (m : SolanaM α) : Prop :=
  ∀ (h2 : VerifyCpiHandler) (s s' : SvmState) (a : α),
    m s = .ok a s' → m { s with cpiHandler := h2 } = .ok a { s' with cpiHandler := h2 }

/-- Unified specification for CPI-free `SolanaM` computations:
    1. `CpiHandlerFree m` (invariant under arbitrary `cpiHandler` swap),
    2. `s'.cpiHandler = s.cpiHandler`, `s'.callerProgramId = s.callerProgramId`,
    3. `s'.stackSp ≤ s.stackSp ≤ s'.stackSp + d` (exact stack drop bound `d`),
    4. Every byte `x ≥ ACC_MEM_LO` outside `R` is untouched. -/
def CpiHandlerFreeSpec (R : UInt64 → Prop) (d : Nat) {α : Type} (m : SolanaM α) : Prop :=
  CpiHandlerFree m ∧
  ∀ s a s', d ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x)

theorem CpiHandlerFreeSpec.mono {R1 R2 : UInt64 → Prop} {d1 d2 : Nat} {α : Type} {m : SolanaM α}
    (hm : CpiHandlerFreeSpec R1 d1 m) (hR : ∀ x, R1 x → R2 x) (hd : d1 ≤ d2) :
    CpiHandlerFreeSpec R2 d2 m :=
  ⟨hm.1, fun s a s' hLo hHi hOk =>
    let ⟨hC, hP, hLe, hDrop, hM⟩ := hm.2 s a s' (Nat.le_trans hd hLo) hHi hOk
    ⟨hC, hP, hLe, Nat.le_trans hDrop (Nat.add_le_add_left hd _),
      fun x hx hNot => hM x hx (fun h1 => hNot (hR x h1))⟩⟩

theorem CpiHandlerFreeSpec.pure {R : UInt64 → Prop} {α : Type} (v : α) :
    CpiHandlerFreeSpec R 0 (Pure.pure v) :=
  ⟨(fun _ _ _ _ h => by cases h; rfl),
   (fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)⟩

theorem CpiHandlerFreeSpec.fail {R : UInt64 → Prop} {α : Type} (e : UInt64) :
    CpiHandlerFreeSpec R 0 (SolanaM.fail e : SolanaM α) :=
  ⟨(fun _ _ _ _ h => by cases h),
   (fun _ _ _ _ _ h => by cases h)⟩

theorem CpiHandlerFreeSpec.require {R : UInt64 → Prop} (c : Bool) (e : UInt64) :
    CpiHandlerFreeSpec R 0 (SolanaM.require c e) :=
  ⟨(fun _ _ _ _ h => by unfold SolanaM.require at h; cases c <;> cases h; rfl),
   (fun _ _ _ _ _ h => by
     unfold SolanaM.require at h; cases c
     · cases h
     · cases h; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)⟩

theorem CpiHandlerFreeSpec.bind {R : UInt64 → Prop} {d1 d2 : Nat} {α β : Type}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFreeSpec R d1 m) (hf : ∀ a, CpiHandlerFreeSpec R d2 (f a)) :
    CpiHandlerFreeSpec R (d1 + d2) (m >>= f) :=
  ⟨(fun h2 s s'' b hOk => by
     rcases (bind_ok_iff m f b s s'').mp hOk with ⟨a, s1, h1, h2'⟩
     exact (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm.1 h2 s s1 a h1, (hf a).1 h2 s1 s'' b h2'⟩),
   (fun s b s'' hLo hHi hOk => by
     rcases (bind_ok_iff m f b s s'').mp hOk with ⟨a, s', h1, h2⟩
     have ⟨hC1, hP1, hLe1, hDr1, hM1⟩ := hm.2 s a s' (by omega) hHi h1
     have ⟨hC2, hP2, hLe2, hDr2, hM2⟩ := (hf a).2 s' b s'' (by omega) (Nat.le_trans hLe1 hHi) h2
     exact ⟨hC2.trans hC1, hP2.trans hP1, Nat.le_trans hLe2 hLe1, by omega,
       fun x hx hNot => (hM2 x hx hNot).trans (hM1 x hx hNot)⟩)⟩

end LeanSVM.Verify
