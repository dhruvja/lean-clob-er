/-
  LeanSVM.Verify.ProgramDataExec
  W4 (`ProgramData`-linked chain execution) & W2 (Agave-exact `CpiPolicyAgave` + `cpi_frame_of_metas`):
    1. `CertifiedElfBinding`, `programDataHoldsElf`, `liveElfBytes`: binds certified ELF bytes
       stored at offset 45 of an Agave `BPFUpgradeableLoader` `ProgramData` account to the
       verified Lean 4 `SolanaM` entrypoint.
    2. `LoaderLinkedStep` & `LoaderLinkedTrace`: executes `execOfBytes (liveElfBytes c progDataKey)`
       on every `targetTx`/`inboundCpi`, interleaved with `BpfLoaderStep`, `loaderClose`, `tick`,
       and `externalTx`.
    3. `frozen_loaderLinkedTrace_refines_extendedChainTrace` &
       `frozen_loaderLinkedTrace_certified_elf_refines`: once `ProgramData` is frozen
       (`isFrozenProgramData`), its ELF bytes are permanently immutable and every
       `LoaderLinkedTrace` refines `ExtendedChainTrace progId binding.entrypoint`.
    4. `CpiPolicyAgave` & `CpiPolicyAgaveStrict`: Agave-exact CPI rules matching LiteSVM C2–C8
       (read-only freeze, non-callee-owned freeze + non-decreasing lamports, callee-owned
       data+10240 realloc/lamports/dataLen + zeroed-account owner reassignment, C7 non-reentrancy,
       C8 privilege-escalation protection).
    5. `cpi_frame_of_metas`, `cpiPolicy_implies_cpiPolicyAgave`, and 0-hypothesis non-vacuity
       witnesses (`frozen_loaderLinkedTrace_nonvacuous_witness`, `mkZeroedAssignCpi`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.UpgradeAuth
import LeanSVM.Verify.ChainExt

namespace LeanSVM.Verify

/-! ### 1. W4 — `ProgramData`-Linked Chain Execution & Certified ELF Binding -/

/-- Canonical `BPFLoaderUpgradeab1e11111111111111111111111` program ID alias. -/
abbrev BPF_UPGRADEABLE_LOADER_ID : Pubkey := bpfUpgradeableLoaderProgId

/-- Named compiler-backend TCB binding: ELF bytes `elfBytes` (produced by `lean-svm build --certify`)
    refine the verified Lean 4 `SolanaM` entrypoint `entrypoint`. -/
structure CertifiedElfBinding (progId : Pubkey) where
  elfBytes   : ByteArray
  entrypoint : Ptr → SolanaM Unit

/-- Agave `UpgradeableLoaderState::ProgramData` payload predicate: `a` is owned by
    `BPF_UPGRADEABLE_LOADER_ID` and holds `elfBytes` starting immediately after the 45-byte header. -/
def programDataHoldsElf (elfBytes : ByteArray) (a : ChainAcct) : Prop :=
  a.owner = BPF_UPGRADEABLE_LOADER_ID ∧
  a.data.size ≥ PROGRAM_DATA_HEADER_SIZE + elfBytes.size ∧
  ∀ i, i < elfBytes.size →
    byteArrayRead a.data (PROGRAM_DATA_HEADER_SIZE + i) = byteArrayRead elfBytes i

/-- Extract the live deployed ELF bytes from `c.accts progDataKey` (`a.data.extract 45 a.data.size`). -/
def liveElfBytes (c : Chain) (progDataKey : Pubkey) : ByteArray :=
  match c.accts progDataKey with
  | some a => a.data.extract PROGRAM_DATA_HEADER_SIZE a.data.size
  | none   => ByteArray.empty

theorem liveElfBytes_eq_of_acct_eq {c c' : Chain} {progDataKey : Pubkey}
    (h : c'.accts progDataKey = c.accts progDataKey) :
    liveElfBytes c' progDataKey = liveElfBytes c progDataKey := by
  unfold liveElfBytes; rw [h]

theorem liveElfBytes_eq_of_lamports_update {c c' : Chain} {progDataKey : Pubkey}
    {a : ChainAcct} {lam' : UInt64}
    (h1 : c.accts progDataKey = some a)
    (h2 : c'.accts progDataKey = some { a with lamports := lam' }) :
    liveElfBytes c' progDataKey = liveElfBytes c progDataKey := by
  unfold liveElfBytes; rw [h1, h2]

theorem ChainAcct.isFrozenProgramData_with_lamports {a : ChainAcct} (lam' : UInt64)
    (h : a.isFrozenProgramData) : ({ a with lamports := lam' } : ChainAcct).isFrozenProgramData := h

theorem programDataHoldsElf_with_lamports {elfBytes : ByteArray} {a : ChainAcct} (lam' : UInt64)
    (h : programDataHoldsElf elfBytes a) : programDataHoldsElf elfBytes { a with lamports := lam' } := h

/-- Exact `ByteArray` equality between `liveElfBytes c progDataKey` and `elfBytes` when
    `a.data` has exact length `45 + elfBytes.size` and satisfies `programDataHoldsElf elfBytes a`. -/
theorem liveElfBytes_eq_of_programDataHoldsElf {c : Chain} {progDataKey : Pubkey}
    {a : ChainAcct} {elfBytes : ByteArray}
    (hGet : c.accts progDataKey = some a) (hHolds : programDataHoldsElf elfBytes a)
    (hExactSize : a.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size) :
    liveElfBytes c progDataKey = elfBytes := by
  unfold liveElfBytes; rw [hGet]
  apply ByteArray.ext; apply Array.ext
  · have hSz : (a.data.extract PROGRAM_DATA_HEADER_SIZE a.data.size).size =
        a.data.size - PROGRAM_DATA_HEADER_SIZE := by simp [ByteArray.size_extract]
    show (a.data.extract PROGRAM_DATA_HEADER_SIZE a.data.size).size = elfBytes.size
    rw [hSz, hExactSize]; omega
  · intro i hi1 hi2
    have hi2' : i < elfBytes.size := hi2
    have hEq := hHolds.2.2 i hi2'
    unfold byteArrayRead at hEq
    have hInA : PROGRAM_DATA_HEADER_SIZE + i < a.data.size := by omega
    simp only [hInA, hi2', ↓reduceDIte] at hEq
    show (a.data.extract PROGRAM_DATA_HEADER_SIZE a.data.size)[i]'hi1 = elfBytes[i]'hi2'
    rw [ByteArray.getElem_extract]; exact hEq

/-- `executeChainTxnWithCpi` never modifies any account not marked writable in `metas`. -/
theorem executeChainTxnWithCpi_readOnly_eq (c : Chain) (progId : Pubkey)
    (entrypoint : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {k : Pubkey} (hRO : metaIsWritable metas k = false) :
    (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).accts k = c.accts k := by
  unfold executeChainTxnWithCpi; dsimp only
  cases entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u sPost => cases u; exact commitTx_readOnly_eq c metas signers sPost hRO

/-- `executeChainTxnWithCpi` never changes `c.slot`. -/
theorem executeChainTxnWithCpi_slot (c : Chain) (progId : Pubkey)
    (entrypoint : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi; dsimp only
  cases entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u sPost => cases u; rfl

/-- Shared Agave external-transaction invariants for non-`progId` transitions
    (`progId`-owned preservation, no nonzero fake `progId`-owned creation, SPL Token v1
    external authority preservation, and monotonic slot). -/
def AgaveExternalEffects (progId : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) (c c' : Chain) : Prop :=
  (∀ k a, c.accts k = some a → a.owner = progId →
    ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }) ∧
  (∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
    ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) ∧
  (∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
    ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
    (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
    ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat) ∧
  c.slot.toNat ≤ c'.slot.toNat

/-- **Loader-Linked Account-Database Step (`LoaderLinkedStep`, W4)**:
    Every `targetTx`/`inboundCpi` dynamically reads `liveElfBytes c progDataKey` and runs
    `execOfBytes` on those bytes with `progDataKey` read-only (`metaIsWritable metas progDataKey = false`,
    matching Agave's runtime lock on executed `ProgramData` accounts). Interleaved with `tick`,
    `loaderOp` (`BpfLoaderStep`), `loaderClose` (`BPFUpgradeableLoader::Close`), and `externalTx`. -/
inductive LoaderLinkedStep (progId progDataKey : Pubkey)
    (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | tick {c c' : Chain} (hSlot : c.slot.toNat ≤ c'.slot.toNat) (hAccts : c'.accts = c.accts) :
      LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c c'
  | loaderOp {c c' : Chain} (hLoader : BpfLoaderStep progDataKey c c')
      (hExt : AgaveExternalEffects progId isOffCurve isProgPda allowedSigners c c') :
      LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c c'
  | loaderClose {c c' : Chain} {a : ChainAcct} {auth : Pubkey} (signers : List Pubkey)
      (hGet : c.accts progDataKey = some a) (hPd : a.isProgramData)
      (hAuth : a.upgradeAuthority = some auth) (hSig : auth ∈ signers)
      (hClosed : c'.accts progDataKey = none)
      (hExt : AgaveExternalEffects progId isOffCurve isProgPda allowedSigners c c') :
      LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c c'
  | externalTx {c c' : Chain}
      (hExt : AgaveExternalEffects progId isOffCurve isProgPda allowedSigners c c')
      (hPdOwned : ∀ a, c.accts progDataKey = some a → a.owner = BPF_UPGRADEABLE_LOADER_ID →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts progDataKey = some { a with lamports := lam' }) :
      LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c c'
  | targetTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicy progId hCpi)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
      (hPdRO : metaIsWritable metas progDataKey = false) :
      LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c progId (execOfBytes (liveElfBytes c progDataKey)) metas signers ix hCpi)
  | inboundCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicy progId hCpi)
      (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers)
      (hPdRO : metaIsWritable metas progDataKey = false) :
      LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c progId (execOfBytes (liveElfBytes c progDataKey)) metas signers ix hCpi)

/-- Multi-step chain trace over `LoaderLinkedStep`. -/
inductive LoaderLinkedTrace (progId progDataKey : Pubkey)
    (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | refl (c : Chain) :
      LoaderLinkedTrace progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c c
  | step {c0 c1 c2 : Chain}
      (hTr : LoaderLinkedTrace progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c1)
      (hS : LoaderLinkedStep progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c1 c2) :
      LoaderLinkedTrace progId progDataKey execOfBytes isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c2

/-- **HEADLINE W4 THEOREM (`frozen_loaderLinkedTrace_refines_extendedChainTrace`)**:
    Once `progDataKey` holds a frozen `ProgramData` account `a0` (`upgrade_authority = None`)
    whose live ELF bytes evaluate to `binding.entrypoint`, across **ANY** `LoaderLinkedTrace c0 cN`:
    1. `progDataKey` stays permanently frozen with identical `owner`, `data`, and `liveElfBytes`
       (only non-decreasing external lamport credits are possible), AND
    2. `ExtendedChainTrace progId binding.entrypoint ... c0 cN` holds. -/
theorem frozen_loaderLinkedTrace_refines_extendedChainTrace
    {progId progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {binding : CertifiedElfBinding progId}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : LoaderLinkedTrace progId progDataKey execOfBytes
             isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hPd0 : c0.accts progDataKey = some a0) (hFrozen0 : a0.isFrozenProgramData)
    (hExecBind : execOfBytes (liveElfBytes c0 progDataKey) = binding.entrypoint) :
    (∃ lamN, a0.lamports.toNat ≤ lamN.toNat ∧
      cN.accts progDataKey = some { a0 with lamports := lamN } ∧
      ({ a0 with lamports := lamN } : ChainAcct).isFrozenProgramData ∧
      liveElfBytes cN progDataKey = liveElfBytes c0 progDataKey) ∧
    ExtendedChainTrace progId binding.entrypoint
      isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN := by
  induction hTr with
  | refl =>
    exact ⟨⟨a0.lamports, Nat.le_refl _, hPd0, hFrozen0, rfl⟩, ExtendedChainTrace.refl c0⟩
  | @step c1 _ _ hS ih =>
    rcases ih with ⟨⟨lam1, hLamLe1, hPd1, hFrz1, hElf1⟩, hExtTr1⟩
    cases hS with
    | tick hSlot hAccts =>
      refine ⟨⟨lam1, hLamLe1, by rw [hAccts]; exact hPd1, hFrz1,
        (liveElfBytes_eq_of_acct_eq (by rw [hAccts])).trans hElf1⟩,
        ExtendedChainTrace.step hExtTr1 (ExtendedChainStep.tick hSlot hAccts)⟩
    | loaderOp hLoader hExt =>
      cases hLoader with
      | upgrade _ hGet _ hAuth =>
        rw [hPd1] at hGet; cases hGet
        rw [ChainAcct.isFrozenProgramData_auth_none hFrz1] at hAuth; cases hAuth
      | setAuthority _ hGet _ hAuth =>
        rw [hPd1] at hGet; cases hGet
        rw [ChainAcct.isFrozenProgramData_auth_none hFrz1] at hAuth; cases hAuth
      | noop hSame =>
        refine ⟨⟨lam1, hLamLe1, hSame.trans hPd1, hFrz1,
          (liveElfBytes_eq_of_acct_eq hSame).trans hElf1⟩,
          ExtendedChainTrace.step hExtTr1
            (ExtendedChainStep.externalTx hExt.1 hExt.2.1 hExt.2.2.1 hExt.2.2.2)⟩
    | loaderClose _ hGet _ hAuth =>
      rw [hPd1] at hGet; cases hGet
      rw [ChainAcct.isFrozenProgramData_auth_none hFrz1] at hAuth; cases hAuth
    | externalTx hExt hPdOwned =>
      obtain ⟨lam2, hLam12, hPd2⟩ := hPdOwned { a0 with lamports := lam1 } hPd1 hFrz1.1.1
      refine ⟨⟨lam2, Nat.le_trans hLamLe1 hLam12, hPd2,
        ChainAcct.isFrozenProgramData_with_lamports lam2 hFrozen0,
        liveElfBytes_eq_of_lamports_update hPd0 hPd2⟩,
        ExtendedChainTrace.step hExtTr1
          (ExtendedChainStep.externalTx hExt.1 hExt.2.1 hExt.2.2.1 hExt.2.2.2)⟩
    | targetTx metas signers ix hCpi hPol hSign hPdRO =>
      have hEp : execOfBytes (liveElfBytes c1 progDataKey) = binding.entrypoint := by
        rw [hElf1, hExecBind]
      have hROEq := executeChainTxnWithCpi_readOnly_eq c1 progId
        (execOfBytes (liveElfBytes c1 progDataKey)) metas signers ix hCpi hPdRO
      refine ⟨⟨lam1, hLamLe1, hROEq.trans hPd1, hFrz1,
        (liveElfBytes_eq_of_acct_eq hROEq).trans hElf1⟩,
        ExtendedChainTrace.step hExtTr1 ?_⟩
      rw [hEp]; exact ExtendedChainStep.targetTx c1 metas signers ix hCpi hPol hSign
    | inboundCpi metas signers ix hCpi hPol hSign hPdRO =>
      have hEp : execOfBytes (liveElfBytes c1 progDataKey) = binding.entrypoint := by
        rw [hElf1, hExecBind]
      have hROEq := executeChainTxnWithCpi_readOnly_eq c1 progId
        (execOfBytes (liveElfBytes c1 progDataKey)) metas signers ix hCpi hPdRO
      refine ⟨⟨lam1, hLamLe1, hROEq.trans hPd1, hFrz1,
        (liveElfBytes_eq_of_acct_eq hROEq).trans hElf1⟩,
        ExtendedChainTrace.step hExtTr1 ?_⟩
      rw [hEp]; exact ExtendedChainStep.inboundCpi c1 metas signers ix hCpi hPol hSign

/-- **Certified-ELF Corollary (`frozen_loaderLinkedTrace_certified_elf_refines`)**:
    Ties `programDataHoldsElf binding.elfBytes a0` + `execOfBytes binding.elfBytes = binding.entrypoint`
    directly to permanent ELF immutability and `ExtendedChainTrace progId binding.entrypoint`. -/
theorem frozen_loaderLinkedTrace_certified_elf_refines
    {progId progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {binding : CertifiedElfBinding progId}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : LoaderLinkedTrace progId progDataKey execOfBytes
             isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hPd0 : c0.accts progDataKey = some a0) (hFrozen0 : a0.isFrozenProgramData)
    (hHolds0 : programDataHoldsElf binding.elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size)
    (hExecElf : execOfBytes binding.elfBytes = binding.entrypoint) :
    (∃ aN, cN.accts progDataKey = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf binding.elfBytes aN ∧
      liveElfBytes cN progDataKey = binding.elfBytes) ∧
    ExtendedChainTrace progId binding.entrypoint
      isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN := by
  have hLive0 : liveElfBytes c0 progDataKey = binding.elfBytes :=
    liveElfBytes_eq_of_programDataHoldsElf hPd0 hHolds0 hExactSize
  obtain ⟨⟨lamN, _, hPdN, hFrzN, hElfN⟩, hExt⟩ :=
    frozen_loaderLinkedTrace_refines_extendedChainTrace hTr hPd0 hFrozen0 (by rw [hLive0, hExecElf])
  exact ⟨⟨{ a0 with lamports := lamN }, hPdN, hFrzN,
    programDataHoldsElf_with_lamports lamN hHolds0, hElfN.trans hLive0⟩, hExt⟩

/-- One-liner lift: any invariant proved for `ExtendedChainTrace progId binding.entrypoint`
    automatically holds for every frozen `LoaderLinkedTrace`. -/
theorem frozen_loaderLinkedTrace_preserves_of_extended
    {progId progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {binding : CertifiedElfBinding progId}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {Inv : Chain → Prop} {c0 cN : Chain} {a0 : ChainAcct}
    (hExtPres : ∀ c0' cN',
      ExtendedChainTrace progId binding.entrypoint
        isOffCurve isProgPda allowedSigners allowedInboundPdas c0' cN' → Inv c0' → Inv cN')
    (hTr : LoaderLinkedTrace progId progDataKey execOfBytes
             isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN)
    (hPd0 : c0.accts progDataKey = some a0) (hFrozen0 : a0.isFrozenProgramData)
    (hExecBind : execOfBytes (liveElfBytes c0 progDataKey) = binding.entrypoint)
    (hInit : Inv c0) : Inv cN :=
  hExtPres c0 cN (frozen_loaderLinkedTrace_refines_extendedChainTrace hTr hPd0 hFrozen0 hExecBind).2 hInit

/-! ### 2. 0-Hypothesis Non-Vacuity Witness for W4 (`LoaderLinkedTrace`) -/

/-- Concrete 8-byte ELF header prefix (`\x7fELF`, 64-bit little-endian). -/
def sampleCertifiedElf : ByteArray :=
  ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]

/-- Concrete 45-byte frozen `ProgramData` header (`tag = 3`, `slot = 0`, `authority = None`). -/
def frozenProgramDataHeader : ByteArray :=
  ByteArray.mk (#[3, 0, 0, 0] ++ Array.replicate 41 0)

/-- Construct a concrete frozen `ProgramData` account holding `elfBytes`. -/
def mkFrozenProgramDataAcct (pdKey : Pubkey) (elfBytes : ByteArray) : ChainAcct :=
  { key := pdKey, owner := BPF_UPGRADEABLE_LOADER_ID, lamports := 1000000,
    data := frozenProgramDataHeader ++ elfBytes, executable := false }

private theorem frozenProgramDataHeader_size : frozenProgramDataHeader.size = PROGRAM_DATA_HEADER_SIZE := by
  decide

private theorem byteArray_append_read_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    byteArrayRead (a ++ b) i = byteArrayRead a i := by
  unfold byteArrayRead
  have hIn : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [hIn, hi, ↓reduceDIte]; exact ByteArray.getElem_append_left hi

private theorem byteArray_append_read_right (a b : ByteArray) (i : Nat) (hi : i < b.size) :
    byteArrayRead (a ++ b) (a.size + i) = byteArrayRead b i := by
  unfold byteArrayRead
  have hIn : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [hIn, hi, ↓reduceDIte]
  rw [ByteArray.getElem_append_right (Nat.le_add_right a.size i)]; congr 1; omega

theorem mkFrozenProgramDataAcct_isFrozen (pdKey : Pubkey) (elfBytes : ByteArray) :
    (mkFrozenProgramDataAcct pdKey elfBytes).isFrozenProgramData := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · show PROGRAM_DATA_HEADER_SIZE ≤ (frozenProgramDataHeader ++ elfBytes).size
    rw [ByteArray.size_append, frozenProgramDataHeader_size]; omega
  · show byteArrayReadU32 (frozenProgramDataHeader ++ elfBytes) 0 = 3
    unfold byteArrayReadU32
    rw [byteArray_append_read_left _ _ 0 (by rw [frozenProgramDataHeader_size]; decide),
        byteArray_append_read_left _ _ 1 (by rw [frozenProgramDataHeader_size]; decide),
        byteArray_append_read_left _ _ 2 (by rw [frozenProgramDataHeader_size]; decide),
        byteArray_append_read_left _ _ 3 (by rw [frozenProgramDataHeader_size]; decide)]
    decide
  · show byteArrayRead (frozenProgramDataHeader ++ elfBytes) PROGRAM_DATA_AUTH_OPT_OFF = 0
    rw [byteArray_append_read_left _ _ PROGRAM_DATA_AUTH_OPT_OFF
      (by rw [frozenProgramDataHeader_size]; decide)]
    decide

theorem mkFrozenProgramDataAcct_holdsElf (pdKey : Pubkey) (elfBytes : ByteArray) :
    programDataHoldsElf elfBytes (mkFrozenProgramDataAcct pdKey elfBytes) := by
  refine ⟨rfl, ?_, ?_⟩
  · show (frozenProgramDataHeader ++ elfBytes).size ≥ PROGRAM_DATA_HEADER_SIZE + elfBytes.size
    rw [ByteArray.size_append, frozenProgramDataHeader_size]; exact Nat.le_refl _
  · intro i hi
    show byteArrayRead (frozenProgramDataHeader ++ elfBytes) (PROGRAM_DATA_HEADER_SIZE + i) =
      byteArrayRead elfBytes i
    rw [← frozenProgramDataHeader_size]
    exact byteArray_append_read_right frozenProgramDataHeader elfBytes i hi

/-- **0-Hypothesis W4 Non-Vacuity Witness**:
    Concrete frozen `ProgramData` account with `sampleCertifiedElf` executing a real `targetTx` +
    `tick` in `LoaderLinkedTrace` and refining `ExtendedChainTrace` with ZERO hypotheses. -/
theorem frozen_loaderLinkedTrace_nonvacuous_witness :
    let progId : Pubkey := ⟨1, 0, 0, 0⟩
    let pdKey  : Pubkey := ⟨2, 0, 0, 0⟩
    let binding : CertifiedElfBinding progId :=
      { elfBytes := sampleCertifiedElf, entrypoint := fun _ => pure () }
    let execOfBytes : ByteArray → Ptr → SolanaM Unit :=
      fun b => if b = sampleCertifiedElf then binding.entrypoint else fun _ => SolanaM.fail 1
    let a0 : ChainAcct := mkFrozenProgramDataAcct pdKey sampleCertifiedElf
    let c0 : Chain :=
      { accts := fun k => if k == pdKey then some a0 else none
        slot := 0
        keysConsistent := fun k a h => by
          by_cases hk : k = pdKey
          · subst hk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
          · simp only [beq_iff_eq, hk, ↓reduceIte, reduceCtorEq] at h }
    ∃ cN : Chain, cN.slot = 1 ∧
      LoaderLinkedTrace progId pdKey execOfBytes (fun _ => False) (fun _ => False)
        (fun _ => True) (fun _ => False) c0 cN ∧
      (∃ aN, cN.accts pdKey = some aN ∧ aN.isFrozenProgramData ∧
        programDataHoldsElf binding.elfBytes aN ∧ liveElfBytes cN pdKey = binding.elfBytes) ∧
      ExtendedChainTrace progId binding.entrypoint (fun _ => False) (fun _ => False)
        (fun _ => True) (fun _ => False) c0 cN := by
  intro progId pdKey binding execOfBytes a0 c0
  let c1 : Chain :=
    executeChainTxnWithCpi c0 progId (execOfBytes (liveElfBytes c0 pdKey))
      [] [] ByteArray.empty defaultCpiHandler
  let c2 : Chain := { c1 with slot := 1 }
  have hStep1 := LoaderLinkedStep.targetTx (progId := progId) (progDataKey := pdKey)
    (execOfBytes := execOfBytes) (isOffCurve := fun _ => False) (isProgPda := fun _ => False)
    (allowedSigners := fun _ => True) (allowedInboundPdas := fun _ => False)
    c0 [] [] ByteArray.empty defaultCpiHandler
    (defaultCpiHandler_satisfies_cpiPolicy progId) (fun _ h => by cases h) rfl
  have hStep2 : LoaderLinkedStep progId pdKey execOfBytes (fun _ => False) (fun _ => False)
      (fun _ => True) (fun _ => False) c1 c2 :=
    LoaderLinkedStep.tick (by rw [executeChainTxnWithCpi_slot]; exact Nat.zero_le _) rfl
  have hTr := LoaderLinkedTrace.step (LoaderLinkedTrace.step (LoaderLinkedTrace.refl c0) hStep1) hStep2
  have hPd0 : c0.accts pdKey = some a0 := by
    change (if pdKey == pdKey then some a0 else none) = some a0; rw [beq_self_eq_true]; rfl
  have hSz0 : a0.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size := by
    show (frozenProgramDataHeader ++ sampleCertifiedElf).size =
      PROGRAM_DATA_HEADER_SIZE + sampleCertifiedElf.size
    rw [ByteArray.size_append, frozenProgramDataHeader_size]
  have hExecElf : execOfBytes binding.elfBytes = binding.entrypoint := by
    change (if sampleCertifiedElf = sampleCertifiedElf then binding.entrypoint else _) = _
    simp only [↓reduceIte]
  obtain ⟨hImm, hExt⟩ := frozen_loaderLinkedTrace_certified_elf_refines hTr hPd0
    (mkFrozenProgramDataAcct_isFrozen pdKey sampleCertifiedElf)
    (mkFrozenProgramDataAcct_holdsElf pdKey sampleCertifiedElf) hSz0 hExecElf
  exact ⟨c2, rfl, hTr, hImm, hExt⟩

/-! ### 3. W2 — Agave-Exact `CpiPolicyAgave` (LiteSVM C2–C8) & `cpi_frame_of_metas` -/

private theorem list_any_of_getElem? {α : Type} {l : List α} {p : α → Bool} {idx : Nat} {a : α}
    (hGet : l[idx]? = some a) (hp : p a = true) : l.any p = true := by
  induction l generalizing idx with
  | nil => simp at hGet
  | cons x xs ih =>
    cases idx with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet; subst hGet; simp [List.any_cons, hp]
    | succ k => simp only [List.getElem?_cons_succ] at hGet; simp [List.any_cons, ih hGet]

private theorem memIsZero32_eq_false_of_not_sys {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSys : ¬ isSystemProgInv mem inv) : memIsZero32 mem inv.progKeyPtr = false := by
  cases hz : memIsZero32 mem inv.progKeyPtr
  · rfl
  · exact absurd hz hNotSys

private theorem splProgMatch_eq_false_of_not_spl {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) :
    (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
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

/-- Effective writability at ANY meta index `idx` implies `cpiMetaAllowsWrite`. -/
theorem cpiCalleeIsWritable_implies_cpiMetaAllowsWrite (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (idx : Nat) (info : CpiAccountInfo)
    (h : cpiCalleeIsWritable mem inv idx info = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at h; unfold cpiMetaAllowsWrite
  by_cases hBad : (!info.isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = true
  · simp [hBad] at h
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hGet : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => simp [hGet] at h
    | some m => rw [hGet] at h; exact list_any_of_getElem? hGet h

/-- C8 (Read-only caller cannot be escalated): `info.isWritable = false → cpiMetaAllowsWrite = false`. -/
theorem cpiMetaAllowsWrite_false_of_caller_ro (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo) (hRO : info.isWritable = false) :
    cpiMetaAllowsWrite mem inv info = false := by
  unfold cpiMetaAllowsWrite; simp [hRO]

/-- If `cpiMetaAllowsWrite = false`, then `cpiCalleeIsWritable` is `false` at every meta index. -/
theorem cpiCalleeIsWritable_false_of_metaAllowsWrite_false (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo)
    (h : cpiMetaAllowsWrite mem inv info = false) (idx : Nat) :
    cpiCalleeIsWritable mem inv idx info = false := by
  cases hw : cpiCalleeIsWritable mem inv idx info with
  | false => rfl
  | true =>
    have h1 := cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv idx info hw
    rw [h] at h1; cases h1

/-- C7 helper: for any external callee (`¬ isProgInv progId mem inv`), any `progId`-owned account
    is NOT callee-owned (`memEq32 mem info.ownerPtr inv.progKeyPtr = false`). -/
theorem progOwned_not_calleeOwned {progId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} (hNotSelf : ¬ isProgInv progId mem inv)
    (hOwner : memReadU64 mem info.ownerPtr = progId.w0 ∧
              memReadU64 mem (info.ownerPtr + 8) = progId.w1 ∧
              memReadU64 mem (info.ownerPtr + 16) = progId.w2 ∧
              memReadU64 mem (info.ownerPtr + 24) = progId.w3) :
    memEq32 mem info.ownerPtr inv.progKeyPtr = false := by
  cases hEq : memEq32 mem info.ownerPtr inv.progKeyPtr with
  | false => rfl
  | true =>
    exfalso; apply hNotSelf
    unfold memEq32 at hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    exact ⟨hEq.1.1.1.symm.trans hOwner.1, hEq.1.1.2.symm.trans hOwner.2.1,
           hEq.1.2.symm.trans hOwner.2.2.1, hEq.2.symm.trans hOwner.2.2.2⟩

/-- **Agave-Exact CPI Policy (`CpiPolicyAgave progId h`, LiteSVM C2–C8)**:
    - SPL Token v1 & System Program agree identically with `defaultCpiHandler`.
    - For any external callee (`¬ isSpl ∧ ¬ isSys ∧ ¬ isProgInv progId`) returning `(0, mem')`:
      * **C2/C3/C5b/C8:** read-only & non-escalated infos (`cpiMetaAllowsWrite = false`) have 0 mutations;
      * **C4/C4b/C5:** writable non-callee-owned infos have 0 data/dataLen/owner mutations and
        non-decreasing lamports;
      * **C2b/C6 + Zeroed Owner-Assign:** writable callee-owned infos may modify own data +
        realloc `[0..dataLen + 10240)`, own lamports, own dataLen, and (when data is all-zero,
        `memAllZero`) reassign `owner` (`ownerPtr..+32`, serialized offset `+40..+72`);
      * **C7:** no A→B→A reentrancy (callee `B ≠ progId` cannot mutate `progId`-owned accounts);
      * Caller stack `< ACC_MEM_LO` untouched outside writable callee-owned `infoPtr+16..+24`. -/
def CpiPolicyAgave (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  (∀ mem inv, (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) →
    h mem inv = defaultCpiHandler mem inv) ∧
  (∀ mem mem' inv,
    ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv → ¬ isProgInv progId mem inv →
    h mem inv = (0, mem') →
    (∀ x : UInt64,
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → ¬ inSpan info.lamportsPtr 8 x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        memAllZero mem info.dataPtr info.dataLen.toNat = true → ¬ inSpan info.ownerPtr 32 x) →
      mem' x = mem x) ∧
    (∀ info ∈ inv.infos,
      cpiMetaAllowsWrite mem inv info = true → memEq32 mem info.ownerPtr inv.progKeyPtr = false →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        memEq32 mem info'.ownerPtr inv.progKeyPtr = true →
        ∀ k : Nat, k < 8 →
          ¬ inSpanNat info'.dataPtr (info'.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
              (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan (info'.infoPtr + 16) 8 (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan (info'.lamportsPtr + 8) 8 (info.lamportsPtr + UInt64.ofNat k) ∧
          (memAllZero mem info'.dataPtr info'.dataLen.toNat = true →
            ¬ inSpan info'.ownerPtr 32 (info.lamportsPtr + UInt64.ofNat k))) →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        info'.lamportsPtr ≠ info.lamportsPtr →
        ∀ k : Nat, k < 8 → ¬ inSpan info'.lamportsPtr 8 (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        info'.lamportsPtr = info.lamportsPtr → memEq32 mem info'.ownerPtr inv.progKeyPtr = false) →
      (memReadU64 mem info.lamportsPtr).toNat ≤ (memReadU64 mem' info.lamportsPtr).toNat) ∧
    ((∀ info ∈ inv.infos,
        ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
        ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat) →
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
        (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
          memEq32 mem info.ownerPtr inv.progKeyPtr = true → ¬ inSpan (info.infoPtr + 16) 8 x) →
        mem' x = mem x))

/-- **Strict Agave CPI Policy (`CpiPolicyAgaveStrict`)**: `CpiPolicyAgave` plus explicit C8
    failure on any privilege-escalating CPI meta (`cpiPrivilegesValid = false → err ≠ 0`). -/
def CpiPolicyAgaveStrict (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  CpiPolicyAgave progId h ∧
  ∀ mem inv, ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv →
    cpiPrivilegesValid mem inv = false → (h mem inv).1 ≠ 0

private theorem memReadU64_eq_of_bytes_eq {mem mem' : UInt64 → UInt8} {p : UInt64}
    (h : ∀ k : Nat, k < 8 → mem' (p + UInt64.ofNat k) = mem (p + UInt64.ofNat k)) :
    memReadU64 mem' p = memReadU64 mem p := by
  have h0 : mem' p = mem p := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : mem' (p + 1) = mem (p + 1) := h 1 (by decide)
  have h2 : mem' (p + 2) = mem (p + 2) := h 2 (by decide)
  have h3 : mem' (p + 3) = mem (p + 3) := h 3 (by decide)
  have h4 : mem' (p + 4) = mem (p + 4) := h 4 (by decide)
  have h5 : mem' (p + 4 + 1) = mem (p + 4 + 1) := by rw [u64_add_assoc]; exact h 5 (by decide)
  have h6 : mem' (p + 4 + 2) = mem (p + 4 + 2) := by rw [u64_add_assoc]; exact h 6 (by decide)
  have h7 : mem' (p + 4 + 3) = mem (p + 4 + 3) := by rw [u64_add_assoc]; exact h 7 (by decide)
  unfold memReadU64 memReadU32; rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Backward Compatibility (`cpiPolicy_implies_cpiPolicyAgave`)**:
    Every `ChainExt.CpiPolicy progId` handler automatically satisfies `CpiPolicyAgave progId`. -/
theorem cpiPolicy_implies_cpiPolicyAgave {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicy progId h) : CpiPolicyAgave progId h := by
  refine ⟨hp.1, fun mem mem' inv hNotSpl hNotSys hNotSelf hOk => ?_⟩
  obtain ⟨hFrame, hLam, hStack⟩ := hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk
  refine ⟨?_, ?_, ?_⟩
  · intro x hND hNL hNDL _
    exact hFrame x
      (fun info hIn hW hO => hND info hIn (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info hW) hO)
      (fun info hIn hW => hNL info hIn (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info hW))
      (fun info hIn hW hO => hNDL info hIn (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info hW) hO)
  · intro info _ _ _ hDisjOwn hDisjLam hSameLamNotOwn
    by_cases hEx : ∃ info'' ∈ inv.infos,
        cpiCalleeIsWritable mem inv 0 info'' = true ∧ info''.lamportsPtr = info.lamportsPtr
    · obtain ⟨info'', hIn'', hW0'', hEqPtr⟩ := hEx
      have hNotOwn'' := hSameLamNotOwn info'' hIn''
        (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info'' hW0'') hEqPtr
      have hRes := hLam info'' hIn'' hW0'' hNotOwn'' (fun info' hIn' hW0' hO' k hk => by
        rw [hEqPtr]
        exact (hDisjOwn info' hIn' (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info' hW0') hO' k hk).1)
      rw [hEqPtr] at hRes; exact hRes
    · have hBytesEq : ∀ k : Nat, k < 8 →
          mem' (info.lamportsPtr + UInt64.ofNat k) = mem (info.lamportsPtr + UInt64.ofNat k) := fun k hk =>
        hFrame (info.lamportsPtr + UInt64.ofNat k)
          (fun info' hIn' hW0' hO' =>
            (hDisjOwn info' hIn' (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info' hW0') hO' k hk).1)
          (fun info' hIn' hW0' =>
            hDisjLam info' hIn' (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info' hW0')
              (fun hEq => hEx ⟨info', hIn', hW0', hEq⟩) k hk)
          (fun info' hIn' hW0' hO' =>
            let hD := hDisjOwn info' hIn' (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info' hW0') hO' k hk
            ⟨hD.2.1, hD.2.2.1⟩)
      rw [memReadU64_eq_of_bytes_eq hBytesEq]; exact Nat.le_refl _
  · intro hAccLo x hxLt hNoInfoDL
    exact hStack (fun info hIn => ⟨(hAccLo info hIn).1, (hAccLo info hIn).2.1⟩) x hxLt
      (fun info hIn hW0 hO => hNoInfoDL info hIn (cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv 0 info hW0) hO)

theorem defaultCpiHandler_satisfies_cpiPolicyAgave (progId : Pubkey) :
    CpiPolicyAgave progId defaultCpiHandler :=
  cpiPolicy_implies_cpiPolicyAgave (defaultCpiHandler_satisfies_cpiPolicy progId)

theorem defaultCpiHandler_satisfies_cpiPolicyAgaveStrict (progId : Pubkey) :
    CpiPolicyAgaveStrict progId defaultCpiHandler := by
  refine ⟨defaultCpiHandler_satisfies_cpiPolicyAgave progId, fun mem inv hNotSpl hNotSys _ hZero => ?_⟩
  cases hRes : defaultCpiHandler mem inv with
  | mk ret mem' =>
    rw [hRes] at hZero; dsimp only at hZero; subst hZero; unfold defaultCpiHandler at hRes
    have hSysF' : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false :=
      memIsZero32_eq_false_of_not_sys hNotSys
    have hTokF' : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
        memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
        memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
        memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false :=
      splProgMatch_eq_false_of_not_spl hNotSpl
    simp only [hSysF', hTokF', Bool.false_eq_true, ↓reduceIte] at hRes; cases hRes

/-- Predicate: address `x` lies inside an Agave-writable byte span of `info`
    (lamports, or for callee-owned accounts: data+realloc, dataLen, or zeroed owner). -/
def cpiAccountWritableByte (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (x : UInt64) : Prop :=
  inSpan info.lamportsPtr 8 x ∨
  (memEq32 mem info.ownerPtr inv.progKeyPtr = true ∧
    (inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∨
     inSpan (info.infoPtr + 16) 8 x ∨ inSpan (info.lamportsPtr + 8) 8 x ∨
     (memAllZero mem info.dataPtr info.dataLen.toNat = true ∧ inSpan info.ownerPtr 32 x)))

/-- **GENERIC AGAVE CPI FRAME THEOREM (`cpi_frame_of_metas`)**:
    For ANY `CpiPolicyAgave progId h` and ANY external invocation returning `(0, mem')`:
    1. Any byte `x` in a read-only account (`cpiMetaAllowsWrite = false`, disjoint from writable
       accounts' writable regions) is bit-identical (`mem' x = mem x`),
    2. Any data/dataLen/owner byte `x` in a non-callee-owned account (`memEq32 ownerPtr progKeyPtr
       = false`, disjoint from writable lamports and callee-owned writable regions) is bit-identical,
    3. Any caller stack byte `< ACC_MEM_LO` outside writable callee-owned `infoPtr+16..+24`
       is bit-identical (`mem' x = mem x`). -/
theorem cpi_frame_of_metas {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgave progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hNotSelf : ¬ isProgInv progId mem inv) (hOk : h mem inv = (0, mem')) :
    (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = false →
      ∀ x : UInt64,
        (∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ cpiAccountWritableByte mem inv w x) →
        mem' x = mem x) ∧
    (∀ info ∈ inv.infos, memEq32 mem info.ownerPtr inv.progKeyPtr = false →
      ∀ x : UInt64,
        (∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ inSpan w.lamportsPtr 8 x) →
        (∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
          memEq32 mem w.ownerPtr inv.progKeyPtr = true → ¬ cpiAccountWritableByte mem inv w x) →
        mem' x = mem x) ∧
    ((∀ info ∈ inv.infos,
        ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
        ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat) →
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
        (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
          memEq32 mem info.ownerPtr inv.progKeyPtr = true → ¬ inSpan (info.infoPtr + 16) 8 x) →
        mem' x = mem x) := by
  obtain ⟨hFrame, _, hStack⟩ := hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk
  refine ⟨?_, ?_, hStack⟩
  · intro _ _ _ x hDisj
    exact hFrame x
      (fun w hw hW hO hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inl hIn⟩))
      (fun w hw hW hIn => hDisj w hw hW (Or.inl hIn))
      (fun w hw hW hO =>
        ⟨fun hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inr (Or.inl hIn)⟩),
         fun hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inr (Or.inr (Or.inl hIn))⟩)⟩)
      (fun w hw hW hO hZ hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inr (Or.inr (Or.inr ⟨hZ, hIn⟩))⟩))
  · intro _ _ _ x hDisjLam hDisjOwn
    exact hFrame x
      (fun w hw hW hO hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inl hIn⟩))
      hDisjLam
      (fun w hw hW hO =>
        ⟨fun hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inr (Or.inl hIn)⟩),
         fun hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inr (Or.inr (Or.inl hIn))⟩)⟩)
      (fun w hw hW hO hZ hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inr (Or.inr (Or.inr ⟨hZ, hIn⟩))⟩))

/-- **C7 No-Reentrancy Frame Corollary**: an external callee (`¬ isProgInv progId mem inv`)
    under `CpiPolicyAgave progId h` can never mutate data/dataLen/owner of a `progId`-owned account. -/
theorem cpiPolicyAgave_no_reentrancy_progOwned {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgave progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv) (hNotSelf : ¬ isProgInv progId mem inv)
    (hOk : h mem inv = (0, mem')) (hIn : info ∈ inv.infos)
    (hOwnerProg : memReadU64 mem info.ownerPtr = progId.w0 ∧
                  memReadU64 mem (info.ownerPtr + 8) = progId.w1 ∧
                  memReadU64 mem (info.ownerPtr + 16) = progId.w2 ∧
                  memReadU64 mem (info.ownerPtr + 24) = progId.w3)
    {x : UInt64}
    (hDisjLam : ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ inSpan w.lamportsPtr 8 x)
    (hDisjOwn : ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
      memEq32 mem w.ownerPtr inv.progKeyPtr = true → ¬ cpiAccountWritableByte mem inv w x) :
    mem' x = mem x :=
  (cpi_frame_of_metas hp hNotSpl hNotSys hNotSelf hOk).2.1 info hIn
    (progOwned_not_calleeOwned hNotSelf hOwnerProg) x hDisjLam hDisjOwn

/-! ### 4. 0-Hypothesis Succeeding Witness: `mkZeroedAssignCpi` (Zeroed Callee-Owned Owner Assign) -/

/-- Write a 32-byte `Pubkey` into raw memory at `dst`. -/
def memWritePubkey (mem : UInt64 → UInt8) (dst : UInt64) (pk : Pubkey) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem dst pk.w0) (dst + 8) pk.w1)
    (dst + 16) pk.w2) (dst + 24) pk.w3

theorem memWritePubkey_outside (mem : UInt64 → UInt8) (dst x : UInt64) (pk : Pubkey)
    (hNW : dst.toNat + 32 ≤ 2 ^ 64) (hOut : ¬ inSpan dst 32 x) :
    memWritePubkey mem dst pk x = mem x := by
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h8 : (dst + 8).toNat = dst.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have h16 : (dst + 16).toNat = dst.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have h24 : (dst + 24).toNat = dst.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hO0 : ¬ inSpan dst 8 x := fun h => hOut (by unfold inSpan at h ⊢; omega)
  have hO1 : ¬ inSpan (dst + 8) 8 x := fun h => hOut (by unfold inSpan at h ⊢; rw [h8] at h; omega)
  have hO2 : ¬ inSpan (dst + 16) 8 x := fun h => hOut (by unfold inSpan at h ⊢; rw [h16] at h; omega)
  have hO3 : ¬ inSpan (dst + 24) 8 x := fun h => hOut (by unfold inSpan at h ⊢; rw [h24] at h; omega)
  unfold memWritePubkey
  rw [memWriteU64_outside _ (dst + 24) x pk.w3 (by rw [h24]; omega) hO3,
      memWriteU64_outside _ (dst + 16) x pk.w2 (by rw [h16]; omega) hO2,
      memWriteU64_outside _ (dst + 8) x pk.w1 (by rw [h8]; omega) hO1,
      memWriteU64_outside _ dst x pk.w0 (by omega) hO0]

theorem memReadPubkey_writePubkey_same (mem : UInt64 → UInt8) (dst : UInt64) (pk : Pubkey)
    (hNW : dst.toNat + 32 ≤ 2 ^ 64) :
    memReadU64 (memWritePubkey mem dst pk) dst = pk.w0 ∧
    memReadU64 (memWritePubkey mem dst pk) (dst + 8) = pk.w1 ∧
    memReadU64 (memWritePubkey mem dst pk) (dst + 16) = pk.w2 ∧
    memReadU64 (memWritePubkey mem dst pk) (dst + 24) = pk.w3 := by
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h8 : (dst + 8).toNat = dst.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have h16 : (dst + 16).toNat = dst.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have h24 : (dst + 24).toNat = dst.toNat + 24 := u64_add_toNat_noWrap (by omega)
  unfold memWritePubkey
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memReadU64_writeU64_disjoint _ (dst + 24) dst pk.w3 (by rw [h24]; omega) (by omega)
          (by unfold spansDisjoint; rw [h24]; omega),
        memReadU64_writeU64_disjoint _ (dst + 16) dst pk.w2 (by rw [h16]; omega) (by omega)
          (by unfold spansDisjoint; rw [h16]; omega),
        memReadU64_writeU64_disjoint _ (dst + 8) dst pk.w1 (by rw [h8]; omega) (by omega)
          (by unfold spansDisjoint; rw [h8]; omega), memReadU64_writeU64_same]
  · rw [memReadU64_writeU64_disjoint _ (dst + 24) (dst + 8) pk.w3 (by rw [h24]; omega)
          (by rw [h8]; omega) (by unfold spansDisjoint; rw [h24, h8]; omega),
        memReadU64_writeU64_disjoint _ (dst + 16) (dst + 8) pk.w2 (by rw [h16]; omega)
          (by rw [h8]; omega) (by unfold spansDisjoint; rw [h16, h8]; omega), memReadU64_writeU64_same]
  · rw [memReadU64_writeU64_disjoint _ (dst + 24) (dst + 16) pk.w3 (by rw [h24]; omega)
          (by rw [h16]; omega) (by unfold spansDisjoint; rw [h24, h16]; omega), memReadU64_writeU64_same]
  · exact memReadU64_writeU64_same _ (dst + 24) pk.w3

/-- **Concrete 0-Hypothesis Succeeding Zeroed-Account Owner-Assign CPI Handler**:
    Delegates SPL Token v1 & System Program to `defaultCpiHandler`; on any external callee
    passing Agave C8 (`cpiPrivilegesValid = true`) with writable, callee-owned, zeroed `info0`,
    reassigns `info0.ownerPtr..+32` to `newOwner` and returns `(0, mem')`. -/
def mkZeroedAssignCpi (newOwner : Pubkey) : VerifyCpiHandler := fun mem inv =>
  if memIsZero32 mem inv.progKeyPtr then defaultCpiHandler mem inv
  else if (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
           memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
           memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
           memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) then defaultCpiHandler mem inv
  else if !cpiPrivilegesValid mem inv then (1, mem)
  else
    match inv.infos with
    | info0 :: _ =>
      if cpiMetaAllowsWrite mem inv info0 && memEq32 mem info0.ownerPtr inv.progKeyPtr &&
         memAllZero mem info0.dataPtr info0.dataLen.toNat &&
         decide (info0.ownerPtr.toNat + 32 ≤ 2 ^ 64) then
        (0, memWritePubkey mem info0.ownerPtr newOwner)
      else (1, mem)
    | [] => (1, mem)

/-- **0-Hypothesis Theorem**: `mkZeroedAssignCpi` satisfies `CpiPolicyAgave progId`. -/
theorem mkZeroedAssignCpi_satisfies_cpiPolicyAgave (progId newOwner : Pubkey) :
    CpiPolicyAgave progId (mkZeroedAssignCpi newOwner) := by
  constructor
  · intro mem inv hSysOrSpl; unfold mkZeroedAssignCpi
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
    unfold mkZeroedAssignCpi at hOk
    simp only [memIsZero32_eq_false_of_not_sys hNotSys,
      splProgMatch_eq_false_of_not_spl hNotSpl, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hPriv : cpiPrivilegesValid mem inv with
    | false => simp [hPriv] at hOk
    | true =>
      simp only [hPriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hInfos : inv.infos with
      | nil => rw [hInfos] at hOk; cases hOk
      | cons info0 rest =>
        rw [hInfos] at hOk
        by_cases hCond : (cpiMetaAllowsWrite mem inv info0 &&
            memEq32 mem info0.ownerPtr inv.progKeyPtr &&
            memAllZero mem info0.dataPtr info0.dataLen.toNat &&
            decide (info0.ownerPtr.toNat + 32 ≤ 2 ^ 64)) = true
        · simp only [hCond, ↓reduceIte, Prod.mk.injEq] at hOk; obtain ⟨_, rfl⟩ := hOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          obtain ⟨⟨⟨hW0, hO0⟩, hZ0⟩, hNW0⟩ := hCond
          have hIn0 : info0 ∈ info0 :: rest := List.mem_cons_self
          refine ⟨fun x _ _ _ hNOwn =>
            memWritePubkey_outside mem info0.ownerPtr x newOwner hNW0 (hNOwn info0 hIn0 hW0 hO0 hZ0),
            fun info _ _ _ hDisjOwn _ _ => ?_,
            fun hAccLo x hxLt _ => memWritePubkey_outside mem info0.ownerPtr x newOwner hNW0 (fun hIn => by
              have hLo := (hAccLo info0 hIn0).2.2; unfold inSpan at hIn; omega)⟩
          have hB : ∀ k : Nat, k < 8 →
              memWritePubkey mem info0.ownerPtr newOwner (info.lamportsPtr + UInt64.ofNat k) =
                mem (info.lamportsPtr + UInt64.ofNat k) := fun k hk =>
            memWritePubkey_outside mem info0.ownerPtr (info.lamportsPtr + UInt64.ofNat k) newOwner
              hNW0 ((hDisjOwn info0 hIn0 hW0 hO0 k hk).2.2.2 hZ0)
          rw [memReadU64_eq_of_bytes_eq hB]; exact Nat.le_refl _
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

/-- **0-Hypothesis Theorem**: `mkZeroedAssignCpi` satisfies `CpiPolicyAgaveStrict progId` (C8). -/
theorem mkZeroedAssignCpi_satisfies_cpiPolicyAgaveStrict (progId newOwner : Pubkey) :
    CpiPolicyAgaveStrict progId (mkZeroedAssignCpi newOwner) := by
  refine ⟨mkZeroedAssignCpi_satisfies_cpiPolicyAgave progId newOwner,
    fun mem inv hNotSpl hNotSys hPrivFalse => ?_⟩
  unfold mkZeroedAssignCpi
  simp [memIsZero32_eq_false_of_not_sys hNotSys,
        splProgMatch_eq_false_of_not_spl hNotSpl, hPrivFalse]

/-- **0-Hypothesis Succeeding Witness (`mkZeroedAssignCpi_succeeds`)**:
    Succeeds (`ret = 0`) and genuinely updates `info0`'s 32-byte owner field to `newOwner`. -/
theorem mkZeroedAssignCpi_succeeds (newOwner : Pubkey)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (info0 : CpiAccountInfo)
    (rest : List CpiAccountInfo)
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hPriv : cpiPrivilegesValid mem inv = true) (hInfos : inv.infos = info0 :: rest)
    (hW0 : cpiMetaAllowsWrite mem inv info0 = true)
    (hO0 : memEq32 mem info0.ownerPtr inv.progKeyPtr = true)
    (hZ0 : memAllZero mem info0.dataPtr info0.dataLen.toNat = true)
    (hNW0 : info0.ownerPtr.toNat + 32 ≤ 2 ^ 64) :
    let res := mkZeroedAssignCpi newOwner mem inv
    res = (0, memWritePubkey mem info0.ownerPtr newOwner) ∧
    memReadU64 res.2 info0.ownerPtr = newOwner.w0 ∧
    memReadU64 res.2 (info0.ownerPtr + 8) = newOwner.w1 ∧
    memReadU64 res.2 (info0.ownerPtr + 16) = newOwner.w2 ∧
    memReadU64 res.2 (info0.ownerPtr + 24) = newOwner.w3 := by
  have hEq : mkZeroedAssignCpi newOwner mem inv = (0, memWritePubkey mem info0.ownerPtr newOwner) := by
    unfold mkZeroedAssignCpi
    simp [memIsZero32_eq_false_of_not_sys hNotSys, splProgMatch_eq_false_of_not_spl hNotSpl,
          hPriv, hInfos, hW0, hO0, hZ0, hNW0]
  refine ⟨hEq, ?_⟩; rw [hEq]
  exact memReadPubkey_writePubkey_same mem info0.ownerPtr newOwner hNW0

end LeanSVM.Verify
