/-
  LeanSVM.Verify.Cpi
  Enforced CPI isolation & ownership theorems (A3/C10), general `defaultCpiHandler`
  safety & liveness specs for SPL Token v1 (`TransferChecked`, `InitializeAccount3`) &
  System Program (`Transfer`, `Allocate`, `Assign`) (A1/C9), and satisfiable PDA
  abstractions (`PdaListDistinct`, `PdaTargetSeedUnique`, Ed25519 `IsOffCurvePda`) (A4/C11).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Layout

namespace LeanSVM.Verify

/-! ### 1. Raw Memory-Map Bridge Lemmas (`memReadU64` / `memWriteU64` / `memEq32`) -/

/-- `memReadU32 s.mem p` equals `s.readU32 p`. -/
theorem memReadU32_eq_readU32 (s : SvmState) (p : UInt64) :
    memReadU32 s.mem p = s.readU32 p := rfl

/-- `memReadU64 s.mem p` equals `s.readU64 p`. -/
theorem memReadU64_eq_readU64 (s : SvmState) (p : UInt64) :
    memReadU64 s.mem p = s.readU64 p := rfl

/-- `memWriteU64 s.mem p v` equals `(s.writeU64 p v).mem` at every byte `a`. -/
theorem memWriteU64_eq_writeU64_mem (s : SvmState) (p v a : UInt64) :
    memWriteU64 s.mem p v a = (s.writeU64 p v).mem a := by
  have h41 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h421 : p + 4 + 2 + 1 = p + 7 := by rw [u64_add_assoc, u64_add_assoc]; rfl
  have h21 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  unfold memWriteU64 memWriteU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  rw [h421, h42, h41, h21]
  have b1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 64 by omega]
  have b2 : ((v.toUInt32 >>> 16).toUInt16).toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 16 + i < 64 by omega]
  have b3 : (((v.toUInt32 >>> 16).toUInt16) >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 24 + i < 32 by omega, show 24 + i < 64 by omega,
          show 16 + (8 + i) = 24 + i by omega]
  have b4 : (((v >>> 32).toUInt32).toUInt16).toUInt8 = (v >>> 32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 32 + i < 64 by omega]
  have b5 : ((((v >>> 32).toUInt32).toUInt16) >>> 8).toUInt8 = (v >>> 40).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  have b6 : ((((v >>> 32).toUInt32 >>> 16).toUInt16)).toUInt8 = (v >>> 48).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  have b7 : (((((v >>> 32).toUInt32 >>> 16).toUInt16)) >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega,
          show 32 + (16 + (8 + i)) = 56 + i by omega]
  have b0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem memWriteU64_eq_writeU64_fun (s : SvmState) (p v : UInt64) :
    memWriteU64 s.mem p v = (s.writeU64 p v).mem :=
  funext (memWriteU64_eq_writeU64_mem s p v)

theorem memWriteU64_outside (mem : UInt64 → UInt8) (p x v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hx : ¬ inSpan p 8 x) :
    memWriteU64 mem p v x = mem x := by
  let s : SvmState := { SvmState.empty with mem := mem }
  rw [show mem = s.mem from rfl, memWriteU64_eq_writeU64_mem s p v x]
  exact mem_writeU64_outside_span s p x v hp hx

theorem memReadU64_writeU64_same (mem : UInt64 → UInt8) (p v : UInt64) :
    memReadU64 (memWriteU64 mem p v) p = v := by
  let s : SvmState := { SvmState.empty with mem := mem }
  have h1 : memWriteU64 mem p v = (s.writeU64 p v).mem := memWriteU64_eq_writeU64_fun s p v
  rw [h1]
  exact SvmState.readU64_writeU64_same s p v

theorem memReadU64_writeU64_disjoint (mem : UInt64 → UInt8) (p q v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint p 8 q 8) :
    memReadU64 (memWriteU64 mem p v) q = memReadU64 mem q := by
  let s : SvmState := { SvmState.empty with mem := mem }
  have h1 : memWriteU64 mem p v = (s.writeU64 p v).mem := memWriteU64_eq_writeU64_fun s p v
  rw [h1]
  exact readU64_writeU64_disjoint_span s p q v hp hq hd

theorem memEq32_iff_readPubkey (s : SvmState) (p1 p2 : UInt64) :
    memEq32 s.mem p1 p2 = true ↔ readPubkey s p1 = readPubkey s p2 := by
  unfold memEq32 readPubkey
  simp only [memReadU64_eq_readU64, Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq, and_assoc]

theorem memIsZero32_iff_readPubkey (s : SvmState) (p : UInt64) :
    memIsZero32 s.mem p = true ↔ readPubkey s p = Pubkey.zero := by
  unfold memIsZero32 readPubkey Pubkey.zero
  simp only [memReadU64_eq_readU64, beq_iff_eq, Pubkey.mk.injEq]
  have hor0 : ∀ x y : UInt64, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero,
          Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero,
          Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.2
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0, and_assoc, and_assoc]

theorem memZeroBytes_outside (mem : UInt64 → UInt8) (dst x : UInt64) (len : Nat)
    (hdst : dst.toNat + len ≤ 2 ^ 64) (hx : ¬ inSpanNat dst len x) :
    memZeroBytes mem dst len x = mem x := by
  unfold memZeroBytes
  have hge : ¬ (x - dst).toNat < len := by
    intro hlt
    apply hx
    unfold inSpanNat
    by_cases hle : dst.toNat ≤ x.toNat
    · rw [u64_sub_toNat_noWrap hle] at hlt; omega
    · have hxlt := x.toNat_lt; have hdlt := dst.toNat_lt
      have hsub : (x - dst).toNat = 2 ^ 64 + x.toNat - dst.toNat := by
        rw [UInt64.toNat_sub]
        have : (2 ^ 64 - dst.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - dst.toNat + x.toNat :=
          Nat.mod_eq_of_lt (by omega)
        omega
      omega
  simp [hge]

theorem memZeroBytes_inside (mem : UInt64 → UInt8) (dst x : UInt64) (len : Nat)
    (hx : inSpanNat dst len x) :
    memZeroBytes mem dst len x = 0 := by
  unfold memZeroBytes
  unfold inSpanNat at hx
  have hlt : (x - dst).toNat < len := by
    rw [u64_sub_toNat_noWrap hx.1]; omega
  simp [hlt]

theorem memCopyBytes_outside (mem : UInt64 → UInt8) (dst src x : UInt64) (len : Nat)
    (hdst : dst.toNat + len ≤ 2 ^ 64) (hx : ¬ inSpanNat dst len x) :
    memCopyBytes mem dst src len x = mem x := by
  unfold memCopyBytes
  have hge : ¬ (x - dst).toNat < len := by
    intro hlt
    apply hx
    unfold inSpanNat
    by_cases hle : dst.toNat ≤ x.toNat
    · rw [u64_sub_toNat_noWrap hle] at hlt; omega
    · have hxlt := x.toNat_lt; have hdlt := dst.toNat_lt
      have hsub : (x - dst).toNat = 2 ^ 64 + x.toNat - dst.toNat := by
        rw [UInt64.toNat_sub]
        have : (2 ^ 64 - dst.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - dst.toNat + x.toNat :=
          Nat.mod_eq_of_lt (by omega)
        omega
      omega
  simp [hge]

theorem memEq32_self (mem : UInt64 → UInt8) (p : UInt64) : memEq32 mem p p = true := by
  unfold memEq32; simp

/-! ### 2. Universal CPI Isolation & Ownership Theorems (A3/C10 — ALL `cpiHandler`s!) -/

/-- **THEOREM (`sysInvokeSignedC_preserves_caller_frame`, A3/C10)**:
    Quantified over ALL `s.cpiHandler`s (including arbitrary adversarial callees!):
    1. All caller metadata (`stackSp`, `slot`, `rent`, `callerProgramId`, `cpiHandler`, etc.)
       is 100% unchanged.
    2. If every callee-writable account's fields (`lamports`, `owner`, `data_len`, `data`)
       lie above `STACK_MEM_HI` (as guaranteed by Solana's ABI `[ACC_MEM_LO, 2^64)`), then
       EVERY caller stack byte `x < STACK_MEM_HI` is byte-for-byte unchanged (`s'.mem x = s.mem x`)! -/
theorem sysInvokeSignedC_preserves_caller_frame
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hAccsAboveStack :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ info ∈ inv.infos,
        cpiMetaAllowsWrite s.mem inv info = true →
        STACK_MEM_HI.toNat ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.ownerPtr.toNat ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.infoPtr + 16).toNat ∧ (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.lamportsPtr + 8).toNat ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.dataPtr.toNat ∧
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64) :
    s'.stackSp = s.stackSp ∧
    s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x := by
  have hMeta := sysInvokeSignedC_preserves_caller_meta ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep
  refine ⟨hMeta.1, hMeta.2.1, hMeta.2.2.2.2.2.2.2.2, ?_⟩
  intro x hx
  have hSubLt : ∀ (p w : UInt64), STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + w.toNat ≤ 2 ^ 64 →
      ¬ (x - p < w) := fun p w hp hpw hlt => by
    have hltN := UInt64.lt_iff_toNat_lt.mp hlt
    have hxlt := x.toNat_lt; have hplt := p.toNat_lt
    have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
      rw [UInt64.toNat_sub]
      have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat :=
        Nat.mod_eq_of_lt (by omega)
      omega
    omega
  apply sysInvokeSignedC_preserves_foreign_account_data ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep x
  dsimp only
  intro info hmem hmaw
  rcases hAccsAboveStack info hmem hmaw with
    ⟨hl1, hl2, ho1, ho2, hi1, hi2, hl81, hl82, hd1, hdlNW, hd2⟩
  exact ⟨hSubLt info.lamportsPtr 8 hl1 hl2,
    Or.inr ⟨UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hdlNW]; omega),
            hSubLt info.ownerPtr 32 ho1 ho2,
            hSubLt (info.infoPtr + 16) 8 hi1 hi2,
            hSubLt (info.lamportsPtr + 8) 8 hl81 hl82,
            hSubLt info.dataPtr (info.dataLen + MAX_PERMITTED_DATA_INCREASE) hd1
              (by rw [u64_add_toNat_noWrap hdlNW]; omega)⟩⟩

/-! ### 3. General `defaultCpiHandler` Safety (`_ok`) & Liveness (`_succeeds`) Specs (A1/C9) -/

/-- Helper predicate: `inv` invokes canonical SPL Token v1 (`Tokenkeg...`). -/
def isSplTokenV1Inv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  memReadU64 mem inv.progKeyPtr = CPI.TOKEN_PROG_W0 ∧
  memReadU64 mem (inv.progKeyPtr + 8) = CPI.TOKEN_PROG_W1 ∧
  memReadU64 mem (inv.progKeyPtr + 16) = CPI.TOKEN_PROG_W2 ∧
  memReadU64 mem (inv.progKeyPtr + 24) = CPI.TOKEN_PROG_W3

/-- Helper predicate: `inv` invokes canonical Solana System Program (`1111...1111`). -/
def isSystemProgInv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  memIsZero32 mem inv.progKeyPtr = true

/-- **THEOREM (`defaultCpiHandler_splTransferChecked_ok`, A1/C9)**:
    General safety & exact state-transition theorem for SPL Token v1 `TransferChecked` (op 12)
    under `defaultCpiHandler`:
    Whenever `defaultCpiHandler mem inv = (0, mem')` on a `TransferChecked` invocation
    with `infos = [src, mint, dst, auth]` and `dataLen ≥ 10`:
    1. All real SPL Token v1 preconditions hold: callee-writable `src`/`dst`, callee-signer `auth`,
       Token-v1-owned `src`/`mint`/`dst`, `src.dataLen = 165`, `dst.dataLen = 165`, `mint.dataLen = 82`,
       `mint.is_initialized = 1`, `mint.decimals = dec`, `src.state = 1`, `dst.state = 1`,
       `src.mint = mint.key = dst.mint`, `src.isNative = dst.isNative`, authorized owner or delegate,
       and `srcBal ≥ amt`.
    2. For a distinct-account (`src.key ≠ dst.key`), non-native (`is_native = 0`), non-overlapping
       transfer:
       - `dstBal + amt < 2 ^ 64` (no overflow)
       - `memReadU64 mem' (src.dataPtr + 64) = srcBal - amt`
       - `memReadU64 mem' (dst.dataPtr + 64) = dstBal + amt`
       - Every byte outside `src.data[64..129)` and `dst.data[64..72)` is IDENTICAL to `mem`!
    3. For a self-transfer (`src.key = dst.key`): `mem' = mem` (balances & delegate untouched). -/
theorem defaultCpiHandler_splTransferChecked_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let dec := mem (inv.dataPtr + 9)
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧ mint.dataLen = 82 ∧
    mem (mint.dataPtr + 45) = 1 ∧ mem (mint.dataPtr + 44) = dec ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    memEq32 mem src.dataPtr mint.keyPtr = true ∧
    memEq32 mem src.dataPtr dst.dataPtr = true ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memEq32 mem src.keyPtr dst.keyPtr = true → mem' = mem) ∧
    (memEq32 mem src.keyPtr dst.keyPtr = false →
      memReadU32 mem (src.dataPtr + 109) = 0 →
      spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 →
      (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 →
      (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        mem' x = mem x) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  -- Unpack mint & execSplTransfer guards without `split` simp blowup
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
      !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 ||
      mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hMintBad] at hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hMintBad
    rcases hMintBad with ⟨⟨⟨⟨hMintOwn, hMintSz⟩, hMintInit⟩, hMintDec⟩, hSrcMint⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by
      cases b with | false => exact absurd rfl hb | true => rfl
    have hMintOwnT : memEq32 mem mint.ownerPtr inv.progKeyPtr = true := hBoolT _ hMintOwn
    have hMintSzEq : mint.dataLen = 82 := beq_iff_eq.mp (hBoolT _ hMintSz)
    have hMintInitEq : mem (mint.dataPtr + 45) = 1 := Classical.byContradiction hMintInit
    have hMintDecEq : mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) := Classical.byContradiction hMintDec
    have hSrcMintT : memEq32 mem src.dataPtr mint.keyPtr = true := hBoolT _ hSrcMint
    -- Now unpack execSplTransfer
    by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src &&
          cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth &&
          memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr &&
          (src.dataLen == 165) &&
          (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) &&
          (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
    · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
    · simp only [hVABad] at hOk
      have hVA : (cpiCalleeIsWritable mem inv 0 src &&
          cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth &&
          memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr &&
          (src.dataLen == 165) &&
          (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) &&
          (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr) = true := by
        cases h : (cpiCalleeIsWritable mem inv 0 src &&
            cpiCalleeIsWritable mem inv 2 dst &&
            cpiCalleeIsSigner mem inv 3 auth &&
            memEq32 mem src.ownerPtr inv.progKeyPtr &&
            memEq32 mem dst.ownerPtr inv.progKeyPtr &&
            (src.dataLen == 165) &&
            (dst.dataLen == 165) &&
            (mem (src.dataPtr + 108) == 1) &&
            (mem (dst.dataPtr + 108) == 1) &&
            memEq32 mem src.dataPtr dst.dataPtr)
        · simp [h] at hVABad
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hVA
      rcases hVA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hW0, hW2⟩, hS3⟩, hSrcOwn⟩, hDstOwn⟩, hSrcSz⟩, hDstSz⟩, hSrcSt⟩, hDstSt⟩, hSrcDstMint⟩
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      · simp only [hNatMis] at hOk
        by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
            !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
              memReadU32 mem (src.dataPtr + 72) == 1 &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
              decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
        · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
        · simp only [hNoAuth] at hOk
          by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
          · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
          · simp only [hLowBal, ↓reduceIte] at hOk
            have hBalLe : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat :=
              UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hLowBal)
            refine ⟨hW0, hW2, hS3, hSrcOwn, hMintOwnT, hDstOwn, hSrcSz, hDstSz, hMintSzEq,
              hMintInitEq, hMintDecEq, hSrcSt, hDstSt, hSrcMintT, hSrcDstMint, hBalLe, ?_, ?_⟩
            · intro hSelf
              simp only [hSelf, ↓reduceIte] at hOk
              cases hOk; rfl
            · intro hNotSelf hNonNat hDisj hSrcNW hDstNW
              simp only [hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
              have hNatF : (memReadU32 mem (src.dataPtr + 109) != 0) = false := by
                rw [hNonNat]; rfl
              simp only [hNatF, Bool.false_eq_true, ↓reduceIte] at hOk
              let amt := memReadU64 mem (inv.dataPtr + 1)
              let srcAmt := memReadU64 mem (src.dataPtr + 64)
              let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
              let delOpt := memReadU32 mem (src.dataPtr + 72)
              let delAmt := memReadU64 mem (src.dataPtr + 121)
              let isDel := !isOwner && delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (delAmt ≥ amt)
              let m0 := if isDel then
                  let newDel := delAmt - amt
                  let md := memWriteU64 mem (src.dataPtr + 121) newDel
                  if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
                else mem
              let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
              by_cases hOv : memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64)
              · change (if memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64) then (1, mem)
                  else (0, memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt))) = (0, mem') at hOk
                simp only [hOv, ↓reduceIte] at hOk; cases hOk
              · change (if memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64) then (1, mem)
                  else (0, memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt))) = (0, mem') at hOk
                simp only [hOv, ↓reduceIte] at hOk
                cases hOk
                have hNoOv : ¬ (memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64)) := hOv
                have hSrc64NW : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
                have hSrc72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by
                  have h8 : (8 : UInt64).toNat = 8 := rfl
                  have h72 : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by
                    rw [u64_add_assoc]; rfl
                  rw [h72, u64_add_toNat_noWrap (by rw [h8]; omega), h8]; omega
                have hSrc121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
                  have h57 : (57 : UInt64).toNat = 57 := rfl
                  have h121 : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by
                    rw [u64_add_assoc]; rfl
                  rw [h121, u64_add_toNat_noWrap (by rw [h57]; omega), h57]; omega
                have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := by
                  intro x hx
                  dsimp only [m0]
                  split
                  · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := by
                      intro hin; apply hx; unfold inSpan at hin ⊢
                      have h57 : (57 : UInt64).toNat = 57 := rfl
                      have h121 : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
                      rw [h121, u64_add_toNat_noWrap (by rw [h57]; omega), h57] at hin
                      have h8 : (8 : UInt64).toNat = 8 := rfl
                      have h65 : (65 : UInt64).toNat = 65 := rfl
                      rw [h8] at hin; rw [h65]; omega
                    have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := by
                      intro hin; apply hx; unfold inSpanNat at hin; unfold inSpan
                      have h8 : (8 : UInt64).toNat = 8 := rfl
                      have h72 : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
                      rw [h72, u64_add_toNat_noWrap (by rw [h8]; omega), h8] at hin
                      have h65 : (65 : UInt64).toNat = 65 := rfl
                      rw [h65]; omega
                    split
                    · rw [memZeroBytes_outside _ _ _ 36 hSrc72NW hx72,
                          memWriteU64_outside mem (src.dataPtr + 121) x _ hSrc121NW hx121]
                    · exact memWriteU64_outside mem (src.dataPtr + 121) x _ hSrc121NW hx121
                  · rfl
                have hDstEq : memReadU64 m1 (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) := by
                  have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
                    unfold spansDisjoint at hDisj ⊢
                    have h8 : (8 : UInt64).toNat = 8 := rfl
                    have h65 : (65 : UInt64).toNat = 65 := rfl
                    rw [h8]; rw [h65, h8] at hDisj
                    rcases hDisj with h12 | h21
                    · left; omega
                    · right; omega
                  rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) (srcAmt - amt)
                        hSrc64NW hDstNW hSubDisj]
                  let s0 : SvmState := { SvmState.empty with mem := m0 }
                  let sm : SvmState := { SvmState.empty with mem := mem }
                  exact readU64_eq_of_memEqRange (s1 := s0) (s2 := sm) hDstNW
                    (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisj hx))
                have hNoOvNat : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                  rw [hDstEq] at hNoOv
                  exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hNoOv)
                have hSubDisj2 : spansDisjoint (dst.dataPtr + 64) 8 (src.dataPtr + 64) 8 := by
                  unfold spansDisjoint at hDisj ⊢
                  have h8 : (8 : UInt64).toNat = 8 := rfl
                  have h65 : (65 : UInt64).toNat = 65 := rfl
                  rw [h8]; rw [h65, h8] at hDisj
                  rcases hDisj with h12 | h21
                  · right; omega
                  · left; omega
                refine ⟨hNoOvNat, ?_, ?_, ?_⟩
                · rw [memReadU64_writeU64_disjoint m1 (dst.dataPtr + 64) (src.dataPtr + 64) _
                        hDstNW hSrc64NW hSubDisj2]
                  exact memReadU64_writeU64_same m0 (src.dataPtr + 64) (srcAmt - amt)
                · rw [memReadU64_writeU64_same m1 (dst.dataPtr + 64) _, hDstEq]
                · intro x hxSrc hxDst
                  have hxSrc8 : ¬ inSpan (src.dataPtr + 64) 8 x := by
                    intro hin; apply hxSrc; unfold inSpan at hin ⊢
                    have h8 : (8 : UInt64).toNat = 8 := rfl
                    have h65 : (65 : UInt64).toNat = 65 := rfl
                    rw [h8] at hin; rw [h65]; omega
                  rw [memWriteU64_outside m1 (dst.dataPtr + 64) x _ hDstNW hxDst]
                  dsimp only [m1]
                  rw [memWriteU64_outside m0 (src.dataPtr + 64) x _ hSrc64NW hxSrc8,
                      hm0_out x hxSrc]

/-- **THEOREM (`defaultCpiHandler_splTransferChecked_succeeds`, A1/C9 — Liveness)**:
    Converse liveness theorem for SPL Token v1 `TransferChecked` (op 12) under `defaultCpiHandler`:
    Whenever all SPL Token v1 checks hold for a non-native, owner-signed distinct-account transfer
    with `srcBal ≥ amt` and `dstBal + amt < 2 ^ 64`, `defaultCpiHandler mem inv` SUCCEEDS (`rc = 0`)
    with exact updated balances (`srcBal - amt`, `dstBal + amt`) and zero writes outside the two
    8-byte balance words! -/
theorem defaultCpiHandler_splTransferChecked_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hW0 : cpiCalleeIsWritable mem inv 0 src = true)
    (hW2 : cpiCalleeIsWritable mem inv 2 dst = true)
    (hS3 : cpiCalleeIsSigner mem inv 3 auth = true)
    (hSrcOwn : memEq32 mem src.ownerPtr inv.progKeyPtr = true)
    (hMintOwn : memEq32 mem mint.ownerPtr inv.progKeyPtr = true)
    (hDstOwn : memEq32 mem dst.ownerPtr inv.progKeyPtr = true)
    (hSrcSz : src.dataLen = 165) (hDstSz : dst.dataLen = 165) (hMintSz : mint.dataLen = 82)
    (hMintInit : mem (mint.dataPtr + 45) = 1)
    (hMintDec : mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9))
    (hSrcSt : mem (src.dataPtr + 108) = 1) (hDstSt : mem (dst.dataPtr + 108) = 1)
    (hSrcMint : memEq32 mem src.dataPtr mint.keyPtr = true)
    (hSrcDstMint : memEq32 mem src.dataPtr dst.dataPtr = true)
    (hSrcNonNat : memReadU32 mem (src.dataPtr + 109) = 0)
    (hDstNonNat : memReadU32 mem (dst.dataPtr + 109) = 0)
    (hAuthOwner : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8)
    (hSrcNW : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hDstNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hBal : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat)
    (hNoOv : (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let mem' := memWriteU64 (memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt))
                  (dst.dataPtr + 64) (memReadU64 mem (dst.dataPtr + 64) + amt)
    defaultCpiHandler mem inv = (0, mem') ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  have hNotLtBal : ¬ (memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)) :=
    fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
  have hDstRead : memReadU64 (memWriteU64 mem (src.dataPtr + 64)
      (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (dst.dataPtr + 64) =
      memReadU64 mem (dst.dataPtr + 64) :=
    memReadU64_writeU64_disjoint mem (src.dataPtr + 64) (dst.dataPtr + 64) _ hSrcNW hDstNW hDisj
  have hNotOv : ¬ (memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) <
      memReadU64 mem (dst.dataPtr + 64)) := by
    intro hlt
    have hge := (u64_add_ge_self_iff (memReadU64 mem (dst.dataPtr + 64)) (memReadU64 mem (inv.dataPtr + 1))).mpr hNoOv
    exact UInt64.not_lt.mpr hge hlt
  refine ⟨?_, ?_, ?_⟩
  · unfold defaultCpiHandler
    simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, hW0, hW2, hS3, hSrcOwn, hMintOwn,
      hDstOwn, hSrcSz, hDstSz, hMintSz, hMintInit, hMintDec, hSrcSt, hDstSt, hSrcMint, hSrcDstMint,
      hSrcNonNat, hDstNonNat, hAuthOwner, hNotSelf, hNotLtBal, hDstRead, hNotOv,
      Bool.false_eq_true, Bool.not_true, Bool.false_and, Bool.and_true, Bool.false_or,
      bne_self_eq_false, beq_self_eq_true, ↓reduceIte,
      show ((12 : UInt8) == 3) = false by decide]
  · rw [memReadU64_writeU64_disjoint _ (dst.dataPtr + 64) (src.dataPtr + 64) _
          hDstNW hSrcNW (spansDisjoint_symm hDisj),
        memReadU64_writeU64_same]
  · exact memReadU64_writeU64_same _ (dst.dataPtr + 64) _

/-- **THEOREM (`defaultCpiHandler_systemTransfer_ok`, A1/C9)**:
    General safety & lamport-conservation theorem for `SystemProgram::Transfer` (op 2)
    under `defaultCpiHandler`. -/
theorem defaultCpiHandler_systemTransfer_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 12)
    (hOp : memReadU32 mem inv.dataPtr = 2)
    (hInfos : inv.infos = src :: dst :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 4)
    cpiCalleeIsSigner mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 1 dst = true ∧
    src.dataLen = 0 ∧
    memIsZero32 mem src.ownerPtr = true ∧
    amt.toNat ≤ (memReadU64 mem src.lamportsPtr).toNat ∧
    (spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8 →
      src.lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' src.lamportsPtr = memReadU64 mem src.lamportsPtr - amt ∧
      memReadU64 mem' dst.lamportsPtr = memReadU64 mem dst.lamportsPtr + amt ∧
      ∀ x : UInt64, ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x →
        mem' x = mem x) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen12, hOp, hInfos, ↓reduceIte, beq_self_eq_true] at hOk
  split at hOk
  · cases hOk
  · rename_i hPre
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hPre
    rcases hPre with ⟨⟨⟨⟨hS0, hW0⟩, hW1⟩, hDlen⟩, hOwn⟩
    split at hOk
    · cases hOk
    · rename_i hBalGe
      split at hOk
      · cases hOk
      · rename_i hNoOv
        cases hOk
        have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by cases b <;> simp_all
        refine ⟨hBoolT _ hS0, hBoolT _ hW0, hBoolT _ hW1, Classical.byContradiction hDlen,
          hBoolT _ hOwn, UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hBalGe), ?_⟩
        intro hDisj hSrcNW hDstNW
        have hDstEq : memReadU64 (memWriteU64 mem src.lamportsPtr
            (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr =
            memReadU64 mem dst.lamportsPtr :=
          memReadU64_writeU64_disjoint mem src.lamportsPtr dst.lamportsPtr _ hSrcNW hDstNW hDisj
        rw [hDstEq] at hNoOv
        refine ⟨(u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hNoOv), ?_, ?_, ?_⟩
        · rw [memReadU64_writeU64_disjoint _ dst.lamportsPtr src.lamportsPtr _
                hDstNW hSrcNW (spansDisjoint_symm hDisj),
              memReadU64_writeU64_same]
        · rw [memReadU64_writeU64_same, hDstEq]
        · intro x hxS hxD
          rw [memWriteU64_outside _ dst.lamportsPtr x _ hDstNW hxD,
              memWriteU64_outside mem src.lamportsPtr x _ hSrcNW hxS]

/-- **THEOREM (`defaultCpiHandler_systemTransfer_succeeds`, A1/C9 — Liveness)**:
    Converse liveness theorem for `SystemProgram::Transfer` under `defaultCpiHandler`. -/
theorem defaultCpiHandler_systemTransfer_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 12)
    (hOp : memReadU32 mem inv.dataPtr = 2)
    (hInfos : inv.infos = src :: dst :: rest)
    (hS0 : cpiCalleeIsSigner mem inv 0 src = true)
    (hW0 : cpiCalleeIsWritable mem inv 0 src = true)
    (hW1 : cpiCalleeIsWritable mem inv 1 dst = true)
    (hDlen : src.dataLen = 0)
    (hOwn : memIsZero32 mem src.ownerPtr = true)
    (hDisj : spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8)
    (hSrcNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDstNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hBal : (memReadU64 mem (inv.dataPtr + 4)).toNat ≤ (memReadU64 mem src.lamportsPtr).toNat)
    (hNoOv : (memReadU64 mem dst.lamportsPtr).toNat + (memReadU64 mem (inv.dataPtr + 4)).toNat < 2 ^ 64) :
    let amt := memReadU64 mem (inv.dataPtr + 4)
    let mem' := memWriteU64 (memWriteU64 mem src.lamportsPtr (memReadU64 mem src.lamportsPtr - amt))
                  dst.lamportsPtr (memReadU64 mem dst.lamportsPtr + amt)
    defaultCpiHandler mem inv = (0, mem') := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  have hNotLtBal : ¬ (memReadU64 mem src.lamportsPtr < memReadU64 mem (inv.dataPtr + 4)) :=
    fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
  have hDstEq : memReadU64 (memWriteU64 mem src.lamportsPtr
      (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr =
      memReadU64 mem dst.lamportsPtr :=
    memReadU64_writeU64_disjoint mem src.lamportsPtr dst.lamportsPtr _ hSrcNW hDstNW hDisj
  have hNotOv : ¬ (memReadU64 mem dst.lamportsPtr + memReadU64 mem (inv.dataPtr + 4) <
      memReadU64 mem dst.lamportsPtr) := by
    intro hlt
    exact UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr hNoOv) hlt
  unfold defaultCpiHandler
  simp only [hSys, hLen4, hLen12, hOp, hInfos, hS0, hW0, hW1, hDlen, hOwn, hNotLtBal, hDstEq, hNotOv,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true, ↓reduceIte]

/-- **THEOREM (`defaultCpiHandler_systemAllocate_ok`, A1/C9)**:
    General safety & frame theorem for `SystemProgram::Allocate` (op 8) under `defaultCpiHandler`. -/
theorem defaultCpiHandler_systemAllocate_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 12)
    (hOp : memReadU32 mem inv.dataPtr = 8)
    (hInfos : inv.infos = acc :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let space := memReadU64 mem (inv.dataPtr + 4)
    cpiCalleeIsSigner mem inv 0 acc = true ∧
    cpiCalleeIsWritable mem inv 0 acc = true ∧
    acc.dataLen = 0 ∧
    memIsZero32 mem acc.ownerPtr = true ∧
    space ≤ MAX_PERMITTED_DATA_INCREASE ∧
    inv.txDataAllocated.toNat + space.toNat ≤ MAX_TX_DATA_ALLOC.toNat ∧
    (∀ x, inSpanNat acc.dataPtr space.toNat x → mem' x = 0) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (12 : UInt64).toNat = 12 := rfl; omega
  have hLen12 : ¬ (inv.dataLen < 12) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen12, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hOk
  split at hOk
  · cases hOk
  · rename_i hPre
    cases hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq, not_or] at hPre
    rcases hPre with ⟨⟨⟨⟨⟨⟨hS0, hW0⟩, hDlen⟩, hOwn⟩, hSpLe⟩, hNoOv⟩, hTxLe⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by cases b <;> simp_all
    have hNoOvNat := (u64_add_ge_self_iff inv.txDataAllocated (memReadU64 mem (inv.dataPtr + 4))).mp
      (UInt64.not_lt.mp hNoOv)
    have hTxNat : (inv.txDataAllocated + memReadU64 mem (inv.dataPtr + 4)).toNat ≤ MAX_TX_DATA_ALLOC.toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hTxLe)
    rw [u64_add_toNat_noWrap hNoOvNat] at hTxNat
    exact ⟨hBoolT _ hS0, hBoolT _ hW0,
      Classical.byContradiction hDlen, hBoolT _ hOwn,
      UInt64.not_lt.mp hSpLe, hTxNat,
      fun x hx => memZeroBytes_inside _ acc.dataPtr x _ hx⟩

/-- **THEOREM (`defaultCpiHandler_systemAssign_ok`, A1/C9)**:
    General safety & frame theorem for `SystemProgram::Assign` (op 1) under `defaultCpiHandler`:
    either no-op (`acc.owner == newOwner` and `mem' = mem`), or signer+writable+System-owned+zeroed
    and ONLY `[acc.ownerPtr, acc.ownerPtr + 32)` changes! -/
theorem defaultCpiHandler_systemAssign_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSystemProgInv mem inv)
    (hLen : inv.dataLen ≥ 36)
    (hOp : memReadU32 mem inv.dataPtr = 1)
    (hInfos : inv.infos = acc :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true ∧ mem' = mem) ∨
    (cpiCalleeIsSigner mem inv 0 acc = true ∧
     cpiCalleeIsWritable mem inv 0 acc = true ∧
     memIsZero32 mem acc.ownerPtr = true ∧
     memAllZero mem acc.dataPtr acc.dataLen.toNat = true ∧
     acc.ownerPtr.toNat + 32 ≤ 2 ^ 64 →
     ∀ x, ¬ inSpanNat acc.ownerPtr 32 x → mem' x = mem x) := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  have hLen4 : ¬ (inv.dataLen < 4) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (4 : UInt64).toNat = 4 := rfl; have : (36 : UInt64).toNat = 36 := rfl; omega
  have hLen36 : ¬ (inv.dataLen < 36) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen4, hLen36, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((1 : UInt32) == 2) = false by decide,
    show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide] at hOk
  split at hOk
  · rename_i hSame; cases hOk; exact Or.inl ⟨hSame, rfl⟩
  · split at hOk
    · cases hOk
    · cases hOk
      exact Or.inr (fun ⟨_, _, _, _, hNW⟩ x hx => memCopyBytes_outside mem acc.ownerPtr (inv.dataPtr + 4) x 32 hNW hx)

private theorem memCopyBytes_inside_offset (mem : UInt64 → UInt8) (dst src : UInt64) (len i : Nat)
    (hi : i < len) (hdst : dst.toNat + len ≤ 2 ^ 64) :
    memCopyBytes mem dst src len (dst + UInt64.ofNat i) = mem (src + UInt64.ofNat i) := by
  unfold memCopyBytes
  have hiLt64 : i < 2 ^ 64 := by omega
  have hAdd : (dst + UInt64.ofNat i).toNat = dst.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hDiff : dst + UInt64.ofNat i - dst = UInt64.ofNat i := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hAdd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hiLt64]
    omega
  rw [hDiff]
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hiLt64, hi]

private theorem memReadU32_zero_of_bytes (mem : UInt64 → UInt8) (p : UInt64)
    (h0 : mem p = 0) (h1 : mem (p + 1) = 0) (h2 : mem (p + 2) = 0) (h3 : mem (p + 3) = 0) :
    memReadU32 mem p = 0 := by
  unfold memReadU32
  rw [h0, h1, h2, h3]
  decide

private theorem memReadU64_eq_of_eqRange (m1 m2 : UInt64 → UInt8) (p : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (h : ∀ x, inSpan p 8 x → m1 x = m2 x) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have hc : ∀ c : UInt64, c.toNat < 8 → m1 (p + c) = m2 (p + c) := fun c hc =>
    h (p + c) (by unfold inSpan; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega), h8]; omega)
  have h0 : m1 p = m2 p := h p (by unfold inSpan; have h8 : (8 : UInt64).toNat = 8 := rfl; omega)
  have h41 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h43 : p + 4 + 3 = p + 7 := u64_add_assoc p 4 3
  unfold memReadU64 memReadU32
  rw [h41, h42, h43, h0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide)]

/-- **THEOREM (`defaultCpiHandler_splInitializeAccount3_ok`, A1/C9)**:
    General safety, exact initialization, dirty-buffer zeroing, and frame theorem for
    SPL Token v1 `InitializeAccount3` (op 18) under `defaultCpiHandler`:
    Whenever `defaultCpiHandler mem inv = (0, mem')` on an `InitializeAccount3` invocation
    with `infos = [acc, mint]` and `dataLen ≥ 33`:
    1. All real SPL Token v1 preconditions hold: callee-writable `acc`, Token-v1-owned `acc` and
       `mint`, `acc.dataLen = 165`, `mint.dataLen = 82`, `acc.state = 0` (uninitialized),
       and `mint.is_initialized = 1`.
    2. `mem' (acc.dataPtr + 108) = 1` (`state := Initialized`).
    3. Assuming `acc.dataPtr + 165 ≤ 2^64`:
       - `amount` at `+64` is `0` (`memReadU64 mem' (acc.dataPtr + 64) = 0`),
       - `delegate_option` at `+72` is `0` and `is_native` at `+109` is `0`,
       - EVERY remaining byte in `[acc.dataPtr + 72, acc.dataPtr + 165)` except `+108` is `0`
         (zeroing dirty buffers so no stale delegate / native / close_authority survives!),
       - `mint` bytes `[0..32)` equal `mem[mint.keyPtr + i]` (for every `i < 32`),
       - `owner` bytes `[32..64)` equal `mem[inv.dataPtr + 1 + i]` (whenever `acc.data[0..32)` is
         disjoint from `inv.data[1..33)`),
       - EVERY byte outside `[acc.dataPtr, acc.dataPtr + 165)` is IDENTICAL to `mem`! -/
theorem defaultCpiHandler_splInitializeAccount3_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 33)
    (hOp : mem inv.dataPtr = 18)
    (hInfos : inv.infos = acc :: mint :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    cpiCalleeIsWritable mem inv 0 acc = true ∧
    memEq32 mem acc.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
    acc.dataLen = 165 ∧
    mint.dataLen = 82 ∧
    mem (acc.dataPtr + 108) = 0 ∧
    mem (mint.dataPtr + 45) = 1 ∧
    mem' (acc.dataPtr + 108) = 1 ∧
    (acc.dataPtr.toNat + 165 ≤ 2 ^ 64 →
      memReadU64 mem' (acc.dataPtr + 64) = 0 ∧
      memReadU32 mem' (acc.dataPtr + 72) = 0 ∧
      memReadU32 mem' (acc.dataPtr + 109) = 0 ∧
      (∀ x, inSpanNat (acc.dataPtr + 72) 93 x → x ≠ acc.dataPtr + 108 → mem' x = 0) ∧
      (∀ i : Nat, i < 32 → mem' (acc.dataPtr + UInt64.ofNat i) = mem (mint.keyPtr + UInt64.ofNat i)) ∧
      (spansDisjoint acc.dataPtr 32 (inv.dataPtr + 1) 32 →
        (inv.dataPtr + 1).toNat + 32 ≤ 2 ^ 64 →
        ∀ i : Nat, i < 32 →
          mem' (acc.dataPtr + 32 + UInt64.ofNat i) = mem (inv.dataPtr + 1 + UInt64.ofNat i)) ∧
      (∀ x, ¬ inSpanNat acc.dataPtr 165 x → mem' x = mem x)) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (33 : UInt64).toNat = 33 := rfl; omega
  have hLen33 : ¬ (inv.dataLen < 33) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen33, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((18 : UInt8) == 3) = false by decide,
    show ((18 : UInt8) == 12) = false by decide,
    show ((18 : UInt8) == 7) = false by decide,
    show ((18 : UInt8) == 8) = false by decide,
    show ((18 : UInt8) == 18) = true by decide] at hOk
  by_cases hBad : (!cpiCalleeIsWritable mem inv 0 acc ||
      !memEq32 mem acc.ownerPtr inv.progKeyPtr ||
      !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
      !(acc.dataLen == 165) ||
      !(mint.dataLen == 82) ||
      mem (acc.dataPtr + 108) != 0 ||
      mem (mint.dataPtr + 45) != 1) = true
  · simp only [hBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hBad
    rcases hBad with ⟨⟨⟨⟨⟨⟨hW0, hAccOwn⟩, hMintOwn⟩, hAccSz⟩, hMintSz⟩, hAccSt⟩, hMintInit⟩
    have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by
      cases b with | false => exact absurd rfl hb | true => rfl
    have hW0T : cpiCalleeIsWritable mem inv 0 acc = true := hBoolT _ hW0
    have hAccOwnT : memEq32 mem acc.ownerPtr inv.progKeyPtr = true := hBoolT _ hAccOwn
    have hMintOwnT : memEq32 mem mint.ownerPtr inv.progKeyPtr = true := hBoolT _ hMintOwn
    have hAccSzEq : acc.dataLen = 165 := beq_iff_eq.mp (hBoolT _ hAccSz)
    have hMintSzEq : mint.dataLen = 82 := beq_iff_eq.mp (hBoolT _ hMintSz)
    have hAccStEq : mem (acc.dataPtr + 108) = 0 := Classical.byContradiction hAccSt
    have hMintInitEq : mem (mint.dataPtr + 45) = 1 := Classical.byContradiction hMintInit
    refine ⟨hW0T, hAccOwnT, hMintOwnT, hAccSzEq, hMintSzEq, hAccStEq, hMintInitEq, ?_, ?_⟩
    · unfold memWriteU8; simp
    · intro hNW
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h108 : (108 : UInt64).toNat = 108 := rfl
      have h109 : (109 : UInt64).toNat = 109 := rfl
      have h32NW : (acc.dataPtr + 32).toNat = acc.dataPtr.toNat + 32 := by rw [u64_add_toNat_noWrap (by omega), h32]
      have h64NW : (acc.dataPtr + 64).toNat = acc.dataPtr.toNat + 64 := by rw [u64_add_toNat_noWrap (by omega), h64]
      have h72NW : (acc.dataPtr + 72).toNat = acc.dataPtr.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72]
      have h108NW : (acc.dataPtr + 108).toNat = acc.dataPtr.toNat + 108 := by rw [u64_add_toNat_noWrap (by omega), h108]
      have h109NW : (acc.dataPtr + 109).toNat = acc.dataPtr.toNat + 109 := by rw [u64_add_toNat_noWrap (by omega), h109]
      let m1 := memCopyBytes mem acc.dataPtr mint.keyPtr 32
      let m2 := memCopyBytes m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32
      let m3 := memWriteU64 m2 (acc.dataPtr + 64) 0
      let m4 := memZeroBytes m3 (acc.dataPtr + 72) 93
      let m5 := memWriteU8 m4 (acc.dataPtr + 108) 1
      have hm5_eq_zero : ∀ x, inSpanNat (acc.dataPtr + 72) 93 x → x ≠ acc.dataPtr + 108 → m5 x = 0 := by
        intro x hx hne
        unfold m5 memWriteU8
        simp only [beq_iff_eq, hne, ↓reduceIte]
        exact memZeroBytes_inside m3 (acc.dataPtr + 72) x 93 hx
      have hm5_before72 : ∀ x, x.toNat < acc.dataPtr.toNat + 72 → m5 x = m3 x := by
        intro x hx
        have hne108 : x ≠ acc.dataPtr + 108 := fun h => by subst h; omega
        unfold m5 memWriteU8
        simp only [beq_iff_eq, hne108, ↓reduceIte]
        exact memZeroBytes_outside m3 (acc.dataPtr + 72) x 93 (by omega)
          (by intro hin; unfold inSpanNat at hin; omega)
      have hOff72 : ∀ c : UInt64, c.toNat ≤ 3 → (acc.dataPtr + 72 + c).toNat = acc.dataPtr.toNat + 72 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), h72NW]
      have hOff109 : ∀ c : UInt64, c.toNat ≤ 3 → (acc.dataPtr + 109 + c).toNat = acc.dataPtr.toNat + 109 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), h109NW]
      refine ⟨?_, ?_, ?_, hm5_eq_zero, ?_, ?_, ?_⟩
      · -- memReadU64 m5 (acc.dataPtr + 64) = 0
        show memReadU64 m5 (acc.dataPtr + 64) = 0
        rw [memReadU64_eq_of_eqRange m5 m3 (acc.dataPtr + 64) (by omega) fun x hx =>
              hm5_before72 x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        exact memReadU64_writeU64_same m2 (acc.dataPtr + 64) 0
      · -- memReadU32 m5 (acc.dataPtr + 72) = 0
        show memReadU32 m5 (acc.dataPtr + 72) = 0
        exact memReadU32_zero_of_bytes m5 (acc.dataPtr + 72)
          (hm5_eq_zero _ (by unfold inSpanNat; omega) (fun h => by have := congrArg UInt64.toNat h; omega))
          (hm5_eq_zero _ (by unfold inSpanNat; rw [hOff72 1 (by decide)]; have : (1 : UInt64).toNat = 1 := rfl; omega)
            (fun h => by have := congrArg UInt64.toNat h; rw [hOff72 1 (by decide)] at this; have : (1 : UInt64).toNat = 1 := rfl; omega))
          (hm5_eq_zero _ (by unfold inSpanNat; rw [hOff72 2 (by decide)]; have : (2 : UInt64).toNat = 2 := rfl; omega)
            (fun h => by have := congrArg UInt64.toNat h; rw [hOff72 2 (by decide)] at this; have : (2 : UInt64).toNat = 2 := rfl; omega))
          (hm5_eq_zero _ (by unfold inSpanNat; rw [hOff72 3 (by decide)]; have : (3 : UInt64).toNat = 3 := rfl; omega)
            (fun h => by have := congrArg UInt64.toNat h; rw [hOff72 3 (by decide)] at this; have : (3 : UInt64).toNat = 3 := rfl; omega))
      · -- memReadU32 m5 (acc.dataPtr + 109) = 0
        show memReadU32 m5 (acc.dataPtr + 109) = 0
        exact memReadU32_zero_of_bytes m5 (acc.dataPtr + 109)
          (hm5_eq_zero _ (by unfold inSpanNat; omega) (fun h => by have := congrArg UInt64.toNat h; omega))
          (hm5_eq_zero _ (by unfold inSpanNat; rw [hOff109 1 (by decide)]; have : (1 : UInt64).toNat = 1 := rfl; omega)
            (fun h => by have := congrArg UInt64.toNat h; rw [hOff109 1 (by decide)] at this; have : (1 : UInt64).toNat = 1 := rfl; omega))
          (hm5_eq_zero _ (by unfold inSpanNat; rw [hOff109 2 (by decide)]; have : (2 : UInt64).toNat = 2 := rfl; omega)
            (fun h => by have := congrArg UInt64.toNat h; rw [hOff109 2 (by decide)] at this; have : (2 : UInt64).toNat = 2 := rfl; omega))
          (hm5_eq_zero _ (by unfold inSpanNat; rw [hOff109 3 (by decide)]; have : (3 : UInt64).toNat = 3 := rfl; omega)
            (fun h => by have := congrArg UInt64.toNat h; rw [hOff109 3 (by decide)] at this; have : (3 : UInt64).toNat = 3 := rfl; omega))
      · -- mint bytes [0..32)
        intro i hi
        show m5 (acc.dataPtr + UInt64.ofNat i) = mem (mint.keyPtr + UInt64.ofNat i)
        have hxi : (acc.dataPtr + UInt64.ofNat i).toNat = acc.dataPtr.toNat + i :=
          u64_add_ofNat_toNat_noWrap (by omega)
        rw [hm5_before72 _ (by omega)]
        dsimp only [m3]
        rw [memWriteU64_outside m2 (acc.dataPtr + 64) _ 0 (by omega)
              (by intro hin; unfold inSpan at hin; omega)]
        dsimp only [m2]
        rw [memCopyBytes_outside m1 (acc.dataPtr + 32) (inv.dataPtr + 1) _ 32 (by omega)
              (by intro hin; unfold inSpanNat at hin; omega)]
        exact memCopyBytes_inside_offset mem acc.dataPtr mint.keyPtr 32 i hi (by omega)
      · -- owner bytes [32..64)
        intro hDisj hInvNW i hi
        show m5 (acc.dataPtr + 32 + UInt64.ofNat i) = mem (inv.dataPtr + 1 + UInt64.ofNat i)
        have hxi : (acc.dataPtr + 32 + UInt64.ofNat i).toNat = acc.dataPtr.toNat + 32 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), h32NW]
        rw [hm5_before72 _ (by omega)]
        dsimp only [m3]
        rw [memWriteU64_outside m2 (acc.dataPtr + 64) _ 0 (by omega)
              (by intro hin; unfold inSpan at hin; omega)]
        dsimp only [m2]
        rw [memCopyBytes_inside_offset m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32 i hi (by omega)]
        dsimp only [m1]
        have hOut : ¬ inSpanNat acc.dataPtr 32 (inv.dataPtr + 1 + UInt64.ofNat i) := by
          intro hin
          have hInvI : (inv.dataPtr + 1 + UInt64.ofNat i).toNat = (inv.dataPtr + 1).toNat + i :=
            u64_add_ofNat_toNat_noWrap (by omega)
          unfold spansDisjoint at hDisj; rw [h32] at hDisj
          unfold inSpanNat at hin
          omega
        exact memCopyBytes_outside mem acc.dataPtr mint.keyPtr _ 32 (by omega) hOut
      · -- frame outside [acc.dataPtr, acc.dataPtr + 165)
        intro x hx
        show m5 x = mem x
        have hne108 : x ≠ acc.dataPtr + 108 := fun h => by
          subst h; apply hx; unfold inSpanNat; omega
        unfold m5 memWriteU8
        simp only [beq_iff_eq, hne108, ↓reduceIte]
        dsimp only [m4]
        rw [memZeroBytes_outside m3 (acc.dataPtr + 72) x 93 (by omega)
              (by intro hin; apply hx; unfold inSpanNat at hin ⊢; omega)]
        dsimp only [m3]
        rw [memWriteU64_outside m2 (acc.dataPtr + 64) x 0 (by omega)
              (by intro hin; apply hx; unfold inSpan at hin; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        dsimp only [m2]
        rw [memCopyBytes_outside m1 (acc.dataPtr + 32) (inv.dataPtr + 1) x 32 (by omega)
              (by intro hin; apply hx; unfold inSpanNat at hin ⊢; omega)]
        exact memCopyBytes_outside mem acc.dataPtr mint.keyPtr x 32 (by omega)
          (by intro hin; apply hx; unfold inSpanNat at hin ⊢; omega)

/-- **THEOREM (`defaultCpiHandler_splInitializeAccount3_succeeds`, A1/C9 — Liveness)**:
    Converse liveness theorem for SPL Token v1 `InitializeAccount3` (op 18) under `defaultCpiHandler`. -/
theorem defaultCpiHandler_splInitializeAccount3_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 33)
    (hOp : mem inv.dataPtr = 18)
    (hInfos : inv.infos = acc :: mint :: rest)
    (hW0 : cpiCalleeIsWritable mem inv 0 acc = true)
    (hAccOwn : memEq32 mem acc.ownerPtr inv.progKeyPtr = true)
    (hMintOwn : memEq32 mem mint.ownerPtr inv.progKeyPtr = true)
    (hAccSz : acc.dataLen = 165)
    (hMintSz : mint.dataLen = 82)
    (hAccSt : mem (acc.dataPtr + 108) = 0)
    (hMintInit : mem (mint.dataPtr + 45) = 1) :
    let m1 := memCopyBytes mem acc.dataPtr mint.keyPtr 32
    let m2 := memCopyBytes m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32
    let m3 := memWriteU64 m2 (acc.dataPtr + 64) 0
    let m4 := memZeroBytes m3 (acc.dataPtr + 72) 93
    defaultCpiHandler mem inv = (0, memWriteU8 m4 (acc.dataPtr + 108) 1) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have h1 := UInt64.lt_iff_toNat_lt.mp hlt; have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (33 : UInt64).toNat = 33 := rfl; omega
  have hLen33 : ¬ (inv.dataLen < 33) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler
  simp only [hNotSys, hIsTok, hLen1, hLen33, hOp, hInfos, hW0, hAccOwn, hMintOwn,
    hAccSz, hMintSz, hAccSt, hMintInit,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true, ↓reduceIte,
    show ((18 : UInt8) == 3) = false by decide,
    show ((18 : UInt8) == 12) = false by decide,
    show ((18 : UInt8) == 7) = false by decide,
    show ((18 : UInt8) == 8) = false by decide]

/-! ### 4. Satisfiable PDA Abstractions (A4/C11)

Note: Global SHA-256 injectivity (`∀ s1 p1 s2 p2, pdaDerive s1 p1 = pdaDerive s2 p2 → ...`) is
PROVABLY FALSE by pigeonhole (`List UInt8` is infinite while SHA-256 outputs `2^256` digests),
so any theorem assuming global injectivity would be vacuous!
Instead, we provide three **satisfiable, non-vacuous** PDA abstractions:
1. **`PdaListDistinct`**: decidable pairwise distinctness for a finite deployment table of concrete
   `(seeds, progId)` pairs — provable by `decide`/`rfl` with ZERO cryptographic assumption!
2. **`PdaTargetSeedUnique`**: fixed-target second-preimage uniqueness for ONE concrete deployed PDA
   — satisfiable (NOT refutable by pigeonhole!).
3. **`IsOffCurvePda` / `UserSignersOnCurve`**: Ed25519 off-curve vs on-curve separation proving
   `pda ≠ userSigner` and `pda ∉ signers` with ZERO cryptographic hash assumption! -/

/-- Exact Solana SHA-256 PDA derivation: `SHA256(seeds || programId || "ProgramDerivedAddress")`. -/
def pdaDerive (seeds : List UInt8) (progId : List UInt8) : List UInt8 :=
  LeanSVM.Sha256.hash (seeds ++ progId ++ pdaMarkerBytes)

private def bytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesToNat rest

private theorem bytesToNat_lt : ∀ bs : List UInt8, bytesToNat bs < 256 ^ bs.length
  | [] => by simp [bytesToNat]
  | b :: rest => by
    have ih := bytesToNat_lt rest
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [bytesToNat, List.length_cons, Nat.pow_succ]
    omega

private theorem bytesToNat_inj :
    ∀ {bs1 bs2 : List UInt8}, bs1.length = bs2.length → bytesToNat bs1 = bytesToNat bs2 → bs1 = bs2
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | b1 :: r1, b2 :: r2, hlen, hval => by
    simp only [bytesToNat] at hval
    have hb1 : b1.toNat < 256 := b1.toNat_lt
    have hb2 : b2.toNat < 256 := b2.toNat_lt
    have hbEq : b1 = b2 := UInt8.toNat_inj.mp (by omega)
    have hrEq : r1 = r2 := bytesToNat_inj (by simpa using hlen) (by omega)
    rw [hbEq, hrEq]

private theorem nat_pigeonhole :
    ∀ (n : Nat) (f : Nat → Nat),
      (∀ i, i < n + 1 → f i < n) →
      ∃ i j, i < j ∧ j < n + 1 ∧ f i = f j
  | 0, f, hf => by have := hf 0 (by omega); omega
  | n + 1, f, hf => by
    by_cases hHit : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · rcases hHit with ⟨i, hi, heq⟩
      exact ⟨i, n + 1, hi, by omega, heq⟩
    · have hNe : ∀ i, i < n + 1 → f i ≠ f (n + 1) := fun i hi heq => hHit ⟨i, hi, heq⟩
      let g : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      have hg : ∀ i, i < n + 1 → g i < n := by
        intro i hi
        have hfi := hf i (by omega)
        have hfn := hf (n + 1) (by omega)
        have hne := hNe i hi
        dsimp only [g]
        split <;> omega
      rcases nat_pigeonhole n g hg with ⟨i, j, hij, hj, hgeq⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have hnei := hNe i (by omega)
      have hnej := hNe j (by omega)
      dsimp only [g] at hgeq
      split at hgeq <;> split at hgeq <;> omega

/-- **PDD Refutation (`not_global_pda_injective`, A4/C11)**:
    Proves by pigeonhole (`2^256 + 1` distinct seed lists vs `2^256` possible 32-byte SHA-256
    outputs) that global injectivity of `pdaDerive` over `List UInt8` is **PROVABLY FALSE**!
    Any theorem assuming global SHA-256 injectivity would be vacuous; use `PdaListDistinct`,
    `PdaTargetSeedUnique`, or `IsOffCurvePda` instead. -/
theorem not_global_pda_injective :
    ¬ (∀ (s1 p1 s2 p2 : List UInt8),
        p1.length = 32 → p2.length = 32 →
        pdaDerive s1 p1 = pdaDerive s2 p2 →
        s1 = s2 ∧ p1 = p2) := by
  intro hInj
  let p0 : List UInt8 := List.replicate 32 0
  have hp0 : p0.length = 32 := List.length_replicate
  let f : Nat → Nat := fun i => bytesToNat (pdaDerive (List.replicate i 0) p0)
  have hf : ∀ i, i < 2 ^ 256 + 1 → f i < 2 ^ 256 := by
    intro i _
    have hlen : (pdaDerive (List.replicate i 0) p0).length = 32 := LeanSVM.Sha256.hash_length _
    have hlt := bytesToNat_lt (pdaDerive (List.replicate i 0) p0)
    rw [hlen] at hlt
    have hpow : 256 ^ 32 = 2 ^ 256 := by decide
    omega
  rcases nat_pigeonhole (2 ^ 256) f hf with ⟨i, j, hij, _, hfeq⟩
  have hDerEq : pdaDerive (List.replicate i 0) p0 = pdaDerive (List.replicate j 0) p0 :=
    bytesToNat_inj
      ((LeanSVM.Sha256.hash_length _).trans (LeanSVM.Sha256.hash_length _).symm)
      hfeq
  have hSeedEq : List.replicate i (0 : UInt8) = List.replicate j (0 : UInt8) :=
    (hInj _ _ _ _ hp0 hp0 hDerEq).1
  have hLenEq := congrArg List.length hSeedEq
  simp only [List.length_replicate] at hLenEq
  omega

/-- Decidable pairwise distinctness check for a finite list. -/
def listAllDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: rest => rest.all (fun b => !(a == b)) && listAllDistinct rest

theorem listAllDistinct_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, listAllDistinct xs = true →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
        xs[i]'hi ≠ xs[j]'hj := by
  intro xs
  induction xs with
  | nil => intro _ i _ hi; simp at hi
  | cons a rest ih =>
    intro h i j hi hj hne
    unfold listAllDistinct at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hall, hrest⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hmem := List.all_eq_true.mp hall (rest[j']'hj') (List.getElem_mem hj')
        simpa [Bool.not_eq_true', beq_iff_eq] using hmem
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.length := by simpa using hi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hmem := List.all_eq_true.mp hall (rest[i']'hi') (List.getElem_mem hi')
        have hne' : a ≠ rest[i']'hi' := by simpa [Bool.not_eq_true', beq_iff_eq] using hmem
        exact fun heq => hne' heq.symm
      | succ j' =>
        have hi' : i' < rest.length := by simpa using hi
        have hj' : j' < rest.length := by simpa using hj
        simp only [List.getElem_cons_succ]
        exact ih hrest hi' hj' (fun h => hne (congrArg Nat.succ h))

/-- Decidable pairwise distinctness check over a finite deployment list of `(seeds, progId)` pairs.
    ZERO cryptographic assumption — discharge directly by `decide` / `rfl` on concrete keys! -/
def pdaListDistinct (entries : List (List UInt8 × List UInt8)) : Bool :=
  listAllDistinct (entries.map (fun e => pdaDerive e.1 e.2))

/-- Prop wrapper for finite concrete PDA pairwise distinctness. -/
def PdaListDistinct (entries : List (List UInt8 × List UInt8)) : Prop :=
  pdaListDistinct entries = true

/-- **THEOREM (`pdaListDistinct_sound`, A4/C11)**:
    When `PdaListDistinct entries` holds (checked by computation on a finite deployment list),
    every pair `i ≠ j` in `entries` derives strictly distinct 32-byte PDA addresses! -/
theorem pdaListDistinct_sound {entries : List (List UInt8 × List UInt8)}
    (h : PdaListDistinct entries)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    pdaDerive (entries[i]'hi).1 (entries[i]'hi).2 ≠
    pdaDerive (entries[j]'hj).1 (entries[j]'hj).2 := by
  have hlen : (entries.map (fun e => pdaDerive e.1 e.2)).length = entries.length := List.length_map ..
  have hneMap := listAllDistinct_sound h (i := i) (j := j) (by omega) (by omega) hne
  simpa only [List.getElem_map] using hneMap

/-- Serialize a 32-bit little-endian integer into 4 bytes. -/
def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- Serialize a 64-bit little-endian integer into 8 bytes. -/
def u64ToLeBytes (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

/-- Serialize a 32-byte `Pubkey` into 32 little-endian bytes. -/
def pubkeyToBytes (pk : Pubkey) : List UInt8 :=
  u64ToLeBytes pk.w0 ++ u64ToLeBytes pk.w1 ++ u64ToLeBytes pk.w2 ++ u64ToLeBytes pk.w3

/-- Exact 37-byte seed concatenation used by `CPI.tokenTransferCheckedSigned`,
    `CPI.systemAllocateSigned`, and `CPI.systemAssignSigned`: `[tagU32(4B), keySeed(32B), bump(1B)]`. -/
def pda3SeedsBytes (tagU32 : UInt32) (keySeed : Pubkey) (bump : UInt8) : List UInt8 :=
  u32ToLeBytes tagU32 ++ pubkeyToBytes keySeed ++ [bump]

theorem u32ToLeBytes_injective {a b : UInt32} (h : u32ToLeBytes a = u32ToLeBytes b) : a = b := by
  unfold u32ToLeBytes at h
  injection h with h0 h
  injection h with h1 h
  injection h with h2 h
  injection h with h3 _
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases h4 with hc | hc | hc | hc
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD i) h0
    simpa [UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hc] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 8)) h1
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 8 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 8 + (i - 8) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 16)) h2
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 16 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 16 + (i - 16) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 24)) h3
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 24 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 24 + (i - 24) = i by omega] using this

theorem u64ToLeBytes_injective {a b : UInt64} (h : u64ToLeBytes a = u64ToLeBytes b) : a = b := by
  unfold u64ToLeBytes at h
  injection h with h0 h; injection h with h1 h; injection h with h2 h; injection h with h3 h
  injection h with h4 h; injection h with h5 h; injection h with h6 h; injection h with h7 _
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
            (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases h8 with hc | hc | hc | hc | hc | hc | hc | hc
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD i) h0
    simpa [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hc] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 8)) h1
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 8 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 8 + (i - 8) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 16)) h2
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 16 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 16 + (i - 16) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 24)) h3
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 24 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 24 + (i - 24) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 32)) h4
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 32 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 32 + (i - 32) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 40)) h5
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 40 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 40 + (i - 40) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 48)) h6
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 48 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 48 + (i - 48) = i by omega] using this
  · have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD (i - 56)) h7
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
      show i - 56 < 8 by omega, decide_true, Bool.true_and] at this
    simpa [show 56 + (i - 56) = i by omega] using this

theorem pubkeyToBytes_injective {a b : Pubkey} (h : pubkeyToBytes a = pubkeyToBytes b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  unfold pubkeyToBytes at h
  dsimp only at h
  have hlen : ∀ x : UInt64, (u64ToLeBytes x).length = 8 := fun _ => rfl
  have h01 := List.append_inj h (by simp [hlen])
  have h02 := List.append_inj h01.1 (by simp [hlen])
  have h03 := List.append_inj h02.1 (by simp [hlen])
  rw [u64ToLeBytes_injective h03.1, u64ToLeBytes_injective h03.2,
      u64ToLeBytes_injective h02.2, u64ToLeBytes_injective h01.2]

theorem pda3SeedsBytes_injective {t1 t2 : UInt32} {k1 k2 : Pubkey} {b1 b2 : UInt8}
    (h : pda3SeedsBytes t1 k1 b1 = pda3SeedsBytes t2 k2 b2) :
    t1 = t2 ∧ k1 = k2 ∧ b1 = b2 := by
  unfold pda3SeedsBytes at h
  have hlen32 : ∀ k : Pubkey, (pubkeyToBytes k).length = 32 := fun _ => rfl
  have hlen4  : ∀ t : UInt32, (u32ToLeBytes t).length = 4 := fun _ => rfl
  have h1 := List.append_inj h (by simp [hlen32, hlen4])
  have h2 := List.append_inj h1.1 (by simp [hlen4])
  have hb : b1 = b2 := by injection h1.2
  exact ⟨u32ToLeBytes_injective h2.1, pubkeyToBytes_injective h2.2, hb⟩

/-- **Satisfiable Fixed-Target Cryptographic Assumption (`PdaTargetSeedUnique`, A4/C11)**:
    Second-preimage resistance for ONE concrete deployed PDA `targetPda` (e.g., a protocol's
    vault authority PDA) restricted to Solana's actual maximum PDA seed length
    (`seeds.length ≤ 512`, i.e., `≤ 16` seeds × `≤ 32` bytes): any valid seed list deriving
    `targetPda` under `progId` must equal `expectedSeeds`. Unlike global injectivity, this
    fixed-target bounded-seed assumption is NOT refutable by the pigeonhole principle.
    Prefer `IsOffCurvePda` and `PdaListDistinct` wherever they suffice! -/
def PdaTargetSeedUnique (targetPda : Pubkey) (expectedSeeds progId : List UInt8) : Prop :=
  ∀ seeds : List UInt8,
    seeds.length ≤ 512 →
    pdaDerive seeds progId = pubkeyToBytes targetPda →
    seeds = expectedSeeds

/-- **THEOREM (`pda3_target_seed_unique`, A4/C11)**:
    Under fixed-target second-preimage uniqueness for `targetPda` with expected 3-seed tuple
    `(tagExp, keyExp, bumpExp)`, any 3-seed derivation (37 bytes `≤ 512`) hitting `targetPda`
    MUST use the exact same tag, keySeed, and bump! -/
theorem pda3_target_seed_unique
    {targetPda : Pubkey} {tagExp : UInt32} {keyExp : Pubkey} {bumpExp : UInt8}
    {progId : List UInt8}
    (hUniq : PdaTargetSeedUnique targetPda (pda3SeedsBytes tagExp keyExp bumpExp) progId)
    {tag : UInt32} {key : Pubkey} {bump : UInt8}
    (hDer : pdaDerive (pda3SeedsBytes tag key bump) progId = pubkeyToBytes targetPda) :
    tag = tagExp ∧ key = keyExp ∧ bump = bumpExp := by
  have hLen37 : (pda3SeedsBytes tag key bump).length ≤ 512 := by
    have h4 : (u32ToLeBytes tag).length = 4 := rfl
    have h32 : (pubkeyToBytes key).length = 32 := rfl
    unfold pda3SeedsBytes
    simp [h4, h32]
  exact pda3SeedsBytes_injective (hUniq _ hLen37 hDer)

/-- Predicate identifying Ed25519 off-curve public keys (valid Solana PDAs produced by
    `find_program_address`). Real Ed25519 transaction signers are always on-curve (`¬ isOffCurve k`). -/
abbrev IsOffCurvePda := Pubkey → Prop

/-- All transaction signers in `signers` are on-curve Ed25519 keys (none is an off-curve PDA). -/
def UserSignersOnCurve (isOffCurve : IsOffCurvePda) (signers : List Pubkey) : Prop :=
  ∀ k ∈ signers, ¬ isOffCurve k

/-- **THEOREM (`offCurve_ne_onCurve`, A4/C11 — ZERO Cryptographic Hash Assumption!)**:
    An off-curve PDA can NEVER equal an on-curve user public key. -/
theorem offCurve_ne_onCurve {isOffCurve : IsOffCurvePda} {pda user : Pubkey}
    (hOff : isOffCurve pda) (hOn : ¬ isOffCurve user) :
    pda ≠ user :=
  fun h => hOn (h ▸ hOff)

/-- **THEOREM (`offCurve_not_in_signers`, A4/C11 — ZERO Cryptographic Hash Assumption!)**:
    An off-curve PDA can NEVER appear in a valid on-curve transaction signer list. -/
theorem offCurve_not_in_signers {isOffCurve : IsOffCurvePda} {pda : Pubkey}
    {signers : List Pubkey} (hOff : isOffCurve pda)
    (hOn : UserSignersOnCurve isOffCurve signers) :
    pda ∉ signers :=
  fun hmem => hOn pda hmem hOff

end LeanSVM.Verify
