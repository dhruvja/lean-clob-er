/-
  LeanSVM.Runtime
  Pure executable SVM memory/syscall semantics for Lean 4 formal verification,
  paired with `@[noinline]` hardware intrinsics recognized by the native Lean→sBPF compiler.

  Key design invariant:
  - In Lean 4 proofs: every operation has transparent, axiom-free semantics over `SvmState`.
  - In sBPF codegen: `SvmState` is a zero-cost ghost token (0 registers, 0 memory),
    and every `raw*` / `sys*` primitive compiles directly to 1 sBPF instruction or syscall.
-/
import LeanSVM.Types
import LeanSVM.Sha256

namespace LeanSVM

/-! ### Raw Memory Helpers & Faithful CPI Invocation Model -/

/-- Read a little-endian `UInt32` directly from a raw byte map `mem`. -/
def memReadU32 (mem : UInt64 → UInt8) (addr : UInt64) : UInt32 :=
  let b0 := (mem addr).toUInt32
  let b1 := (mem (addr + 1)).toUInt32
  let b2 := (mem (addr + 2)).toUInt32
  let b3 := (mem (addr + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Read a little-endian `UInt64` directly from a raw byte map `mem`. -/
def memReadU64 (mem : UInt64 → UInt8) (addr : UInt64) : UInt64 :=
  (memReadU32 mem addr).toUInt64 ||| ((memReadU32 mem (addr + 4)).toUInt64 <<< 32)

/-- Write a single byte to a raw byte map `mem`. -/
def memWriteU8 (mem : UInt64 → UInt8) (addr : UInt64) (v : UInt8) : UInt64 → UInt8 :=
  fun a => if a == addr then v else mem a

/-- Write a little-endian `UInt32` to a raw byte map `mem`. -/
def memWriteU32 (mem : UInt64 → UInt8) (addr : UInt64) (v : UInt32) : UInt64 → UInt8 :=
  let m0 := memWriteU8 mem addr v.toUInt8
  let m1 := memWriteU8 m0 (addr + 1) (v >>> 8).toUInt8
  let m2 := memWriteU8 m1 (addr + 2) (v >>> 16).toUInt8
  memWriteU8 m2 (addr + 3) (v >>> 24).toUInt8

/-- Write a little-endian `UInt64` to a raw byte map `mem`. -/
def memWriteU64 (mem : UInt64 → UInt8) (addr v : UInt64) : UInt64 → UInt8 :=
  let m0 := memWriteU8 mem addr v.toUInt8
  let m1 := memWriteU8 m0 (addr + 1) (v >>> 8).toUInt8
  let m2 := memWriteU8 m1 (addr + 2) (v >>> 16).toUInt8
  let m3 := memWriteU8 m2 (addr + 3) (v >>> 24).toUInt8
  let m4 := memWriteU8 m3 (addr + 4) (v >>> 32).toUInt8
  let m5 := memWriteU8 m4 (addr + 5) (v >>> 40).toUInt8
  let m6 := memWriteU8 m5 (addr + 6) (v >>> 48).toUInt8
  memWriteU8 m6 (addr + 7) (v >>> 56).toUInt8

/-- Copy `len` bytes from `src` to `dst` inside a raw byte map `mem` (snapshot copy, O(1) lookup). -/
def memCopyBytes (mem : UInt64 → UInt8) (dst src : UInt64) (len : Nat) : UInt64 → UInt8 :=
  fun a =>
    let off := (a - dst).toNat
    if off < len then mem (src + UInt64.ofNat off) else mem a

/-- Zero `len` bytes starting at `dst` inside a raw byte map `mem` (O(1) lookup). -/
def memZeroBytes (mem : UInt64 → UInt8) (dst : UInt64) (len : Nat) : UInt64 → UInt8 :=
  fun a =>
    if (a - dst).toNat < len then 0 else mem a

/-- Read `n` consecutive bytes starting at `addr` from a raw byte map `mem`. -/
def memReadBytes (mem : UInt64 → UInt8) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => mem addr :: memReadBytes mem (addr + 1) k

/-- Returns `true` iff all 32 bytes at `ptr` are zero (canonical Solana System Program ID `1111...1111`). -/
def memIsZero32 (mem : UInt64 → UInt8) (ptr : UInt64) : Bool :=
  (memReadU64 mem ptr ||| memReadU64 mem (ptr + 8) |||
   memReadU64 mem (ptr + 16) ||| memReadU64 mem (ptr + 24)) == 0

/-- Returns `true` iff the 32-byte pubkeys at `a` and `b` are byte-for-byte identical. -/
def memEq32 (mem : UInt64 → UInt8) (a b : UInt64) : Bool :=
  memReadU64 mem a == memReadU64 mem b &&
  memReadU64 mem (a + 8) == memReadU64 mem (b + 8) &&
  memReadU64 mem (a + 16) == memReadU64 mem (b + 16) &&
  memReadU64 mem (a + 24) == memReadU64 mem (b + 24)

/-- Returns `true` iff all `n` bytes starting at `ptr` are zero (Agave `is_zeroed`). -/
def memAllZero (mem : UInt64 → UInt8) (ptr : UInt64) : Nat → Bool
  | 0 => true
  | k + 1 => mem ptr == 0 && memAllZero mem (ptr + 1) k

/-- Agave `MAX_PERMITTED_DATA_INCREASE` (10 KiB per realloc / CPI allocate). -/
abbrev MAX_PERMITTED_DATA_INCREASE : UInt64 := 10240

/-- Agave `MAX_PERMITTED_ACCOUNTS_DATA_ALLOCATIONS_PER_TRANSACTION` (20 MiB per tx). -/
abbrev MAX_TX_DATA_ALLOC : UInt64 := 20971520

/-- Agave `MAX_SIGNERS` (max PDA signer-seed groups in `sol_invoke_signed_c`). -/
abbrev MAX_CPI_SIGNERS : UInt64 := 16

/-- Agave `MAX_SEEDS` (max individual seeds per PDA signer group). -/
abbrev MAX_PDA_SEEDS : UInt64 := 16

/-- Agave `MAX_SEED_LEN` (max byte length of one PDA seed). -/
abbrev MAX_PDA_SEED_LEN : UInt64 := 32

/-- ASCII bytes of `"ProgramDerivedAddress"` (21 bytes). -/
def pdaMarkerBytes : List UInt8 :=
  [80, 114, 111, 103, 114, 97, 109, 68, 101, 114, 105, 118, 101, 100, 65, 100, 100, 114, 101, 115, 115]

/-- Decoded 16-byte `SolAccountMeta` struct (`[pubkey_ptr:u64, is_writable:u8, is_signer:u8, pad:6]`). -/
structure CpiAccountMeta where
  pubkeyPtr  : UInt64
  isWritable : Bool
  isSigner   : Bool
  deriving Repr, BEq

/-- Decoded 56-byte `SolAccountInfo` struct passed to `sol_invoke_signed_c`. -/
structure CpiAccountInfo where
  infoPtr     : UInt64
  keyPtr      : UInt64
  lamportsPtr : UInt64
  dataLen     : UInt64
  dataPtr     : UInt64
  ownerPtr    : UInt64
  isSigner    : Bool
  isWritable  : Bool
  deriving Repr, BEq

/-- Decoded CPI call passed to `sol_invoke_signed_c(ixPtr, infosPtr, infosLen, seedsPtr, seedsLen)`. -/
structure CpiInvocation where
  progKeyPtr      : UInt64
  metasPtr        : UInt64
  metasLen        : UInt64
  dataPtr         : UInt64
  dataLen         : UInt64
  infos           : List CpiAccountInfo
  seedsPtr        : UInt64
  seedsLen        : UInt64
  callerProgramId : List UInt8 := List.replicate 32 0
  txDataAllocated : UInt64 := 0
  deriving Repr, BEq

/-- Decode `n` consecutive 16-byte `SolAccountMeta` entries starting at `metasPtr`. -/
def decodeCpiMetas (mem : UInt64 → UInt8) (metasPtr : UInt64) : Nat → List CpiAccountMeta
  | 0 => []
  | k + 1 =>
    let m : CpiAccountMeta :=
      { pubkeyPtr  := memReadU64 mem metasPtr
        isWritable := mem (metasPtr + 8) != 0
        isSigner   := mem (metasPtr + 9) != 0 }
    m :: decodeCpiMetas mem (metasPtr + 16) k

/-- Decode `n` consecutive 56-byte `SolAccountInfo` entries starting at `infosPtr`. -/
def decodeCpiInfos (mem : UInt64 → UInt8) (infosPtr : UInt64) : Nat → List CpiAccountInfo
  | 0 => []
  | k + 1 =>
    let info : CpiAccountInfo :=
      { infoPtr     := infosPtr
        keyPtr      := memReadU64 mem infosPtr
        lamportsPtr := memReadU64 mem (infosPtr + 8)
        dataLen     := memReadU64 mem (infosPtr + 16)
        dataPtr     := memReadU64 mem (infosPtr + 24)
        ownerPtr    := memReadU64 mem (infosPtr + 32)
        isSigner    := mem (infosPtr + 48) != 0
        isWritable  := mem (infosPtr + 49) != 0 }
    info :: decodeCpiInfos mem (infosPtr + 56) k

/-- Decode a 40-byte `SolInstruction` + `infosLen` `SolAccountInfo` array from `mem`. -/
def decodeCpiInvocation (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (callerProgramId : List UInt8 := List.replicate 32 0)
    (txDataAllocated : UInt64 := 0) : CpiInvocation :=
  { progKeyPtr      := memReadU64 mem ixPtr
    metasPtr        := memReadU64 mem (ixPtr + 8)
    metasLen        := memReadU64 mem (ixPtr + 16)
    dataPtr         := memReadU64 mem (ixPtr + 24)
    dataLen         := memReadU64 mem (ixPtr + 32)
    infos           := decodeCpiInfos mem infosPtr infosLen.toNat
    seedsPtr        := seedsPtr
    seedsLen        := seedsLen
    callerProgramId := callerProgramId
    txDataAllocated := txDataAllocated }

/-- Decode one PDA signer seed slice array (`numSeeds` × 16-byte `SolSignerSeedC [addr, len]`),
    enforcing Agave's `MAX_SEED_LEN = 32` bound on each seed. -/
def decodeSignerSeedGroup (mem : UInt64 → UInt8) (seedsArrPtr : UInt64) : Nat → Option (List UInt8)
  | 0 => some []
  | k + 1 =>
    let addr := memReadU64 mem seedsArrPtr
    let len  := memReadU64 mem (seedsArrPtr + 8)
    if len > MAX_PDA_SEED_LEN || (len != 0 && addr == 0) then none
    else
      match decodeSignerSeedGroup mem (seedsArrPtr + 16) k with
      | none => none
      | some rest => some (memReadBytes mem addr len.toNat ++ rest)

/-- Check whether any of `n` consecutive 16-byte `SolSignerSeedsC` groups derives `keyPtr`
    via `SHA256(seeds || callerProgramId || "ProgramDerivedAddress")` (enforcing Agave's
    `MAX_SEEDS = 16` and `MAX_SEED_LEN = 32` bounds).
    Note: checks exact SHA-256 PDA hash derivation without ed25519 off-curve decompression. -/
def cpiSignedBySeedsLoop (mem : UInt64 → UInt8) (callerProgId : List UInt8)
    (keyPtr signersPtr : UInt64) : Nat → Bool
  | 0 => false
  | k + 1 =>
    let seedsArrPtr := memReadU64 mem signersPtr
    let numSeeds    := memReadU64 mem (signersPtr + 8)
    let matched :=
      if numSeeds > MAX_PDA_SEEDS || (numSeeds != 0 && seedsArrPtr == 0) || callerProgId.length != 32 then
        false
      else
        match decodeSignerSeedGroup mem seedsArrPtr numSeeds.toNat with
        | none => false
        | some seedBytes =>
          let digest := LeanSVM.Sha256.hash (seedBytes ++ callerProgId ++ pdaMarkerBytes)
          digest == memReadBytes mem keyPtr 32
    matched || cpiSignedBySeedsLoop mem callerProgId keyPtr (signersPtr + 16) k

/-- Returns `true` iff `keyPtr` is validly authorized by one of `seedsLen` PDA signer-seed groups. -/
def cpiSignedBySeeds (mem : UInt64 → UInt8) (callerProgId : List UInt8)
    (keyPtr seedsPtr seedsLen : UInt64) : Bool :=
  if seedsLen == 0 || seedsLen > MAX_CPI_SIGNERS || seedsPtr == 0 then false
  else cpiSignedBySeedsLoop mem callerProgId keyPtr seedsPtr seedsLen.toNat

/-- Agave `sol_invoke_signed_c` privilege-escalation guard:
    - Enforces `seedsLen <= 16` and non-null `seedsPtr` when `seedsLen > 0`.
    - Enforces `metasLen <= 255` and non-null `metasPtr` when `metasLen > 0`
      (rejects `metasLen > 0 && metasPtr == 0` instead of bypassing checks!).
    - Validates every `SolAccountMeta` against `inv.infos`: no read-only account may be escalated
      to writable, and no non-signer account may be escalated to signer unless authorized by
      `inv.seedsPtr`/`inv.seedsLen` for `inv.callerProgramId`. -/
def cpiPrivilegesValid (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  if inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0) then false
  else if inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0) then false
  else if inv.metasLen == 0 then true
  else
    let metas := decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat
    metas.all fun m =>
      match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
      | none => false
      | some info =>
        (!m.isWritable || info.isWritable) &&
        (!m.isSigner || info.isSigner ||
          cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)

/-- Effective callee signer privilege for `inv.infos[idx]`:
    requires non-empty `SolAccountMeta` (`metasLen > 0 && metasPtr != 0`), a matching
    `SolAccountMeta` at `idx` with `isSigner = true`, AND caller `info.isSigner` OR valid PDA seeds.
    NEVER falls back to caller privileges when `metasPtr == 0` or `metasLen == 0`! -/
def cpiCalleeIsSigner (mem : UInt64 → UInt8) (inv : CpiInvocation) (idx : Nat)
    (info : CpiAccountInfo) : Bool :=
  if inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    let auth := info.isSigner ||
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen
    match (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | some m => m.isSigner && memEq32 mem info.keyPtr m.pubkeyPtr && auth
    | none   => false

/-- Effective callee writable privilege for `inv.infos[idx]`:
    requires caller `info.isWritable`, non-empty `SolAccountMeta` (`metasLen > 0 && metasPtr != 0`),
    AND a matching `SolAccountMeta` at `idx` with `isWritable = true`.
    NEVER falls back to caller privileges when `metasPtr == 0` or `metasLen == 0`! -/
def cpiCalleeIsWritable (mem : UInt64 → UInt8) (inv : CpiInvocation) (idx : Nat)
    (info : CpiAccountInfo) : Bool :=
  if !info.isWritable || inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    match (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | some m => m.isWritable && memEq32 mem info.keyPtr m.pubkeyPtr
    | none   => false

/-- Effective Agave callee writability for `info` across `inv`'s `SolAccountMeta` table:
    an account is writable by the CPI callee iff BOTH the caller holds it writable
    (`info.isWritable = true`) AND `inv`'s `SolAccountMeta` table passes it writable
    (`m.isWritable = true` for a matching pubkey). -/
def cpiMetaAllowsWrite (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) : Bool :=
  if !info.isWritable || inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    (decodeCpiMetas origMem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isWritable && memEq32 origMem info.keyPtr m.pubkeyPtr)

/-- Precomputed per-account Agave write window for one CPI call (computed ONCE per account
    at CPI commit rather than re-evaluated on every byte read!). -/
structure CpiWriteWindow where
  lamportsPtr     : UInt64
  lamportsAllowed : Bool
  ownerPtr        : UInt64
  infoPtr         : UInt64
  dataPtr         : UInt64
  maxLen          : UInt64
  isOwned         : Bool

/-- Compute the Agave write window for one `SolAccountInfo` (returns `none` if not callee-writable).
    Enforces Agave's account-ownership rule: `owner`, `data_len`, and `data` require
    `memEq32 origMem info.ownerPtr inv.progKeyPtr = true`; non-owned writable accounts may
    only receive non-decreasing lamport credits. -/
def cpiWriteWindowOf (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) : Option CpiWriteWindow :=
  if !cpiMetaAllowsWrite origMem inv info then none
  else
    let isOwned := memEq32 origMem info.ownerPtr inv.progKeyPtr
    let lamportsAllowed :=
      isOwned || memReadU64 proposedMem info.lamportsPtr ≥ memReadU64 origMem info.lamportsPtr
    let maxLen :=
      if !isOwned then 0
      else
        let newLen := memReadU64 proposedMem (info.infoPtr + 16)
        if newLen > info.dataLen then
          if newLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then newLen
          else info.dataLen + MAX_PERMITTED_DATA_INCREASE
        else info.dataLen
    some {
      lamportsPtr     := info.lamportsPtr
      lamportsAllowed := lamportsAllowed
      ownerPtr        := info.ownerPtr
      infoPtr         := info.infoPtr
      dataPtr         := info.dataPtr
      maxLen          := maxLen
      isOwned         := isOwned
    }

/-- O(1) address-membership check against a precomputed `CpiWriteWindow`. -/
@[inline] def CpiWriteWindow.contains (w : CpiWriteWindow) (a : UInt64) : Bool :=
  (w.lamportsAllowed && (a - w.lamportsPtr < 8)) ||
  (w.isOwned && (
    (a - w.ownerPtr < 32) ||
    (a - (w.infoPtr + 16) < 8) ||
    (a - (w.lamportsPtr + 8) < 8) ||
    (a - w.dataPtr < w.maxLen)))

/-- Agave write-protection & ownership predicate for one `SolAccountInfo`:
    - Only accounts writable in BOTH caller `SolAccountInfo` AND callee `SolAccountMeta`
      (`cpiMetaAllowsWrite`) may be modified at all.
    - **Agave Account-Ownership Rule (A3/C10)**: `owner` (32B), `data_len` (`infoPtr+16` &
      `lamportsPtr+8`), and `data` (up to `dataLen + 10240`) may ONLY be modified when the
      account is owned by the CPI callee (`memEq32 origMem info.ownerPtr inv.progKeyPtr = true`).
    - `lamports` (8B) may be modified freely by the account's owner, or credited (non-decreasing)
      by any callee holding the account writable. -/
def cpiAccountWritable (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (a : UInt64) : Bool :=
  match cpiWriteWindowOf origMem proposedMem inv info with
  | none => false
  | some w => w.contains a

/-- Returns `true` iff address `a` lies within an account field writable by the callee in `inv`. -/
def cpiAddrWritable (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (a : UInt64) : Bool :=
  inv.infos.any (cpiAccountWritable origMem proposedMem inv · a)

theorem filterMap_any_contains_eq_cpiAddrWritable (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (infos : List CpiAccountInfo) (a : UInt64) :
    (infos.filterMap (cpiWriteWindowOf origMem proposedMem inv)).any (·.contains a) =
      infos.any (cpiAccountWritable origMem proposedMem inv · a) := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    simp only [List.filterMap_cons, List.any_cons]
    cases h : cpiWriteWindowOf origMem proposedMem inv info with
    | none => simp [cpiAccountWritable, h, ih]
    | some w => simp [cpiAccountWritable, h, ih]

/-- Total clamped data-length growth across callee-owned writable `infos` (for Agave's 20 MiB per-tx budget). -/
def cpiTotalDataIncrease (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) :
    List CpiAccountInfo → UInt64
  | [] => 0
  | info :: rest =>
    let inc : UInt64 :=
      if !cpiMetaAllowsWrite origMem inv info || !memEq32 origMem info.ownerPtr inv.progKeyPtr then 0
      else
        let newLen := memReadU64 proposedMem (info.infoPtr + 16)
        if newLen > info.dataLen then
          let delta := newLen - info.dataLen
          if delta ≤ MAX_PERMITTED_DATA_INCREASE then delta else MAX_PERMITTED_DATA_INCREASE
        else 0
    inc + cpiTotalDataIncrease origMem proposedMem inv rest

/-- Built-in Agave-faithful CPI handler for canonical Solana programs:
    - **System Program** (`1111...1111`):
      - `Transfer` (op 2): enforces `from` signer, both writable, `from.dataLen == 0`
        (`InvalidArgument`), `from.owner == SystemProgram` (`ExternalAccountLamportSpend`),
        sufficient lamports, and overflow-free destination credit.
      - `Allocate` (op 8): enforces signer, writable, `dataLen == 0` & System-owned
        (`AccountAlreadyInUse`), `space <= 10240`, and Agave's 20 MiB per-transaction
        data-allocation budget (`MAX_TX_DATA_ALLOC`).
      - `Assign` (op 1): matches Agave's exact no-op fast path (`acc.owner == newOwner`
        returns `0` even on read-only/non-signer/non-zero accounts); otherwise enforces
        signer, writable, System-owned, and all-zero account data (`memAllZero`).
    - **SPL Token v1 ONLY** (`Tokenkeg...` — Token-2022 `TokenzQd...` is explicitly rejected here
      and out of SPL v1 scope because extensions like `TransferFee`/`TransferHook` alter semantics):
      `Transfer` (op 3), `TransferChecked` (op 12), `MintTo` (op 7), `Burn` (op 8), and
      `InitializeAccount3` (op 18), enforcing REAL `spl-token` v1 checks:
      - `account.owner == TOKEN_PROGRAM_ID`, exact account size `dataLen == 165` & mint size `82`
      - `src.mint == dst.mint` (and `== mint.key`, `mint.is_initialized == 1`, `mint.decimals == dec`
        for `TransferChecked`)
      - `state == 1` (`Initialized`) on both `src` and `dst` (rejecting `0` Uninitialized and `2` Frozen)
      - Native wSOL (`is_native` @ `+109..113`): rejected in `Burn` (`NativeNotSupported`);
        in `Transfer`/`TransferChecked`, rejects native/non-native mismatch and updates BOTH
        token `amount` AND account `lamports` when transferring native wSOL
      - Authority check: `auth` signed AND (`auth.key == src.owner` OR valid delegate with
        `delegateOption == 1`, `delegate == auth.key`, `delegatedAmount >= amount`)
      - Self-transfer (`src.key == dst.key`): validates privileges/frozen/balance and returns `Ok`
        WITHOUT decrementing `delegated_amount` (matching real `spl-token`)
      - Delegate exhaustion (`newDelegated == 0`): clears BOTH `delegateOption` (`+72..76`) AND all
        32 bytes of `delegate` (`+76..108`) (`COption::None`)
      - `InitializeAccount3`: zeroes ALL remaining bytes `+72..165` before setting `state := 1`
      **Explicit model abstractions**: SPL Token-2022 extensions (`TransferFee`, `TransferHook`,
      `ConfidentialTransfer`, etc.) and multisig (`355B`) authorities are not modeled, and
      `cpiSignedBySeedsLoop` checks SHA-256 PDA derivation without ed25519 off-curve decompression.
    Returns `(1, mem)` for unknown programs (including Token-2022) or failed precondition checks.
    Note: Universal proofs over `∀ s : SvmState` quantify over arbitrary `s.cpiHandler`, so
    proving unsound "CPI leaves writable accounts unchanged" theorems is impossible! -/
def defaultCpiHandler (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  let w0 := memReadU64 mem inv.progKeyPtr
  let w1 := memReadU64 mem (inv.progKeyPtr + 8)
  let w2 := memReadU64 mem (inv.progKeyPtr + 16)
  let w3 := memReadU64 mem (inv.progKeyPtr + 24)
  let isSystem := (w0 ||| w1 ||| w2 ||| w3) == 0
  let isSplTokenV1 :=
    w0 == 0x93a165d7e1f6dd06 && w1 == 0xac79ebce46e1cbd9 &&
    w2 == 0x91375b5fed85b41c && w3 == 0xa900ff7e85f58c3a
  let validTokSize (len : UInt64) : Bool := len == 165
  let validMintSize (len : UInt64) : Bool := len == 82
  let execSplTransfer (src dst auth : CpiAccountInfo) (srcIdx dstIdx authIdx : Nat)
      (amt : UInt64) : UInt64 × (UInt64 → UInt8) :=
    let validAccs :=
      cpiCalleeIsWritable mem inv srcIdx src &&
      cpiCalleeIsWritable mem inv dstIdx dst &&
      cpiCalleeIsSigner mem inv authIdx auth &&
      memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr &&
      validTokSize src.dataLen &&
      validTokSize dst.dataLen &&
      mem (src.dataPtr + 108) == 1 &&
      mem (dst.dataPtr + 108) == 1 &&
      memEq32 mem src.dataPtr dst.dataPtr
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
          else if memEq32 mem src.keyPtr dst.keyPtr then
            -- Self-transfer: validate privileges/frozen/balance and return Ok WITHOUT decrementing delegate!
            (0, mem)
          else
            let m0 :=
              if isDelegate then
                let newDel := delAmt - amt
                let md := memWriteU64 mem (src.dataPtr + 121) newDel
                -- When delegate allowance hits 0, clear BOTH delegate_option (+72..76) AND 32B delegate (+76..108)
                if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
              else mem
            let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
            let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
            if dstAmt + amt < dstAmt then (1, mem)
            else
              let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
              if srcIsNative then
                -- Native wSOL transfer: also move `amt` lamports from `src` to `dst`
                let srcLam := memReadU64 m2 src.lamportsPtr
                let dstLam := memReadU64 m2 dst.lamportsPtr
                if srcLam < amt || dstLam + amt < dstLam then (1, mem)
                else
                  let m3 := memWriteU64 m2 src.lamportsPtr (srcLam - amt)
                  (0, memWriteU64 m3 dst.lamportsPtr (dstLam + amt))
              else
                (0, m2)
  if isSystem then
    if inv.dataLen < 4 then (1, mem)
    else
      let op := memReadU32 mem inv.dataPtr
      if op == 2 then
        -- SystemProgram::Transfer(lamports: u64): [from(W,S), to(W)]
        if inv.dataLen < 12 then (1, mem)
        else match inv.infos with
          | src :: dst :: _ =>
            if !cpiCalleeIsSigner mem inv 0 src ||
               !cpiCalleeIsWritable mem inv 0 src ||
               !cpiCalleeIsWritable mem inv 1 dst ||
               src.dataLen != 0 ||
               !memIsZero32 mem src.ownerPtr then (1, mem)
            else
              let amt := memReadU64 mem (inv.dataPtr + 4)
              let srcLam := memReadU64 mem src.lamportsPtr
              if srcLam < amt then (1, mem)
              else
                let m1 := memWriteU64 mem src.lamportsPtr (srcLam - amt)
                let dstLam := memReadU64 m1 dst.lamportsPtr
                if dstLam + amt < dstLam then (1, mem)
                else (0, memWriteU64 m1 dst.lamportsPtr (dstLam + amt))
          | _ => (1, mem)
      else if op == 8 then
        -- SystemProgram::Allocate(space: u64): [acc(W,S)]
        if inv.dataLen < 12 then (1, mem)
        else match inv.infos with
          | acc :: _ =>
            let space := memReadU64 mem (inv.dataPtr + 4)
            let newTxAlloc := inv.txDataAllocated + space
            if !cpiCalleeIsSigner mem inv 0 acc ||
               !cpiCalleeIsWritable mem inv 0 acc ||
               acc.dataLen != 0 ||
               !memIsZero32 mem acc.ownerPtr ||
               space > MAX_PERMITTED_DATA_INCREASE ||
               newTxAlloc < inv.txDataAllocated ||
               newTxAlloc > MAX_TX_DATA_ALLOC then (1, mem)
            else
              let m1 := memWriteU64 mem (acc.infoPtr + 16) space
              let m2 := memWriteU64 m1 (acc.lamportsPtr + 8) space
              (0, memZeroBytes m2 acc.dataPtr space.toNat)
          | _ => (1, mem)
      else if op == 1 then
        -- SystemProgram::Assign(owner: Pubkey): [acc(W,S)] (no-op if already assigned to owner)
        if inv.dataLen < 36 then (1, mem)
        else match inv.infos with
          | acc :: _ =>
            if memEq32 mem acc.ownerPtr (inv.dataPtr + 4) then
              -- Agave fast path: assigning to the current owner is a no-op even on read-only accounts
              (0, mem)
            else if !cpiCalleeIsSigner mem inv 0 acc ||
                    !cpiCalleeIsWritable mem inv 0 acc ||
                    !memIsZero32 mem acc.ownerPtr ||
                    !memAllZero mem acc.dataPtr acc.dataLen.toNat then (1, mem)
            else (0, memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32)
          | _ => (1, mem)
      else (1, mem)
  else if isSplTokenV1 then
    if inv.dataLen < 1 then (1, mem)
    else
      let op := mem inv.dataPtr
      if op == 3 then
        -- SPL Token v1 Transfer(amount: u64): [src(W), dst(W), auth(S)]
        if inv.dataLen < 9 then (1, mem)
        else match inv.infos with
          | src :: dst :: auth :: _ =>
            execSplTransfer src dst auth 0 1 2 (memReadU64 mem (inv.dataPtr + 1))
          | _ => (1, mem)
      else if op == 12 then
        -- SPL Token v1 TransferChecked(amount: u64, decimals: u8): [src(W), mint, dst(W), auth(S)]
        if inv.dataLen < 10 then (1, mem)
        else match inv.infos with
          | src :: mint :: dst :: auth :: _ =>
            let amt := memReadU64 mem (inv.dataPtr + 1)
            let dec := mem (inv.dataPtr + 9)
            let mintDec := mem (mint.dataPtr + 44)
            let mintInit := mem (mint.dataPtr + 45)
            if !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !validMintSize mint.dataLen ||
               mintInit != 1 ||
               mintDec != dec ||
               !memEq32 mem src.dataPtr mint.keyPtr then (1, mem)
            else
              execSplTransfer src dst auth 0 2 3 amt
          | _ => (1, mem)
      else if op == 7 then
        -- SPL Token v1 MintTo(amount: u64): [mint(W), dst(W), auth(S)]
        if inv.dataLen < 9 then (1, mem)
        else match inv.infos with
          | mint :: dst :: auth :: _ =>
            let amt := memReadU64 mem (inv.dataPtr + 1)
            if !cpiCalleeIsWritable mem inv 0 mint ||
               !cpiCalleeIsWritable mem inv 1 dst ||
               !cpiCalleeIsSigner mem inv 2 auth ||
               !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !memEq32 mem dst.ownerPtr inv.progKeyPtr ||
               !validMintSize mint.dataLen ||
               !validTokSize dst.dataLen ||
               mem (mint.dataPtr + 45) != 1 ||
               memReadU32 mem mint.dataPtr != 1 ||
               !memEq32 mem (mint.dataPtr + 4) auth.keyPtr ||
               mem (dst.dataPtr + 108) != 1 ||
               !memEq32 mem dst.dataPtr mint.keyPtr then (1, mem)
            else
              let sup := memReadU64 mem (mint.dataPtr + 36)
              let dstAmt := memReadU64 mem (dst.dataPtr + 64)
              if sup + amt < sup || dstAmt + amt < dstAmt then (1, mem)
              else
                let m1 := memWriteU64 mem (mint.dataPtr + 36) (sup + amt)
                (0, memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt))
          | _ => (1, mem)
      else if op == 8 then
        -- SPL Token v1 Burn(amount: u64): [src(W), mint(W), auth(S)]
        -- Rejects native wSOL accounts (`is_native != 0`, matching `TokenError::NativeNotSupported`)!
        if inv.dataLen < 9 then (1, mem)
        else match inv.infos with
          | src :: mint :: auth :: _ =>
            let amt := memReadU64 mem (inv.dataPtr + 1)
            if !cpiCalleeIsWritable mem inv 0 src ||
               !cpiCalleeIsWritable mem inv 1 mint ||
               !cpiCalleeIsSigner mem inv 2 auth ||
               !memEq32 mem src.ownerPtr inv.progKeyPtr ||
               !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !validTokSize src.dataLen ||
               !validMintSize mint.dataLen ||
               mem (mint.dataPtr + 45) != 1 ||
               mem (src.dataPtr + 108) != 1 ||
               memReadU32 mem (src.dataPtr + 109) != 0 ||
               !memEq32 mem src.dataPtr mint.keyPtr then (1, mem)
            else
              let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
              let delOpt := memReadU32 mem (src.dataPtr + 72)
              let delAmt := memReadU64 mem (src.dataPtr + 121)
              let isDelegate := !isOwner && delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && delAmt ≥ amt
              if !isOwner && !isDelegate then (1, mem)
              else
                let srcAmt := memReadU64 mem (src.dataPtr + 64)
                let sup := memReadU64 mem (mint.dataPtr + 36)
                if srcAmt < amt || sup < amt then (1, mem)
                else
                  let m0 :=
                    if isDelegate then
                      let newDel := delAmt - amt
                      let md := memWriteU64 mem (src.dataPtr + 121) newDel
                      if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
                    else mem
                  let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
                  (0, memWriteU64 m1 (mint.dataPtr + 36) (sup - amt))
          | _ => (1, mem)
      else if op == 18 then
        -- SPL Token v1 InitializeAccount3(owner: Pubkey): [acc(W), mint]
        -- Zeroes ALL remaining bytes `+72..165` (`delegate_option`, `delegate`, `is_native`,
        -- `delegated_amount`, `close_authority`) before setting `state := 1` so dirty buffers
        -- can NEVER leak stale authority/delegate/native flags!
        if inv.dataLen < 33 then (1, mem)
        else match inv.infos with
          | acc :: mint :: _ =>
            if !cpiCalleeIsWritable mem inv 0 acc ||
               !memEq32 mem acc.ownerPtr inv.progKeyPtr ||
               !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !validTokSize acc.dataLen ||
               !validMintSize mint.dataLen ||
               mem (acc.dataPtr + 108) != 0 ||
               mem (mint.dataPtr + 45) != 1 then (1, mem)
            else
              let m1 := memCopyBytes mem acc.dataPtr mint.keyPtr 32
              let m2 := memCopyBytes m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32
              let m3 := memWriteU64 m2 (acc.dataPtr + 64) 0
              let m4 := memZeroBytes m3 (acc.dataPtr + 72) 93
              (0, memWriteU8 m4 (acc.dataPtr + 108) 1)
          | _ => (1, mem)
      else (1, mem)
  else (1, mem)

/-- Solana `#[repr(C)]` 24-byte `Rent` sysvar fields (mainnet defaults: `3480`, `2.0`, `50`). -/
structure RentSysvar where
  /-- Rental rate in lamports per byte-year (default `3480`). -/
  lamportsPerByteYear    : UInt64 := 3480
  /-- Rent-exemption threshold as IEEE-754 `f64` bit pattern (default `2.0` = `0x4000000000000000`). -/
  exemptionThresholdBits : UInt64 := 0x4000000000000000
  /-- Percentage of collected rent burned (default `50`). -/
  burnPercent            : UInt8  := 50
  deriving Repr, BEq, DecidableEq

/-- Serialize `RentSysvar` to Agave's exact 24-byte `#[repr(C)]` layout (little-endian `u64` +
    `f64` bits + `u8` + **7 zeroed alignment padding bytes `17..23`** matching Agave `CloneZeroed`). -/
def RentSysvar.toBytes (r : RentSysvar) : List UInt8 :=
  [ r.lamportsPerByteYear.toUInt8,
    (r.lamportsPerByteYear >>> 8).toUInt8,
    (r.lamportsPerByteYear >>> 16).toUInt8,
    (r.lamportsPerByteYear >>> 24).toUInt8,
    (r.lamportsPerByteYear >>> 32).toUInt8,
    (r.lamportsPerByteYear >>> 40).toUInt8,
    (r.lamportsPerByteYear >>> 48).toUInt8,
    (r.lamportsPerByteYear >>> 56).toUInt8,
    r.exemptionThresholdBits.toUInt8,
    (r.exemptionThresholdBits >>> 8).toUInt8,
    (r.exemptionThresholdBits >>> 16).toUInt8,
    (r.exemptionThresholdBits >>> 24).toUInt8,
    (r.exemptionThresholdBits >>> 32).toUInt8,
    (r.exemptionThresholdBits >>> 40).toUInt8,
    (r.exemptionThresholdBits >>> 48).toUInt8,
    (r.exemptionThresholdBits >>> 56).toUInt8,
    r.burnPercent,
    0, 0, 0, 0, 0, 0, 0 ]

theorem RentSysvar.toBytes_length (r : RentSysvar) : r.toBytes.length = 24 := rfl

/-- Agave `MAX_RETURN_DATA = 1024` bytes. -/
def MAX_RETURN_DATA : UInt64 := 1024

/-- Pure functional model of the Solana Virtual Machine state for kernel-checked proofs. -/
structure SvmState where
  /-- Byte-addressable virtual memory (`addr -> byte`). -/
  mem     : UInt64 → UInt8
  /-- Program log output buffer (newest appended at end). -/
  logs    : List String := []
  /-- Next available stack buffer address (grows downward from `0x200001000`). -/
  stackSp : UInt64 := 0x200001000
  /-- Mock clock slot (used by `sysGetClock` in pure Lean proofs). -/
  slot                : UInt64 := 0
  /-- Mock clock epoch start timestamp (signed i64 bit pattern). -/
  epochStartTimestamp : UInt64 := 0
  /-- Mock clock epoch. -/
  epoch               : UInt64 := 0
  /-- Mock clock leader schedule epoch. -/
  leaderScheduleEpoch : UInt64 := 0
  /-- Mock clock Unix timestamp (signed i64 bit pattern). -/
  unixTimestamp       : UInt64 := 0
  /-- Mock Rent sysvar (used by `sysGetRent` in pure Lean proofs). -/
  rent                : RentSysvar := {}
  /-- Program return data buffer set via `sysSetReturnData` (max `MAX_RETURN_DATA = 1024` bytes). -/
  returnData          : List UInt8 := []
  /-- Program ID that set `returnData`. -/
  returnDataProgramId : List UInt8 := []
  /-- 32-byte executing program ID (used to verify PDA signer seeds in `sysInvokeSignedC`). -/
  callerProgramId     : List UInt8 := List.replicate 32 0
  /-- Cumulative account data bytes allocated in the current transaction (Agave 20 MiB budget). -/
  txDataAllocated     : UInt64 := 0
  /-- Pluggable CPI callee semantics `(mem, inv) ↦ (rc, proposedMem)` constrained by
      Agave's writable-account writeback boundary in `sysInvokeSignedC`. -/
  cpiHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := defaultCpiHandler

namespace SvmState

def empty : SvmState := { mem := fun _ => 0 }

def readU8 (s : SvmState) (addr : UInt64) : UInt8 :=
  s.mem addr

def readU16 (s : SvmState) (addr : UInt64) : UInt16 :=
  let b0 := (s.mem addr).toUInt16
  let b1 := (s.mem (addr + 1)).toUInt16
  b0 ||| (b1 <<< 8)

def readU32 (s : SvmState) (addr : UInt64) : UInt32 :=
  let b0 := (s.mem addr).toUInt32
  let b1 := (s.mem (addr + 1)).toUInt32
  let b2 := (s.mem (addr + 2)).toUInt32
  let b3 := (s.mem (addr + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def readU64 (s : SvmState) (addr : UInt64) : UInt64 :=
  let lo := (s.readU32 addr).toUInt64
  let hi := (s.readU32 (addr + 4)).toUInt64
  lo ||| (hi <<< 32)

def writeU8 (s : SvmState) (addr : UInt64) (v : UInt8) : SvmState :=
  { s with mem := fun a => if a == addr then v else s.mem a }

def writeU16 (s : SvmState) (addr : UInt64) (v : UInt16) : SvmState :=
  let s1 := s.writeU8 addr v.toUInt8
  s1.writeU8 (addr + 1) (v >>> 8).toUInt8

def writeU32 (s : SvmState) (addr : UInt64) (v : UInt32) : SvmState :=
  let s1 := s.writeU16 addr v.toUInt16
  s1.writeU16 (addr + 2) (v >>> 16).toUInt16

def writeU64 (s : SvmState) (addr : UInt64) (v : UInt64) : SvmState :=
  let s1 := s.writeU32 addr v.toUInt32
  s1.writeU32 (addr + 4) (v >>> 32).toUInt32

private theorem u64_add_cancel_beq (a k c : UInt64) : (a + k == a + c) = (k == c) := by
  by_cases h : k = c
  · subst h; simp
  · have hne : a + k ≠ a + c := fun heq => h (by
      have hnat := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add] at hnat
      have hk := k.toNat_lt; have hc := c.toNat_lt
      have hsz : UInt64.size = 2 ^ 64 := rfl
      exact UInt64.toNat_inj.mp (by omega))
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem u64_add_0 (a : UInt64) : a + 0 = a := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero a.toBitVec

private theorem u64_add_assoc_const (a c1 c2 : UInt64) : a + c1 + c2 = a + (c1 + c2) := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc a.toBitVec c1.toBitVec c2.toBitVec

private theorem u64_disjoint_ne (a b k c : UInt64)
    (h : a + 8 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7)
    (hk : k < 8) (hc : c.toNat < 8) :
    b + k ≠ a + c := by
  intro heq
  have ha' : a.toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp ha
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hb' : b.toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp hb
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hk' : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hbk : (b + k).toNat = b.toNat + k.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hac : (a + c).toNat = a.toNat + c.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hNat : b.toNat + k.toNat = a.toNat + c.toNat := by
    rw [← hbk, ← hac, heq]
  rcases h with h1 | h2
  · have h1' := UInt64.le_iff_toNat_le.mp h1
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8] at h1'
    omega
  · have h2' := UInt64.le_iff_toNat_le.mp h2
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8] at h2'
    omega

private theorem u64_outside_ne (a x c : UInt64)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hout : x < a ∨ a + 8 ≤ x) (hc : c.toNat < 8) :
    x ≠ a + c := by
  intro heq
  have ha' : a.toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp ha
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hac : (a + c).toNat = a.toNat + c.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hx : x.toNat = a.toNat + c.toNat := by rw [heq, hac]
  rcases hout with h1 | h2
  · have := UInt64.lt_iff_toNat_lt.mp h1; omega
  · have h2' := UInt64.le_iff_toNat_le.mp h2
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8] at h2'
    omega

private theorem mem_writeU64_at (s : SvmState) (a v : UInt64) (k : UInt64) :
    (s.writeU64 a v).mem (a + k) =
      if k == 7 then (v >>> 56).toUInt8
      else if k == 6 then (v >>> 48).toUInt8
      else if k == 5 then (v >>> 40).toUInt8
      else if k == 4 then (v >>> 32).toUInt8
      else if k == 3 then (v >>> 24).toUInt8
      else if k == 2 then (v >>> 16).toUInt8
      else if k == 1 then (v >>> 8).toUInt8
      else if k == 0 then v.toUInt8
      else s.mem (a + k) := by
  unfold writeU64 writeU32 writeU16 writeU8
  simp only
  have e7 : (a + k == a + 4 + 2 + 1) = (k == 7) := by
    rw [u64_add_assoc_const, u64_add_assoc_const]; exact u64_add_cancel_beq a k 7
  have e6 : (a + k == a + 4 + 2) = (k == 6) := by
    rw [u64_add_assoc_const]; exact u64_add_cancel_beq a k 6
  have e5 : (a + k == a + 4 + 1) = (k == 5) := by
    rw [u64_add_assoc_const]; exact u64_add_cancel_beq a k 5
  have e4 : (a + k == a + 4) = (k == 4) := u64_add_cancel_beq a k 4
  have e3 : (a + k == a + 2 + 1) = (k == 3) := by
    rw [u64_add_assoc_const]; exact u64_add_cancel_beq a k 3
  have e2 : (a + k == a + 2) = (k == 2) := u64_add_cancel_beq a k 2
  have e1 : (a + k == a + 1) = (k == 1) := u64_add_cancel_beq a k 1
  have e0 : (a + k == a) = (k == 0) := by
    conv => lhs; rhs; rw [← u64_add_0 a]
    exact u64_add_cancel_beq a k 0
  have b7 : (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega, show 32 + (16 + (8 + i)) = 56 + i by omega]
  have b6 : ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 48).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  have b5 : ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 40).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  have b4 : (v >>> 32).toUInt32.toUInt16.toUInt8 = (v >>> 32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have b3 : ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega, show 24 + i < 32 by omega]
  have b2 : (v.toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega]
  have b1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega]
  have b0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  simp only [e7, e6, e5, e4, e3, e2, e1, e0, b7, b6, b5, b4, b3, b2, b1, b0]

theorem readU64_writeU64_same (s : SvmState) (addr v : UInt64) :
    (s.writeU64 addr v).readU64 addr = v := by
  unfold readU64 readU32
  have p41 : addr + 4 + 1 = addr + 5 := u64_add_assoc_const addr 4 1
  have p42 : addr + 4 + 2 = addr + 6 := u64_add_assoc_const addr 4 2
  have p43 : addr + 4 + 3 = addr + 7 := u64_add_assoc_const addr 4 3
  have p0  : addr + 0 = addr := u64_add_0 addr
  have h0 : (s.writeU64 addr v).mem addr = v.toUInt8 := by
    have hm := mem_writeU64_at s addr v 0; rw [p0] at hm; simpa using hm
  have h1 : (s.writeU64 addr v).mem (addr + 1) = (v >>> 8).toUInt8 := by
    have hm := mem_writeU64_at s addr v 1; simpa using hm
  have h2 : (s.writeU64 addr v).mem (addr + 2) = (v >>> 16).toUInt8 := by
    have hm := mem_writeU64_at s addr v 2; simpa using hm
  have h3 : (s.writeU64 addr v).mem (addr + 3) = (v >>> 24).toUInt8 := by
    have hm := mem_writeU64_at s addr v 3; simpa using hm
  have h4 : (s.writeU64 addr v).mem (addr + 4) = (v >>> 32).toUInt8 := by
    have hm := mem_writeU64_at s addr v 4; simpa using hm
  have h5 : (s.writeU64 addr v).mem (addr + 5) = (v >>> 40).toUInt8 := by
    have hm := mem_writeU64_at s addr v 5; simpa using hm
  have h6 : (s.writeU64 addr v).mem (addr + 6) = (v >>> 48).toUInt8 := by
    have hm := mem_writeU64_at s addr v 6; simpa using hm
  have h7 : (s.writeU64 addr v).mem (addr + 7) = (v >>> 56).toUInt8 := by
    have hm := mem_writeU64_at s addr v 7; simpa using hm
  simp only [p41, p42, p43, h0, h1, h2, h3, h4, h5, h6, h7]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have hlt : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
             (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hlt with h | h | h | h | h | h | h | h
  · simp [hi, h, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show i - 8 < 8 by omega,
          show i < 16 by omega, show i < 24 by omega, show 8 + (i - 8) = i by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
          show ¬ (i < 16) by omega, show i - 16 < 8 by omega, show i < 24 by omega,
          show 16 + (i - 16) = i by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
          show ¬ (i < 16) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i < 24) by omega,
          show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show i - 32 < 8 by omega, show i - 32 < 16 by omega,
          show i - 32 < 24 by omega, show 32 + (i - 32) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show i - 32 - 8 < 8 by omega,
          show i - 32 < 16 by omega, show i - 32 < 24 by omega, show i - 32 < 32 by omega,
          show 40 + (i - 32 - 8) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 - 8 < 8) by omega,
          show ¬ (i - 32 < 16) by omega, show i - 32 - 16 < 8 by omega, show i - 32 < 24 by omega,
          show i - 32 < 32 by omega, show 48 + (i - 32 - 16) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 - 8 < 8) by omega,
          show ¬ (i - 32 < 16) by omega, show ¬ (i - 32 - 16 < 8) by omega, show ¬ (i - 32 < 24) by omega,
          show i - 32 - 24 < 8 by omega, show i - 32 < 32 by omega, show 56 + (i - 32 - 24) = i by omega]

theorem readU64_writeU64_disjoint (s : SvmState) (a b v : UInt64)
    (h : a + 8 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have hmem : ∀ (k : UInt64), k < 8 →
      (s.writeU64 a v).mem (b + k) = s.mem (b + k) := by
    intro k hk
    unfold writeU64 writeU32 writeU16 writeU8
    simp only
    have c7 : (b + k == a + 4 + 2 + 1) = false := by
      rw [u64_add_assoc_const, u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 7 h ha hb hk (by decide)
    have c6 : (b + k == a + 4 + 2) = false := by
      rw [u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 6 h ha hb hk (by decide)
    have c5 : (b + k == a + 4 + 1) = false := by
      rw [u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 5 h ha hb hk (by decide)
    have c4 : (b + k == a + 4) = false := by
      rw [beq_eq_false_iff_ne]; exact u64_disjoint_ne a b k 4 h ha hb hk (by decide)
    have c3 : (b + k == a + 2 + 1) = false := by
      rw [u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 3 h ha hb hk (by decide)
    have c2 : (b + k == a + 2) = false := by
      rw [beq_eq_false_iff_ne]; exact u64_disjoint_ne a b k 2 h ha hb hk (by decide)
    have c1 : (b + k == a + 1) = false := by
      rw [beq_eq_false_iff_ne]; exact u64_disjoint_ne a b k 1 h ha hb hk (by decide)
    have c0 : (b + k == a) = false := by
      rw [← u64_add_0 a, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 0 h ha hb hk (by decide)
    simp [c7, c6, c5, c4, c3, c2, c1, c0]
  unfold readU64 readU32
  have p41 : b + 4 + 1 = b + 5 := u64_add_assoc_const b 4 1
  have p42 : b + 4 + 2 = b + 6 := u64_add_assoc_const b 4 2
  have p43 : b + 4 + 3 = b + 7 := u64_add_assoc_const b 4 3
  have e0 := hmem 0 (by decide)
  have e1 := hmem 1 (by decide)
  have e2 := hmem 2 (by decide)
  have e3 := hmem 3 (by decide)
  have e4 := hmem 4 (by decide)
  have e5 := hmem 5 (by decide)
  have e6 := hmem 6 (by decide)
  have e7 := hmem 7 (by decide)
  have b0 : b + 0 = b := u64_add_0 b
  rw [b0] at e0
  simp only [p41, p42, p43, e0, e1, e2, e3, e4, e5, e6, e7]

theorem mem_writeU64_outside (s : SvmState) (a x v : UInt64)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hout : x < a ∨ a + 8 ≤ x) :
    (s.writeU64 a v).mem x = s.mem x := by
  unfold writeU64 writeU32 writeU16 writeU8
  simp only
  have c7 : (x == a + 4 + 2 + 1) = false := by
    rw [u64_add_assoc_const, u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 7 ha hout (by decide)
  have c6 : (x == a + 4 + 2) = false := by
    rw [u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 6 ha hout (by decide)
  have c5 : (x == a + 4 + 1) = false := by
    rw [u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 5 ha hout (by decide)
  have c4 : (x == a + 4) = false := by
    rw [beq_eq_false_iff_ne]; exact u64_outside_ne a x 4 ha hout (by decide)
  have c3 : (x == a + 2 + 1) = false := by
    rw [u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 3 ha hout (by decide)
  have c2 : (x == a + 2) = false := by
    rw [beq_eq_false_iff_ne]; exact u64_outside_ne a x 2 ha hout (by decide)
  have c1 : (x == a + 1) = false := by
    rw [beq_eq_false_iff_ne]; exact u64_outside_ne a x 1 ha hout (by decide)
  have c0 : (x == a) = false := by
    rw [← u64_add_0 a, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 0 ha hout (by decide)
  simp [c7, c6, c5, c4, c3, c2, c1, c0]

end SvmState

/-!
## Hardware Intrinsics (`@[noinline]`)
These exact declarations are recognized by the native Lean→sBPF compiler and lowered
directly to single sBPF instructions / syscalls with zero `SvmState` runtime overhead.
In Lean 4 proofs, they remain completely transparent definitions over `SvmState`.
-/

/-- Result of an SVM step: either error code `err != 0` or `(value, nextState)`. -/
inductive SvmStep (α : Type) where
  | ok (val : α) (st : SvmState)
  | err (code : UInt64) (st : SvmState)

/-- Zero-cost Solana program monad with full executable Lean 4 verification semantics. -/
abbrev SolanaM (α : Type) := SvmState → SvmStep α

namespace SolanaM

@[inline] def pure (a : α) : SolanaM α := fun s => .ok a s

@[inline] def bind (m : SolanaM α) (f : α → SolanaM β) : SolanaM β := fun s =>
  match m s with
  | .ok a s' => f a s'
  | .err c s' => .err c s'

instance : Monad SolanaM where
  pure := SolanaM.pure
  bind := SolanaM.bind

/-- Fail immediately with Solana program error code `code`. -/
@[inline] def fail (code : UInt64) : SolanaM α := fun s => .err code s

/-- Assert condition `cond` or fail with `code`. -/
@[inline] def require (cond : Bool) (code : UInt64) : SolanaM Unit :=
  if cond then pure () else fail code

/-- Run a `SolanaM Unit` entrypoint to a raw Solana `UInt64` exit code (`0` = success). -/
@[inline] def runEntry (m : SolanaM Unit) (s : SvmState) : UInt64 × SvmState :=
  match m s with
  | .ok () s' => (0, s')
  | .err code s' => (code, s')

end SolanaM

/-! ### Low-Level Memory Load / Store Intrinsics -/

@[noinline] def rawLoadU8 (ptr : Ptr) (s : SvmState) : SvmStep UInt8 :=
  .ok (s.readU8 ptr) s

@[noinline] def rawLoadU16 (ptr : Ptr) (s : SvmState) : SvmStep UInt16 :=
  .ok (s.readU16 ptr) s

@[noinline] def rawLoadU32 (ptr : Ptr) (s : SvmState) : SvmStep UInt32 :=
  .ok (s.readU32 ptr) s

@[noinline] def rawLoadU64 (ptr : Ptr) (s : SvmState) : SvmStep UInt64 :=
  .ok (s.readU64 ptr) s

@[noinline] def rawStoreU8 (ptr : Ptr) (val : UInt8) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU8 ptr val)

@[noinline] def rawStoreU16 (ptr : Ptr) (val : UInt16) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU16 ptr val)

@[noinline] def rawStoreU32 (ptr : Ptr) (val : UInt32) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU32 ptr val)

@[noinline] def rawStoreU64 (ptr : Ptr) (val : UInt64) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU64 ptr val)

/-! ### Stack Buffer Allocation Intrinsic (Zero Heap Allocation!) -/

/-- Allocate `size` bytes (8-byte aligned) on the sBPF stack frame (`r10 - offset`).
    Compile-time constant `size` folds into a single `mov64 r, r10; add64 r, -off` pair.
    Zero heap usage!
    NOTE: Models each call as a fresh disjoint frame-local buffer (`s.stackSp - aligned`);
    `Lower.lean` enforces consistency by rejecting `rawStackAlloc` inside inlined tail-recursive loops
    (while outlined helpers receive a fresh sBPF call frame per call). -/
@[noinline] def rawStackAlloc (size : UInt64) (s : SvmState) : SvmStep Ptr :=
  let aligned := (size + 7) &&& 0xFFFFFFFFFFFFFFF8
  let nextSp := s.stackSp - aligned
  .ok nextSp { s with stackSp := nextSp }

/-! ### Solana Syscall Intrinsics -/

/-- Emit a UTF-8 log message via `sol_log_(ptr, len)`. String literal lives in `.rodata`. -/
@[noinline] def sysLog (msg : String) (s : SvmState) : SvmStep Unit :=
  .ok () { s with logs := s.logs ++ [msg] }

/-- Emit 5 `UInt64` values via `sol_log_64_(a, b, c, d, e)`. -/
@[noinline] def sysLog64 (a b c d e : UInt64) (s : SvmState) : SvmStep Unit :=
  .ok () { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] }

/-- Log remaining compute units via `sol_log_compute_units_()`. -/
@[noinline] def sysLogComputeUnits (s : SvmState) : SvmStep Unit :=
  .ok () s

/-- Copy `len` bytes from `src` to `dst` via `sol_memcpy_(dst, src, len)`.
    Matches Agave `sol_memcpy_` (`SyscallError::CopyOverlapping`): traps/errors whenever
    `len ≠ 0` and `[dst, dst + len)` overlaps `[src, src + len)`! -/
@[noinline] def sysMemcpy (dst src len : UInt64) (s : SvmState) : SvmStep Unit :=
  if len != 0 && !(dst.toNat + len.toNat ≤ src.toNat || src.toNat + len.toNat ≤ dst.toNat) then
    .err Err.invalidInstructionData s
  else
    let rec loop (i : Nat) (st : SvmState) : SvmState :=
      match i with
      | 0 => st
      | n + 1 =>
        let off := (len.toNat - (n + 1)).toUInt64
        loop n (st.writeU8 (dst + off) (st.readU8 (src + off)))
    .ok () (loop len.toNat s)

/-- Overlapping ranges ALWAYS trap in `sysMemcpy`, matching Agave `sol_memcpy_` (`CopyOverlapping`). -/
theorem sysMemcpy_overlap_traps (dst src len : UInt64) (s : SvmState)
    (hLen : len ≠ 0)
    (hOv1 : src.toNat < dst.toNat + len.toNat)
    (hOv2 : dst.toNat < src.toNat + len.toNat) :
    sysMemcpy dst src len s = .err Err.invalidInstructionData s := by
  unfold sysMemcpy
  have hBne : (len != 0) = true := bne_iff_ne.mpr hLen
  have h1 : ¬(dst.toNat + len.toNat ≤ src.toNat) := by omega
  have h2 : ¬(src.toNat + len.toNat ≤ dst.toNat) := by omega
  simp [hBne, h1, h2]

/-- Fill `len` bytes at `dst` with `val` via `sol_memset_(dst, val, len)`. -/
@[noinline] def sysMemset (dst val len : UInt64) (s : SvmState) : SvmStep Unit :=
  let rec loop (i : Nat) (st : SvmState) : SvmState :=
    match i with
    | 0 => st
    | n + 1 =>
      let off := (len.toNat - (n + 1)).toUInt64
      loop n (st.writeU8 (dst + off) val.toUInt8)
  .ok () (loop len.toNat s)

/-- Pure byte-wise lexicographic comparison matching Solana `sol_memcmp_`:
    scans `remaining` bytes starting at `offset`, returning `(lhs - rhs : UInt32)` (the exact
    two's-complement i32 difference) at the first mismatch, or `0` if all bytes are equal. -/
def SvmState.memcmpLoop (s : SvmState) (a b : UInt64) : Nat → UInt64 → UInt32
  | 0, _ => 0
  | n + 1, off =>
    let lhs := s.readU8 (a + off)
    let rhs := s.readU8 (b + off)
    if lhs == rhs then
      s.memcmpLoop a b n (off + 1)
    else
      lhs.toUInt32 - rhs.toUInt32

/-- **THEOREM (`memcmpLoop` Exact Zero-iff-Equal)**:
    `s.memcmpLoop a b n off = 0` iff EVERY byte `i < n` at `a + off + i` equals `b + off + i`. -/
theorem SvmState.memcmpLoop_eq_zero_iff (s : SvmState) (a b : UInt64) (n : Nat) (off : UInt64) :
    s.memcmpLoop a b n off = 0 ↔
    ∀ i : Nat, i < n → s.readU8 (a + (off + UInt64.ofNat i)) = s.readU8 (b + (off + UInt64.ofNat i)) := by
  induction n generalizing off with
  | zero =>
    simp [memcmpLoop]
  | succ k ih =>
    unfold memcmpLoop
    dsimp only
    have h0 : off + UInt64.ofNat 0 = off := by simp [UInt64.ofNat]
    have hStep : ∀ j : Nat, off + 1 + UInt64.ofNat j = off + UInt64.ofNat (j + 1) := by
      intro j
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (1 + j % 2 ^ 64) % 2 ^ 64 = (j + 1) % 2 ^ 64
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    by_cases heq : s.readU8 (a + off) = s.readU8 (b + off)
    · have hbeq : (s.readU8 (a + off) == s.readU8 (b + off)) = true := beq_iff_eq.mpr heq
      rw [hbeq]; simp only [↓reduceIte, ih (off + 1)]
      constructor
      · intro hall i hi
        cases i with
        | zero => rwa [h0]
        | succ j =>
          rw [← hStep j]
          exact hall j (Nat.lt_of_succ_lt_succ hi)
      · intro hall j hj
        rw [hStep j]
        exact hall (j + 1) (Nat.succ_lt_succ hj)
    · have hbeq : (s.readU8 (a + off) == s.readU8 (b + off)) = false := beq_false_of_ne heq
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hne32 : (s.readU8 (a + off)).toUInt32 - (s.readU8 (b + off)).toUInt32 ≠ 0 := by
        intro hz
        have hsub : ∀ x y : UInt8, x.toUInt32 - y.toUInt32 = 0 → x = y := by
          intro x y h
          have h1 : x.toUInt32 = y.toUInt32 := by
            have := congrArg (· + y.toUInt32) h
            have hc1 : x.toUInt32 - y.toUInt32 + y.toUInt32 = x.toUInt32 := by
              apply UInt32.toBitVec_inj.mp; exact BitVec.sub_add_cancel x.toUInt32.toBitVec y.toUInt32.toBitVec
            have hc2 : (0 : UInt32) + y.toUInt32 = y.toUInt32 := by
              apply UInt32.toBitVec_inj.mp; exact BitVec.zero_add y.toUInt32.toBitVec
            simpa [hc1, hc2] using this
          apply UInt8.toNat_inj.mp
          have := congrArg UInt32.toNat h1
          simpa [UInt8.toNat_toUInt32] using this
        exact heq (hsub _ _ hz)
      constructor
      · intro hz; exact absurd hz hne32
      · intro hall
        have hzero := hall 0 (Nat.zero_lt_succ k)
        rw [h0] at hzero
        exact absurd hzero heq

/-- Compare `len` bytes at `a` and `b`, storing signed i32 first-byte difference at `resultPtr`,
    via `sol_memcmp_`. -/
@[noinline] def sysMemcmp (a b len resultPtr : UInt64) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU32 resultPtr (s.memcmpLoop a b len.toNat 0))

/-- Read `n` consecutive bytes starting at `addr`. -/
def SvmState.readBytes (s : SvmState) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => s.readU8 addr :: s.readBytes (addr + 1) k

/-- Write a byte list sequentially starting at `addr`. -/
def SvmState.writeBytes (s : SvmState) (addr : UInt64) : List UInt8 → SvmState
  | [] => s
  | b :: bs => (s.writeU8 addr b).writeBytes (addr + 1) bs

/-- Read and concatenate `n` Solana `SolBytes` slice descriptors `(ptr: u64, len: u64)` at `valsPtr`. -/
def SvmState.readSliceVec (s : SvmState) (valsPtr : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 =>
    let ptr := s.readU64 valsPtr
    let len := s.readU64 (valsPtr + 8)
    s.readBytes ptr len.toNat ++ s.readSliceVec (valsPtr + 16) k

theorem SvmState.writeBytes_mem_outside (s : SvmState) (addr : UInt64) (bs : List UInt8) (x : UInt64)
    (hnoWrap : addr.toNat + bs.length ≤ 2 ^ 64)
    (hout : x.toNat < addr.toNat ∨ addr.toNat + bs.length ≤ x.toNat) :
    (s.writeBytes addr bs).mem x = s.mem x := by
  induction bs generalizing s addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [SvmState.writeBytes, List.length_cons] at hnoWrap hout ⊢
    have hltMax : addr.toNat + 1 < 2 ^ 64 ∨ addr.toNat + 1 = 2 ^ 64 := by omega
    have hneq : x ≠ addr := by
      intro h; subst h; omega
    have hbeq : (x == addr) = false := beq_false_of_ne hneq
    cases rest with
    | nil =>
      simp [SvmState.writeBytes, SvmState.writeU8, hneq]
    | cons b2 rest2 =>
      have h1 : (addr + 1).toNat = addr.toNat + 1 := by
        rw [UInt64.toNat_add]
        have : (1 : UInt64).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by simp at hnoWrap; omega)]
      have hnoWrap' : (addr + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
        rw [h1]; simp at hnoWrap ⊢; omega
      have hout' : x.toNat < (addr + 1).toNat ∨ (addr + 1).toNat + (b2 :: rest2).length ≤ x.toNat := by
        rw [h1]; simp at hout ⊢; omega
      rw [ih (s.writeU8 addr b) (addr + 1) hnoWrap' hout']
      simp [SvmState.writeU8, hneq]

theorem SvmState.readBytes_writeBytes_same (s : SvmState) (addr : UInt64) (bs : List UInt8)
    (hnoWrap : addr.toNat + bs.length ≤ 2 ^ 64) :
    (s.writeBytes addr bs).readBytes addr bs.length = bs := by
  induction bs generalizing s addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [SvmState.writeBytes, SvmState.readBytes, List.length_cons] at hnoWrap ⊢
    cases rest with
    | nil =>
      simp [SvmState.writeBytes, SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
    | cons b2 rest2 =>
      have h1 : (addr + 1).toNat = addr.toNat + 1 := by
        rw [UInt64.toNat_add]
        have : (1 : UInt64).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by simp at hnoWrap; omega)]
      have hnoWrap' : (addr + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
        rw [h1]; simp at hnoWrap ⊢; omega
      have hhead : ((s.writeU8 addr b).writeBytes (addr + 1) (b2 :: rest2)).readU8 addr = b := by
        unfold SvmState.readU8
        rw [SvmState.writeBytes_mem_outside (s.writeU8 addr b) (addr + 1) (b2 :: rest2) addr hnoWrap'
              (Or.inl (by rw [h1]; omega))]
        simp [SvmState.writeU8]
      rw [hhead, ih (s.writeU8 addr b) (addr + 1) hnoWrap']

/-- Compute byte-exact FIPS 180-4 SHA-256 over `valsLen` `(ptr, len)` slice descriptors at `valsPtr`,
    writing all 32 digest bytes into `resultPtr`, via `sol_sha256`.
    Returns error code `1` without mutating memory on null `resultPtr`, null `valsPtr` with
    `valsLen > 0`, or `valsLen > 20000` (Agave `HASH_BYTES_MAX_SLICES`). -/
@[noinline] def sysSha256 (valsPtr valsLen resultPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if resultPtr == 0 || (valsLen != 0 && valsPtr == 0) || valsLen > 20000 then
    .ok 1 s
  else
    let msg := s.readSliceVec valsPtr valsLen.toNat
    let digest := Sha256.hash msg
    .ok 0 (s.writeBytes resultPtr digest)

/-- **THEOREM (`sysSha256_spec` — Null-Safety, Exact 32-Byte FIPS 180-4 Digest & Frame)**:
    1. Null `resultPtr = 0` returns `.ok 1 s` without mutating memory.
    2. For valid non-wrapping `resultPtr` and `valsLen ≤ 20000`, `sysSha256` returns `.ok 0 s'`
       where `s'.readBytes resultPtr 32 = Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)`
       and every byte outside `[resultPtr, resultPtr + 32)` is preserved unchanged! -/
theorem sysSha256_spec (valsPtr valsLen resultPtr : UInt64) (s : SvmState) :
    (resultPtr = 0 → sysSha256 valsPtr valsLen resultPtr s = .ok 1 s) ∧
    (resultPtr ≠ 0 → (valsLen = 0 ∨ valsPtr ≠ 0) → valsLen ≤ 20000 →
      resultPtr.toNat + 32 ≤ 2 ^ 64 →
      ∃ s', sysSha256 valsPtr valsLen resultPtr s = .ok 0 s' ∧
        s'.readBytes resultPtr 32 = Sha256.hash (s.readSliceVec valsPtr valsLen.toNat) ∧
        ∀ x : UInt64, (x.toNat < resultPtr.toNat ∨ resultPtr.toNat + 32 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  constructor
  · intro h0; subst h0; simp [sysSha256]
  · intro hres hvp hlen hnoWrap
    have hcond : (resultPtr == 0 || (valsLen != 0 && valsPtr == 0) || valsLen > 20000) = false := by
      have h1 : (resultPtr == 0) = false := beq_false_of_ne hres
      have h2 : (valsLen != 0 && valsPtr == 0) = false := by
        rcases hvp with hv0 | hpn
        · subst hv0; rfl
        · simp [beq_false_of_ne hpn]
      have h3 : decide (valsLen > 20000) = false :=
        decide_eq_false (UInt64.not_lt.mpr hlen)
      simp [h1, h2, h3]
    unfold sysSha256
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hlen32 : (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Sha256.hash_length _
      have hnw : resultPtr.toNat + (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)).length ≤ 2 ^ 64 := by
        rw [hlen32]; exact hnoWrap
      have hrb := SvmState.readBytes_writeBytes_same s resultPtr
        (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)) hnw
      rwa [hlen32] at hrb
    · intro x hout
      have hlen32 : (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Sha256.hash_length _
      exact SvmState.writeBytes_mem_outside s resultPtr _ x
        (by rw [hlen32]; exact hnoWrap) (by rw [hlen32]; exact hout)

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysSha256_multislice_and_distinct_same_ptr`)**:
    Closes Issue #3 directly:
    1. Hashing multi-slice `["ab", "c"]` through `sysSha256` produces all 32 bytes of NIST `SHA-256("abc")`.
    2. Hashing two DIFFERENT byte payloads stored at the EXACT SAME pointer address produces
       DIFFERENT 32-byte digests (no pointer-only collision, and bytes `8..32` are written!). -/
theorem sysSha256_multislice_and_distinct_same_ptr :
    let descPtr : UInt64 := 0x200000100
    let dataA   : UInt64 := 0x200000200
    let dataB   : UInt64 := 0x200000210
    let outPtr  : UInt64 := 0x200000300
    -- State 1: two slices ["ab", "c"]
    let s1 : SvmState :=
      ((((((SvmState.empty.writeBytes dataA [0x61, 0x62]).writeBytes dataB [0x63]).writeU64
        descPtr dataA).writeU64 (descPtr + 8) 2).writeU64 (descPtr + 16) dataB).writeU64 (descPtr + 24) 1)
    -- State 2: same slice pointer `dataA`, different bytes ["ab", "d"]!
    let s2 : SvmState := s1.writeU8 dataB 0x64
    (match sysSha256 descPtr 2 outPtr s1 with
     | .ok 0 s1' =>
       s1'.readBytes outPtr 32 ==
         [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
          0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
          0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
          0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]
     | _ => false) = true ∧
    (match sysSha256 descPtr 2 outPtr s1, sysSha256 descPtr 2 outPtr s2 with
     | .ok 0 s1', .ok 0 s2' =>
       (s1'.readBytes outPtr 32 != s2'.readBytes outPtr 32) &&
       (s1'.readU8 (outPtr + 31) == 0xad)
     | _, _ => false) = true := by
  exact ⟨rfl, rfl⟩

/-- Read the Solana Clock sysvar (40 bytes: `slot`, `epoch_start_timestamp`, `epoch`,
    `leader_schedule_epoch`, `unix_timestamp`) into `outPtr` via `sol_get_clock_sysvar`.
    Returns error code `1` without mutating memory when `outPtr == 0`. -/
@[noinline] def sysGetClock (outPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if outPtr == 0 then
    .ok 1 s
  else
    let s1 := s.writeU64 outPtr        s.slot
    let s2 := s1.writeU64 (outPtr + 8)  s.epochStartTimestamp
    let s3 := s2.writeU64 (outPtr + 16) s.epoch
    let s4 := s3.writeU64 (outPtr + 24) s.leaderScheduleEpoch
    let s5 := s4.writeU64 (outPtr + 32) s.unixTimestamp
    .ok 0 s5

/-- **THEOREM (`sysGetClock` Null-Pointer Safety & Full 40-Byte Spec)**:
    1. `sysGetClock 0 s = .ok 1 s` (returns error without mutating memory).
    2. For valid non-wrapping `outPtr ≠ 0`, `sysGetClock outPtr s` returns `.ok 0 s'`
       writing ALL 5 `Clock` fields (`slot`, `epochStartTimestamp`, `epoch`,
       `leaderScheduleEpoch`, `unixTimestamp`) at offsets `0, 8, 16, 24, 32`. -/
theorem sysGetClock_spec (outPtr : UInt64) (s : SvmState) :
    (outPtr = 0 → sysGetClock outPtr s = .ok 1 s) ∧
    (outPtr ≠ 0 → outPtr ≤ 0xFFFFFFFFFFFFFFD7 →
      ∃ s', sysGetClock outPtr s = .ok 0 s' ∧
        s'.readU64 outPtr = s.slot ∧
        s'.readU64 (outPtr + 8) = s.epochStartTimestamp ∧
        s'.readU64 (outPtr + 16) = s.epoch ∧
        s'.readU64 (outPtr + 24) = s.leaderScheduleEpoch ∧
        s'.readU64 (outPtr + 32) = s.unixTimestamp) := by
  constructor
  · intro h0; subst h0; rfl
  · intro hne hle
    have hbeq : (outPtr == 0) = false := beq_false_of_ne hne
    unfold sysGetClock; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hleNat : outPtr.toNat ≤ 2 ^ 64 - 41 := by
      have := UInt64.le_iff_toNat_le.mp hle
      have hmax : (0xFFFFFFFFFFFFFFD7 : UInt64).toNat = 2 ^ 64 - 41 := by decide
      omega
    have hOffLe : ∀ c : UInt64, c.toNat ≤ 32 → outPtr + c ≤ 0xFFFFFFFFFFFFFFF7 := fun c hc => by
      apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hDisj : ∀ c1 c2 : UInt64, c1.toNat + 8 ≤ c2.toNat → c2.toNat ≤ 32 →
        (outPtr + c1) + 8 ≤ outPtr + c2 := fun c1 c2 h12 h2 => by
      apply UInt64.le_iff_toNat_le.mpr
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
      omega
    have hDisj0 : ∀ c2 : UInt64, 8 ≤ c2.toNat → c2.toNat ≤ 32 → outPtr + 8 ≤ outPtr + c2 := fun c2 h12 h2 => by
      have := hDisj 0 c2 (by simpa using h12) h2
      have h0 : outPtr + 0 = outPtr := by apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero outPtr.toBitVec
      simpa [h0] using this
    have hLe0 : outPtr ≤ 0xFFFFFFFFFFFFFFF7 := by
      have := hOffLe 0 (by decide)
      have h0 : outPtr + 0 = outPtr := by apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero outPtr.toBitVec
      simpa [h0] using this
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 32 (by decide) (by decide))) (hOffLe 32 (by decide)) hLe0,
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 24 (by decide) (by decide))) (hOffLe 24 (by decide)) hLe0,
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 16 (by decide) (by decide))) (hOffLe 16 (by decide)) hLe0,
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 8 (by decide) (by decide))) (hOffLe 8 (by decide)) hLe0,
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 8 32 (by decide) (by decide))) (hOffLe 32 (by decide)) (hOffLe 8 (by decide)),
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 8 24 (by decide) (by decide))) (hOffLe 24 (by decide)) (hOffLe 8 (by decide)),
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 8 16 (by decide) (by decide))) (hOffLe 16 (by decide)) (hOffLe 8 (by decide)),
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 16 32 (by decide) (by decide))) (hOffLe 32 (by decide)) (hOffLe 16 (by decide)),
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 16 24 (by decide) (by decide))) (hOffLe 24 (by decide)) (hOffLe 16 (by decide)),
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 24 32 (by decide) (by decide))) (hOffLe 32 (by decide)) (hOffLe 24 (by decide)),
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_same]

/-- Read the Solana `#[repr(C)]` 24-byte Rent sysvar into `outPtr` via `sol_get_rent_sysvar`.
    Writes `lamportsPerByteYear` (bytes `0..7`), `exemptionThresholdBits` (bytes `8..15`),
    `burnPercent` (byte `16`), AND all 7 zeroed alignment padding bytes `17..23` (matching
    Agave's `#[repr(C)]` `CloneZeroed` behavior on dirty buffers!).
    Returns error code `1` without mutating memory when `outPtr == 0`. -/
@[noinline] def sysGetRent (outPtr : Ptr) (s : SvmState) : SvmStep UInt64 :=
  if outPtr == 0 then
    .ok 1 s
  else
    .ok 0 (s.writeBytes outPtr s.rent.toBytes)

private theorem u64_reconstruct_le_bytes (v : UInt64) :
    ((v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24)).toUInt64 |||
     ((((v >>> 32).toUInt8.toUInt32 ||| ((v >>> 40).toUInt8.toUInt32 <<< 8) |||
       ((v >>> 48).toUInt8.toUInt32 <<< 16) ||| ((v >>> 56).toUInt8.toUInt32 <<< 24)).toUInt64) <<< 32)) = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hb8  : (8  : UInt32).toNat % 32 = 8  := rfl
  have hb16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have hb24 : (24 : UInt32).toNat % 32 = 24 := rfl
  have hw8  : (8  : UInt64).toNat % 64 = 8  := rfl
  have hw16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have hw24 : (24 : UInt64).toNat % 64 = 24 := rfl
  have hw32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have hw40 : (40 : UInt64).toNat % 64 = 40 := rfl
  have hw48 : (48 : UInt64).toNat % 64 = 48 := rfl
  have hw56 : (56 : UInt64).toNat % 64 = 56 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    hb8, hb16, hb24, hw8, hw16, hw24, hw32, hw40, hw48, hw56,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · by_cases h16 : i < 16
      · by_cases h8 : i < 8
        · simp [h64, h32, h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
            show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega]
        · simp [h64, h32, h8, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
            show 8 + (i - 8) = i by omega]
      · by_cases h24 : i < 24
        · simp [h64, h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
            show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega,
            show ¬(32 ≤ i) by omega, show 16 + (i - 16) = i by omega]
        · simp [h64, h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
            show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega, show i - 24 < 8 by omega,
            show ¬(32 ≤ i) by omega, show 24 + (i - 24) = i by omega]
    · by_cases h48 : i < 48
      · by_cases h40 : i < 40
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show i - 32 < 8 by omega,
            show ¬(i < 8) by omega, show ¬(8 ≤ i - 32) by omega,
            show ¬(16 ≤ i - 32) by omega, show ¬(24 ≤ i - 32) by omega,
            show 32 + (i - 32) = i by omega]
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show ¬(i < 8) by omega,
            show ¬(i - 32 < 8) by omega, show 8 ≤ i - 32 by omega, show i - 32 - 8 < 8 by omega,
            show ¬(16 ≤ i - 32) by omega, show ¬(24 ≤ i - 32) by omega,
            show 40 + (i - 32 - 8) = i by omega]
      · by_cases h56 : i < 56
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show ¬(i < 8) by omega,
            show ¬(i - 32 < 8) by omega, show ¬(i - 32 - 8 < 8) by omega,
            show 16 ≤ i - 32 by omega, show i - 32 - 16 < 8 by omega,
            show ¬(24 ≤ i - 32) by omega, show 48 + (i - 32 - 16) = i by omega]
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show ¬(i < 8) by omega,
            show ¬(i - 32 < 8) by omega, show ¬(i - 32 - 8 < 8) by omega,
            show ¬(i - 32 - 16 < 8) by omega, show 24 ≤ i - 32 by omega,
            show i - 32 - 24 < 8 by omega, show 56 + (i - 32 - 24) = i by omega]
  · have hge : 64 ≤ i := Nat.le_of_not_lt h64
    have hV : v.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge))
    simp [h64, hV, show ¬(i < 8) by omega, show ¬(i < 32) by omega]

private theorem readBytes_getElem_eq (s : SvmState) (addr : UInt64) (n : Nat) :
    ∀ (k : Nat) (hk : k < n),
      (s.readBytes addr n)[k]'(by
        have hlen : (s.readBytes addr n).length = n := by
          clear hk; induction n generalizing addr with
          | zero => rfl
          | succ m ih => simp [SvmState.readBytes, ih]
        omega) = s.readU8 (addr + UInt64.ofNat k) := by
  induction n generalizing addr with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp [SvmState.readBytes, show UInt64.ofNat 0 = 0 from rfl]
    | succ j =>
      simp only [SvmState.readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1) j (Nat.lt_of_succ_lt_succ hk)]
      congr 1
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have hOf : ∀ t : Nat, (UInt64.ofNat t).toNat = t % 2 ^ 64 := fun _ => rfl
      simp only [UInt64.toNat_add, hOf]
      rw [show (1 : UInt64).toNat = 1 from rfl, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

/-- **THEOREM (`sysGetRent_spec` — Null-Safety, Exact 24-Byte Layout, Zeroed Padding `17..23` & Frame)**:
    Pure kernel Lean (ZERO `bv_decide`)!
    1. `sysGetRent 0 s = .ok 1 s` (returns error without mutating memory).
    2. For valid non-wrapping `outPtr ≠ 0` (`outPtr.toNat + 24 ≤ 2^64`), `sysGetRent outPtr s`
       returns `.ok 0 s'` with:
       - `s'.readBytes outPtr 24 = s.rent.toBytes`,
       - `s'.readU64 outPtr = s.rent.lamportsPerByteYear`,
       - `s'.readU64 (outPtr + 8) = s.rent.exemptionThresholdBits`,
       - `s'.readU8 (outPtr + 16) = s.rent.burnPercent`,
       - **every trailing alignment padding byte `17 ≤ k < 24` is zeroed (`0x00`)**, and
       - every byte outside `[outPtr, outPtr + 24)` is preserved unchanged! -/
theorem sysGetRent_spec (outPtr : Ptr) (s : SvmState) :
    (outPtr = 0 → sysGetRent outPtr s = .ok 1 s) ∧
    (outPtr ≠ 0 → outPtr.toNat + 24 ≤ 2 ^ 64 →
      ∃ s', sysGetRent outPtr s = .ok 0 s' ∧
        s'.readBytes outPtr 24 = s.rent.toBytes ∧
        s'.readU64 outPtr = s.rent.lamportsPerByteYear ∧
        s'.readU64 (outPtr + 8) = s.rent.exemptionThresholdBits ∧
        s'.readU8 (outPtr + 16) = s.rent.burnPercent ∧
        (∀ k : Nat, 17 ≤ k → k < 24 → s'.readU8 (outPtr + UInt64.ofNat k) = 0) ∧
        (∀ x : UInt64, (x.toNat < outPtr.toNat ∨ outPtr.toNat + 24 ≤ x.toNat) → s'.mem x = s.mem x)) := by
  constructor
  · intro h0; subst h0; rfl
  · intro hne hnoWrap
    have hbeq : (outPtr == 0) = false := beq_false_of_ne hne
    unfold sysGetRent; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    let s' := s.writeBytes outPtr s.rent.toBytes
    have hBytes : s'.readBytes outPtr 24 = s.rent.toBytes := by
      have hnw : outPtr.toNat + s.rent.toBytes.length ≤ 2 ^ 64 := by
        rw [RentSysvar.toBytes_length]; exact hnoWrap
      have hrb := SvmState.readBytes_writeBytes_same s outPtr s.rent.toBytes hnw
      rwa [RentSysvar.toBytes_length] at hrb
    have hByteAt : ∀ (k : Nat) (hk : k < 24),
        s'.readU8 (outPtr + UInt64.ofNat k) = s.rent.toBytes[k]'(by rw [RentSysvar.toBytes_length]; exact hk) := by
      intro k hk
      rw [← readBytes_getElem_eq s' outPtr 24 k hk]
      simp [hBytes]
    have hAddAssoc : ∀ (a b : Nat), (outPtr + UInt64.ofNat a) + UInt64.ofNat b = outPtr + UInt64.ofNat (a + b) := by
      intro a b
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have hOf : ∀ t : Nat, (UInt64.ofNat t).toNat = t % 2 ^ 64 := fun _ => rfl
      simp only [UInt64.toNat_add, hOf, ← Nat.add_mod]
    have hMemAt : ∀ (k : Nat) (hk : k < 24),
        s'.mem (outPtr + UInt64.ofNat k) = s.rent.toBytes[k]'(by rw [RentSysvar.toBytes_length]; exact hk) :=
      hByteAt
    refine ⟨s', rfl, hBytes, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SvmState.readU64 SvmState.readU32
      have h0 : outPtr = outPtr + UInt64.ofNat 0 := by simp [UInt64.ofNat]
      have hMem0 : s'.mem outPtr = s.rent.toBytes[0]'(by rw [RentSysvar.toBytes_length]; decide) := by
        rw [h0]; exact hMemAt 0 (by decide)
      have h1 : outPtr + 1 = outPtr + UInt64.ofNat 1 := rfl
      have h2 : outPtr + 2 = outPtr + UInt64.ofNat 2 := rfl
      have h3 : outPtr + 3 = outPtr + UInt64.ofNat 3 := rfl
      have h4 : outPtr + 4 = outPtr + UInt64.ofNat 4 := rfl
      have h5 : outPtr + 4 + 1 = outPtr + UInt64.ofNat 5 := hAddAssoc 4 1
      have h6 : outPtr + 4 + 2 = outPtr + UInt64.ofNat 6 := hAddAssoc 4 2
      have h7 : outPtr + 4 + 3 = outPtr + UInt64.ofNat 7 := hAddAssoc 4 3
      rw [h1, h2, h3, h5, h6, h7, h4]
      rw [hMem0, hMemAt 1 (by decide), hMemAt 2 (by decide), hMemAt 3 (by decide),
          hMemAt 4 (by decide), hMemAt 5 (by decide), hMemAt 6 (by decide), hMemAt 7 (by decide)]
      exact u64_reconstruct_le_bytes s.rent.lamportsPerByteYear
    · unfold SvmState.readU64 SvmState.readU32
      have h8  : outPtr + 8 = outPtr + UInt64.ofNat 8 := rfl
      have h9  : outPtr + 8 + 1 = outPtr + UInt64.ofNat 9 := hAddAssoc 8 1
      have h10 : outPtr + 8 + 2 = outPtr + UInt64.ofNat 10 := hAddAssoc 8 2
      have h11 : outPtr + 8 + 3 = outPtr + UInt64.ofNat 11 := hAddAssoc 8 3
      have h12 : outPtr + 8 + 4 = outPtr + UInt64.ofNat 12 := hAddAssoc 8 4
      have h13 : outPtr + 8 + 4 + 1 = outPtr + UInt64.ofNat 13 := by rw [h12]; exact hAddAssoc 12 1
      have h14 : outPtr + 8 + 4 + 2 = outPtr + UInt64.ofNat 14 := by rw [h12]; exact hAddAssoc 12 2
      have h15 : outPtr + 8 + 4 + 3 = outPtr + UInt64.ofNat 15 := by rw [h12]; exact hAddAssoc 12 3
      rw [h9, h10, h11, h13, h14, h15, h12, h8]
      rw [hMemAt 8 (by decide), hMemAt 9 (by decide), hMemAt 10 (by decide), hMemAt 11 (by decide),
          hMemAt 12 (by decide), hMemAt 13 (by decide), hMemAt 14 (by decide), hMemAt 15 (by decide)]
      exact u64_reconstruct_le_bytes s.rent.exemptionThresholdBits
    · exact hByteAt 16 (by decide)
    · intro k hlo hhi
      rw [hByteAt k hhi]
      have hCases : k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hout
      exact SvmState.writeBytes_mem_outside s outPtr s.rent.toBytes x
        (by rw [RentSysvar.toBytes_length]; exact hnoWrap)
        (by rw [RentSysvar.toBytes_length]; exact hout)

/-- Set program return data (`bytesPtr[0..len)`) via `sol_set_return_data`.
    Matches Agave `sol_set_return_data`: traps/errors when `len > 1024` (`MAX_RETURN_DATA`) or
    when `len ≠ 0 && bytesPtr == 0`; otherwise copies `len` bytes from `s.mem` into `s.returnData`
    (recording `returnDataProgramId := s.callerProgramId`) without modifying `s.mem`. -/
@[noinline] def sysSetReturnData (bytesPtr len : UInt64) (s : SvmState) : SvmStep Unit :=
  if len > MAX_RETURN_DATA || (len != 0 && bytesPtr == 0) then
    .err Err.invalidInstructionData s
  else
    .ok () { s with
      returnData := s.readBytes bytesPtr len.toNat
      returnDataProgramId := s.callerProgramId
    }

/-- **THEOREM (`sysSetReturnData_spec` — `MAX_RETURN_DATA = 1024` Bound, Exact Payload & Memory Frame)**:
    Pure kernel Lean (ZERO `bv_decide`)!
    1. `len > 1024` ALWAYS traps with `.err Err.invalidInstructionData s`.
    2. For `len ≤ 1024` and `(len = 0 ∨ bytesPtr ≠ 0)`, `sysSetReturnData bytesPtr len s`
       returns `.ok () s'` with `s'.returnData = s.readBytes bytesPtr len.toNat`,
       `s'.returnDataProgramId = s.callerProgramId`, and `s'.mem = s.mem`! -/
theorem sysSetReturnData_spec (bytesPtr len : UInt64) (s : SvmState) :
    (len > MAX_RETURN_DATA → sysSetReturnData bytesPtr len s = .err Err.invalidInstructionData s) ∧
    (len ≤ MAX_RETURN_DATA → (len = 0 ∨ bytesPtr ≠ 0) →
      ∃ s', sysSetReturnData bytesPtr len s = .ok () s' ∧
        s'.returnData = s.readBytes bytesPtr len.toNat ∧
        s'.returnDataProgramId = s.callerProgramId ∧
        s'.mem = s.mem) := by
  constructor
  · intro hGt
    unfold sysSetReturnData
    have hT : decide (len > MAX_RETURN_DATA) = true := decide_eq_true hGt
    simp [hT]
  · intro hLe hPtr
    unfold sysSetReturnData
    have hF1 : decide (len > MAX_RETURN_DATA) = false := decide_eq_false (UInt64.not_lt.mpr hLe)
    have hF2 : (len != 0 && bytesPtr == 0) = false := by
      rcases hPtr with rfl | hNe
      · rfl
      · simp [beq_false_of_ne hNe]
    simp [hF1, hF2]

/-- Cross-program invocation via `sol_invoke_signed_c`.
    Decodes `SolInstruction` and all `infosLen` `SolAccountInfo` structs from `s.mem`,
    enforces Agave's CPI privilege-escalation guard (`cpiPrivilegesValid`),
    invokes `s.cpiHandler`, enforces Agave's 20 MiB per-transaction data-allocation budget
    (`MAX_TX_DATA_ALLOC`), and commits memory updates strictly within Agave's
    writable-account writeback boundary (`cpiAddrWritable`). -/
@[noinline] def sysInvokeSignedC (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  if ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255 then
    .ok 1 s
  else
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    if !cpiPrivilegesValid s.mem inv then
      .ok 1 s
    else
      let (rc, proposedMem) := s.cpiHandler s.mem inv
      if rc != 0 then
        .ok rc s
      else
        let growth := cpiTotalDataIncrease s.mem proposedMem inv inv.infos
        let newTxAlloc := s.txDataAllocated + growth
        if newTxAlloc < s.txDataAllocated || newTxAlloc > MAX_TX_DATA_ALLOC then
          .ok 1 s
        else
          let windows := inv.infos.filterMap (cpiWriteWindowOf s.mem proposedMem inv)
          .ok 0 { s with
            mem := fun a =>
              if windows.any (·.contains a) then proposedMem a else s.mem a,
            txDataAllocated := newTxAlloc }

/-- **THEOREM (`sysInvokeSignedC_preserves_non_writable` — Universal Agave Write-Protection Frame)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees — even adversarial
    unknown programs!), if `sysInvokeSignedC` succeeds with `(rc, s')`, then:
    - If `rc ≠ 0`, `s' = s` (failed CPI mutates nothing).
    - If `rc = 0`, EVERY address `a` outside the callee-writable `SolAccountInfo` fields (read-only
      accounts, accounts passed read-only in `SolAccountMeta`, stack buffers, and non-CPI accounts)
      satisfies `s'.mem a = s.mem a`! -/
theorem sysInvokeSignedC_preserves_non_writable
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    (rc ≠ 0 → s' = s) ∧
    (∀ a : UInt64,
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      let proposedMem := (s.cpiHandler s.mem inv).2
      cpiAddrWritable s.mem proposedMem inv a = false →
      s'.mem a = s.mem a) := by
  unfold sysInvokeSignedC at hstep
  split at hstep
  · cases hstep
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · dsimp only at hstep
    split at hstep
    · cases hstep
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · split at hstep
      · cases hstep
        exact ⟨fun _ => rfl, fun _ _ => rfl⟩
      · split at hstep
        · cases hstep
          exact ⟨fun _ => rfl, fun _ _ => rfl⟩
        · cases hstep
          constructor
          · intro hne; exact absurd rfl hne
          · intro a inv proposedMem hnw
            dsimp only at hnw ⊢
            rw [filterMap_any_contains_eq_cpiAddrWritable]
            change (if cpiAddrWritable s.mem proposedMem inv a then proposedMem a else s.mem a) = s.mem a
            rw [hnw]
            rfl

/-- **THEOREM (`sysInvokeSignedC_readonly_account_preserved`)**:
    Corollary of `sysInvokeSignedC_preserves_non_writable`: if EVERY `SolAccountInfo` in a CPI
    call has `isWritable = false`, then `s'.mem = s.mem` for ALL `cpiHandler`s. -/
theorem sysInvokeSignedC_readonly_account_preserved
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hro : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated).infos,
      info.isWritable = false) :
    ∀ a : UInt64, s'.mem a = s.mem a := by
  intro a
  have hframe := (sysInvokeSignedC_preserves_non_writable ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep).2 a
  apply hframe
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hmem
  simp [cpiAccountWritable, cpiWriteWindowOf, cpiMetaAllowsWrite, hro info hmem]

/-- **THEOREM (`sysInvokeSignedC_callee_readonly_meta_preserved`)**:
    Even when the caller holds `info.isWritable = true`, if EVERY `SolAccountMeta` passed to the
    callee has `isWritable = false` (or `metasLen = 0` / `metasPtr = 0`), then `s'.mem = s.mem`
    for ALL `cpiHandler`s (including adversarial callees)! -/
theorem sysInvokeSignedC_callee_readonly_meta_preserved
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hroMeta :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ m ∈ decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat, m.isWritable = false) :
    ∀ a : UInt64, s'.mem a = s.mem a := by
  intro a
  have hframe := (sysInvokeSignedC_preserves_non_writable ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep).2 a
  apply hframe
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info _
  have hAllF : (decodeCpiMetas s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated).metasPtr
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated).metasLen.toNat).any
      (fun m => m.isWritable && memEq32 s.mem info.keyPtr m.pubkeyPtr) = false := by
    rw [List.any_eq_false]
    intro m hm
    simp [hroMeta m hm]
  simp [cpiAccountWritable, cpiWriteWindowOf, cpiMetaAllowsWrite, hAllF]

/-- **THEOREM (`sysInvokeSignedC_preserves_caller_meta` — Universal Caller Frame/Metadata Isolation, A3/C10)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees — even adversarial
    unknown programs!), `sysInvokeSignedC` NEVER mutates `stackSp`, `slot`, `epochStartTimestamp`,
    `epoch`, `leaderScheduleEpoch`, `unixTimestamp`, `rent`, `callerProgramId`, or `cpiHandler`! -/
theorem sysInvokeSignedC_preserves_caller_meta
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    s'.stackSp = s.stackSp ∧
    s'.slot = s.slot ∧
    s'.epochStartTimestamp = s.epochStartTimestamp ∧
    s'.epoch = s.epoch ∧
    s'.leaderScheduleEpoch = s.leaderScheduleEpoch ∧
    s'.unixTimestamp = s.unixTimestamp ∧
    s'.rent = s.rent ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at hstep
  split at hstep
  · cases hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only at hstep
    split at hstep
    · cases hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split at hstep
      · cases hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split at hstep
        · cases hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **THEOREM (`sysInvokeSignedC_preserves_foreign_account_data` — Universal Agave Ownership Isolation, A3/C10)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees!), any memory address
    `a` that is NOT in the 8-byte `lamports` slot of a writable account, and NOT inside any
    callee-owned writable account (`memEq32 s.mem info.ownerPtr inv.progKeyPtr = true`), is
    GUARANTEED byte-for-byte unchanged (`s'.mem a = s.mem a`) after `sysInvokeSignedC`!
    In particular, an SPL Token or System Program CPI can NEVER mutate a caller-program-owned
    state account's `data`, `data_len`, or `owner` — even if accidentally passed writable! -/
theorem sysInvokeSignedC_preserves_foreign_account_data
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (a : UInt64)
    (hForeign :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ info ∈ inv.infos,
        cpiMetaAllowsWrite s.mem inv info = true →
        ¬ (a - info.lamportsPtr < 8) ∧
        (memEq32 s.mem info.ownerPtr inv.progKeyPtr = false ∨
         (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
          ¬ (a - info.ownerPtr < 32) ∧
          ¬ (a - (info.infoPtr + 16) < 8) ∧
          ¬ (a - (info.lamportsPtr + 8) < 8) ∧
          ¬ (a - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE)))) :
    s'.mem a = s.mem a := by
  have hframe := (sysInvokeSignedC_preserves_non_writable ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep).2 a
  apply hframe
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hmem
  unfold cpiAccountWritable cpiWriteWindowOf
  cases hmaw : cpiMetaAllowsWrite s.mem _ info with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains]
    have ⟨hNoLamp, hOwnOrOut⟩ := hForeign info hmem hmaw
    have hLampF : decide (a - info.lamportsPtr < 8) = false := decide_eq_false hNoLamp
    simp only [hLampF, Bool.and_false, Bool.false_or]
    rcases hOwnOrOut with hNotOwn | ⟨hNoWrap, hNoOwn, hNoLen1, hNoLen2, hNoData⟩
    · simp [hNotOwn]
    · by_cases hOwn : memEq32 s.mem info.ownerPtr
          (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated).progKeyPtr = true
      · simp only [hOwn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        have hMaxLe :
          (if memReadU64 (s.cpiHandler s.mem
              (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)).2
                (info.infoPtr + 16) > info.dataLen then
            if memReadU64 (s.cpiHandler s.mem
              (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)).2
                (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
              memReadU64 (s.cpiHandler s.mem
                (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)).2
                (info.infoPtr + 16)
            else info.dataLen + MAX_PERMITTED_DATA_INCREASE
          else info.dataLen) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
          split
          · split
            · assumption
            · exact UInt64.le_refl _
          · exact hNoWrap
        have hDataF : ¬ (a - info.dataPtr < _) := fun hlt => hNoData (UInt64.lt_of_lt_of_le hlt hMaxLe)
        simp [decide_eq_false hNoOwn, decide_eq_false hNoLen1, decide_eq_false hNoLen2,
              decide_eq_false hDataF]
      · have hOwnF := Bool.eq_false_iff.mpr hOwn
        simp [hOwnF]

private def readLeU64Byte (v : UInt64) (off : UInt64) : UInt8 :=
  (v >>> (off * 8)).toUInt8

private def readTokProgByte (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte 0x93a165d7e1f6dd06 off
  else if off < 16 then readLeU64Byte 0xac79ebce46e1cbd9 (off - 8)
  else if off < 24 then readLeU64Byte 0x91375b5fed85b41c (off - 16)
  else if off < 32 then readLeU64Byte 0xa900ff7e85f58c3a (off - 24)
  else 0

private def readTok2022ProgByte (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte 0xde8f75eee1f6dd06 off
  else if off < 16 then readLeU64Byte 0xdacd6ce4bc5d4218 (off - 8)
  else if off < 24 then readLeU64Byte 0x270db9834dfc1ab6 (off - 16)
  else if off < 32 then readLeU64Byte 0xfc8ba1d828f9bdfe (off - 24)
  else 0

private def readMetaByte (keyPtr : UInt64) (w sig : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte keyPtr off
  else if off == 8 then w
  else if off == 9 then sig
  else 0

private def readInfoByte (acc len : UInt64) (sig w : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte (acc + 8) off
  else if off < 16 then readLeU64Byte (acc + 72) (off - 8)
  else if off < 24 then readLeU64Byte len (off - 16)
  else if off < 32 then readLeU64Byte (acc + 88) (off - 24)
  else if off < 40 then readLeU64Byte (acc + 40) (off - 32)
  else if off == 48 then sig
  else if off == 49 then w
  else 0

/-- Helper constructing a parameterized SPL Token v1 `TransferChecked` CPI test state
    with O(1) page-dispatched raw memory and explicit `SolAccountMeta` table at `0x200000200`. -/
def mkSplV1TransferTestState (srcOwnOk : Bool) (srcLen : UInt64) (dstMint : UInt64)
    (srcSt dstSt : UInt8) (authKey : UInt64) (delOpt : UInt32) (delKey delAmt : UInt64)
    (metasPtr : UInt64 := 0x200000200) (dstKey : UInt64 := 3) (isNative : UInt32 := 0)
    (useTok2022 : Bool := false) : SvmState :=
  let progByte (off : UInt64) : UInt8 :=
    if useTok2022 then readTok2022ProgByte off else readTokProgByte off
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      if off < 32 then progByte off
      else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then readLeU64Byte metasPtr (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 4 (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then readLeU64Byte 10 (off - 96)
      else if off == 128 then 12
      else if off >= 129 && off < 137 then readLeU64Byte 300 (off - 129)
      else if off == 137 then 6
      else 0
    else if page == 0x2000001 then
      if off < 56 then readInfoByte 0x400000100 srcLen 0 1 off
      else if off < 112 then readInfoByte 0x400000300 82 0 0 (off - 56)
      else if off < 168 then readInfoByte 0x400000500 165 0 1 (off - 112)
      else if off < 224 then readInfoByte 0x400000700 0 1 0 (off - 168)
      else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte 0x400000108 1 0 off
      else if off < 32 then readMetaByte 0x400000308 0 0 (off - 16)
      else if off < 48 then readMetaByte 0x400000508 1 0 (off - 32)
      else if off < 64 then readMetaByte 0x400000708 0 1 (off - 48)
      else 0
    else if page == 0x4000001 then
      if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
      else if off >= 40 && off < 72 then if srcOwnOk then progByte (off - 40) else 0
      else if off >= 72 && off < 80 then readLeU64Byte 5000 (off - 72)
      else if off >= 88 && off < 96 then readLeU64Byte 2 (off - 88)
      else if off >= 120 && off < 128 then readLeU64Byte 4 (off - 120)
      else if off >= 152 && off < 160 then readLeU64Byte 1000 (off - 152)
      else if off >= 160 && off < 164 then readLeU64Byte delOpt.toUInt64 (off - 160)
      else if off >= 164 && off < 172 then readLeU64Byte delKey (off - 164)
      else if off == 196 then srcSt
      else if off >= 197 && off < 201 then readLeU64Byte isNative.toUInt64 (off - 197)
      else if off >= 209 && off < 217 then readLeU64Byte delAmt (off - 209)
      else 0
    else if page == 0x4000003 then
      if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
      else if off >= 40 && off < 72 then progByte (off - 40)
      else if off == 132 then 6
      else if off == 133 then 1
      else 0
    else if page == 0x4000005 then
      if off >= 8 && off < 16 then readLeU64Byte dstKey (off - 8)
      else if off >= 40 && off < 72 then progByte (off - 40)
      else if off >= 72 && off < 80 then readLeU64Byte 2000 (off - 72)
      else if off >= 88 && off < 96 then readLeU64Byte dstMint (off - 88)
      else if off >= 152 && off < 160 then readLeU64Byte 50 (off - 152)
      else if off == 196 then dstSt
      else if off >= 197 && off < 201 then readLeU64Byte isNative.toUInt64 (off - 197)
      else 0
    else if page == 0x4000007 then
      if off >= 8 && off < 16 then readLeU64Byte authKey (off - 8)
      else 0
    else 0
  { SvmState.empty with mem := mem }

/-- **THEOREM (`sysInvokeSignedC_spl_transfer_mutates_balances`)**:
    Closes Issue #4 directly under realistic SPL Token v1 validation: an SPL Token v1
    `TransferChecked` CPI of `300` tokens from `src` (balance `1000`) to `dst` (balance `50`)
    with valid `TOKEN_PROGRAM_ID` owners, exact sizes (`165` / `82`), initialized states (`1`),
    matching mint pubkeys, and owner signer `auth` genuinely mutates `src.data[64..72]` to `700`
    and `dst.data[64..72]` to `350` while preserving read-only `mint`! -/
theorem sysInvokeSignedC_spl_transfer_mutates_balances :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0
        (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0) with
    | .ok 0 s' =>
      (s'.readU64 (0x400000100 + 88 + 64) == 700) &&
      (s'.readU64 (0x400000500 + 88 + 64) == 350) &&
      (s'.readU8 (0x400000300 + 88 + 44) == 6)
    | _ => false) = true := rfl

def splV1TransferRejected (st : SvmState) : Bool :=
  match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 st with | .ok 1 _ => true | _ => false

theorem sysInvokeSignedC_spl_v1_rejects_wrong_owner :
    splV1TransferRejected (mkSplV1TransferTestState false 165 2 1 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_bad_size :
    splV1TransferRejected (mkSplV1TransferTestState true 170 2 1 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_mint_mismatch :
    splV1TransferRejected (mkSplV1TransferTestState true 165 9 1 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_frozen :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 2 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_uninitialized :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 0 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_unauthorized :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 9 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_low_delegate :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 9 1 9 200) = true := rfl

theorem sysInvokeSignedC_spl_v1_valid_delegate_succeeds :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 (mkSplV1TransferTestState true 165 2 1 1 9 1 9 300) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 700 &&
        s'.readU64 (0x400000500 + 88 + 64) == 350 &&
        s'.readU64 (0x400000100 + 88 + 121) == 0 &&
        s'.readU32 (0x400000100 + 88 + 72) == 0 &&
        s'.readU64 (0x400000100 + 88 + 76) == 0
      | _ => false) = true := rfl

/-- Null `metasPtr == 0` with `metasLen > 0` is strictly rejected (`rc = 1`), closing the
    `metasPtr == 0` privilege-check bypass! -/
theorem sysInvokeSignedC_rejects_null_metasPtr :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0 (metasPtr := 0)) = true := rfl

/-- `splToken2022ProgramId` is strictly rejected by the SPL Token v1 default CPI handler (`rc = 1`). -/
theorem sysInvokeSignedC_spl_v1_rejects_token2022 :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0 (useTok2022 := true)) = true := rfl

/-- Delegate self-transfer (`src.key == dst.key`) succeeds WITHOUT decrementing `delegated_amount`
    or clearing `delegateOption`, matching real `spl-token`! -/
theorem sysInvokeSignedC_spl_v1_delegate_self_transfer_preserves_allowance :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0
        (mkSplV1TransferTestState true 165 2 1 1 9 1 9 300 (dstKey := 1)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 1000 &&
        s'.readU64 (0x400000100 + 88 + 121) == 300 &&
        s'.readU32 (0x400000100 + 88 + 72) == 1 &&
        s'.readU64 (0x400000100 + 88 + 76) == 9
      | _ => false) = true := rfl

/-- Native wSOL (`is_native = 1`) transfer moves BOTH token `amount` AND account `lamports`! -/
theorem sysInvokeSignedC_spl_v1_native_wsol_transfer_moves_lamports :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0
        (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0 (isNative := 1)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 700 &&
        s'.readU64 (0x400000500 + 88 + 64) == 350 &&
        s'.readU64 (0x400000100 + 72) == 4700 &&
        s'.readU64 (0x400000500 + 72) == 2300
      | _ => false) = true := rfl

/-- Native wSOL (`is_native = 1`) `Burn` is strictly rejected (`TokenError::NativeNotSupported`)! -/
theorem sysInvokeSignedC_spl_v1_native_wsol_burn_rejected :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then readTokProgByte off
        else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 3 (off - 80)
        else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
        else if off >= 96 && off < 104 then readLeU64Byte 9 (off - 96)
        else if off == 128 then 8
        else if off >= 129 && off < 137 then readLeU64Byte 100 (off - 129)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 165 0 1 off
        else if off < 112 then readInfoByte 0x400000300 82 0 1 (off - 56)
        else if off < 168 then readInfoByte 0x400000700 0 1 0 (off - 112)
        else 0
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 1 0 off
        else if off < 32 then readMetaByte 0x400000308 1 0 (off - 16)
        else if off < 48 then readMetaByte 0x400000708 0 1 (off - 32)
        else 0
      else if page == 0x4000001 then
        if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
        else if off >= 40 && off < 72 then readTokProgByte (off - 40)
        else if off >= 88 && off < 96 then readLeU64Byte 2 (off - 88)
        else if off >= 120 && off < 128 then readLeU64Byte 4 (off - 120)
        else if off >= 152 && off < 160 then readLeU64Byte 1000 (off - 152)
        else if off == 196 then 1
        else if off >= 197 && off < 201 then readLeU64Byte 1 (off - 197) -- is_native = 1!
        else 0
      else if page == 0x4000003 then
        if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
        else if off >= 40 && off < 72 then readTokProgByte (off - 40)
        else if off >= 124 && off < 132 then readLeU64Byte 1000 (off - 124)
        else if off == 133 then 1
        else 0
      else if page == 0x4000007 then
        if off >= 8 && off < 16 then readLeU64Byte 4 (off - 8)
        else 0
      else 0
    (match sysInvokeSignedC 0x200000040 0x200000100 3 0 0 { SvmState.empty with mem := mem } with
      | .ok 1 _ => true | _ => false) = true := rfl

/-- `InitializeAccount3` on a dirty 165-byte buffer zeroes ALL remaining bytes `+72..165`
    (`delegate_option`, `delegate`, `is_native`, `delegated_amount`, `close_authority`) before
    setting `state := 1` at `+108`! -/
theorem sysInvokeSignedC_spl_v1_initAccount3_zeroes_dirty_tail :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then readTokProgByte off
        else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 2 (off - 80)
        else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
        else if off >= 96 && off < 104 then readLeU64Byte 33 (off - 96)
        else if off == 128 then 18
        else if off >= 129 && off < 137 then readLeU64Byte 77 (off - 129)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 165 0 1 off
        else if off < 112 then readInfoByte 0x400000300 82 0 0 (off - 56)
        else 0
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 1 0 off
        else if off < 32 then readMetaByte 0x400000308 0 0 (off - 16)
        else 0
      else if page == 0x4000001 then
        if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
        else if off >= 40 && off < 72 then readTokProgByte (off - 40)
        -- Dirty pre-existing bytes across +72..165 (except state@108=0 so init is allowed)
        else if off == 196 then 0
        else if off >= 160 && off < 253 then 0xAB
        else 0
      else if page == 0x4000003 then
        if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
        else if off >= 40 && off < 72 then readTokProgByte (off - 40)
        else if off == 133 then 1
        else 0
      else 0
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 { SvmState.empty with mem := mem } with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88) == 2 &&
        s'.readU64 (0x400000100 + 88 + 32) == 77 &&
        s'.readU64 (0x400000100 + 88 + 64) == 0 &&
        s'.readU32 (0x400000100 + 88 + 72) == 0 &&
        s'.readU64 (0x400000100 + 88 + 76) == 0 &&
        s'.readU8  (0x400000100 + 88 + 108) == 1 &&
        s'.readU32 (0x400000100 + 88 + 109) == 0 &&
        s'.readU64 (0x400000100 + 88 + 121) == 0 &&
        s'.readU32 (0x400000100 + 88 + 129) == 0 &&
        s'.readU8  (0x400000100 + 88 + 164) == 0
      | _ => false) = true := rfl

/-- An adversarial callee CANNOT mutate an account passed read-only in `SolAccountMeta`
    (`meta.isWritable = 0`), EVEN when the caller holds `info.isWritable = 1`! -/
theorem sysInvokeSignedC_callee_readonly_meta_blocks_adversarial_write :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 1 (off - 80)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 8 0 1 off else 0 -- caller info.isWritable = 1
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 0 0 off else 0   -- callee meta.isWritable = 0!
      else if page == 0x4000001 then
        if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8) else 0
      else 0
    let advHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
      fun m _ => (0, memWriteU64 m (0x400000100 + 88) 0xDEADBEEF)
    (match sysInvokeSignedC 0x200000040 0x200000100 1 0 0
        { SvmState.empty with mem := mem, cpiHandler := advHandler } with
      | .ok 0 s' => s'.readU64 (0x400000100 + 88) == 0
      | _ => false) = true := rfl

/-- **Concrete Adversarial Ownership Test (A3/C10)**:
    Even when an account is passed writable in BOTH caller `SolAccountInfo` (`isWritable = 1`)
    AND callee `SolAccountMeta` (`isWritable = 1`), if `account.owner ≠ callee_program_id`, an
    adversarial `cpiHandler` CANNOT modify its `data`, CANNOT change its `owner`, and CANNOT
    debit its `lamports`! -/
theorem sysInvokeSignedC_foreign_owner_blocks_adversarial_write :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then readTokProgByte off
        else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 1 (off - 80)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 16 0 1 off else 0
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 1 0 off else 0
      else if page == 0x4000001 then
        if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
        else if off >= 40 && off < 48 then readLeU64Byte 0x5555555555555555 (off - 40)
        else if off >= 72 && off < 80 then readLeU64Byte 1000 (off - 72)
        else if off >= 88 && off < 96 then readLeU64Byte 0xCAFEBABE (off - 88)
        else 0
      else 0
    let advHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
      fun m _ =>
        let m1 := memWriteU64 m (0x400000100 + 88) 0xDEADBEEF
        let m2 := memWriteU64 m1 (0x400000100 + 40) 0
        let m3 := memWriteU64 m2 (0x400000100 + 72) 500
        (0, m3)
    (match sysInvokeSignedC 0x200000040 0x200000100 1 0 0
        { SvmState.empty with mem := mem, cpiHandler := advHandler } with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88) == 0xCAFEBABE &&
        s'.readU64 (0x400000100 + 40) == 0x5555555555555555 &&
        s'.readU64 (0x400000100 + 72) == 1000
      | _ => false) = true := rfl

/-- **THEOREM (`sysInvokeSignedC_spl_v1_security_checks`)**:
    Combined verification of all 8 real SPL Token v1 checks at the raw `SvmState.mem` byte level
    under `defaultCpiHandler`: wrong owner, spoofed/Token-2022 size (`170 ≠ 165`), mint mismatch,
    frozen (`state = 2`), uninitialized (`state = 0`), unauthorized signer, insufficient delegate
    allowance, and valid delegate transfer with allowance decrement & full 36-byte `COption::None` clear. -/
theorem sysInvokeSignedC_spl_v1_security_checks :
    splV1TransferRejected (mkSplV1TransferTestState false 165 2 1 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  170 2 1 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 9 1 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 2 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 1 0 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 1 1 9 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 1 1 9 1 9 200) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 (mkSplV1TransferTestState true 165 2 1 1 9 1 9 300) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 700 &&
        s'.readU64 (0x400000500 + 88 + 64) == 350 &&
        s'.readU64 (0x400000100 + 88 + 121) == 0 &&
        s'.readU32 (0x400000100 + 88 + 72) == 0 &&
        s'.readU64 (0x400000100 + 88 + 76) == 0
      | _ => false) = true :=
  ⟨sysInvokeSignedC_spl_v1_rejects_wrong_owner,
   sysInvokeSignedC_spl_v1_rejects_bad_size,
   sysInvokeSignedC_spl_v1_rejects_mint_mismatch,
   sysInvokeSignedC_spl_v1_rejects_frozen,
   sysInvokeSignedC_spl_v1_rejects_uninitialized,
   sysInvokeSignedC_spl_v1_rejects_unauthorized,
   sysInvokeSignedC_spl_v1_rejects_low_delegate,
   sysInvokeSignedC_spl_v1_valid_delegate_succeeds⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_system_allocate_and_assign`)**:
    Under `defaultCpiHandler`, a signed System-owned `SystemProgram::Allocate` updates `data_len`
    at BOTH `SolAccountInfo+16` and `AccountView+80` (zeroing newly allocated bytes and debiting
    `txDataAllocated`), and `SystemProgram::Assign` updates the 32-byte `owner` at `acc+40`! -/
theorem sysInvokeSignedC_system_allocate_and_assign :
    let sysKeyPtr : UInt64 := 0x200000000 -- 32 zero bytes = System Program
    let ixPtr     : UInt64 := 0x200000040
    let dataPtr   : UInt64 := 0x200000080
    let metasPtr  : UInt64 := 0x2000000C0
    let infosPtr  : UInt64 := 0x200000100
    let pdaAcc    : UInt64 := 0x400000200
    -- Write dirty byte at pdaAcc.data[0] to confirm Allocate zeroes it
    let s0 := SvmState.empty.writeU8 (pdaAcc + 88) 0xAB
    -- Write SolAccountInfo for pdaAcc (dataLen = 0, signer = 1, writable = 1, owner = System)
    let s1 := ((((((s0.writeU64 infosPtr (pdaAcc + 8)).writeU64 (infosPtr + 8) (pdaAcc + 72)).writeU64
      (infosPtr + 16) 0).writeU64 (infosPtr + 24) (pdaAcc + 88)).writeU64 (infosPtr + 32) (pdaAcc + 40)).writeU8
      (infosPtr + 48) 1).writeU8 (infosPtr + 49) 1
    -- Write SolAccountMeta: [pubkey = pdaAcc+8, isWritable = 1, isSigner = 1]
    let s1m := ((s1.writeU64 metasPtr (pdaAcc + 8)).writeU8 (metasPtr + 8) 1).writeU8 (metasPtr + 9) 1
    -- Allocate(space = 8): ixData = [8u32, 8u64] (12 bytes)
    let sAlloc := ((((((s1m.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64 (ixPtr + 16) 1).writeU64
      (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 12).writeU32 dataPtr 8).writeU64 (dataPtr + 4) 8
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 sAlloc with
    | .ok 0 sAfterAlloc =>
      -- Assign(newOwner = 0x1122334455667788 at word 0): ixData = [1u32, newOwner32] (36 bytes)
      let sAssign := (((sAfterAlloc.writeU64 (ixPtr + 32) 36).writeU32 dataPtr 1).writeU64
        (dataPtr + 4) 0x1122334455667788)
      match sysInvokeSignedC ixPtr infosPtr 1 0 0 sAssign with
      | .ok 0 sFinal =>
        (sAfterAlloc.readU64 (infosPtr + 16) == 8) &&
        (sAfterAlloc.readU64 (pdaAcc + 80) == 8) &&
        (sAfterAlloc.readU8 (pdaAcc + 88) == 0) &&
        (sAfterAlloc.txDataAllocated == 8) &&
        (sFinal.readU64 (pdaAcc + 40) == 0x1122334455667788)
      | _ => false
    | _ => false) = true := by
  decide +kernel

private def mkSysTransferPrecondState (fromDataLen fromOwnerW0 : UInt64) (fromSig : UInt8) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then readLeU64Byte 0x2000000C0 (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 2 (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then readLeU64Byte 12 (off - 96)
      else if off >= 128 && off < 132 then readLeU64Byte 2 (off - 128)
      else if off >= 132 && off < 140 then readLeU64Byte 1000 (off - 132)
      else if off >= 192 && off < 208 then readMetaByte 0x400000108 1 fromSig (off - 192)
      else if off >= 208 && off < 224 then readMetaByte 0x400000308 1 0 (off - 208)
      else 0
    else if page == 0x2000001 then
      if off < 56 then readInfoByte 0x400000100 fromDataLen fromSig 1 off
      else if off < 112 then readInfoByte 0x400000300 0 0 1 (off - 56)
      else 0
    else if page == 0x4000001 then
      if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
      else if off >= 40 && off < 48 then readLeU64Byte fromOwnerW0 (off - 40)
      else if off >= 72 && off < 80 then readLeU64Byte 5000 (off - 72)
      else 0
    else if page == 0x4000003 then
      if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
      else if off >= 72 && off < 80 then readLeU64Byte 100 (off - 72)
      else 0
    else 0
  { SvmState.empty with mem := mem }

private theorem sysTransfer_rejects_nonempty :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 1 0 1) with
      | .ok 1 _ => true | _ => false) = true := rfl

private theorem sysTransfer_rejects_foreign_owner :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 1 1) with
      | .ok 1 _ => true | _ => false) = true := rfl

private theorem sysTransfer_rejects_unsigned :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 0) with
      | .ok 1 _ => true | _ => false) = true := rfl

private theorem sysTransfer_accepts_valid :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 1) with
      | .ok 0 s' => s'.readU64 (0x400000100 + 72) == 4000 && s'.readU64 (0x400000300 + 72) == 1100
      | _ => false) = true := rfl

/-- **THEOREM (`sysInvokeSignedC_system_transfer_agave_preconditions`)** (Issue #9):
    Under `defaultCpiHandler`, `SystemProgram::Transfer` rejects:
    1. Payer with non-empty data (`dataLen = 1`, Agave `InvalidArgument`),
    2. Payer owned by a non-System program (Agave `ExternalAccountLamportSpend`),
    3. Unsigned payer (`isSigner = 0`, Agave `MissingRequiredSignature`),
    and accepts a valid System-owned, empty-data, writable signer payer! -/
theorem sysInvokeSignedC_system_transfer_agave_preconditions :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 1 0 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 1 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 0) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 1) with
      | .ok 0 s' => s'.readU64 (0x400000100 + 72) == 4000 && s'.readU64 (0x400000300 + 72) == 1100
      | _ => false) = true :=
  ⟨sysTransfer_rejects_nonempty, sysTransfer_rejects_foreign_owner,
   sysTransfer_rejects_unsigned, sysTransfer_accepts_valid⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_system_allocate_agave_preconditions`)** (Issue #9):
    Under `defaultCpiHandler`, `SystemProgram::Allocate` rejects:
    1. Non-signer (`isSigner = 0`, Agave `MissingRequiredSignature`),
    2. Non-System owner (`owner != SystemProgram`, Agave `AccountAlreadyInUse`),
    3. Exceeding Agave's 20 MiB per-transaction allocation budget (`MAX_TX_DATA_ALLOC`). -/
theorem sysInvokeSignedC_system_allocate_agave_preconditions :
    let sysKeyPtr : UInt64 := 0x200000000
    let ixPtr     : UInt64 := 0x200000040
    let dataPtr   : UInt64 := 0x200000080
    let metasPtr  : UInt64 := 0x2000000C0
    let infosPtr  : UInt64 := 0x200000100
    let acc       : UInt64 := 0x400000200
    let mkAlloc (ownerW0 : UInt64) (sig : UInt8) (prevAlloc : UInt64) : SvmState :=
      let s0 := { SvmState.empty.writeU64 (acc + 40) ownerW0 with txDataAllocated := prevAlloc }
      let s1 := ((((((s0.writeU64 infosPtr (acc + 8)).writeU64 (infosPtr + 8) (acc + 72)).writeU64
        (infosPtr + 16) 0).writeU64 (infosPtr + 24) (acc + 88)).writeU64
        (infosPtr + 32) (acc + 40)).writeU8 (infosPtr + 48) sig).writeU8 (infosPtr + 49) 1
      let s1m := ((s1.writeU64 metasPtr (acc + 8)).writeU8 (metasPtr + 8) 1).writeU8 (metasPtr + 9) sig
      ((((((s1m.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64 (ixPtr + 16) 1).writeU64
        (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 12).writeU32 dataPtr 8).writeU64 (dataPtr + 4) 8
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAlloc 0 0 0) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAlloc 7 1 0) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAlloc 0 1 (MAX_TX_DATA_ALLOC - 4)) with
      | .ok 1 _ => true | _ => false) = true := by
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_system_assign_agave_preconditions_and_noop`)** (Issue #9):
    Under `defaultCpiHandler`, `SystemProgram::Assign`:
    1. Rejects non-signer, non-System owner, and non-zero account data when changing owner, AND
    2. Accepts a no-op `Assign` to the account's current owner even when read-only, unsigned,
       non-System-owned, and holding non-zero data (matching Agave's exact `if to.get_owner() == owner` fast path)! -/
theorem sysInvokeSignedC_system_assign_agave_preconditions_and_noop :
    let sysKeyPtr : UInt64 := 0x200000000
    let ixPtr     : UInt64 := 0x200000040
    let dataPtr   : UInt64 := 0x200000080
    let metasPtr  : UInt64 := 0x2000000C0
    let infosPtr  : UInt64 := 0x200000100
    let acc       : UInt64 := 0x400000200
    let mkAssign (curOwner newOwner : UInt64) (dLen : UInt64) (dByte : UInt8) (sig wr : UInt8) : SvmState :=
      let s0 := (SvmState.empty.writeU64 (acc + 40) curOwner).writeU8 (acc + 88) dByte
      let s1 := ((((((s0.writeU64 infosPtr (acc + 8)).writeU64 (infosPtr + 8) (acc + 72)).writeU64
        (infosPtr + 16) dLen).writeU64 (infosPtr + 24) (acc + 88)).writeU64
        (infosPtr + 32) (acc + 40)).writeU8 (infosPtr + 48) sig).writeU8 (infosPtr + 49) wr
      let s1m := ((s1.writeU64 metasPtr (acc + 8)).writeU8 (metasPtr + 8) wr).writeU8 (metasPtr + 9) sig
      ((((((s1m.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64 (ixPtr + 16) 1).writeU64
        (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 36).writeU32 dataPtr 1).writeU64 (dataPtr + 4) newOwner
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 0 99 4 0 0 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 42 99 4 0 1 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 0 99 4 0xFF 1 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 42 42 4 0xFF 0 0) with
      | .ok 0 s' => s'.readU64 (acc + 40) == 42 && s'.readU8 (acc + 88) == 0xFF
      | _ => false) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_pda_seeds_and_privilege_escalation`)** (Issue #9):
    Verifies full Agave CPI privilege checking via `SolAccountMeta` + `SolSignerSeedsC`:
    1. Escalating a read-only or non-signer `SolAccountInfo` in `SolAccountMeta` without valid PDA
       signer seeds is unconditionally rejected (`rc = 1`).
    2. Supplying valid SHA-256 PDA signer seeds matching `s.callerProgramId` authorizes `Allocate`
       on an account with `info.isSigner = false` (`rc = 0`, `dataLen = 8`).
    3. Supplying wrong `callerProgramId` with the same seeds is rejected (`rc = 1`). -/
theorem sysInvokeSignedC_pda_seeds_and_privilege_escalation :
    let sysKeyPtr  : UInt64 := 0x200000000
    let ixPtr      : UInt64 := 0x200000040
    let metasPtr   : UInt64 := 0x200000080
    let dataPtr    : UInt64 := 0x2000000C0
    let infosPtr   : UInt64 := 0x200000100
    let seedBuf    : UInt64 := 0x200000180
    let seedsArr   : UInt64 := 0x2000001A0
    let signersArr : UInt64 := 0x2000001C0
    let pdaAcc     : UInt64 := 0x400000200
    let progId : List UInt8 := 0x55 :: List.replicate 31 0
    let wrongProgId : List UInt8 := 0x66 :: List.replicate 31 0
    -- Exact 1-block SHA256([0x01] ++ progId ++ "ProgramDerivedAddress")
    let expectedPda : List UInt8 :=
      [111, 126, 64, 227, 53, 181, 200, 31, 164, 95, 17, 190, 212, 13, 154, 135,
       82, 15, 245, 200, 89, 166, 217, 105, 157, 244, 148, 161, 61, 138, 49, 194]
    let base (caller : List UInt8) (infoW : UInt8) : SvmState :=
      let s0 := { SvmState.empty.writeBytes (pdaAcc + 8) expectedPda with callerProgramId := caller }
      -- SolAccountInfo: isSigner = 0, isWritable = infoW
      let s1 := ((((((s0.writeU64 infosPtr (pdaAcc + 8)).writeU64 (infosPtr + 8) (pdaAcc + 72)).writeU64
        (infosPtr + 16) 0).writeU64 (infosPtr + 24) (pdaAcc + 88)).writeU64
        (infosPtr + 32) (pdaAcc + 40)).writeU8 (infosPtr + 48) 0).writeU8 (infosPtr + 49) infoW
      -- SolAccountMeta: [pubkey = pdaAcc+8, isWritable = 1, isSigner = 1]
      let s2 := ((s1.writeU64 metasPtr (pdaAcc + 8)).writeU8 (metasPtr + 8) 1).writeU8 (metasPtr + 9) 1
      -- SolInstruction: [sysKeyPtr, metasPtr, 1, dataPtr, 12], Allocate(8)
      let s3 := ((((((s2.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64
        (ixPtr + 16) 1).writeU64 (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 12).writeU32
        dataPtr 8).writeU64 (dataPtr + 4) 8
      -- SolSignerSeedsC: 1 signer group with 1 seed [0x01] (len 1)
      ((((s3.writeU8 seedBuf 0x01).writeU64 seedsArr seedBuf).writeU64
        (seedsArr + 8) 1).writeU64 signersArr seedsArr).writeU64 (signersArr + 8) 1
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (base progId 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base progId 0) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base wrongProgId 1) with | .ok 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base progId 1) with
      | .ok 0 s' => s'.readU64 (infosPtr + 16) == 8 && s'.readU64 (pdaAcc + 80) == 8 && s'.txDataAllocated == 8
      | _ => false) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private def pdaEd25519P : Nat := 2 ^ 255 - 19
private def pdaEd25519D : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555
private def pdaEd25519Exp : Nat := (pdaEd25519P - 5) / 8
private def pdaEd25519Mask255 : Nat := 2 ^ 255

private def pdaModPow (base exp m : Nat) : Nat :=
  let rec go (b e acc : Nat) : Nat :=
    if e = 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      go ((b * b) % m) (e / 2) acc'
  termination_by e
  go (base % m) exp 1

private def pdaBytesToLeNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * pdaBytesToLeNat rest

/-- Exact Agave / `curve25519-dalek` Ed25519 off-curve check on a 32-byte digest. -/
private def pdaDigestIsOffCurve (digest : List UInt8) : Bool :=
  let y := (pdaBytesToLeNat digest % pdaEd25519Mask255) % pdaEd25519P
  let y2 := (y * y) % pdaEd25519P
  let u := (y2 + pdaEd25519P - 1) % pdaEd25519P
  let v := (pdaEd25519D * y2 + 1) % pdaEd25519P
  let v2 := (v * v) % pdaEd25519P
  let v3 := (v2 * v) % pdaEd25519P
  let v4 := (v2 * v2) % pdaEd25519P
  let uv3 := (u * v3) % pdaEd25519P
  let uv7 := (uv3 * v4) % pdaEd25519P
  let pow := pdaModPow uv7 pdaEd25519Exp pdaEd25519P
  let x := (uv3 * pow) % pdaEd25519P
  let vx2 := (v * ((x * x) % pdaEd25519P)) % pdaEd25519P
  !((vx2 == u) || (vx2 == (pdaEd25519P - u) % pdaEd25519P))

private def findPdaBumpLoop (seedBytes progBytes : List UInt8) : Nat → Option (List UInt8 × UInt8)
  | 0 => none
  | k + 1 =>
    let bump : UInt8 := UInt8.ofNat k
    let digest := Sha256.hash (seedBytes ++ [bump] ++ progBytes ++ pdaMarkerBytes)
    if pdaDigestIsOffCurve digest then some (digest, bump)
    else findPdaBumpLoop seedBytes progBytes k

/-- Find a canonical Program Derived Address via `sol_try_find_program_address`.
    Matches Agave `SyscallTryFindProgramAddress`:
    - `seedsLen <= 15` (reserving the 16th seed for the 1-byte bump) and every seed `len <= 32`
    - Traps (`.err Err.invalidSeeds`) on null pointers, invalid seed lengths, or overlapping output buffers
    - Searches `bump` from `255` down to `0` for the first Ed25519 off-curve SHA-256 digest
    - Returns `.ok 0` on success or `.ok 1` if all 256 bumps fall on-curve. -/
@[noinline] def sysTryFindProgramAddress (seedsPtr seedsLen progIdPtr outPubkeyPtr outBumpPtr : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  let outOverlap := outBumpPtr.toNat ≥ outPubkeyPtr.toNat && outBumpPtr.toNat < outPubkeyPtr.toNat + 32
  if outPubkeyPtr == 0 || outBumpPtr == 0 || progIdPtr == 0 || outOverlap ||
     (seedsLen != 0 && seedsPtr == 0) || seedsLen >= MAX_PDA_SEEDS then
    .err Err.invalidSeeds s
  else
    match decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat with
    | none => .err Err.invalidSeeds s
    | some seedBytes =>
      let progBytes := s.readBytes progIdPtr 32
      match findPdaBumpLoop seedBytes progBytes 256 with
      | none => .ok 1 s
      | some (digest, bump) =>
        let s1 := s.writeBytes outPubkeyPtr digest
        let s2 := s1.writeU8 outBumpPtr bump
        .ok 0 s2

/-! ### Ergonomic `SolanaM` Wrappers -/

@[inline] def loadU8  (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt8  := rawLoadU8  (ptr + off)
@[inline] def loadU16 (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt16 := rawLoadU16 (ptr + off)
@[inline] def loadU32 (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt32 := rawLoadU32 (ptr + off)
@[inline] def loadU64 (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt64 := rawLoadU64 (ptr + off)

@[inline] def storeU8  (ptr : Ptr) (off : UInt64) (v : UInt8)  : SolanaM Unit := rawStoreU8  (ptr + off) v
@[inline] def storeU16 (ptr : Ptr) (off : UInt64) (v : UInt16) : SolanaM Unit := rawStoreU16 (ptr + off) v
@[inline] def storeU32 (ptr : Ptr) (off : UInt64) (v : UInt32) : SolanaM Unit := rawStoreU32 (ptr + off) v
@[inline] def storeU64 (ptr : Ptr) (off : UInt64) (v : UInt64) : SolanaM Unit := rawStoreU64 (ptr + off) v

@[inline] def stackAlloc (size : UInt64) : SolanaM Ptr := rawStackAlloc size
@[inline] def log (msg : String) : SolanaM Unit := sysLog msg
@[inline] def log64 (a b c d e : UInt64) : SolanaM Unit := sysLog64 a b c d e
@[inline] def logComputeUnits : SolanaM Unit := sysLogComputeUnits
@[inline] def memcpy (dst src len : UInt64) : SolanaM Unit := sysMemcpy dst src len
@[inline] def memset (dst val len : UInt64) : SolanaM Unit := sysMemset dst val len
@[inline] def sha256 (valsPtr valsLen resultPtr : UInt64) : SolanaM UInt64 := sysSha256 valsPtr valsLen resultPtr
@[inline] def getClock (outPtr : UInt64) : SolanaM UInt64 := sysGetClock outPtr
@[inline] def getRent (outPtr : Ptr) : SolanaM UInt64 := sysGetRent outPtr
@[inline] def setReturnData (bytesPtr len : UInt64) : SolanaM Unit := sysSetReturnData bytesPtr len
@[inline] def tryFindProgramAddress (seedsPtr seedsLen progIdPtr outPubkeyPtr outBumpPtr : UInt64) :
    SolanaM UInt64 :=
  sysTryFindProgramAddress seedsPtr seedsLen progIdPtr outPubkeyPtr outBumpPtr

end LeanSVM
