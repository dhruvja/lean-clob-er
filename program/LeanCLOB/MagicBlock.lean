/-
  LeanCLOB.MagicBlock
  Zero-heap, stack-allocated MagicBlock Ephemeral Rollups protocol bindings for Lean 4 (`lean-svm`).

  Implements the exact wire protocol of `ephemeral-rollups-pinocchio`:
  - `delegateAccount`: Buffer PDA creation, state copy, System Assign -> Delegation Program,
    `DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh` Delegate CPI, and buffer closure.
  - `commitAccount`: `MagicProgram::ScheduleIntentBundle` (variant 11) Commit Standalone CPI.
  - `commitAndUndelegateAccount`: `MagicProgram::ScheduleIntentBundle` (variant 11)
    CommitAndUndelegate Standalone CPI.
  - `processUndelegation`: Delegation Program callback (`[196, 28, 41, 206, 48, 37, 51, 167]`)
    verifying canonical undelegation buffer PDA, recreating the PDA via `CreateAccount`, and
    restoring committed state bytes.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI

namespace LeanCLOB.MagicBlock

/-! ### Canonical MagicBlock Program & Context IDs (4 LE `UInt64` words each) -/

/-- `DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh` -/
abbrev DELEGATION_PROG_W0 : UInt64 := 0xc03a57f2e100b7b5
abbrev DELEGATION_PROG_W1 : UInt64 := 0x97cf4a34012206cc
abbrev DELEGATION_PROG_W2 : UInt64 := 0x9819e58ceb0635b8
abbrev DELEGATION_PROG_W3 : UInt64 := 0x3ea78093187e62cc

/-- `Magic11111111111111111111111111111111111111` -/
abbrev MAGIC_PROG_W0 : UInt64 := 0x9570dab024b44505
abbrev MAGIC_PROG_W1 : UInt64 := 0x28d777c3ded6b9ec
abbrev MAGIC_PROG_W2 : UInt64 := 0xd612ea928ee7b691
abbrev MAGIC_PROG_W3 : UInt64 := 0x00000000403abbdf

/-- `MagicContext1111111111111111111111111111111` -/
abbrev MAGIC_CTX_W0 : UInt64 := 0xbf28a5c424b44505
abbrev MAGIC_CTX_W1 : UInt64 := 0x8e8252442f03b45f
abbrev MAGIC_CTX_W2 : UInt64 := 0xf797dcd2c1ab38bb
abbrev MAGIC_CTX_W3 : UInt64 := 0x0000008054948b3f

/-- External undelegation callback discriminator: `[196, 28, 41, 206, 48, 37, 51, 167]` LE. -/
abbrev UNDELEGATE_DISC : UInt64 := 0xa7332530ce291cc4

/-- `"buffer"` seed bytes (6B) for delegation buffer PDA. -/
abbrev BUF_SEED_W0 : UInt32 := 0x66667562
abbrev BUF_SEED_W1 : UInt16 := 0x7265

/-- `"undelegate-buffer"` seed bytes (17B) for canonical undelegation buffer PDA. -/
abbrev UNDEL_BUF_W0 : UInt64 := 0x6167656c65646e75
abbrev UNDEL_BUF_W1 : UInt64 := 0x65666675622d6574
abbrev UNDEL_BUF_B16 : UInt8 := 0x72

/-! ### Canonical Program-ID Checks -/

@[noinline] def checkKey4 (ptr : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a0 ← loadU64 ptr 0
  if a0 != w0 then return false
  let a1 ← loadU64 ptr 8
  if a1 != w1 then return false
  let a2 ← loadU64 ptr 16
  if a2 != w2 then return false
  let a3 ← loadU64 ptr 24
  return a3 == w3

@[inline] def checkDelegationProg (acc : AccountView) : SolanaM Unit := do
  let ok ← checkKey4 (AccountView.keyPtr acc) DELEGATION_PROG_W0 DELEGATION_PROG_W1 DELEGATION_PROG_W2 DELEGATION_PROG_W3
  SolanaM.require ok Err.incorrectProgramId

@[inline] def checkMagicProg (acc : AccountView) : SolanaM Unit := do
  let ok ← checkKey4 (AccountView.keyPtr acc) MAGIC_PROG_W0 MAGIC_PROG_W1 MAGIC_PROG_W2 MAGIC_PROG_W3
  SolanaM.require ok Err.incorrectProgramId

@[inline] def checkMagicContext (acc : AccountView) : SolanaM Unit := do
  let ok ← checkKey4 (AccountView.keyPtr acc) MAGIC_CTX_W0 MAGIC_CTX_W1 MAGIC_CTX_W2 MAGIC_CTX_W3
  SolanaM.require ok Err.invalidAccountData

@[inline] def storeDelegationProgKey (dst : Ptr) : SolanaM Unit := do
  storeU64 dst 0  DELEGATION_PROG_W0
  storeU64 dst 8  DELEGATION_PROG_W1
  storeU64 dst 16 DELEGATION_PROG_W2
  storeU64 dst 24 DELEGATION_PROG_W3

/-! ### Low-Level System CPI Helpers -/

/-- Exact integer Rent minimum-balance calculation from the 24-byte `sol_get_rent_sysvar` buffer.
    Handles `exemption_threshold = 1.0`, `2.0`, and general positive IEEE-754 `f64` thresholds
    via exact 53-bit significand `mulDiv64` without floating-point instructions. -/
@[noinline] def rentMinimumBalance (space : UInt64) : SolanaM UInt64 := do
  let rentBuf ← stackAlloc 24
  let rc ← getRent rentBuf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let lamportsPerByteYear ← loadU64 rentBuf 0
  let thresholdBits ← loadU64 rentBuf 8
  let totalBytes ← checkedAdd64 space 128
  let base ← checkedMul64 totalBytes lamportsPerByteYear
  if thresholdBits == 0x3ff0000000000000 then
    return base
  else if thresholdBits == 0x4000000000000000 then
    checkedMul64 base 2
  else
    let signBit := thresholdBits >>> 63
    let expBits := (thresholdBits >>> 52) &&& 0x7FF
    let frac    := thresholdBits &&& 0xFFFFFFFFFFFFF
    SolanaM.require (signBit == 0 && expBits >= 1023 && expBits <= 1030) Err.unsupportedSysvar
    let mant  := ((1 : UInt64) <<< 52) ||| frac
    let shift := expBits - 1023
    LeanSVM.Math.mulDiv64 base mant ((1 : UInt64) <<< (52 - shift))

/-- Invoke `SystemProgram::CreateAccount` (opcode `0u32`) with a pre-built `SolSignerSeedsC` pointer.
    Stack usage: 240 bytes (40 ix + 32 metas + 112 infos + 56 data). -/
@[noinline] def systemCreateAccountWithSigners (sysProg fromAcc toAcc : AccountView)
    (lamports space : UInt64) (ownerKeyPtr signersPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 0 -- CreateAccount opcode
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) ownerKeyPtr
  writeMeta metas        fromAcc 1 1
  writeMeta (metas + 16) toAcc   1 1
  writeAccountInfo infos        fromAcc
  writeAccountInfo (infos + 56) toAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
  let rc ← sysInvokeSignedC buf infos 2 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- Invoke `SystemProgram::Allocate` (opcode `8u32`) with a pre-built `SolSignerSeedsC` pointer. -/
@[noinline] def systemAllocateWithSigners (sysProg pdaAcc : AccountView)
    (space : UInt64) (signersPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pdaAcc 1 1
  writeAccountInfo infos pdaAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf infos 1 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- Invoke `SystemProgram::Assign` (opcode `1u32`) with a pre-built `SolSignerSeedsC` pointer. -/
@[noinline] def systemAssignWithSigners (sysProg pdaAcc : AccountView)
    (ownerKeyPtr signersPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 152
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 1
  pubkeyCopy (data + 4) ownerKeyPtr
  writeMeta metas pdaAcc 1 1
  writeAccountInfo infos pdaAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- Create a buffer PDA `["buffer", targetKey, bump]` with `space` bytes owned by `ownerProgKeyPtr`.
    Uses PDA-signed `Allocate` + `Assign` (immune to lamport pre-funding griefing on `CreateAccount`). -/
@[noinline] def createBufferPda (sysProg bufferAcc targetAcc : AccountView)
    (space : UInt64) (ownerProgKeyPtr : Ptr) : SolanaM Unit := do
  -- 8B "buffer"+bump + 32B outPda + 48B seedsArr(3x16) + 16B signersArr = 104 bytes
  let sbuf ← stackAlloc 104
  let outPda     := sbuf + 8
  let seedsArr   := sbuf + 40
  let signersArr := sbuf + 88
  storeU32 sbuf 0 BUF_SEED_W0
  storeU16 sbuf 4 BUF_SEED_W1
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  6
  storeU64 seedsArr 16 (AccountView.keyPtr targetAcc)
  storeU64 seedsArr 24 32
  let rc ← tryFindProgramAddress seedsArr 2 ownerProgKeyPtr outPda (sbuf + 6)
  SolanaM.require (rc == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr bufferAcc)) Err.invalidSeeds
  storeU64 seedsArr 32 (sbuf + 6)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  systemAllocateWithSigners sysProg bufferAcc space signersArr
  systemAssignWithSigners sysProg bufferAcc ownerProgKeyPtr signersArr

/-- Close a program-owned PDA back to `payer`: zero data, transfer lamports, resize to 0, assign to System Program. -/
@[noinline] def closePdaToPayer (payer pdaAcc : AccountView) : SolanaM Unit := do
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr payer) (AccountView.keyPtr pdaAcc))) Err.invalidArgument
  let dlen ← AccountView.dataLen pdaAcc
  if dlen > 0 then
    memset (AccountView.dataPtr pdaAcc) 0 dlen
  let pLamp ← AccountView.lamports payer
  let aLamp ← AccountView.lamports pdaAcc
  let total ← checkedAdd64 pLamp aLamp
  AccountView.setLamports payer total
  AccountView.setLamports pdaAcc 0
  rawStoreU64 (pdaAcc + ABI.accDataLenOffset) 0
  zeroWords (AccountView.ownerPtr pdaAcc) 0 4

/-! ### Delegate CPI (Base Layer) -/

/-- CPI into `DELEGATION_PROGRAM_ID` (`Delegate`, discriminator `0u64 LE`) for a 2-seed PDA
    `[tagU32 (4B), keySeed (32B)]` with bump `bump`.
    `validatorPtr`: `0` for `None`, or pointer to 32-byte validator pubkey for `Some(validator)`. -/
@[noinline] def cpiDelegate2Seed (delegationProg payer pdaAcc ownerProg bufferAcc delRec delMeta sysProg : AccountView)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (validatorPtr : Ptr) : SolanaM Unit := do
  -- 40B ix + 112B metas (7*16) + 392B infos (7*56) + 96B data + 72B seeds = 712 bytes
  let buf ← stackAlloc 712
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 640

  -- Write 7 AccountMetas
  writeMeta metas        payer     1 1
  writeMeta (metas + 16) pdaAcc    1 1
  writeMeta (metas + 32) ownerProg 0 0
  writeMeta (metas + 48) bufferAcc 1 0
  writeMeta (metas + 64) delRec    1 0
  writeMeta (metas + 80) delMeta   1 0
  writeMeta (metas + 96) sysProg   0 0

  -- Write 7 AccountInfos
  writeAccountInfo infos         payer
  writeAccountInfo (infos + 56)  pdaAcc
  writeAccountInfo (infos + 112) ownerProg
  writeAccountInfo (infos + 168) bufferAcc
  writeAccountInfo (infos + 224) delRec
  writeAccountInfo (infos + 280) delMeta
  writeAccountInfo (infos + 336) sysProg

  -- Build Delegate instruction data (Borsh):
  -- [0..8]   discriminator = 0u64 LE
  -- [8..12]  commit_frequency_ms = 0xFFFFFFFF (u32::MAX)
  -- [12..16] seeds.len = 2u32 LE
  -- [16..20] seed0.len = 4u32 LE
  -- [20..24] seed0 = tagU32 (4 bytes)
  -- [24..28] seed1.len = 32u32 LE
  -- [28..60] seed1 = keySeed (32 bytes)
  -- [60]     validator tag (0=None, 1=Some)
  -- [61..93] validator pubkey (if Some)
  storeU64 data 0 0
  storeU32 data 8 0xFFFFFFFF
  storeU32 data 12 2
  storeU32 data 16 4
  storeU32 data 20 tagU32
  storeU32 data 24 32
  pubkeyCopy (data + 28) keySeedPtr
  let dataLen : UInt64 ←
    if validatorPtr == 0 then
      storeU8 data 60 0
      pure 61
    else
      storeU8 data 60 1
      pubkeyCopy (data + 61) validatorPtr
      pure 93

  -- Build 3-seed PDA signer `[tagU32 (4B), keySeed (32B), bump (1B)]`
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tagU32
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 keySeedPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3

  writeInstruction buf (AccountView.keyPtr delegationProg) metas 7 data dataLen
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Full MagicBlock delegation sequence for a 2-seed PDA `[tagU32 (4B), keySeed (32B)]`:
    1. Create buffer PDA `["buffer", pdaAcc]`
    2. Copy `pdaAcc` data -> `bufferAcc`, zero `pdaAcc` data
    3. Assign `pdaAcc` owner to System Program (in-place), then System `Assign` CPI -> Delegation Program
    4. CPI `DELEGATION_PROGRAM_ID` (`Delegate`)
    5. Close `bufferAcc` back to `payer` -/
@[noinline] def delegateAccount2Seed
    (payer pdaAcc ownerProg bufferAcc delRec delMeta sysProg delegationProg : AccountView)
    (progId : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (validatorPtr : Ptr) :
    SolanaM Unit := do
  AccountView.requireNonDup payer
  AccountView.requireNonDup pdaAcc
  AccountView.requireNonDup ownerProg
  AccountView.requireNonDup bufferAcc
  AccountView.requireNonDup delRec
  AccountView.requireNonDup delMeta
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup delegationProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pdaAcc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr ownerProg) progId) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pdaAcc) progId) Err.illegalOwner
  checkSystemProg sysProg
  checkDelegationProg delegationProg

  let dlen ← AccountView.dataLen pdaAcc
  createBufferPda sysProg bufferAcc pdaAcc dlen progId
  memcpy (AccountView.dataPtr bufferAcc) (AccountView.dataPtr pdaAcc) dlen
  memset (AccountView.dataPtr pdaAcc) 0 dlen

  -- In-place assign to System Program (`[0u8; 32]`), then PDA-signed Assign to Delegation Program
  zeroWords (AccountView.ownerPtr pdaAcc) 0 4
  systemAssignSigned sysProg pdaAcc (AccountView.keyPtr delegationProg) tagU32 keySeedPtr bump

  cpiDelegate2Seed delegationProg payer pdaAcc ownerProg bufferAcc delRec delMeta sysProg
    tagU32 keySeedPtr bump validatorPtr

  closePdaToPayer payer bufferAcc

/-! ### ScheduleIntentBundle CPI (Ephemeral Rollup -> Base Layer Commit / Undelegate) -/

/-- Invoke `MagicProgram::ScheduleIntentBundle` (bincode variant `11u32`) for a single account.
    `undelegate = false`: Commit Standalone (29 bytes).
    `undelegate = true` : CommitAndUndelegate Standalone (33 bytes). -/
@[noinline] def scheduleIntentSingle (payer targetAcc magicProg magicCtx : AccountView)
    (undelegate : Bool) : SolanaM Unit := do
  AccountView.requireNonDup payer
  AccountView.requireNonDup targetAcc
  AccountView.requireNonDup magicProg
  AccountView.requireNonDup magicCtx
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  checkMagicProg magicProg
  checkMagicContext magicCtx

  -- 40B ix + 48B metas (3*16) + 168B infos (3*56) + 40B data = 296 bytes
  let buf ← stackAlloc 296
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256

  let pWrt ← rawLoadU8 (payer + ABI.accIsWritableOffset)
  let tWrt ← rawLoadU8 (targetAcc + ABI.accIsWritableOffset)
  let tSig ← rawLoadU8 (targetAcc + ABI.accIsSignerOffset)

  writeMeta metas        payer     pWrt 1
  writeMeta (metas + 16) magicCtx  1    0
  writeMeta (metas + 32) targetAcc tWrt tSig

  writeAccountInfo infos         payer
  writeAccountInfo (infos + 56)  magicCtx
  writeAccountInfo (infos + 112) targetAcc

  let dataLen : UInt64 ←
    if !undelegate then
      -- ScheduleIntentBundle: Commit Standalone for account index 2 (29 bytes)
      storeU32 data 0  11 -- MagicBlockInstruction::ScheduleIntentBundle
      storeU8  data 4  1  -- commit = Some
      storeU32 data 5  0  -- CommitTypeArgs::Standalone
      storeU64 data 9  1  -- indices.len = 1
      storeU8  data 17 2  -- indices[0] = 2 (targetAcc)
      storeU8  data 18 0  -- commit_and_undelegate = None
      storeU8  data 19 0  -- commit_finalize = None
      storeU8  data 20 0  -- commit_finalize_and_undelegate = None
      storeU64 data 21 0  -- standalone_actions.len = 0
      pure 29
    else
      -- ScheduleIntentBundle: CommitAndUndelegate Standalone for account index 2 (33 bytes)
      storeU32 data 0  11 -- MagicBlockInstruction::ScheduleIntentBundle
      storeU8  data 4  0  -- commit = None
      storeU8  data 5  1  -- commit_and_undelegate = Some
      storeU32 data 6  0  -- CommitTypeArgs::Standalone
      storeU64 data 10 1  -- indices.len = 1
      storeU8  data 18 2  -- indices[0] = 2 (targetAcc)
      storeU32 data 19 0  -- UndelegateTypeArgs::Standalone
      storeU8  data 23 0  -- commit_finalize = None
      storeU8  data 24 0  -- commit_finalize_and_undelegate = None
      storeU64 data 25 0  -- standalone_actions.len = 0
      pure 33

  writeInstruction buf (AccountView.keyPtr magicProg) metas 3 data dataLen
  let rc ← sysInvokeSignedC buf infos 3 0 0
  SolanaM.require (rc == 0) rc

/-! ### Process Undelegation Callback (Base Layer, invoked by Delegation Program) -/

/-- Handle the `EXTERNAL_UNDELEGATE_DISCRIMINATOR` callback from `DELEGATION_PROGRAM_ID`.
    Accounts: `[delegatedAcc(W), bufferAcc(S), payer(W,S), systemProgram]`
    `cbPtr`, `cbLen`: callback args after the 8-byte discriminator (Borsh `Vec<Vec<u8>>` seeds).
    Supports 1 to 3 PDA seeds (without bump), derives bump via `sol_try_find_program_address`,
    verifies canonical undelegation buffer PDA, recreates `delegatedAcc`, and copies data back. -/
@[noinline] def processUndelegation (delegatedAcc bufferAcc payer sysProg : AccountView)
    (progId cbPtr : Ptr) (cbLen : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup delegatedAcc
  AccountView.requireNonDup bufferAcc
  AccountView.requireNonDup payer
  AccountView.requireNonDup sysProg
  SolanaM.require (← AccountView.isSigner bufferAcc) Err.missingRequiredSignature
  let bufOwnedByDel ← checkKey4 (AccountView.ownerPtr bufferAcc)
    DELEGATION_PROG_W0 DELEGATION_PROG_W1 DELEGATION_PROG_W2 DELEGATION_PROG_W3
  SolanaM.require bufOwnedByDel Err.illegalOwner
  checkSystemProg sysProg

  -- 1. Verify `bufferAcc` is the canonical undelegation buffer PDA `["undelegate-buffer", delegatedAcc]`
  --    under `DELEGATION_PROGRAM_ID`.
  -- Stack: 24B ("undelegate-buffer" 17B + bufBump@17 + pdaBump@18) + 32B delProgKey + 32B outPda
  --      + 32B bufSeeds(2x16) + 64B pdaSeeds(4x16) + 16B signersArr = 200 bytes
  let work ← stackAlloc 200
  let delProgKey := work + 24
  let outPda     := work + 56
  let bufSeeds   := work + 88
  let pdaSeeds   := work + 120
  let signersArr := work + 184

  storeU64 work 0  UNDEL_BUF_W0
  storeU64 work 8  UNDEL_BUF_W1
  storeU8  work 16 UNDEL_BUF_B16
  storeDelegationProgKey delProgKey
  storeU64 bufSeeds 0  work
  storeU64 bufSeeds 8  17
  storeU64 bufSeeds 16 (AccountView.keyPtr delegatedAcc)
  storeU64 bufSeeds 24 32
  let rcBuf ← tryFindProgramAddress bufSeeds 2 delProgKey outPda (work + 17)
  SolanaM.require (rcBuf == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr bufferAcc)) Err.invalidSeeds

  -- 2. Parse Borsh `Vec<Vec<u8>>` seeds from `cbPtr[0..cbLen)` (supports 1..3 seeds, pure bindings)
  SolanaM.require (cbLen >= 4) Err.invalidInstructionData
  let numSeeds ← loadU32 cbPtr 0
  SolanaM.require (numSeeds >= 1 && numSeeds <= 3) Err.invalidInstructionData
  -- Seed 0 (always present)
  SolanaM.require (8 <= cbLen) Err.invalidInstructionData
  let s0Len := (← loadU32 cbPtr 4).toUInt64
  SolanaM.require (s0Len <= cbLen - 8) Err.invalidInstructionData
  storeU64 pdaSeeds 0 (cbPtr + 8)
  storeU64 pdaSeeds 8 s0Len
  let off1 := 8 + s0Len

  let off2 ←
    if numSeeds >= 2 then
      SolanaM.require (off1 <= cbLen && 4 <= cbLen - off1) Err.invalidInstructionData
      let s1Len := (← loadU32 cbPtr off1).toUInt64
      let s1Start := off1 + 4
      SolanaM.require (s1Len <= cbLen - s1Start) Err.invalidInstructionData
      storeU64 pdaSeeds 16 (cbPtr + s1Start)
      storeU64 pdaSeeds 24 s1Len
      pure (s1Start + s1Len)
    else
      pure off1

  let off3 ←
    if numSeeds >= 3 then
      SolanaM.require (off2 <= cbLen && 4 <= cbLen - off2) Err.invalidInstructionData
      let s2Len := (← loadU32 cbPtr off2).toUInt64
      let s2Start := off2 + 4
      SolanaM.require (s2Len <= cbLen - s2Start) Err.invalidInstructionData
      storeU64 pdaSeeds 32 (cbPtr + s2Start)
      storeU64 pdaSeeds 40 s2Len
      pure (s2Start + s2Len)
    else
      pure off2

  SolanaM.require (off3 == cbLen) Err.invalidInstructionData

  -- 3. Derive canonical PDA + bump under `progId`
  let nSeeds64 := numSeeds.toUInt64
  let rcPda ← tryFindProgramAddress pdaSeeds nSeeds64 progId outPda (work + 18)
  SolanaM.require (rcPda == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr delegatedAcc)) Err.invalidSeeds

  -- Append 1-byte bump seed at slot `numSeeds`
  let bumpSlotOff := nSeeds64 * 16
  storeU64 pdaSeeds bumpSlotOff (work + 18)
  storeU64 pdaSeeds (bumpSlotOff + 8) 1
  storeU64 signersArr 0 pdaSeeds
  storeU64 signersArr 8 (nSeeds64 + 1)

  -- 4. Compute exact rent-exempt lamports, recreate `delegatedAcc`, and copy data from `bufferAcc`
  let space ← AccountView.dataLen bufferAcc
  let lamports ← rentMinimumBalance space

  systemCreateAccountWithSigners sysProg payer delegatedAcc lamports space progId signersArr
  memcpy (AccountView.dataPtr delegatedAcc) (AccountView.dataPtr bufferAcc) space

end LeanCLOB.MagicBlock
