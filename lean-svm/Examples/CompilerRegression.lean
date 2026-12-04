/-
  Examples.CompilerRegression
  End-to-end LiteSVM regression & microbenchmark exercising:
  1. Exact Solana sBPF `ALU32` sign-extension fixup (`add32`/`sub32`/`mul32` crossing bit 31)
  2. `VRange` interval analysis (`add32`/`mul32` -> `add64`/`mul64` promotion, redundant low-bit
     mask elimination, and range-proven dead-branch folding)
  3. Constant-length `sol_memset_` inline expansion (`0x00`, `0xFF`, and arbitrary byte `0xAB`
     with zero `sol_memset_` syscall overhead!)
  4. Interprocedural dead-helper elimination (`removeDeadHelpers`)

  Accounts:
    0. `[writable]` Output buffer account (128 bytes, owned by this program)
       - `[0..8]`   : `(a + b).toUInt64` where `a, b : UInt32` from `ix[0..8]`
       - `[8..16]`  : `(c - d).toUInt64` where `c, d : UInt32` from `ix[8..16]`
       - `[16..24]` : `(e * f).toUInt64` where `e, f : UInt32` from `ix[16..24]`
       - `[24..32]` : range-promoted `((u8_0.toUInt32 + u8_1.toUInt32).toUInt64 &&& 0xFF) + ...`
       - `[32..72]` : 40 bytes filled with `0x00` via inline `memset` (5 x `stdw 0`)
       - `[72..104]`: 32 bytes filled with `0xFF` via inline `memset` (4 x `stdw -1`)
       - `[104..124]`: 20 bytes filled with `0xAB` via inline `memset` (5 x `stw 0xABABABAB`)
       - `[124..128]`: untouched sentinel bytes (must remain `0x55`)
-/
import LeanSVM

open LeanSVM

namespace Examples.CompilerRegression

/-- Custom 1-field wrapper with non-structural `BEq` (compares parity bit only!).
    Used to verify `bne` (`!=`) respects custom `BEq` instances instead of lowering to raw `cmp .ne`. -/
structure ParityId where
  val : UInt64

@[noinline] def parityBeq (a b : ParityId) : Bool :=
  (a.val &&& 1) == (b.val &&& 1)

instance : BEq ParityId where
  beq := parityBeq

@[noinline] def polyBne {α : Type} [BEq α] (a b : α) : Bool :=
  a != b

/-- Custom 3-field struct used to test multi-register struct crossing join points & outlined helpers. -/
structure Triplet where
  x : UInt64
  y : UInt32
  flag : Bool

/-- Pure `Nat` helper marked `@[noinline]` to verify that checked `Nat.add` overflow inside a
    helper STILL traps with `Err.arithmeticOverflow` (never silently outlined as a bare scalar call!). -/
@[noinline] def natAddHelper (x y : Nat) : Nat :=
  x + y

/-- Outlined helper with an unused parameter (LCNF emits `useRedArg._redArg`) verifying
    `._redArg` lowering and `@[noinline]` preservation across arity reduction. -/
@[noinline] def useRedArg (_unused : UInt64) (x : UInt64) : UInt64 :=
  x + 33

/-- Outlined helper taking `Option UInt64` (exact PR #6 regression: must pass tag + payload!). -/
@[noinline] def useOpt (o : Option UInt64) : UInt64 :=
  match o with
  | none => 77
  | some d => d + 100

/-- Outlined helper taking nested `Except UInt64 (UInt64 × UInt64)` (tag + 2 payload regs!). -/
@[noinline] def useExc (e : Except UInt64 (UInt64 × UInt64)) : UInt64 :=
  match e with
  | .error err => err + 1000
  | .ok (x, y) => x * 10 + y

/-- Outlined helper taking 3-field struct `Triplet` (3 flat payload regs!). -/
@[noinline] def useTriplet (t : Triplet) : UInt64 :=
  t.x + t.y.toUInt64 + (if t.flag then 1 else 0)

/-- Tail-recursive loop carrying an `Option UInt64` accumulator across loop iterations and returning `Option UInt64`. -/
def sumOptLoop (n : UInt64) (acc : Option UInt64) : Option UInt64 :=
  if n == 0 then acc
  else
    let nextAcc := match acc with
      | none => some n
      | some s => some (s + n)
    sumOptLoop (n - 1) nextAcc
termination_by n.toNat
decreasing_by
  have hne : n.toNat ≠ 0 := by
    intro h
    have hn : n = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    subst hn
    simp_all
  have hsub : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))
  omega

/-- Ascending counting loop starting at constant `0` (regression test for
    `computeForwardFactCert` `VRange` widening on loop-counter induction variables!). -/
@[noinline] def writeSlotZero (base : Ptr) (idx : UInt64) : SolanaM Unit :=
  storeU64 base (idx * 8) idx

def fillCountingLoop (base : Ptr) (idx : UInt64) : SolanaM Unit := do
  if idx < 8 then
    writeSlotZero base idx
    fillCountingLoop base (idx + 1)
  else
    pure ()
termination_by 8 - idx.toNat
decreasing_by
  have hlt : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp ‹_›
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h1 : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unreachable helper that MUST be stripped by `removeDeadHelpers` after `VRange` folds the
    impossible `u8 > 500` branch! -/
@[noinline] def unreachableHelper (acc : AccountView) (v : UInt64) : SolanaM Unit := do
  AccountView.writeDataU64 acc 0 (v + 1)
  AccountView.writeDataU64 acc 8 (v + 2)
  AccountView.writeDataU64 acc 16 (v + 3)
  AccountView.writeDataU64 acc 24 (v + 4)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable outAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen outAcc
  SolanaM.require (dlen == 256) Err.invalidAccountData
  if ix.len == 17 then
    -- Checked Lean `Nat.add` & `Nat.mul` regression mode (`[tag:u8, x:u64, y:u64]`):
    -- Exact `Nat` results when `< 2^64`; traps with `Err.arithmeticOverflow` on overflow!
    let tag ← loadU8 ix.ptr 0
    let x ← loadU64 ix.ptr 1
    let y ← loadU64 ix.ptr 9
    if tag == 0 then
      AccountView.writeDataU64 outAcc 0 (x.toNat + y.toNat).toUInt64
    else if tag == 1 then
      AccountView.writeDataU64 outAcc 0 (x.toNat * y.toNat).toUInt64
    else if tag == 2 then
      AccountView.writeDataU64 outAcc 0 (natAddHelper x.toNat y.toNat).toUInt64
    else if tag == 3 then
      -- `sub64` with `Int32.minValue` (`-2^31 = 0xFFFFFFFF80000000`): lowered as 2x `add64 +0x40000000` (0 `SUB64_IMM`!)
      AccountView.writeDataU64 outAcc 0 (x - (0xFFFFFFFF80000000 : UInt64))
    else if tag == 4 then
      -- `sub32` with `Int32.minValue` (`0x80000000`): lowered as `add32 -2^31; mov32` (0 `SUB32_IMM`!)
      AccountView.writeDataU64 outAcc 0 (x.toUInt32 - (0x80000000 : UInt32)).toUInt64
    else if tag == 5 then
      -- `sol_get_rent_sysvar`: pre-fill 24-byte stack buffer with `0xAA` and verify `getRent`
      -- writes the full `#[repr(C)]` 24-byte `Rent` struct including all 7 zeroed padding bytes!
      let rentBuf ← stackAlloc 24
      memset rentBuf 0xAA 24
      let rcRent ← getRent rentBuf
      SolanaM.require (rcRent == 0) Err.unsupportedSysvar
      AccountView.writeDataU64 outAcc 0  (← loadU64 rentBuf 0)
      AccountView.writeDataU64 outAcc 8  (← loadU64 rentBuf 8)
      AccountView.writeDataU64 outAcc 16 (← loadU64 rentBuf 16)
    else if tag == 6 then
      -- `sol_set_return_data`: write `x` (8 bytes) into stack buffer and publish `y` bytes of return data.
      let retBuf ← stackAlloc 8
      storeU64 retBuf 0 x
      setReturnData retBuf y
    else if tag == 7 then
      -- `instDecidableEqBool` regression: `decide (b1 = b2)` on all 4 Bool truth-table pairs
      -- (catches the fixed bug where `instDecidableEqBool` previously returned `arg 0`!).
      let b1 : Bool := (x != 0)
      let b2 : Bool := (y != 0)
      let eqRes : UInt64 := if decide (b1 = b2) then 1 else 0
      AccountView.writeDataU64 outAcc 0 eqRes
    else if tag == 8 then
      -- `UInt{8,16,32,64}.ofNatClamp` (alias of `ofNatTruncate`) saturating clamping regression (dynamic + literal!):
      -- Previously miscompiled as modular wraparound (`300 &&& 0xFF = 44` instead of `255`!).
      AccountView.writeDataU64 outAcc 0  (UInt8.ofNatClamp x.toNat).toUInt64
      AccountView.writeDataU64 outAcc 8  (UInt16.ofNatClamp x.toNat).toUInt64
      AccountView.writeDataU64 outAcc 16 (UInt32.ofNatClamp x.toNat).toUInt64
      AccountView.writeDataU64 outAcc 24 (UInt64.ofNatClamp y.toNat)
      AccountView.writeDataU64 outAcc 32 (UInt8.ofNatClamp 300).toUInt64
      AccountView.writeDataU64 outAcc 40 (UInt16.ofNatClamp 70000).toUInt64
      AccountView.writeDataU64 outAcc 48 (UInt32.ofNatClamp 5000000000).toUInt64
      AccountView.writeDataU64 outAcc 56 (UInt64.ofNatClamp 18446744073709551699)
    else if tag == 9 then
      -- Custom `BEq` with `bne` (`!=`) regression: `ParityId` compares only bit 0 (`val &&& 1`).
      -- Raw register `cmp .ne` would wrongly report `ParityId.mk 2 != ParityId.mk 4` as `true`!
      let a : ParityId := ⟨x⟩
      let b : ParityId := ⟨y⟩
      let directRes : UInt64 := if (a != b) then 1 else 0
      let polyRes   : UInt64 := if polyBne a b then 1 else 0
      AccountView.writeDataU64 outAcc 0 directRes
      AccountView.writeDataU64 outAcc 8 polyRes
    else if tag == 10 then
      -- CPI `metasPtr == 0` with `metasLen = 1` regression: real Agave/LiteSVM MUST reject!
      let ixBuf ← stackAlloc 40
      LeanSVM.CPI.writeInstruction ixBuf progId 0 1 0 0
      let rc ← sysInvokeSignedC ixBuf 0 0 0 0
      SolanaM.require (rc == 0) rc
    else if tag == 11 then
      -- CPI callee `SolAccountMeta.isWritable` downgrade test (caller holds `outAcc` writable!):
      -- Self-CPI invoking `tag = 0` (`Nat.add 10 20` -> writes `30` to `outAcc[0..8]`) with
      -- `meta.isWritable = x.toUInt8` (`0` = callee read-only MUST fail; `1` = writable succeeds!).
      let ixBuf ← stackAlloc 40
      let metaBuf ← stackAlloc 16
      let infoBuf ← stackAlloc 56
      let dataBuf ← stackAlloc 17
      storeU8  dataBuf 0 0
      storeU64 dataBuf 1 10
      storeU64 dataBuf 9 20
      LeanSVM.CPI.writeMeta metaBuf outAcc x.toUInt8 0
      LeanSVM.CPI.writeAccountInfo infoBuf outAcc
      LeanSVM.CPI.writeInstruction ixBuf progId metaBuf 1 dataBuf 17
      let rc ← sysInvokeSignedC ixBuf infoBuf 1 0 0
      SolanaM.require (rc == 0) rc
    else if tag == 12 then
      -- Ascending counting-loop regression (`i := 0; while i < 8: writeSlotZero(base, i); i += 1`):
      -- exercises `computeForwardFactCert` Phase 2 `VRange` widening under `lean-svm build --certify`!
      fillCountingLoop (AccountView.dataPtr outAcc) 0
    else
      SolanaM.fail Err.invalidInstructionData
  else
  SolanaM.require (ix.len == 42) Err.invalidInstructionData

  -- 1. Sign-extension edge cases on UInt32 arithmetic (crossing bit 31!)
  let a ← loadU32 ix.ptr 0
  let b ← loadU32 ix.ptr 4
  let c ← loadU32 ix.ptr 8
  let d ← loadU32 ix.ptr 12
  let e ← loadU32 ix.ptr 16
  let f ← loadU32 ix.ptr 20

  let sum32 : UInt32 := a + b
  let dif32 : UInt32 := c - d
  let mul32 : UInt32 := e * f

  AccountView.writeDataU64 outAcc 0 sum32.toUInt64
  AccountView.writeDataU64 outAcc 8 dif32.toUInt64
  AccountView.writeDataU64 outAcc 16 mul32.toUInt64

  -- 2. VRange optimizations:
  --    - `u0, u1 ∈ [0, 255]` so `u0.toUInt32 + u1.toUInt32` promotes `add32 -> add64`
  --    - `u0.toUInt64 &&& 0xFF` eliminates the redundant mask
  --    - `u0.toUInt64 > 500` folds to `false`, making `unreachableHelper` dead!
  let u0 ← loadU8 ix.ptr 24
  let u1 ← loadU8 ix.ptr 25
  if u0.toUInt64 > 500 then
    unreachableHelper outAcc u0.toUInt64
  else
    let prom : UInt32 := u0.toUInt32 + u1.toUInt32
    let masked : UInt64 := u0.toUInt64 &&& 0xFF
    AccountView.writeDataU64 outAcc 24 (prom.toUInt64 + masked)

    -- 3. Constant-length `sol_memset_` inline expansion (0x00, 0xFF, 0xAB)
    let base := AccountView.dataPtr outAcc
    memset (base + 32)  0x00 40
    memset (base + 72)  0xFF 32
    memset (base + 104) 0xAB 20

    -- 4. Total Lean scalar semantics (`Nat.sub` saturation, `UInt64`/`UInt32` div/mod by 0, shift32 >= 32)
    --    Stored into `[32..64]` (overwriting first 32B of the zeroed region for verification)
    let natSeed ← loadU64 ix.ptr 26
    let div64In ← loadU64 ix.ptr 34
    let natSat : UInt64 := (natSeed.toNat - 1).toUInt64
    let q64 := (1000 : UInt64) / div64In
    let r64 := (1000 : UInt64) % div64In
    let div32In : UInt32 := div64In.toUInt32
    let q32 : UInt32 := (1000 : UInt32) / div32In
    let r32 : UInt32 := (1000 : UInt32) % div32In
    let sh32 : UInt32 := (3 : UInt32) <<< (33 : UInt32)  -- masks 33 % 32 = 1 -> 6
    AccountView.writeDataU64 outAcc 32 natSat
    AccountView.writeDataU64 outAcc 40 (q64 ^^^ r64)
    AccountView.writeDataU64 outAcc 48 ((q32 ^^^ r32).toUInt64)
    AccountView.writeDataU64 outAcc 56 sh32.toUInt64

    -- 5. Positive LiteSVM check for `sol_memcmp_` (equal & late-byte signed i32 diff) + full 40B `sol_get_clock_sysvar`!
    let cmpBufA ← stackAlloc 32
    let cmpBufB ← stackAlloc 32
    let cmpRes  ← stackAlloc 8
    memset cmpBufA 0xFF 32
    memset cmpBufB 0xFF 32
    sysMemcmp cmpBufA cmpBufB 32 cmpRes
    let eqRes ← loadU32 cmpRes 0
    storeU8 cmpBufA 31 5
    storeU8 cmpBufB 31 8
    sysMemcmp cmpBufA cmpBufB 32 cmpRes
    let diffRes ← loadU32 cmpRes 0  -- 5 - 8 = -3 = 0xFFFFFFFD (signed i32!)
    AccountView.writeDataU64 outAcc 128 eqRes.toUInt64
    AccountView.writeDataU64 outAcc 136 diffRes.toUInt64
    let clockBuf ← stackAlloc 40
    let rcClk ← getClock clockBuf  -- writes all 40B (5 x u64) to stack buffer (Agave forbids MM_INPUT_START!)
    SolanaM.require (rcClk == 0) Err.unsupportedSysvar
    AccountView.writeDataU64 outAcc 144 (← loadU64 clockBuf 0)
    AccountView.writeDataU64 outAcc 152 (← loadU64 clockBuf 8)
    AccountView.writeDataU64 outAcc 160 (← loadU64 clockBuf 16)
    AccountView.writeDataU64 outAcc 168 (← loadU64 clockBuf 24)
    AccountView.writeDataU64 outAcc 176 (← loadU64 clockBuf 32)
    -- 6. Multi-slice `sol_sha256(["ab", "c"])` differential check against `LeanSVM.Sha256.nist_abc`!
    let shaSlices ← stackAlloc 32
    let shaData   ← stackAlloc 8
    storeU8 shaData 0 0x61 -- 'a'
    storeU8 shaData 1 0x62 -- 'b'
    storeU8 shaData 4 0x63 -- 'c'
    storeU64 shaSlices 0  shaData
    storeU64 shaSlices 8  2
    storeU64 shaSlices 16 (shaData + 4)
    storeU64 shaSlices 24 1
    let rcSha ← sha256 shaSlices 2 (base + 184)
    SolanaM.require (rcSha == 0) Err.invalidArgument

    -- 7. Multi-register non-scalar values crossing join points, outlined `@[noinline]` helpers, and loops!
    let optVal : Option UInt64 := if natSeed != 0 then some div64In else none
    let optRes := useOpt optVal
    let excVal : Except UInt64 (UInt64 × UInt64) :=
      if natSeed != 0 then .ok (natSeed, div64In) else .error 42
    let excRes := useExc excVal
    let tripVal : Triplet :=
      if natSeed != 0 then ⟨natSeed, div64In.toUInt32, true⟩ else ⟨3, 4, false⟩
    let tripRes := useTriplet tripVal
    let loopRes := match sumOptLoop natSeed none with
      | none => 999
      | some s => s
    AccountView.writeDataU64 outAcc 216 optRes
    AccountView.writeDataU64 outAcc 224 excRes
    AccountView.writeDataU64 outAcc 232 tripRes
    AccountView.writeDataU64 outAcc 240 loopRes
    AccountView.writeDataU64 outAcc 248 (useRedArg natSeed div64In)

end Examples.CompilerRegression
