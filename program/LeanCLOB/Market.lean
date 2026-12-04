/-
  LeanCLOB.Market
  Formally verified, zero-heap Micro-CLOB matching engine for Solana & MagicBlock Ephemeral Rollups.

  Single-PDA self-contained Market account (`["clob", authority]`, 1,280 bytes):
    Header [0..128):
      [0]       initialized    : u8
      [1]       bump           : u8
      [8..40]   authority      : Pubkey (32B)
      [40..48]  next_order_id  : u64
      [48..56]  num_traders    : u64 (0..8)
      [56..64]  total_trades   : u64
      [64..72]  total_base_vol : u64
      [72..80]  total_quote_vol: u64
      [80..88]  last_price     : u64
      [88..96]  last_qty       : u64
      [96]      last_side      : u8
      [104..112] seq           : u64

    Trader Ledger [128..640) — MAX_TRADERS = 8, stride = 64 bytes:
      [+0..+32] owner          : Pubkey
      [+32..+40] base_free     : u64
      [+40..+48] base_locked   : u64
      [+48..+56] quote_free    : u64
      [+56..+64] quote_locked  : u64

    Orderbook [640..1280) — MAX_ORDERS = 16, stride = 40 bytes:
      [+0]      active         : u8 (0 = empty, 1 = resting)
      [+1]      side           : u8 (0 = bid, 1 = ask)
      [+2]      trader_idx     : u8 (0..7)
      [+8..+16] order_id       : u64
      [+16..+24] price         : u64
      [+24..+32] remaining     : u64
      [+32..+40] orig_qty      : u64

  Instructions:
    op 0  InitMarket              [payer(W,S), market(W), sysProg]                    data: [0, bump:u8]
    op 1  RegisterAndDeposit      [authority(S), market(W), traderAcc]                data: [1, base:u64, quote:u64]
    op 2  PlaceOrder              [trader(S), market(W)]                              data: [2, side:u8, price:u64, qty:u64]
    op 3  CancelOrder             [trader(S), market(W)]                              data: [3, order_id:u64]
    op 4  DelegateMarket          [payer(W,S), market(W), ownerProg, buf(W), delRec(W), delMeta(W), sysProg, delProg]
                                                                                      data: [4, hasVal:u8, (val:32B)]
    op 5  CommitMarket            [payer(W,S), market(W), magicProg, magicCtx]        data: [5]
    op 6  CommitAndUndelegate     [payer(W,S), market(W), magicProg, magicCtx]        data: [6]
    disc  ProcessUndelegation     [market(W), buffer(S), payer(W,S), sysProg]         data: [UNDELEGATE_DISC(8B), seeds...]
-/
import LeanSVM
import LeanCLOB.MagicBlock

open LeanSVM
open LeanSVM.CPI
open LeanCLOB.MagicBlock

namespace LeanCLOB

/-! ### Constants & Byte Offsets -/

abbrev TAG_CLOB        : UInt32 := 0x626f6c63 -- "clob" LE
abbrev MARKET_SIZE     : UInt64 := 1280
abbrev MAX_TRADERS     : UInt64 := 8
abbrev TRADER_BASE     : UInt64 := 128
abbrev TRADER_STRIDE   : UInt64 := 64
abbrev MAX_ORDERS            : UInt64 := 16
abbrev MAX_ORDERS_PER_TRADER : UInt64 := 6
abbrev ORDER_BASE            : UInt64 := 640
abbrev ORDER_STRIDE    : UInt64 := 40

abbrev SIDE_BID        : UInt8  := 0
abbrev SIDE_ASK        : UInt8  := 1

abbrev offInit         : UInt64 := 0
abbrev offBump         : UInt64 := 1
abbrev offAuthority    : UInt64 := 8
abbrev offNextOrderId  : UInt64 := 40
abbrev offNumTraders   : UInt64 := 48
abbrev offTotalTrades  : UInt64 := 56
abbrev offTotalBaseVol : UInt64 := 64
abbrev offTotalQuoteVol: UInt64 := 72
abbrev offLastPrice    : UInt64 := 80
abbrev offLastQty      : UInt64 := 88
abbrev offLastSide     : UInt64 := 96
abbrev offSeq          : UInt64 := 104

-- Relative offsets within a 64-byte Trader record
abbrev trOffOwner      : UInt64 := 0
abbrev trOffBaseFree   : UInt64 := 32
abbrev trOffBaseLocked : UInt64 := 40
abbrev trOffQuoteFree  : UInt64 := 48
abbrev trOffQuoteLocked: UInt64 := 56

-- Relative offsets within a 40-byte Order record
abbrev ordOffActive    : UInt64 := 0
abbrev ordOffSide      : UInt64 := 1
abbrev ordOffTraderIdx : UInt64 := 2
abbrev ordOffOrderId   : UInt64 := 8
abbrev ordOffPrice     : UInt64 := 16
abbrev ordOffRemaining : UInt64 := 24
abbrev ordOffOrigQty   : UInt64 := 32

/-! ### Pure Matching & Accounting Model (Shared Between Runtime Logic & Formal Proofs) -/

/-- Exact crossing predicate:
    - Bid (`side = 0`) crosses resting Ask iff `makerPrice ≤ takerPrice`.
    - Ask (`side = 1`) crosses resting Bid iff `makerPrice ≥ takerPrice`. -/
@[inline] def canMatch (takerSide : UInt8) (takerPrice makerPrice : UInt64) : Bool :=
  if takerSide == SIDE_BID then makerPrice <= takerPrice else makerPrice >= takerPrice

/-- Strict price-time priority comparator: returns `true` iff candidate `(candPrice, candId)`
    strictly beats current best `(bestPrice, bestId)` for a taker on `takerSide`.
    - Taker Bid wants LOWEST ask price, tie-broken by LOWEST `orderId` (FIFO).
    - Taker Ask wants HIGHEST bid price, tie-broken by LOWEST `orderId` (FIFO). -/
@[inline] def isBetterMatch (takerSide : UInt8)
    (candPrice candId bestPrice bestId : UInt64) : Bool :=
  if takerSide == SIDE_BID then
    candPrice < bestPrice || (candPrice == bestPrice && candId < bestId)
  else
    candPrice > bestPrice || (candPrice == bestPrice && candId < bestId)

/-! ### Account Pointer Helpers -/

@[inline] def traderPtr (market : AccountView) (idx : UInt64) : Ptr :=
  AccountView.dataPtr market + TRADER_BASE + idx * TRADER_STRIDE

@[inline] def orderPtr (market : AccountView) (idx : UInt64) : Ptr :=
  AccountView.dataPtr market + ORDER_BASE + idx * ORDER_STRIDE

@[noinline] def checkMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market offInit) == 1) Err.uninitializedAccount

/-! ### Tail-Recursive Table Scans (Compile to Zero-Call sBPF Loops) -/

/-- Find trader index `0 .. numTraders-1` matching `keyPtr`, or return `MAX_TRADERS` (8) if not found. -/
def findTraderLoop (market : AccountView) (keyPtr : Ptr) (idx numTraders : UInt64) : SolanaM UInt64 := do
  if h : idx >= numTraders then
    return MAX_TRADERS
  else
    let tp := traderPtr market idx
    if (← pubkeyEq tp keyPtr) then
      return idx
    else
      findTraderLoop market keyPtr (idx + 1) numTraders
termination_by (numTraders - idx).toNat
decreasing_by
  have hlt : idx.toNat < numTraders.toNat := by
    have h1 : ¬ (numTraders ≤ idx) := h
    have h2 : ¬ (numTraders.toNat ≤ idx.toNat) := fun hc => h1 (UInt64.le_iff_toNat_le.mpr hc)
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    have hlt2 : numTraders.toNat < 2 ^ 64 := numTraders.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hle1 : idx ≤ numTraders := UInt64.le_iff_toNat_le.mpr (by omega)
  have hle2 : idx + 1 ≤ numTraders := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hadd]
  omega

/-- Find first empty order slot (`active == 0`) in `0..15`, or return `MAX_ORDERS` (16) if full. -/
def findFreeOrderSlot (market : AccountView) (idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return MAX_ORDERS
  else
    let op := orderPtr market idx
    let act ← loadU8 op ordOffActive
    if act == 0 then
      return idx
    else
      findFreeOrderSlot market (idx + 1)
termination_by (MAX_ORDERS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_ORDERS.toNat := by
    have h1 : ¬ (MAX_ORDERS ≤ idx) := h
    have h2 : ¬ (MAX_ORDERS.toNat ≤ idx.toNat) := fun hc => h1 (UInt64.le_iff_toNat_le.mpr hc)
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_ORDERS.toNat = 16 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hle1 : idx ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
  have hle2 : idx + 1 ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hadd]
  omega

/-- Find active order slot with `order_id == targetId` in `0..15`, or return `MAX_ORDERS` (16). -/
def findOrderById (market : AccountView) (targetId idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return MAX_ORDERS
  else
    let op := orderPtr market idx
    let act ← loadU8 op ordOffActive
    if act == 1 then
      let oid ← loadU64 op ordOffOrderId
      if oid == targetId then
        return idx
      else
        findOrderById market targetId (idx + 1)
    else
      findOrderById market targetId (idx + 1)
termination_by (MAX_ORDERS - idx).toNat
decreasing_by
  all_goals
    have hlt : idx.toNat < MAX_ORDERS.toNat := by
      have h1 : ¬ (MAX_ORDERS ≤ idx) := h
      have h2 : ¬ (MAX_ORDERS.toNat ≤ idx.toNat) := fun hc => h1 (UInt64.le_iff_toNat_le.mpr hc)
      omega
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hmax : MAX_ORDERS.toNat = 16 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hle1 : idx ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
    have hle2 : idx + 1 ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hadd]
    omega

/-- Count active resting orders owned by `traderIdx` across slots `idx..15`. -/
def countTraderOrders (market : AccountView) (traderIdx idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return acc
  else
    let op := orderPtr market idx
    let act ← loadU8 op ordOffActive
    if act == 1 then
      let oTrader := (← loadU8 op ordOffTraderIdx).toUInt64
      if oTrader == traderIdx then
        countTraderOrders market traderIdx (idx + 1) (acc + 1)
      else
        countTraderOrders market traderIdx (idx + 1) acc
    else
      countTraderOrders market traderIdx (idx + 1) acc
termination_by (MAX_ORDERS - idx).toNat
decreasing_by
  all_goals
    have hlt : idx.toNat < MAX_ORDERS.toNat := by
      have h1 : ¬ (MAX_ORDERS ≤ idx) := h
      have h2 : ¬ (MAX_ORDERS.toNat ≤ idx.toNat) := fun hc => h1 (UInt64.le_iff_toNat_le.mpr hc)
      omega
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hmax : MAX_ORDERS.toNat = 16 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hle1 : idx ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
    have hle2 : idx + 1 ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hadd]
    omega

/-- Scan order slots `idx..15` for the highest-priority crossing resting order against
    `(takerSide, takerPrice)` across ALL traders (including self-orders so Cancel-Maker STP
    in `matchLoop` prevents crossed books!). Returns best slot `0..15`, or `MAX_ORDERS` (16). -/
def findBestMatchLoop (market : AccountView) (takerSide : UInt8) (takerPrice : UInt64)
    (idx bestSlot bestPrice bestId : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_ORDERS then
    return bestSlot
  else
    let op := orderPtr market idx
    let act ← loadU8 op ordOffActive
    if act == 1 then
      let oSide ← loadU8 op ordOffSide
      if oSide != takerSide then
        let oPrice ← loadU64 op ordOffPrice
        if canMatch takerSide takerPrice oPrice then
          let oId ← loadU64 op ordOffOrderId
          if bestSlot == MAX_ORDERS || isBetterMatch takerSide oPrice oId bestPrice bestId then
            findBestMatchLoop market takerSide takerPrice (idx + 1) idx oPrice oId
          else
            findBestMatchLoop market takerSide takerPrice (idx + 1) bestSlot bestPrice bestId
        else
          findBestMatchLoop market takerSide takerPrice (idx + 1) bestSlot bestPrice bestId
      else
        findBestMatchLoop market takerSide takerPrice (idx + 1) bestSlot bestPrice bestId
    else
      findBestMatchLoop market takerSide takerPrice (idx + 1) bestSlot bestPrice bestId
termination_by (MAX_ORDERS - idx).toNat
decreasing_by
  all_goals
    have hlt : idx.toNat < MAX_ORDERS.toNat := by
      have h1 : ¬ (MAX_ORDERS ≤ idx) := h
      have h2 : ¬ (MAX_ORDERS.toNat ≤ idx.toNat) := fun hc => h1 (UInt64.le_iff_toNat_le.mpr hc)
      omega
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hmax : MAX_ORDERS.toNat = 16 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hle1 : idx ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
    have hle2 : idx + 1 ≤ MAX_ORDERS := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ hle2, UInt64.toNat_sub_of_le _ _ hle1, hadd]
    omega

/-! ### Atomic Fill Settlement (Strictly Conserving Base & Quote) -/

/-- Settle a single fill between `takerIdx` and `makerIdx` (guaranteed `makerIdx != takerIdx`).
    Executes at resting `makerPrice`, transferring exact `fillQty` base and `fillQty * makerPrice`
    quote, and refunding exact price improvement `(takerPrice - makerPrice) * fillQty` on Bids. -/
@[noinline] def settleOneFill (market : AccountView) (takerSide : UInt8)
    (takerIdx makerIdx takerPrice makerPrice fillQty : UInt64) : SolanaM Unit := do
  let takerP := traderPtr market takerIdx
  let makerP := traderPtr market makerIdx
  let execQuote ← checkedMul64 fillQty makerPrice
  if takerSide == SIDE_BID then
    -- Taker locked `fillQty * takerPrice` quote; pays `execQuote` to maker, gets improvement back.
    let takerLockedCost ← checkedMul64 fillQty takerPrice
    let improvement ← checkedSub64 takerLockedCost execQuote
    let tQLock ← loadU64 takerP trOffQuoteLocked
    let tQFree ← loadU64 takerP trOffQuoteFree
    let tBFree ← loadU64 takerP trOffBaseFree
    let mBLock ← loadU64 makerP trOffBaseLocked
    let mQFree ← loadU64 makerP trOffQuoteFree
    let tQLock' ← checkedSub64 tQLock takerLockedCost Err.insufficientFunds
    let tQFree' ← checkedAdd64 tQFree improvement
    let tBFree' ← checkedAdd64 tBFree fillQty
    let mBLock' ← checkedSub64 mBLock fillQty Err.insufficientFunds
    let mQFree' ← checkedAdd64 mQFree execQuote
    storeU64 takerP trOffQuoteLocked tQLock'
    storeU64 takerP trOffQuoteFree   tQFree'
    storeU64 takerP trOffBaseFree    tBFree'
    storeU64 makerP trOffBaseLocked  mBLock'
    storeU64 makerP trOffQuoteFree   mQFree'
  else
    -- Taker Ask locked `fillQty` base; Maker Bid locked `execQuote` quote at `makerPrice`.
    let tBLock ← loadU64 takerP trOffBaseLocked
    let tQFree ← loadU64 takerP trOffQuoteFree
    let mQLock ← loadU64 makerP trOffQuoteLocked
    let mBFree ← loadU64 makerP trOffBaseFree
    let tBLock' ← checkedSub64 tBLock fillQty Err.insufficientFunds
    let tQFree' ← checkedAdd64 tQFree execQuote
    let mQLock' ← checkedSub64 mQLock execQuote Err.insufficientFunds
    let mBFree' ← checkedAdd64 mBFree fillQty
    storeU64 takerP trOffBaseLocked  tBLock'
    storeU64 takerP trOffQuoteFree   tQFree'
    storeU64 makerP trOffQuoteLocked mQLock'
    storeU64 makerP trOffBaseFree    mBFree'

  -- Record trade stats on header
  let trades ← AccountView.readDataU64 market offTotalTrades
  let bVol   ← AccountView.readDataU64 market offTotalBaseVol
  let qVol   ← AccountView.readDataU64 market offTotalQuoteVol
  let trades' ← checkedAdd64 trades 1
  let bVol'   ← checkedAdd64 bVol fillQty
  let qVol'   ← checkedAdd64 qVol execQuote
  AccountView.writeDataU64 market offTotalTrades   trades'
  AccountView.writeDataU64 market offTotalBaseVol  bVol'
  AccountView.writeDataU64 market offTotalQuoteVol qVol'
  AccountView.writeDataU64 market offLastPrice     makerPrice
  AccountView.writeDataU64 market offLastQty       fillQty
  AccountView.writeDataU8  market offLastSide      takerSide

/-- Unlock a resting order's remaining collateral back to its owner and deactivate the slot. -/
@[noinline] def cancelMakerSlot (market : AccountView) (slot : UInt64) : SolanaM Unit := do
  let mp := orderPtr market slot
  let mSide  ← loadU8  mp ordOffSide
  let mIdx   := (← loadU8 mp ordOffTraderIdx).toUInt64
  let mPrice ← loadU64 mp ordOffPrice
  let mRem   ← loadU64 mp ordOffRemaining
  let mpTrader := traderPtr market mIdx
  if mSide == SIDE_BID then
    let refund ← checkedMul64 mRem mPrice
    let qLock ← loadU64 mpTrader trOffQuoteLocked
    let qFree ← loadU64 mpTrader trOffQuoteFree
    let qLock' ← checkedSub64 qLock refund
    let qFree' ← checkedAdd64 qFree refund
    storeU64 mpTrader trOffQuoteLocked qLock'
    storeU64 mpTrader trOffQuoteFree   qFree'
  else
    let bLock ← loadU64 mpTrader trOffBaseLocked
    let bFree ← loadU64 mpTrader trOffBaseFree
    let bLock' ← checkedSub64 bLock mRem
    let bFree' ← checkedAdd64 bFree mRem
    storeU64 mpTrader trOffBaseLocked bLock'
    storeU64 mpTrader trOffBaseFree   bFree'
  storeU8 mp ordOffActive 0

/-- Price-time priority matching loop with Cancel-Maker self-trade prevention:
    repeatedly matches against the best crossing resting order (or cancels a crossing self-order)
    until `remQty == 0`, no resting order crosses, or `fuel == 0`. Returns unfilled `remQty`. -/
def matchLoop (market : AccountView) (takerSide : UInt8)
    (takerIdx takerPrice remQty fuel : UInt64) : SolanaM UInt64 := do
  if h : remQty == 0 || fuel == 0 then
    return remQty
  else
    let bestSlot ← findBestMatchLoop market takerSide takerPrice 0 MAX_ORDERS 0 0
    if bestSlot >= MAX_ORDERS then
      return remQty
    else
      let mp := orderPtr market bestSlot
      let makerIdx := (← loadU8 mp ordOffTraderIdx).toUInt64
      if makerIdx == takerIdx then
        -- Cancel-Maker STP: cancel resting self-order so the book can never cross!
        cancelMakerSlot market bestSlot
        matchLoop market takerSide takerIdx takerPrice remQty (fuel - 1)
      else
        let makerPrice ← loadU64 mp ordOffPrice
        let makerRem   ← loadU64 mp ordOffRemaining
        let fillQty    := if remQty <= makerRem then remQty else makerRem
        settleOneFill market takerSide takerIdx makerIdx takerPrice makerPrice fillQty
        let makerRem'  := makerRem - fillQty
        storeU64 mp ordOffRemaining makerRem'
        if makerRem' == 0 then
          storeU8 mp ordOffActive 0
        matchLoop market takerSide takerIdx takerPrice (remQty - fillQty) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hfuel : fuel.toNat ≠ 0 := by
      intro hz
      have h0 : fuel = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
      apply h
      simp [h0]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    omega

/-! ### Instruction Handlers -/

/-- `op = 0`: Initialize canonical `Market` PDA (`["clob", payer, canonBump]`, 1,280 bytes).
    Accounts (3): `[payer(W,S), market(W), system_program]`
    Data: `[0, bump:u8]` (verified strictly against `sol_try_find_program_address`). -/
@[noinline] def handleInitMarket (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let payer   := a0
  let market  ← AccountView.nextCursor payer
  let sysProg ← AccountView.nextCursor market
  AccountView.requireNonDup payer
  AccountView.requireNonDup market
  AccountView.requireNonDup sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  checkSystemProg sysProg

  let curLen ← AccountView.dataLen market
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized

  -- Verify `(market.key, bump)` strictly matches the canonical PDA for `["clob", payer]`
  let bump ← loadU8 ixPtr 1
  let sbuf ← stackAlloc 72 -- 8B tag+canonBump + 32B outPda + 32B seedsArr(2x16)
  let outPda   := sbuf + 8
  let seedsArr := sbuf + 40
  storeU32 sbuf 0 TAG_CLOB
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 (AccountView.keyPtr payer)
  storeU64 seedsArr 24 32
  let rcPda ← tryFindProgramAddress seedsArr 2 progId outPda (sbuf + 4)
  SolanaM.require (rcPda == 0) Err.invalidSeeds
  let canonBump ← loadU8 sbuf 4
  SolanaM.require (bump == canonBump) Err.invalidSeeds
  SolanaM.require (← pubkeyEq outPda (AccountView.keyPtr market)) Err.invalidSeeds

  -- Compute exact rent-exempt minimum for 1,280 bytes and create PDA via Transfer + Allocate + Assign
  -- (immune to pre-funding lamport griefing).
  let needed ← rentMinimumBalance MARKET_SIZE
  let curLamp ← AccountView.lamports market
  if curLamp < needed then
    systemTransfer sysProg payer market (needed - curLamp)
  systemAllocateSigned sysProg market MARKET_SIZE TAG_CLOB (AccountView.keyPtr payer) canonBump
  systemAssignSigned sysProg market progId TAG_CLOB (AccountView.keyPtr payer) canonBump

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market offInit) == 0) Err.accountAlreadyInitialized

  zeroWords (AccountView.dataPtr market) 0 (MARKET_SIZE >>> 3)
  AccountView.writeDataU8  market offInit 1
  AccountView.writeDataU8  market offBump canonBump
  pubkeyCopy (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr payer)
  AccountView.writeDataU64 market offNextOrderId 1
  AccountView.writeDataU64 market offSeq 1

/-- `op = 1`: Register a trader (if new) and credit base + quote balances.
    Gated by `market.authority`. Supports `trader_acc == authority` via `resolveDup`.
    Accounts (3): `[authority(S), market(W), trader_acc]`
    Data: `[1, base_amount:u64, quote_amount:u64]` -/
@[noinline] def handleRegisterDeposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let auth         := a0
  let market       ← AccountView.nextCursor auth
  let rawTraderAcc ← AccountView.nextCursor market
  AccountView.requireNonDup auth
  AccountView.requireNonDup market
  let traderAcc    ← AccountView.resolveDup rawTraderAcc 0 auth
  SolanaM.require (← AccountView.isSigner auth) Err.missingRequiredSignature
  checkMarket market progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr auth))
    Err.missingRequiredSignature

  let baseAmt  ← loadU64 ixPtr 1
  let quoteAmt ← loadU64 ixPtr 9
  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData

  let existing ← findTraderLoop market (AccountView.keyPtr traderAcc) 0 numTraders
  let slot ←
    if existing < MAX_TRADERS then
      pure existing
    else
      SolanaM.require (numTraders < MAX_TRADERS) Err.accountDataTooSmall
      let tp := traderPtr market numTraders
      pubkeyCopy tp (AccountView.keyPtr traderAcc)
      AccountView.writeDataU64 market offNumTraders (numTraders + 1)
      pure numTraders

  let tp := traderPtr market slot
  let curBase  ← loadU64 tp trOffBaseFree
  let curQuote ← loadU64 tp trOffQuoteFree
  let newBase  ← checkedAdd64 curBase baseAmt
  let newQuote ← checkedAdd64 curQuote quoteAmt
  storeU64 tp trOffBaseFree  newBase
  storeU64 tp trOffQuoteFree newQuote
  let seq ← AccountView.readDataU64 market offSeq
  let seq' ← checkedAdd64 seq 1
  AccountView.writeDataU64 market offSeq seq'

/-- `op = 2`: Place a limit order, auto-matching crossing resting orders in price-time priority
    (with Cancel-Maker STP) and resting any remaining quantity up to per-trader and book caps.
    Accounts (2): `[trader(S), market(W)]`
    Data: `[2, side:u8 (0=bid, 1=ask), price:u64, qty:u64]` -/
@[noinline] def processPlaceOrder (trader market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 18) Err.invalidInstructionData
  AccountView.requireNonDup trader
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market offInit) == 1) Err.uninitializedAccount

  let side  ← loadU8  ixPtr 1
  let price ← loadU64 ixPtr 2
  let qty   ← loadU64 ixPtr 10
  SolanaM.require (side <= 1) Err.invalidArgument
  SolanaM.require (price > 0 && qty > 0) Err.invalidArgument
  let notional ← checkedMul64 price qty

  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData
  let takerIdx ← findTraderLoop market (AccountView.keyPtr trader) 0 numTraders
  SolanaM.require (takerIdx < MAX_TRADERS) Err.uninitializedAccount

  -- Lock worst-case collateral up front
  let tp := traderPtr market takerIdx
  if side == SIDE_BID then
    let qFree ← loadU64 tp trOffQuoteFree
    let qLock ← loadU64 tp trOffQuoteLocked
    let qFree' ← checkedSub64 qFree notional Err.insufficientFunds
    let qLock' ← checkedAdd64 qLock notional
    storeU64 tp trOffQuoteFree   qFree'
    storeU64 tp trOffQuoteLocked qLock'
  else
    let bFree ← loadU64 tp trOffBaseFree
    let bLock ← loadU64 tp trOffBaseLocked
    let bFree' ← checkedSub64 bFree qty Err.insufficientFunds
    let bLock' ← checkedAdd64 bLock qty
    storeU64 tp trOffBaseFree   bFree'
    storeU64 tp trOffBaseLocked bLock'

  -- Execute crossing matches in strict price-time priority (with Cancel-Maker STP)
  let remQty ← matchLoop market side takerIdx price qty MAX_ORDERS

  -- Rest remaining quantity (subject to book capacity and per-trader active cap);
  -- reject non-crossing orders if unable to rest, or refund remainder after partial fill.
  if remQty > 0 then
    let freeSlot ← findFreeOrderSlot market 0
    let traderOrders ← countTraderOrders market takerIdx 0 0
    if freeSlot < MAX_ORDERS && traderOrders < MAX_ORDERS_PER_TRADER then
      let oid ← AccountView.readDataU64 market offNextOrderId
      let oid' ← checkedAdd64 oid 1
      let op := orderPtr market freeSlot
      storeU8  op ordOffActive    1
      storeU8  op ordOffSide      side
      storeU8  op ordOffTraderIdx takerIdx.toUInt8
      storeU64 op ordOffOrderId   oid
      storeU64 op ordOffPrice     price
      storeU64 op ordOffRemaining remQty
      storeU64 op ordOffOrigQty   qty
      AccountView.writeDataU64 market offNextOrderId oid'
    else
      -- Reject completely unfilled orders instead of silently dropping them
      SolanaM.require (remQty < qty) Err.accountDataTooSmall
      -- Partial fill succeeded; unlock remaining collateral back to taker's free balance
      if side == SIDE_BID then
        let refund ← checkedMul64 remQty price
        let qLock ← loadU64 tp trOffQuoteLocked
        let qFree ← loadU64 tp trOffQuoteFree
        let qLock' ← checkedSub64 qLock refund
        let qFree' ← checkedAdd64 qFree refund
        storeU64 tp trOffQuoteLocked qLock'
        storeU64 tp trOffQuoteFree   qFree'
      else
        let bLock ← loadU64 tp trOffBaseLocked
        let bFree ← loadU64 tp trOffBaseFree
        let bLock' ← checkedSub64 bLock remQty
        let bFree' ← checkedAdd64 bFree remQty
        storeU64 tp trOffBaseLocked bLock'
        storeU64 tp trOffBaseFree   bFree'

  let seq ← AccountView.readDataU64 market offSeq
  let seq' ← checkedAdd64 seq 1
  AccountView.writeDataU64 market offSeq seq'

/-- `op = 3`: Cancel a resting order owned by `trader` and unlock exact remaining collateral.
    Accounts (2): `[trader(S), market(W)]`
    Data: `[3, order_id:u64]` -/
@[noinline] def processCancelOrder (trader market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  AccountView.requireNonDup trader
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market offInit) == 1) Err.uninitializedAccount

  let orderId ← loadU64 ixPtr 1
  let numTraders ← AccountView.readDataU64 market offNumTraders
  SolanaM.require (numTraders <= MAX_TRADERS) Err.invalidAccountData
  let traderIdx ← findTraderLoop market (AccountView.keyPtr trader) 0 numTraders
  SolanaM.require (traderIdx < MAX_TRADERS) Err.uninitializedAccount

  let slot ← findOrderById market orderId 0
  SolanaM.require (slot < MAX_ORDERS) Err.invalidArgument
  let op := orderPtr market slot
  let ownerIdx := (← loadU8 op ordOffTraderIdx).toUInt64
  SolanaM.require (ownerIdx == traderIdx) Err.missingRequiredSignature

  cancelMakerSlot market slot
  let seq ← AccountView.readDataU64 market offSeq
  let seq' ← checkedAdd64 seq 1
  AccountView.writeDataU64 market offSeq seq'

/-- `op = 4`: Delegate `Market` PDA to MagicBlock Ephemeral Rollup (runs on Base Layer).
    Accounts (8): `[payer(W,S), market(W), ownerProg, buffer(W), delRec(W), delMeta(W), sysProg, delProg]`
    Data: `[4, has_validator:u8, (optional validator_pubkey:32B)]` -/
@[noinline] def handleDelegateMarket (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let payer     := a0
  let market    ← AccountView.nextCursor payer
  let ownerProg ← AccountView.nextCursor market
  let bufferAcc ← AccountView.nextCursor ownerProg
  let delRec    ← AccountView.nextCursor bufferAcc
  let delMeta   ← AccountView.nextCursor delRec
  let sysProg   ← AccountView.nextCursor delMeta
  let delProg   ← AccountView.nextCursor sysProg
  AccountView.requireNonDup payer
  AccountView.requireNonDup market
  AccountView.requireNonDup ownerProg
  AccountView.requireNonDup bufferAcc
  AccountView.requireNonDup delRec
  AccountView.requireNonDup delMeta
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup delProg

  checkMarket market progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr payer))
    Err.missingRequiredSignature

  let bump ← AccountView.readDataU8 market offBump
  -- Save `authority` seed on stack BEFORE `delegateAccount2Seed` zeroes `market` data!
  let authCopy ← stackAlloc 32
  pubkeyCopy authCopy (AccountView.dataPtr market + offAuthority)

  let hasVal ← loadU8 ixPtr 1
  let valPtr : Ptr ←
    if hasVal == 0 then
      pure 0
    else
      SolanaM.require (ixLen >= 34) Err.invalidInstructionData
      pure (ixPtr + 2)

  delegateAccount2Seed payer market ownerProg bufferAcc delRec delMeta sysProg delProg
    progId TAG_CLOB authCopy bump valPtr

/-- `op = 5`: Commit delegated `Market` state to Solana Base Layer (runs on ER).
    Gated by `market.authority` to protect the 10-commit session quota and delegation deposit.
    Accounts (4): `[payer(W,S), market(W), magicProg, magicCtx]` -/
@[noinline] def processCommitMarket (payer market magicProg magicCtx : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  AccountView.requireNonDup payer
  AccountView.requireNonDup market
  AccountView.requireNonDup magicProg
  AccountView.requireNonDup magicCtx
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == MARKET_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market offInit) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr payer))
    Err.missingRequiredSignature
  scheduleIntentSingle payer market magicProg magicCtx false

@[noinline] def handleCommitMarket (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let payer     := a0
  let market    ← AccountView.nextCursor payer
  let magicProg ← AccountView.nextCursor market
  let magicCtx  ← AccountView.nextCursor magicProg
  processCommitMarket payer market magicProg magicCtx progId

/-- `op = 6`: Commit and undelegate `Market` back to Solana Base Layer (runs on ER).
    Gated by `market.authority`.
    Accounts (4): `[payer(W,S), market(W), magicProg, magicCtx]` -/
@[noinline] def handleCommitAndUndelegate (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let payer     := a0
  let market    ← AccountView.nextCursor payer
  let magicProg ← AccountView.nextCursor market
  let magicCtx  ← AccountView.nextCursor magicProg
  AccountView.requireNonDup payer
  AccountView.requireNonDup market
  AccountView.requireNonDup magicProg
  AccountView.requireNonDup magicCtx
  checkMarket market progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr payer))
    Err.missingRequiredSignature
  scheduleIntentSingle payer market magicProg magicCtx true

/-- Delegation Program callback (`EXTERNAL_UNDELEGATE_DISCRIMINATOR`) on Base Layer.
    Accounts (4+): `[delegated_market(W), buffer(S), payer(W,S), sysProg]` -/
@[noinline] def handleUndelegateCallback (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  let delegatedAcc := a0
  let bufferAcc    ← AccountView.nextCursor delegatedAcc
  let payer        ← AccountView.nextCursor bufferAcc
  let sysProg      ← AccountView.nextCursor payer
  processUndelegation delegatedAcc bufferAcc payer sysProg progId (ixPtr + 8) (ixLen - 8)

/-! ### Solana Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData

  -- Check 8-byte MagicBlock undelegation callback discriminator first
  if ix.len >= 8 then
    let disc ← loadU64 ix.ptr 0
    if disc == UNDELEGATE_DISC then
      SolanaM.require (n >= 4) Err.notEnoughAccountKeys
      handleUndelegateCallback a0 progId ix.ptr ix.len
      return ()

  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleInitMarket a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleRegisterDeposit a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    let market ← AccountView.nextCursor a0
    processPlaceOrder a0 market progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    let market ← AccountView.nextCursor a0
    processCancelOrder a0 market progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleDelegateMarket a0 progId ix.ptr ix.len
  else if op == 5 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleCommitMarket a0 progId
  else if op == 6 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleCommitAndUndelegate a0 progId
  else
    SolanaM.fail Err.invalidInstructionData

end LeanCLOB
