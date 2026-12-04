/-
  LeanCLOB.Proofs
  Pure Lean 4 kernel-checked formal verification theorems for the Micro-CLOB matching engine.
  0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import LeanCLOB.Market

open LeanSVM
open LeanCLOB

namespace LeanCLOB.Proofs

/-! ### 1. Pure Accounting & Settlement Model (Exact Nat Semantics) -/

structure TraderBal where
  baseFree    : Nat
  baseLocked  : Nat
  quoteFree   : Nat
  quoteLocked : Nat

def TraderBal.totalBase (b : TraderBal) : Nat := b.baseFree + b.baseLocked
def TraderBal.totalQuote (b : TraderBal) : Nat := b.quoteFree + b.quoteLocked

/-- Exact bid-taker fill settlement matching `settleOneFill` (`takerSide == SIDE_BID`):
    Taker locked `fillQty * takerPrice` quote, pays `fillQty * makerPrice` to maker,
    and receives `(takerPrice - makerPrice) * fillQty` price-improvement refund. -/
def settleBidFill (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat) :
    TraderBal × TraderBal :=
  let execQuote   := fillQty * makerPrice
  let lockedCost  := fillQty * takerPrice
  let improvement := lockedCost - execQuote
  let taker' : TraderBal := {
    baseFree    := taker.baseFree + fillQty
    baseLocked  := taker.baseLocked
    quoteFree   := taker.quoteFree + improvement
    quoteLocked := taker.quoteLocked - lockedCost
  }
  let maker' : TraderBal := {
    baseFree    := maker.baseFree
    baseLocked  := maker.baseLocked - fillQty
    quoteFree   := maker.quoteFree + execQuote
    quoteLocked := maker.quoteLocked
  }
  (taker', maker')

/-- Exact ask-taker fill settlement matching `settleOneFill` (`takerSide == SIDE_ASK`):
    Taker locked `fillQty` base, Maker locked `fillQty * makerPrice` quote at maker's bid price. -/
def settleAskFill (taker maker : TraderBal) (makerPrice fillQty : Nat) :
    TraderBal × TraderBal :=
  let execQuote := fillQty * makerPrice
  let taker' : TraderBal := {
    baseFree    := taker.baseFree
    baseLocked  := taker.baseLocked - fillQty
    quoteFree   := taker.quoteFree + execQuote
    quoteLocked := taker.quoteLocked
  }
  let maker' : TraderBal := {
    baseFree    := maker.baseFree + fillQty
    baseLocked  := maker.baseLocked
    quoteFree   := maker.quoteFree
    quoteLocked := maker.quoteLocked - execQuote
  }
  (taker', maker')

/-- Lock collateral on order entry (bid locks `qty * price` quote; ask locks `qty` base). -/
def lockCollateral (b : TraderBal) (isBid : Bool) (price qty : Nat) : TraderBal :=
  if isBid then
    { b with quoteFree := b.quoteFree - price * qty, quoteLocked := b.quoteLocked + price * qty }
  else
    { b with baseFree := b.baseFree - qty, baseLocked := b.baseLocked + qty }

/-- Unlock collateral on cancel or IOC remainder refund. -/
def unlockCollateral (b : TraderBal) (isBid : Bool) (price rem : Nat) : TraderBal :=
  if isBid then
    { b with quoteFree := b.quoteFree + rem * price, quoteLocked := b.quoteLocked - rem * price }
  else
    { b with baseFree := b.baseFree + rem, baseLocked := b.baseLocked - rem }

/-! ### 2. Strict Conservation of Funds Theorems -/

/-- **THEOREM 1a (`bid_fill_conserves_base_and_quote`)**:
    For ANY aggressive Bid matching a crossing resting Ask (`makerPrice ≤ takerPrice`) with
    sufficient locked collateral, total Base AND total Quote across `(taker, maker)` are
    strictly conserved — not a single unit is created or destroyed. -/
theorem bid_fill_conserves_base_and_quote
    (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat)
    (hCross : makerPrice ≤ takerPrice)
    (hTakerLock : fillQty * takerPrice ≤ taker.quoteLocked)
    (hMakerLock : fillQty ≤ maker.baseLocked) :
    let (t', m') := settleBidFill taker maker takerPrice makerPrice fillQty
    t'.totalBase + m'.totalBase = taker.totalBase + maker.totalBase ∧
    t'.totalQuote + m'.totalQuote = taker.totalQuote + maker.totalQuote := by
  have hExecLe : fillQty * makerPrice ≤ fillQty * takerPrice :=
    Nat.mul_le_mul_left fillQty hCross
  dsimp only [settleBidFill, TraderBal.totalBase, TraderBal.totalQuote]
  omega

/-- **THEOREM 1b (`ask_fill_conserves_base_and_quote`)**:
    For ANY aggressive Ask matching a resting Bid with sufficient locked collateral,
    total Base AND total Quote across `(taker, maker)` are strictly conserved. -/
theorem ask_fill_conserves_base_and_quote
    (taker maker : TraderBal) (makerPrice fillQty : Nat)
    (hTakerLock : fillQty ≤ taker.baseLocked)
    (hMakerLock : fillQty * makerPrice ≤ maker.quoteLocked) :
    let (t', m') := settleAskFill taker maker makerPrice fillQty
    t'.totalBase + m'.totalBase = taker.totalBase + maker.totalBase ∧
    t'.totalQuote + m'.totalQuote = taker.totalQuote + maker.totalQuote := by
  dsimp only [settleAskFill, TraderBal.totalBase, TraderBal.totalQuote]
  omega

/-- **THEOREM 2 (`lock_and_unlock_conserve_balances`)**:
    Locking collateral when placing an order and unlocking remaining collateral on cancel
    or book-full IOC fallback strictly preserve both `totalBase` and `totalQuote`. -/
theorem lock_conserves_balances (b : TraderBal) (isBid : Bool) (price qty : Nat)
    (hBid : isBid = true → price * qty ≤ b.quoteFree)
    (hAsk : isBid = false → qty ≤ b.baseFree) :
    (lockCollateral b isBid price qty).totalBase = b.totalBase ∧
    (lockCollateral b isBid price qty).totalQuote = b.totalQuote := by
  cases b with
  | mk bf bl qf ql =>
    cases isBid
    · have h : qty ≤ bf := hAsk rfl
      simp [lockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega
    · have h : price * qty ≤ qf := hBid rfl
      simp [lockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega

theorem unlock_conserves_balances (b : TraderBal) (isBid : Bool) (price rem : Nat)
    (hBid : isBid = true → rem * price ≤ b.quoteLocked)
    (hAsk : isBid = false → rem ≤ b.baseLocked) :
    (unlockCollateral b isBid price rem).totalBase = b.totalBase ∧
    (unlockCollateral b isBid price rem).totalQuote = b.totalQuote := by
  cases b with
  | mk bf bl qf ql =>
    cases isBid
    · have h : rem ≤ bl := hAsk rfl
      simp [unlockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega
    · have h : rem * price ≤ ql := hBid rfl
      simp [unlockCollateral, TraderBal.totalBase, TraderBal.totalQuote]
      omega

/-- **THEOREM 3 (`bid_fill_price_improvement_exact`)**:
    When a Bid at `takerPrice ≥ makerPrice` fills against a resting Ask, the fill executes
    strictly at the maker's price and returns exact price improvement `fillQty * (takerPrice - makerPrice)`
    to the taker's free quote balance. -/
theorem bid_fill_price_improvement_exact
    (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat) :
    let (t', m') := settleBidFill taker maker takerPrice makerPrice fillQty
    m'.quoteFree = maker.quoteFree + fillQty * makerPrice ∧
    t'.quoteFree = taker.quoteFree + fillQty * (takerPrice - makerPrice) := by
  dsimp only [settleBidFill]
  rw [Nat.mul_sub_left_distrib]
  exact ⟨rfl, rfl⟩

/-- **THEOREM 4 (`bid_fill_preserves_remaining_collateral_solvency`)**:
    If a taker locked `remQty * takerPrice` and fills `fillQty ≤ remQty`, their remaining
    locked quote is still at least `(remQty - fillQty) * takerPrice` — guarantees partial fills
    can NEVER exhaust collateral needed to rest or settle the remainder. -/
theorem bid_fill_preserves_remaining_collateral_solvency
    (taker maker : TraderBal) (takerPrice makerPrice remQty fillQty : Nat)
    (hLock : remQty * takerPrice ≤ taker.quoteLocked) :
    let (t', _) := settleBidFill taker maker takerPrice makerPrice fillQty
    (remQty - fillQty) * takerPrice ≤ t'.quoteLocked := by
  dsimp only [settleBidFill]
  rw [Nat.sub_mul]
  omega

/-- **THEOREM 5 (`cancel_after_lock_exact_roundtrip`)**:
    Placing an unfilled order and immediately cancelling it restores every single balance field
    to its exact original state (`baseFree, baseLocked, quoteFree, quoteLocked`). -/
theorem cancel_after_lock_exact_roundtrip (b : TraderBal) (isBid : Bool) (price qty : Nat)
    (hBid : isBid = true → price * qty ≤ b.quoteFree)
    (hAsk : isBid = false → qty ≤ b.baseFree) :
    unlockCollateral (lockCollateral b isBid price qty) isBid price qty = b := by
  cases b with
  | mk bf bl qf ql =>
    cases isBid
    · have h : qty ≤ bf := hAsk rfl
      simp only [lockCollateral, unlockCollateral, Bool.false_eq_true, ↓reduceIte]
      congr 1 <;> omega
    · have h : price * qty ≤ qf := hBid rfl
      simp only [lockCollateral, unlockCollateral, ↓reduceIte]
      have hcomm : qty * price = price * qty := Nat.mul_comm qty price
      rw [hcomm]
      congr 1 <;> omega

/-! ### 3. Price-Time Priority & Crossing Soundness (Directly on On-Chain Comparators) -/

/-- **THEOREM 6 (`canMatch_iff_crossing`)**:
    Our on-chain `canMatch` function returns `true` if and only if the orders actually cross:
    `makerPrice ≤ takerPrice` for Bids, `makerPrice ≥ takerPrice` for Asks. -/
theorem canMatch_bid_iff (takerPrice makerPrice : UInt64) :
    canMatch SIDE_BID takerPrice makerPrice = true ↔ makerPrice ≤ takerPrice := by
  unfold canMatch SIDE_BID
  simp

theorem canMatch_ask_iff (takerPrice makerPrice : UInt64) :
    canMatch SIDE_ASK takerPrice makerPrice = true ↔ makerPrice ≥ takerPrice := by
  unfold canMatch SIDE_ASK SIDE_BID
  simp

/-- **THEOREM 7 (`isBetterMatch_strict_order`)**:
    Our on-chain price-time priority comparator `isBetterMatch` is irreflexive and transitive
    for both Bids and Asks — ensuring deterministic FIFO matching with no priority cycles. -/
theorem isBetterMatch_irrefl (side : UInt8) (p id : UInt64) :
    isBetterMatch side p id p id = false := by
  unfold isBetterMatch SIDE_BID
  split <;> simp

theorem isBetterMatch_trans (side : UInt8) (p1 id1 p2 id2 p3 id3 : UInt64)
    (h12 : isBetterMatch side p1 id1 p2 id2 = true)
    (h23 : isBetterMatch side p2 id2 p3 id3 = true) :
    isBetterMatch side p1 id1 p3 id3 = true := by
  unfold isBetterMatch SIDE_BID at h12 h23 ⊢
  by_cases hside : (side == 0) = true
  · simp only [hside, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h12 h23 ⊢
    rcases h12 with h12p | ⟨rfl, h12i⟩
    · rcases h23 with h23p | ⟨rfl, _⟩
      · left; omega
      · left; omega
    · rcases h23 with h23p | ⟨rfl, h23i⟩
      · left; omega
      · right; exact ⟨rfl, by omega⟩
  · have hfalse : (side == 0) = false := Bool.eq_false_iff.mpr hside
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt] at h12 h23 ⊢
    rcases h12 with h12p | ⟨rfl, h12i⟩
    · rcases h23 with h23p | ⟨rfl, _⟩
      · left; omega
      · left; omega
    · rcases h23 with h23p | ⟨rfl, h23i⟩
      · left; omega
      · right; exact ⟨rfl, by omega⟩

/-! ### 4. Direct On-Chain `SolanaM` / `SvmState` Security Proofs (Zero Memory Mutation on Reject) -/

private theorem solanaM_bind_ok {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s s1 : SvmState) (a : α)
    (h : m s = .ok a s1) :
    (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1
  unfold SolanaM.bind
  rw [h]

private theorem solanaM_bind_err {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s s1 : SvmState) (e : UInt64)
    (h : m s = .err e s1) :
    (m >>= f) s = .err e s1 := by
  change SolanaM.bind m f s = .err e s1
  unfold SolanaM.bind
  rw [h]

private theorem require_true_step (c : Bool) (e : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  unfold SolanaM.require; rw [hc]; rfl

private theorem require_false_step (c : Bool) (e : UInt64) (s : SvmState) (hc : c = false) :
    SolanaM.require c e s = .err e s := by
  unfold SolanaM.require; rw [hc]; rfl

private theorem pubkeyEq_ok_false (p1 p2 : Ptr) (s : SvmState)
    (hne : s.readU64 p1 ≠ s.readU64 p2) :
    pubkeyEq p1 p2 s = .ok false s := by
  unfold pubkeyEq rawLoadU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hne, bne_iff_ne, ne_eq,
    not_false_eq_true, ↓reduceIte]

private theorem pubkeyEq_ok_true (p1 p2 : Ptr) (s : SvmState)
    (h0 : s.readU64 p1 = s.readU64 p2)
    (h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8))
    (h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16))
    (h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) :
    pubkeyEq p1 p2 s = .ok true s := by
  unfold pubkeyEq rawLoadU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3,
    beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- **THEOREM 8 (`placeOrder_rejects_non_signer`)**:
    Calling `processPlaceOrder` without `trader`'s signature unconditionally rejects with
    `Err.missingRequiredSignature` and leaves VM memory byte-for-byte unchanged. -/
theorem placeOrder_rejects_non_signer
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 : SolanaM.require (decide (ixLen ≥ 18)) Err.invalidInstructionData s = .ok () s :=
    require_true_step _ _ _ (decide_eq_true hlen)
  have h2 : AccountView.isSigner trader s = .ok false s := by
    unfold AccountView.isSigner rawLoadU8
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hnosig]
  have h3 : SolanaM.require false Err.missingRequiredSignature s = .err Err.missingRequiredSignature s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_err _ _ _ _ _ h3]

/-- **THEOREM 9 (`placeOrder_rejects_wrong_owner`)**:
    Calling `processPlaceOrder` on any account NOT owned by `progId` unconditionally rejects
    with `Err.illegalOwner` and leaves VM memory unchanged. -/
theorem placeOrder_rejects_wrong_owner
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (hne : s.readU64 (market + ABI.accOwnerOffset) ≠ s.readU64 progId) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 : SolanaM.require (decide (ixLen ≥ 18)) Err.invalidInstructionData s = .ok () s :=
    require_true_step _ _ _ (decide_eq_true hlen)
  have h2 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h3 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h4 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h5 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h6 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok false s :=
    pubkeyEq_ok_false _ _ _ hne
  have h7 : SolanaM.require false Err.illegalOwner s = .err Err.illegalOwner s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_err _ _ _ _ _ h7]

/-- **THEOREM 10 (`placeOrder_rejects_invalid_side`)**:
    Calling `processPlaceOrder` with `side > 1` unconditionally rejects with `Err.invalidArgument`
    and leaves VM memory unchanged. -/
theorem placeOrder_rejects_invalid_side
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (market + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (market + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (market + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (market + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hdlen : s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE)
    (hinit : s.readU8 (market + (ABI.accDataOffset + offInit)) = 1)
    (hbadSide : ¬ (s.readU8 (ixPtr + 1) ≤ 1)) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 : SolanaM.require (decide (ixLen ≥ 18)) Err.invalidInstructionData s = .ok () s :=
    require_true_step _ _ _ (decide_eq_true hlen)
  have h2 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h3 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h4 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h5 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h6 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h7 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h8 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h9 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h10 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h11 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h12 : loadU8 ixPtr 1 s = .ok (s.readU8 (ixPtr + 1)) s := rfl
  have h13 : loadU64 ixPtr 2 s = .ok (s.readU64 (ixPtr + 2)) s := rfl
  have h14 : loadU64 ixPtr 10 s = .ok (s.readU64 (ixPtr + 10)) s := rfl
  have h15 : SolanaM.require (decide (s.readU8 (ixPtr + 1) ≤ 1)) Err.invalidArgument s = .err Err.invalidArgument s :=
    require_false_step _ _ _ (decide_eq_false hbadSide)
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_err _ _ _ _ _ h15]

/-- **THEOREM 11 (`placeOrder_rejects_zero_price`)**:
    Calling `processPlaceOrder` with `price = 0` unconditionally rejects with `Err.invalidArgument`
    and leaves VM memory unchanged. -/
theorem placeOrder_rejects_zero_price
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (market + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (market + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (market + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (market + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hdlen : s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE)
    (hinit : s.readU8 (market + (ABI.accDataOffset + offInit)) = 1)
    (hside : s.readU8 (ixPtr + 1) ≤ 1)
    (hprice0 : s.readU64 (ixPtr + 2) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 : SolanaM.require (decide (ixLen ≥ 18)) Err.invalidInstructionData s = .ok () s :=
    require_true_step _ _ _ (decide_eq_true hlen)
  have h2 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h3 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h4 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h5 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h6 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h7 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h8 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h9 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h10 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h11 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h12 : loadU8 ixPtr 1 s = .ok (s.readU8 (ixPtr + 1)) s := rfl
  have h13 : loadU64 ixPtr 2 s = .ok 0 s := by unfold loadU64 rawLoadU64; simp [hprice0]
  have h14 : loadU64 ixPtr 10 s = .ok (s.readU64 (ixPtr + 10)) s := rfl
  have h15 : SolanaM.require (decide (s.readU8 (ixPtr + 1) ≤ 1)) Err.invalidArgument s = .ok () s :=
    require_true_step _ _ _ (decide_eq_true hside)
  have h16 : SolanaM.require (decide ((0 : UInt64) > 0) && decide (s.readU64 (ixPtr + 10) > 0)) Err.invalidArgument s =
      .err Err.invalidArgument s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_ok _ _ _ _ _ h15,
      solanaM_bind_err _ _ _ _ _ h16]

/-- **THEOREM 12 (`cancelOrder_rejects_non_signer`)**:
    Calling `processCancelOrder` without `trader`'s signature unconditionally rejects with
    `Err.missingRequiredSignature` and leaves VM memory unchanged. -/
theorem cancelOrder_rejects_non_signer
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 9)
    (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processCancelOrder trader market progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processCancelOrder
  have h1 : SolanaM.require (decide (ixLen ≥ 9)) Err.invalidInstructionData s = .ok () s :=
    require_true_step _ _ _ (decide_eq_true hlen)
  have h2 : AccountView.isSigner trader s = .ok false s := by
    unfold AccountView.isSigner rawLoadU8
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hnosig]
  have h3 : SolanaM.require false Err.missingRequiredSignature s = .err Err.missingRequiredSignature s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_err _ _ _ _ _ h3]

end LeanCLOB.Proofs
