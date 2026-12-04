/-
  LeanCLOB.Proofs
  Pure Lean 4 kernel-checked formal verification theorems for the Micro-CLOB matching engine.
  20 theorems, 0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

  Scope of proofs (explicit boundaries):
    - Section 1–2 (7 theorems): exact `Nat` accounting-model invariants (`TraderBal` lock/unlock/fill).
    - Section 3 (4 theorems): exact properties of the on-chain `canMatch` and `isBetterMatch` comparators.
    - Section 4 (9 theorems): direct `SolanaM` / `SvmState` pre-write guard & rejection proofs on
      `processPlaceOrder`, `processCancelOrder`, and `processCommitMarket` (exact error code and
      unchanged VM memory on every covered guard). Post-lock failures inside `matchLoop` rely on
      Solana runtime atomic transaction rollback.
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

/-- Unlock collateral on cancel or partial-fill IOC remainder refund. -/
def unlockCollateral (b : TraderBal) (isBid : Bool) (price rem : Nat) : TraderBal :=
  if isBid then
    { b with quoteFree := b.quoteFree + rem * price, quoteLocked := b.quoteLocked - rem * price }
  else
    { b with baseFree := b.baseFree + rem, baseLocked := b.baseLocked - rem }

/-! ### 2. Pure Accounting-Model Conservation & Solvency Theorems -/

/-- **THEOREM 1 (`bid_fill_conserves_base_and_quote`)** -/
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

/-- **THEOREM 2 (`ask_fill_conserves_base_and_quote`)** -/
theorem ask_fill_conserves_base_and_quote
    (taker maker : TraderBal) (makerPrice fillQty : Nat)
    (hTakerLock : fillQty ≤ taker.baseLocked)
    (hMakerLock : fillQty * makerPrice ≤ maker.quoteLocked) :
    let (t', m') := settleAskFill taker maker makerPrice fillQty
    t'.totalBase + m'.totalBase = taker.totalBase + maker.totalBase ∧
    t'.totalQuote + m'.totalQuote = taker.totalQuote + maker.totalQuote := by
  dsimp only [settleAskFill, TraderBal.totalBase, TraderBal.totalQuote]
  omega

/-- **THEOREM 3 (`lock_conserves_balances`)** -/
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

/-- **THEOREM 4 (`unlock_conserves_balances`)** -/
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

/-- **THEOREM 5 (`bid_fill_price_improvement_exact`)**:
    For crossing `makerPrice ≤ takerPrice` and valid locked quote, execution at `makerPrice`
    credits `fillQty * makerPrice` to maker, refunds exact `fillQty * (takerPrice - makerPrice)`
    to taker's free quote, and decrements taker's locked quote by `fillQty * takerPrice`. -/
theorem bid_fill_price_improvement_exact
    (taker maker : TraderBal) (takerPrice makerPrice fillQty : Nat)
    (hCross : makerPrice ≤ takerPrice)
    (hTakerLock : fillQty * takerPrice ≤ taker.quoteLocked) :
    let (t', m') := settleBidFill taker maker takerPrice makerPrice fillQty
    m'.quoteFree = maker.quoteFree + fillQty * makerPrice ∧
    t'.quoteFree = taker.quoteFree + fillQty * (takerPrice - makerPrice) ∧
    t'.quoteLocked + fillQty * takerPrice = taker.quoteLocked ∧
    fillQty * makerPrice + fillQty * (takerPrice - makerPrice) = fillQty * takerPrice := by
  have hExecLe : fillQty * makerPrice ≤ fillQty * takerPrice :=
    Nat.mul_le_mul_left fillQty hCross
  dsimp only [settleBidFill]
  rw [Nat.mul_sub_left_distrib]
  refine ⟨rfl, rfl, by omega, by omega⟩

/-- **THEOREM 6 (`bid_fill_preserves_remaining_collateral_solvency`)** -/
theorem bid_fill_preserves_remaining_collateral_solvency
    (taker maker : TraderBal) (takerPrice makerPrice remQty fillQty : Nat)
    (hLock : remQty * takerPrice ≤ taker.quoteLocked) :
    let (t', _) := settleBidFill taker maker takerPrice makerPrice fillQty
    (remQty - fillQty) * takerPrice ≤ t'.quoteLocked := by
  dsimp only [settleBidFill]
  rw [Nat.sub_mul]
  omega

/-- **THEOREM 7 (`cancel_after_lock_exact_roundtrip`)** -/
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

/-- **THEOREM 8 (`canMatch_bid_iff`)** -/
theorem canMatch_bid_iff (takerPrice makerPrice : UInt64) :
    canMatch SIDE_BID takerPrice makerPrice = true ↔ makerPrice ≤ takerPrice := by
  unfold canMatch SIDE_BID
  simp

/-- **THEOREM 9 (`canMatch_ask_iff`)** -/
theorem canMatch_ask_iff (takerPrice makerPrice : UInt64) :
    canMatch SIDE_ASK takerPrice makerPrice = true ↔ makerPrice ≥ takerPrice := by
  unfold canMatch SIDE_ASK SIDE_BID
  simp

/-- **THEOREM 10 (`isBetterMatch_irrefl`)** -/
theorem isBetterMatch_irrefl (side : UInt8) (p id : UInt64) :
    isBetterMatch side p id p id = false := by
  unfold isBetterMatch SIDE_BID
  split <;> simp

/-- **THEOREM 11 (`isBetterMatch_trans`)** -/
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

/-! ### 4. Direct On-Chain `SolanaM` / `SvmState` Pre-Write Guard Proofs -/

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

private theorem requireNonDup_ok (acc : AccountView) (err : UInt64) (s : SvmState)
    (hnd : s.readU8 acc = ABI.nonDupMarker) :
    AccountView.requireNonDup acc err s = .ok () s := by
  unfold AccountView.requireNonDup rawLoadU8
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require, hnd]

private theorem requireNonDup_err (acc : AccountView) (err : UInt64) (s : SvmState)
    (hdup : s.readU8 acc ≠ ABI.nonDupMarker) :
    AccountView.requireNonDup acc err s = .err err s := by
  unfold AccountView.requireNonDup rawLoadU8
  simp [Bind.bind, SolanaM.bind, SolanaM.fail, SolanaM.require, hdup]

private theorem pubkeyEq_ok_false_any (p1 p2 : Ptr) (s : SvmState)
    (hne : s.readU64 p1 ≠ s.readU64 p2 ∨
           s.readU64 (p1 + 8) ≠ s.readU64 (p2 + 8) ∨
           s.readU64 (p1 + 16) ≠ s.readU64 (p2 + 16) ∨
           s.readU64 (p1 + 24) ≠ s.readU64 (p2 + 24)) :
    pubkeyEq p1 p2 s = .ok false s := by
  unfold pubkeyEq rawLoadU64
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · have h3 : s.readU64 (p1 + 24) ≠ s.readU64 (p2 + 24) := by
          rcases hne with h | h | h | h
          · exact absurd h0 h
          · exact absurd h1 h
          · exact absurd h2 h
          · exact h
        simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3]
      · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2]
    · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1]
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0]

private theorem pubkeyEq_ok_true (p1 p2 : Ptr) (s : SvmState)
    (h0 : s.readU64 p1 = s.readU64 p2)
    (h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8))
    (h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16))
    (h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) :
    pubkeyEq p1 p2 s = .ok true s := by
  unfold pubkeyEq rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3]

/-- **THEOREM 12 (`placeOrder_rejects_dup_market`)**:
    Passing a duplicate-account stub for `market` rejects with `Err.invalidAccountData`
    and leaves VM memory unchanged. -/
theorem placeOrder_rejects_dup_market
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hdupM : s.readU8 market ≠ ABI.nonDupMarker) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.invalidAccountData, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_err market Err.invalidAccountData s hdupM
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_err _ _ _ _ _ h3]

/-- **THEOREM 13 (`placeOrder_rejects_non_signer`)** -/
theorem placeOrder_rejects_non_signer
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
    (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok false s := by
    unfold AccountView.isSigner rawLoadU8
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hnosig]
  have h5 : SolanaM.require false Err.missingRequiredSignature s = .err Err.missingRequiredSignature s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_err _ _ _ _ _ h5]

/-- **THEOREM 14 (`placeOrder_rejects_wrong_owner`)**:
    If ANY of the 4 64-bit words of `market.owner` differs from `progId`,
    `processPlaceOrder` rejects with `Err.illegalOwner` and leaves VM memory unchanged. -/
theorem placeOrder_rejects_wrong_owner
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (hne : s.readU64 (market + ABI.accOwnerOffset) ≠ s.readU64 progId ∨
           s.readU64 (market + ABI.accOwnerOffset + 8) ≠ s.readU64 (progId + 8) ∨
           s.readU64 (market + ABI.accOwnerOffset + 16) ≠ s.readU64 (progId + 16) ∨
           s.readU64 (market + ABI.accOwnerOffset + 24) ≠ s.readU64 (progId + 24)) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.illegalOwner, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h5 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h6 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h7 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h8 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok false s :=
    pubkeyEq_ok_false_any _ _ _ hne
  have h9 : SolanaM.require false Err.illegalOwner s = .err Err.illegalOwner s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_err _ _ _ _ _ h9]

/-- **THEOREM 15 (`placeOrder_rejects_invalid_side`)** -/
theorem placeOrder_rejects_invalid_side
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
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
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h5 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h6 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h7 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h8 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h9 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h10 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h11 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h12 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h13 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h14 : loadU8 ixPtr 1 s = .ok (s.readU8 (ixPtr + 1)) s := rfl
  have h15 : loadU64 ixPtr 2 s = .ok (s.readU64 (ixPtr + 2)) s := rfl
  have h16 : loadU64 ixPtr 10 s = .ok (s.readU64 (ixPtr + 10)) s := rfl
  have h17 := require_false_step (decide (s.readU8 (ixPtr + 1) ≤ 1)) Err.invalidArgument s (decide_eq_false hbadSide)
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_ok _ _ _ _ _ h15,
      solanaM_bind_ok _ _ _ _ _ h16, solanaM_bind_err _ _ _ _ _ h17]

/-- **THEOREM 16 (`placeOrder_rejects_zero_price`)** -/
theorem placeOrder_rejects_zero_price
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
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
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h5 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h6 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h7 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h8 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h9 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h10 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h11 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h12 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h13 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h14 : loadU8 ixPtr 1 s = .ok (s.readU8 (ixPtr + 1)) s := rfl
  have h15 : loadU64 ixPtr 2 s = .ok 0 s := by unfold loadU64 rawLoadU64; simp [hprice0]
  have h16 : loadU64 ixPtr 10 s = .ok (s.readU64 (ixPtr + 10)) s := rfl
  have h17 := require_true_step (decide (s.readU8 (ixPtr + 1) ≤ 1)) Err.invalidArgument s (decide_eq_true hside)
  have h18 : SolanaM.require (decide ((0 : UInt64) > 0) && decide (s.readU64 (ixPtr + 10) > 0)) Err.invalidArgument s =
      .err Err.invalidArgument s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_ok _ _ _ _ _ h15,
      solanaM_bind_ok _ _ _ _ _ h16, solanaM_bind_ok _ _ _ _ _ h17, solanaM_bind_err _ _ _ _ _ h18]

/-- **THEOREM 17 (`placeOrder_rejects_zero_qty`)** -/
theorem placeOrder_rejects_zero_qty
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (market + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (market + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (market + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (market + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hdlen : s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE)
    (hinit : s.readU8 (market + (ABI.accDataOffset + offInit)) = 1)
    (hside : s.readU8 (ixPtr + 1) ≤ 1)
    (hqty0 : s.readU64 (ixPtr + 10) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.invalidArgument, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h5 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h6 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h7 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h8 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h9 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h10 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h11 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h12 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h13 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h14 : loadU8 ixPtr 1 s = .ok (s.readU8 (ixPtr + 1)) s := rfl
  have h15 : loadU64 ixPtr 2 s = .ok (s.readU64 (ixPtr + 2)) s := rfl
  have h16 : loadU64 ixPtr 10 s = .ok 0 s := by unfold loadU64 rawLoadU64; simp [hqty0]
  have h17 := require_true_step (decide (s.readU8 (ixPtr + 1) ≤ 1)) Err.invalidArgument s (decide_eq_true hside)
  have h18 : SolanaM.require (decide (s.readU64 (ixPtr + 2) > 0) && decide ((0 : UInt64) > 0)) Err.invalidArgument s =
      .err Err.invalidArgument s := by
    simp [SolanaM.require, SolanaM.fail]
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_ok _ _ _ _ _ h15,
      solanaM_bind_ok _ _ _ _ _ h16, solanaM_bind_ok _ _ _ _ _ h17, solanaM_bind_err _ _ _ _ _ h18]

/-- **THEOREM 18 (`placeOrder_rejects_notional_overflow`)**:
    When `price > 0`, `qty > 0`, and `price * qty` overflows `UInt64` (`(price * qty) / price ≠ qty`),
    `processPlaceOrder` rejects with `Err.arithmeticOverflow` before mutating VM memory. -/
theorem placeOrder_rejects_notional_overflow
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (market + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (market + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (market + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (market + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hdlen : s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE)
    (hinit : s.readU8 (market + (ABI.accDataOffset + offInit)) = 1)
    (hside : s.readU8 (ixPtr + 1) ≤ 1)
    (hpPos : s.readU64 (ixPtr + 2) > 0)
    (hqPos : s.readU64 (ixPtr + 10) > 0)
    (hovf : (s.readU64 (ixPtr + 2) * s.readU64 (ixPtr + 10)) / s.readU64 (ixPtr + 2) ≠ s.readU64 (ixPtr + 10)) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.arithmeticOverflow, s) := by
  unfold SolanaM.runEntry processPlaceOrder
  have h1 := require_true_step (decide (ixLen ≥ 18)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h5 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h6 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h7 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h8 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h9 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h10 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h11 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h12 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h13 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h14 : loadU8 ixPtr 1 s = .ok (s.readU8 (ixPtr + 1)) s := rfl
  have h15 : loadU64 ixPtr 2 s = .ok (s.readU64 (ixPtr + 2)) s := rfl
  have h16 : loadU64 ixPtr 10 s = .ok (s.readU64 (ixPtr + 10)) s := rfl
  have h17 := require_true_step (decide (s.readU8 (ixPtr + 1) ≤ 1)) Err.invalidArgument s (decide_eq_true hside)
  have h18 : SolanaM.require (decide (s.readU64 (ixPtr + 2) > 0) && decide (s.readU64 (ixPtr + 10) > 0)) Err.invalidArgument s = .ok () s := by
    simp [SolanaM.require, SolanaM.pure, hpPos, hqPos]
  have hpNe0 : s.readU64 (ixPtr + 2) ≠ 0 := by
    intro hz
    have hlt : (0 : UInt64).toNat < (s.readU64 (ixPtr + 2)).toNat := UInt64.lt_iff_toNat_lt.mp hpPos
    rw [hz] at hlt
    exact Nat.lt_irrefl _ hlt
  have h19 : checkedMul64 (s.readU64 (ixPtr + 2)) (s.readU64 (ixPtr + 10)) s = .err Err.arithmeticOverflow s := by
    unfold checkedMul64
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.fail, SolanaM.require, hpNe0, hovf]
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_ok _ _ _ _ _ h15,
      solanaM_bind_ok _ _ _ _ _ h16, solanaM_bind_ok _ _ _ _ _ h17, solanaM_bind_ok _ _ _ _ _ h18,
      solanaM_bind_err _ _ _ _ _ h19]

/-- **THEOREM 19 (`cancelOrder_rejects_non_signer`)** -/
theorem cancelOrder_rejects_non_signer
    (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 9)
    (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker)
    (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processCancelOrder trader market progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processCancelOrder
  have h1 := require_true_step (decide (ixLen ≥ 9)) Err.invalidInstructionData s (decide_eq_true hlen)
  have h2 := requireNonDup_ok trader Err.invalidAccountData s hndT
  have h3 := requireNonDup_ok market Err.invalidAccountData s hndM
  have h4 : AccountView.isSigner trader s = .ok false s := by
    unfold AccountView.isSigner rawLoadU8
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hnosig]
  have h5 : SolanaM.require false Err.missingRequiredSignature s = .err Err.missingRequiredSignature s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_err _ _ _ _ _ h5]

/-- **THEOREM 20 (`commitMarket_rejects_non_authority`)**:
    Any ER signer whose pubkey differs from `market.authority` in ANY 64-bit word is rejected
    by `processCommitMarket` with `Err.missingRequiredSignature` and zero VM memory mutation,
    protecting the 10-commit session quota and delegation PDA deposit. -/
theorem commitMarket_rejects_non_authority
    (payer market magicProg magicCtx progId : UInt64) (s : SvmState)
    (hnd0 : s.readU8 payer = ABI.nonDupMarker)
    (hnd1 : s.readU8 market = ABI.nonDupMarker)
    (hnd2 : s.readU8 magicProg = ABI.nonDupMarker)
    (hnd3 : s.readU8 magicCtx = ABI.nonDupMarker)
    (hsig : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (market + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (market + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (market + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (market + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hdlen : s.readU64 (market + ABI.accDataLenOffset) = MARKET_SIZE)
    (hinit : s.readU8 (market + (ABI.accDataOffset + offInit)) = 1)
    (hneAuth : s.readU64 (market + ABI.accDataOffset + offAuthority) ≠ s.readU64 (payer + ABI.accKeyOffset) ∨
               s.readU64 (market + ABI.accDataOffset + offAuthority + 8) ≠ s.readU64 (payer + ABI.accKeyOffset + 8) ∨
               s.readU64 (market + ABI.accDataOffset + offAuthority + 16) ≠ s.readU64 (payer + ABI.accKeyOffset + 16) ∨
               s.readU64 (market + ABI.accDataOffset + offAuthority + 24) ≠ s.readU64 (payer + ABI.accKeyOffset + 24)) :
    SolanaM.runEntry (processCommitMarket payer market magicProg magicCtx progId) s =
      (Err.missingRequiredSignature, s) := by
  unfold SolanaM.runEntry processCommitMarket
  have h1 := requireNonDup_ok payer Err.invalidAccountData s hnd0
  have h2 := requireNonDup_ok market Err.invalidAccountData s hnd1
  have h3 := requireNonDup_ok magicProg Err.invalidAccountData s hnd2
  have h4 := requireNonDup_ok magicCtx Err.invalidAccountData s hnd3
  have h5 : AccountView.isSigner payer s = .ok true s := by
    unfold AccountView.isSigner rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hsig]
  have h6 : SolanaM.require true Err.missingRequiredSignature s = .ok () s := rfl
  have h7 : AccountView.isWritable market s = .ok true s := by
    unfold AccountView.isWritable rawLoadU8; simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hwrt]
  have h8 : SolanaM.require true Err.invalidAccountData s = .ok () s := rfl
  have h9 : pubkeyEq (AccountView.ownerPtr market) progId s = .ok true s :=
    pubkeyEq_ok_true _ _ _ ho0 ho1 ho2 ho3
  have h10 : SolanaM.require true Err.illegalOwner s = .ok () s := rfl
  have h11 : AccountView.dataLen market s = .ok MARKET_SIZE s := by
    unfold AccountView.dataLen rawLoadU64; simp [hdlen]
  have h12 : SolanaM.require (MARKET_SIZE == MARKET_SIZE) Err.invalidAccountData s = .ok () s := rfl
  have h13 : AccountView.readDataU8 market offInit s = .ok 1 s := by
    unfold AccountView.readDataU8 rawLoadU8; exact congrArg (fun x => SvmStep.ok x s) hinit
  have h14 : SolanaM.require ((1 : UInt8) == 1) Err.uninitializedAccount s = .ok () s := rfl
  have h15 : pubkeyEq (AccountView.dataPtr market + offAuthority) (AccountView.keyPtr payer) s = .ok false s :=
    pubkeyEq_ok_false_any _ _ _ hneAuth
  have h16 : SolanaM.require false Err.missingRequiredSignature s = .err Err.missingRequiredSignature s := rfl
  rw [solanaM_bind_ok _ _ _ _ _ h1, solanaM_bind_ok _ _ _ _ _ h2, solanaM_bind_ok _ _ _ _ _ h3,
      solanaM_bind_ok _ _ _ _ _ h4, solanaM_bind_ok _ _ _ _ _ h5, solanaM_bind_ok _ _ _ _ _ h6,
      solanaM_bind_ok _ _ _ _ _ h7, solanaM_bind_ok _ _ _ _ _ h8, solanaM_bind_ok _ _ _ _ _ h9,
      solanaM_bind_ok _ _ _ _ _ h10, solanaM_bind_ok _ _ _ _ _ h11, solanaM_bind_ok _ _ _ _ _ h12,
      solanaM_bind_ok _ _ _ _ _ h13, solanaM_bind_ok _ _ _ _ _ h14, solanaM_bind_ok _ _ _ _ _ h15,
      solanaM_bind_err _ _ _ _ _ h16]

end LeanCLOB.Proofs
