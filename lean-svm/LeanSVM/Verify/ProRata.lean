/-
  LeanSVM.Verify.ProRata
  Generic fixed-point, pro-rata pool distribution, ADL proportionality, share-pool
  anti-inflation, and bounded-step liveness lemmas (reusable across DeFi vaults,
  perpetuals, lending markets, and reward auctions).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Memory

namespace LeanSVM.Verify

/-! ### 1. Fixed-Point `mulDiv` / `mulDivCeil` Rounding & Monotonicity -/

/-- Exact floor ratio `⌊a * b / d⌋`. -/
def mulDivNat (a b d : Nat) : Nat := (a * b) / d

/-- Exact ceil ratio `⌈a * b / d⌉` (for `d > 0`). -/
def mulDivCeilNat (a b d : Nat) : Nat := (a * b + (d - 1)) / d

theorem mulDivNat_mul_le (a b d : Nat) :
    mulDivNat a b d * d ≤ a * b :=
  Nat.div_mul_le_self (a * b) d

theorem mulDivNat_le_of_mul_le {a b d k : Nat} (_hd : 0 < d) (h : a * b ≤ k * d) :
    mulDivNat a b d ≤ k := by
  unfold mulDivNat
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm d k]; exact h)

theorem mulDivNat_mono_left {a1 a2 b d : Nat} (h : a1 ≤ a2) :
    mulDivNat a1 b d ≤ mulDivNat a2 b d :=
  Nat.div_le_div_right (Nat.mul_le_mul_right b h)

theorem mulDivNat_mono_right {a b1 b2 d : Nat} (h : b1 ≤ b2) :
    mulDivNat a b1 d ≤ mulDivNat a b2 d :=
  Nat.div_le_div_right (Nat.mul_le_mul_left a h)

theorem mulDivNat_le_ceil (a b d : Nat) :
    mulDivNat a b d ≤ mulDivCeilNat a b d :=
  Nat.div_le_div_right (Nat.le_add_right _ _)

theorem mulDivCeilNat_mul_ge (a b d : Nat) (hd : 0 < d) :
    a * b ≤ mulDivCeilNat a b d * d := by
  unfold mulDivCeilNat
  have hMod : (a * b + (d - 1)) % d < d := Nat.mod_lt _ hd
  have hDiv := Nat.div_add_mod (a * b + (d - 1)) d
  have hComm : d * ((a * b + (d - 1)) / d) = ((a * b + (d - 1)) / d) * d := Nat.mul_comm _ _
  omega

/-- Floor-then-floor round-trip never exceeds original principal:
    `⌊⌊a * b / d⌋ * d / b⌋ ≤ a`. -/
theorem mulDivNat_roundtrip_le (a b d : Nat) (hb : 0 < b) (_hd : 0 < d) :
    mulDivNat (mulDivNat a b d) d b ≤ a := by
  apply mulDivNat_le_of_mul_le hb
  exact mulDivNat_mul_le a b d

/-! ### 2. Pro-Rata Pool Distribution (Order-Independence & Issue #122 Non-Dilution) -/

/-- Exact pro-rata claim `⌊p * R / T⌋` depends solely on `(p, R, T)` (order-independent). -/
theorem proRata_payout_le_pool (p R T : Nat) (hp : p ≤ T) (hT : 0 < T) :
    mulDivNat p R T ≤ R := by
  apply mulDivNat_le_of_mul_le hT
  calc p * R ≤ T * R := Nat.mul_le_mul_right R hp
    _ = R * T := Nat.mul_comm T R

/-- **Non-Dilutive Pro-Rata Step (Issue #122 class)**:
    When a claimant with weight `p ≤ T` withdraws their floored share `q = ⌊p * R / T⌋`,
    the remaining pool `R' = R - q` and remaining total `T' = T - p` preserve (and weakly
    improve!) the per-unit ratio: `R * T' ≤ R' * T`.
    Consequently, early claimers can NEVER dilute later claimers! -/
theorem proRata_non_dilutive_step (p R T : Nat) (hp : p ≤ T) (hT : 0 < T) :
    let q := mulDivNat p R T
    q ≤ R ∧ R * (T - p) ≤ (R - q) * T := by
  have hqLe : mulDivNat p R T ≤ R := proRata_payout_le_pool p R T hp hT
  have hMul : mulDivNat p R T * T ≤ p * R := mulDivNat_mul_le p R T
  refine ⟨hqLe, ?_⟩
  have h1 : R * (T - p) + p * R = R * T := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm p R]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left R hp)
  have h2 : (R - mulDivNat p R T) * T + mulDivNat p R T * T = R * T := by
    rw [Nat.mul_sub_right_distrib]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_right T hqLe)
  omega

/-- **Corollary (Later Claimer Monotonicity)**:
    After an early claimant takes `q = ⌊p * R / T⌋` (`p < T`), any remaining claimant `p2`
    receives at least their original pro-rata share: `⌊p2 * R / T⌋ ≤ ⌊p2 * (R - q) / (T - p)⌋`. -/
theorem proRata_later_claimer_non_decreasing (p p2 R T : Nat) (hp : p < T) :
    let q := mulDivNat p R T
    mulDivNat p2 R T ≤ mulDivNat p2 (R - q) (T - p) := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  have hT' : 0 < T - p := Nat.sub_pos_of_lt hp
  have ⟨_, hRatio⟩ := proRata_non_dilutive_step p R T (Nat.le_of_lt hp) hT
  unfold mulDivNat
  have hStep1 : (p2 * R / T) * T ≤ p2 * R := Nat.div_mul_le_self (p2 * R) T
  have hCross : (p2 * R / T) * (T - p) * T ≤ p2 * (R - mulDivNat p R T) * T := by
    calc (p2 * R / T) * (T - p) * T
        = ((p2 * R / T) * T) * (T - p) := by rw [Nat.mul_right_comm]
      _ ≤ (p2 * R) * (T - p) := Nat.mul_le_mul_right (T - p) hStep1
      _ = p2 * (R * (T - p)) := Nat.mul_assoc p2 R (T - p)
      _ ≤ p2 * ((R - mulDivNat p R T) * T) := Nat.mul_le_mul_left p2 hRatio
      _ = p2 * (R - mulDivNat p R T) * T := (Nat.mul_assoc p2 _ T).symm
  have hCancel : (p2 * R / T) * (T - p) ≤ p2 * (R - mulDivNat p R T) :=
    Nat.le_of_mul_le_mul_right hCross hT
  exact Nat.le_div_iff_mul_le hT' |>.mpr hCancel

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- **Global Pool Solvency (`proRata_sum_le_pool`)**:
    For ANY list of claimants `ps` with `∑ p_i ≤ T`, the sum of individual floored pro-rata
    payouts `∑ ⌊p_i * R / T⌋` NEVER exceeds the pool `R`! -/
theorem proRata_sum_le_pool (ps : List Nat) (R T : Nat) (hT : 0 < T)
    (hSum : listSum ps ≤ T) :
    listSum (ps.map (fun p => mulDivNat p R T)) ≤ R := by
  suffices h : listSum (ps.map (fun p => mulDivNat p R T)) * T ≤ listSum ps * R by
    have hBound : listSum ps * R ≤ R * T := by
      calc listSum ps * R ≤ T * R := Nat.mul_le_mul_right R hSum
        _ = R * T := Nat.mul_comm T R
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h hBound) hT
  clear hSum
  induction ps with
  | nil => simp [listSum]
  | cons p rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le p R T) ih

/-- **Pro-Rata ADL Sum Bound (`proRata_adl_sum_le_shortfall`)**:
    When a bankruptcy shortfall `shortfall` lowers an ADL index from `adlOld` to `adlNew`
    across opposite-side effective OI `totalOi` (with `(adlOld - adlNew) * totalOi ≤ shortfall * adlOld`),
    every individual opposite-side leg `q_i` loses the exact same proportional fraction
    `(adlOld - adlNew) / adlOld`, and the sum of floored per-leg reductions is `≤ shortfall`! -/
theorem proRata_adl_sum_le_shortfall
    (legQtys : List Nat) (adlOld adlNew shortfall : Nat)
    (hAdlPos : 0 < adlOld) (_hAdlLe : adlNew ≤ adlOld)
    (hGlobal : (adlOld - adlNew) * listSum legQtys ≤ shortfall * adlOld) :
    listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlNew) adlOld)) ≤ shortfall := by
  suffices h : listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlNew) adlOld)) * adlOld ≤
      listSum legQtys * (adlOld - adlNew) by
    have hComm : listSum legQtys * (adlOld - adlNew) = (adlOld - adlNew) * listSum legQtys :=
      Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h (hComm ▸ hGlobal)) hAdlPos
  clear hGlobal
  induction legQtys with
  | nil => simp [listSum]
  | cons q rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le q (adlOld - adlNew) adlOld) ih

/-! ### 3. Share-Pool Anti-Inflation & NAV Monotonicity -/

/-- Minting `sh = ⌊d * S / V⌋` shares on deposit `d` preserves (and weakly improves) NAV:
    `V * (S + sh) ≤ (V + d) * S`. -/
theorem share_deposit_nav_monotone (d V S : Nat) :
    let sh := mulDivNat d S V
    V * (S + sh) ≤ (V + d) * S := by
  have hMul : mulDivNat d S V * V ≤ d * S := mulDivNat_mul_le d S V
  have hComm : V * mulDivNat d S V = mulDivNat d S V * V := Nat.mul_comm _ _
  have hL : V * (S + mulDivNat d S V) = V * S + V * mulDivNat d S V := Nat.mul_add _ _ _
  have hR : (V + d) * S = V * S + d * S := Nat.add_mul _ _ _
  omega

/-- Redeeming `sh ≤ S` shares for `out = ⌊sh * V / S⌋` preserves (and weakly improves) NAV
    for remaining LPs: `V * (S - sh) ≤ (V - out) * S`. -/
theorem share_redeem_nav_monotone (sh V S : Nat) (hSh : sh ≤ S) (hS : 0 < S) :
    let out := mulDivNat sh V S
    out ≤ V ∧ V * (S - sh) ≤ (V - out) * S :=
  proRata_non_dilutive_step sh V S hSh hS

/-- **Zero-Profit Deposit-then-Redeem Round-Trip**:
    Depositing `d` into a live pool `(V, S)` (`V > 0, S > 0`) mints `sh = ⌊d * S / V⌋` shares,
    and immediately redeeming `sh` returns `⌊sh * (V + d) / (S + sh)⌋ ≤ d`. -/
theorem share_mint_redeem_no_profit (d V S : Nat) (_hV : 0 < V) (hS : 0 < S) :
    let sh := mulDivNat d S V
    mulDivNat sh (V + d) (S + sh) ≤ d := by
  have hPos : 0 < S + mulDivNat d S V := by omega
  apply mulDivNat_le_of_mul_le hPos
  have hMul : mulDivNat d S V * V ≤ d * S := mulDivNat_mul_le d S V
  have hL : mulDivNat d S V * (V + d) = mulDivNat d S V * V + mulDivNat d S V * d := Nat.mul_add _ _ _
  have hR : d * (S + mulDivNat d S V) = d * S + d * mulDivNat d S V := Nat.mul_add _ _ _
  have hComm : mulDivNat d S V * d = d * mulDivNat d S V := Nat.mul_comm _ _
  omega

/-- Monotone NAV implies non-decreasing floored redemption value for any fixed share count `sh`. -/
theorem nav_monotone_implies_redemption_monotone (sh I S I' S' : Nat)
    (hS : 0 < S) (hS' : 0 < S') (hNav : I * S' ≤ I' * S) :
    mulDivNat sh I S ≤ mulDivNat sh I' S' := by
  unfold mulDivNat
  have h1 : (sh * I / S) * S ≤ sh * I := Nat.div_mul_le_self (sh * I) S
  have hCross : (sh * I / S) * S' * S ≤ sh * I' * S := by
    calc (sh * I / S) * S' * S
        = ((sh * I / S) * S) * S' := by rw [Nat.mul_right_comm]
      _ ≤ (sh * I) * S' := Nat.mul_le_mul_right S' h1
      _ = sh * (I * S') := Nat.mul_assoc sh I S'
      _ ≤ sh * (I' * S) := Nat.mul_le_mul_left sh hNav
      _ = sh * I' * S := (Nat.mul_assoc sh I' S).symm
  exact (Nat.le_div_iff_mul_le hS').mpr (Nat.le_of_mul_le_mul_right hCross hS)

/-! ### 4. Generic Bounded-Step Permissionless Liveness Combinator -/

/-- Bounded-length reachability in `≤ k` steps under a step relation `Step`. -/
inductive ReachWithin {α : Type} (Step : α → α → Prop) : Nat → α → α → Prop where
  | refl (x : α) (k : Nat) : ReachWithin Step k x x
  | step {k : Nat} {x y z : α} (h : Step x y) (hRest : ReachWithin Step k y z) :
      ReachWithin Step (k + 1) x z

theorem ReachWithin.mono {α : Type} {Step : α → α → Prop} {k1 k2 : Nat} {x y : α}
    (h : ReachWithin Step k1 x y) (hle : k1 ≤ k2) : ReachWithin Step k2 x y := by
  induction h generalizing k2 with
  | refl x _ => exact ReachWithin.refl x k2
  | @step k a b c hs _ ih =>
    cases k2 with
    | zero => omega
    | succ k2' => exact ReachWithin.step hs (ih (by omega))

/-- **Generic Bounded-Step Liveness Combinator (`liveness_bounded_steps`)**:
    Given a potential `measure : α → Nat`, an invariant `Inv : α → Prop`, and a target
    predicate `Goal : α → Prop`, if every `Inv`-state either already satisfies `Goal` (when
    `measure x = 0` or directly) OR admits a single permissionless `Step x y` preserving `Inv`
    and strictly decreasing `measure y < measure x`, then ANY `Inv`-state reaches a `Goal`-state
    within `≤ measure x` steps! -/
theorem liveness_bounded_steps {α : Type} (Step : α → α → Prop)
    (Inv Goal : α → Prop) (measure : α → Nat)
    (hStep : ∀ x, Inv x → ¬ Goal x → ∃ y, Step x y ∧ Inv y ∧ measure y < measure x) :
    ∀ x, Inv x → ∃ y, ReachWithin Step (measure x) x y ∧ Inv y ∧ Goal y := by
  suffices h : ∀ n x, Inv x → measure x ≤ n → ∃ y, ReachWithin Step n x y ∧ Inv y ∧ Goal y by
    intro x hx
    exact h (measure x) x hx (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx hm
    by_cases hg : Goal x
    · exact ⟨x, ReachWithin.refl x 0, hx, hg⟩
    · obtain ⟨y, _, _, hlt⟩ := hStep x hx hg
      omega
  | succ n ih =>
    intro x hx hm
    by_cases hg : Goal x
    · exact ⟨x, ReachWithin.refl x (n + 1), hx, hg⟩
    · obtain ⟨y, hs, hy, hlt⟩ := hStep x hx hg
      obtain ⟨z, hReach, hz, hgz⟩ := ih y hy (by omega)
      exact ⟨z, ReachWithin.step hs hReach, hz, hgz⟩

end LeanSVM.Verify
