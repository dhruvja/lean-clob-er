/-
  LeanSVM.Verify.Pure
  Purity predicate `PureM (m : SolanaM α)` stating that any successful execution preserves
  the entire `SvmState` unchanged (`m s = .ok a s' → s' = s`), closed under `pure`, `fail`,
  `require`, `bind`, `ite`/`dite`, `match`, and bounded loops, with instances for ALL read-only
  `SolanaM` primitives (`loadU*`, `rawLoadU*`, `checked*`, `pubkeyEq`, `require*`, `AccountView.*`,
  `Input.parse*`, `Input.parseStrict*`, `Input.parseIxOnly`, `Input.skipAccounts`, etc.).

  Pure Lean 4 kernel: 0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI

namespace LeanSVM.Verify

open LeanSVM

/-- A `SolanaM` computation is pure if every successful run leaves `SvmState` completely unchanged. -/
def PureM {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (a : α) (s' : SvmState), m s = .ok a s' → s' = s

namespace PureM

theorem eq_state {α : Type} {m : SolanaM α} (hp : PureM m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : s' = s :=
  hp s a s' h

theorem pure {α : Type} (a : α) : PureM (Pure.pure a : SolanaM α) := by
  intro s b s' h; cases h; rfl

theorem solanaPure {α : Type} (a : α) : PureM (SolanaM.pure a) := by
  intro s b s' h; cases h; rfl

theorem fail {α : Type} (code : UInt64) : PureM (SolanaM.fail code : SolanaM α) := by
  intro s b s' h; cases h

theorem require (cond : Bool) (code : UInt64) : PureM (SolanaM.require cond code) := by
  intro s a s' h
  unfold SolanaM.require at h
  cases cond <;> cases h <;> rfl

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PureM m) (hf : ∀ a, PureM (f a)) : PureM (m >>= f) := by
  intro s b s' h
  change SolanaM.bind m f s = .ok b s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st => rw [hm_eq] at h; cases h
  | ok a s1 =>
    rw [hm_eq] at h
    have hs1 : s1 = s := hm s a s1 hm_eq
    rw [hs1] at h
    exact hf a s b s' h

theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : PureM m) (hn : PureM n) : PureM (m >>= fun _ => n) :=
  bind hm (fun _ => hn)

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → PureM t) (he : ¬ c → PureM e) : PureM (if c then t else e) := by
  intro s a s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc s a s' h
  · simp only [hc, ↓reduceIte] at h; exact he hc s a s' h

theorem dite {α : Type} (c : Prop) [Decidable c] {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, PureM (t hc)) (he : ∀ hnc, PureM (e hnc)) :
    PureM (if hc : c then t hc else e hc) := by
  intro s a s' h
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h; exact ht hc s a s' h
  · simp only [hc, ↓reduceDIte] at h; exact he hc s a s' h

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → PureM t) (he : b = false → PureM e) :
    PureM (if b then t else e) :=
  ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

/-- Generic bounded loop purity rule: a `Nat`-countdown loop whose step is pure is pure. -/
theorem natLoop {α : Type} (step : Nat → α → SolanaM α) (hStep : ∀ i a, PureM (step i a)) :
    ∀ (n : Nat) (init : α), PureM (Nat.rec (motive := fun _ => α → SolanaM α)
      (fun a => SolanaM.pure a)
      (fun k ih a => step k a >>= ih) n init)
  | 0, init => solanaPure init
  | k + 1, init => bind (hStep k init) (fun a' => natLoop step hStep k a')

/-! ### Purity Instances for All Read-Only `SolanaM` Primitives -/

theorem rawLoadU8 (ptr : Ptr) : PureM (LeanSVM.rawLoadU8 ptr) := by
  intro s a s' h; cases h; rfl

theorem rawLoadU16 (ptr : Ptr) : PureM (LeanSVM.rawLoadU16 ptr) := by
  intro s a s' h; cases h; rfl

theorem rawLoadU32 (ptr : Ptr) : PureM (LeanSVM.rawLoadU32 ptr) := by
  intro s a s' h; cases h; rfl

theorem rawLoadU64 (ptr : Ptr) : PureM (LeanSVM.rawLoadU64 ptr) := by
  intro s a s' h; cases h; rfl

theorem loadU8 (ptr : Ptr) (off : UInt64 := 0) : PureM (LeanSVM.loadU8 ptr off) :=
  rawLoadU8 (ptr + off)

theorem loadU16 (ptr : Ptr) (off : UInt64 := 0) : PureM (LeanSVM.loadU16 ptr off) :=
  rawLoadU16 (ptr + off)

theorem loadU32 (ptr : Ptr) (off : UInt64 := 0) : PureM (LeanSVM.loadU32 ptr off) :=
  rawLoadU32 (ptr + off)

theorem loadU64 (ptr : Ptr) (off : UInt64 := 0) : PureM (LeanSVM.loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

theorem sysLogComputeUnits : PureM LeanSVM.sysLogComputeUnits := by
  intro s a s' h; cases h; rfl

theorem checkedAdd64 (a b : UInt64) : PureM (LeanSVM.checkedAdd64 a b) :=
  bind (require _ _) (fun _ => pure _)

theorem checkedSub64 (a b : UInt64) (errCode : UInt64 := Err.arithmeticOverflow) :
    PureM (LeanSVM.checkedSub64 a b errCode) :=
  bind (require _ _) (fun _ => pure _)

theorem checkedMul64 (a b : UInt64) : PureM (LeanSVM.checkedMul64 a b) := by
  unfold LeanSVM.checkedMul64
  exact cond _ (fun _ => pure _) (fun _ => bind (require _ _) (fun _ => pure _))

theorem pubkeyEq (p1 p2 : Ptr) : PureM (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem requireKeyEq (p1 p2 : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require _ _)

theorem requireKeyNe (p1 p2 : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (LeanSVM.requireKeyNe p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require _ _)

theorem isSigner (acc : AccountView) : PureM (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isWritable (acc : AccountView) : PureM (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isExecutable (acc : AccountView) : PureM (AccountView.isExecutable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem lamports (acc : AccountView) : PureM (AccountView.lamports acc) :=
  rawLoadU64 _

theorem dataLen (acc : AccountView) : PureM (AccountView.dataLen acc) :=
  rawLoadU64 _

theorem readDataU8 (acc : AccountView) (off : UInt64) : PureM (AccountView.readDataU8 acc off) :=
  rawLoadU8 _

theorem readDataU32 (acc : AccountView) (off : UInt64) : PureM (AccountView.readDataU32 acc off) :=
  rawLoadU32 _

theorem readDataU64 (acc : AccountView) (off : UInt64) : PureM (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem requireSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) :
    PureM (LeanSVM.requireSigner acc err) :=
  bind (isSigner acc) (fun _ => require _ _)

theorem requireWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    PureM (LeanSVM.requireWritable acc err) :=
  bind (isWritable acc) (fun _ => require _ _)

theorem requireNonDup (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    PureM (LeanSVM.requireNonDup acc err) :=
  bind (rawLoadU8 _) (fun _ => require _ _)

theorem resolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64 := Err.invalidAccountData) :
    PureM (AccountView.resolveDup acc prevIdx prevAcc err) :=
  bind (rawLoadU8 _) fun _ => cond _ (fun _ => pure _) (fun _ => bind (require _ _) fun _ => pure _)

theorem nextCursor (acc : AccountView) : PureM (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ => cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

theorem numAccounts (input : Ptr) : PureM (Input.numAccounts input) :=
  rawLoadU64 input

theorem skipAccounts (cursor : Ptr) (rem : UInt64) : PureM (Input.skipAccounts cursor rem) := by
  intro s a s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      Input.skipAccounts c r s = .ok a s' → s' = s from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r c hr hok
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; rfl
  | succ k ih =>
    intro r c hr hok
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hok
    cases hnc : AccountView.nextCursor c s with
    | err e st => rw [hnc] at hok; cases hok
    | ok nxt s1 =>
      rw [hnc] at hok
      have hs1 : s1 = s := nextCursor c s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

theorem instructionDataAt (after : Ptr) : PureM (Input.instructionDataAt after) :=
  bind (rawLoadU64 _) (fun _ => pure _)

theorem programIdAt (after : Ptr) : PureM (Input.programIdAt after) :=
  bind (rawLoadU64 _) (fun _ => pure _)

theorem parse0 (input : Ptr) : PureM (Input.parse0 input) :=
  bind (numAccounts input) fun _ => bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse1 (input : Ptr) : PureM (Input.parse1 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (skipAccounts _ _) fun _ =>
  bind (rawLoadU64 _) fun _ => pure _

theorem parse2 (input : Ptr) : PureM (Input.parse2 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse3 (input : Ptr) : PureM (Input.parse3 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse4 (input : Ptr) : PureM (Input.parse4 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse5 (input : Ptr) : PureM (Input.parse5 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse6 (input : Ptr) : PureM (Input.parse6 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse7 (input : Ptr) : PureM (Input.parse7 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parse8 (input : Ptr) : PureM (Input.parse8 input) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parseIxOnly (input : Ptr) : PureM (Input.parseIxOnly input) :=
  bind (numAccounts input) fun _ => bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem parseStrict1 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict1 input err) :=
  bind (parse1 input) fun _ => bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict2 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict2 input err) :=
  bind (parse2 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict3 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict3 input err) :=
  bind (parse3 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict4 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict4 input err) :=
  bind (parse4 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict5 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict5 input err) :=
  bind (parse5 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict6 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict6 input err) :=
  bind (parse6 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict7 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict7 input err) :=
  bind (parse7 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ => pure _

theorem parseStrict8 (input : Ptr) (err : UInt64 := Err.invalidAccountData) :
    PureM (Input.parseStrict8 input err) :=
  bind (parse8 input) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => bind (requireNonDup _ err) fun _ =>
  bind (requireNonDup _ err) fun _ => pure _

theorem checkSystemProg (acc : AccountView) : PureM (CPI.checkSystemProg acc) := by
  unfold CPI.checkSystemProg
  exact bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => require _ _

theorem checkTokenProg (acc : AccountView) : PureM (CPI.checkTokenProg acc) := by
  unfold CPI.checkTokenProg
  exact bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => require _ _

theorem checkTokenOr2022Prog (acc : AccountView) : PureM (CPI.checkTokenOr2022Prog acc) := by
  unfold CPI.checkTokenOr2022Prog
  exact bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => require _ _

end PureM

end LeanSVM.Verify
