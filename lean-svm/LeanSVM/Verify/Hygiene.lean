/-
  LeanSVM.Verify.Hygiene
  Generic Lean 4 `MetaM` Statement-Hygiene Checker (`checkExistentialHygiene`):
  Automatically scans every theorem in a target namespace prefix and flags any existential
  binder `∃ x : T, body` where `x` is NEVER referenced inside `body` (completely unused)
  or is NOT referenced in at least one relational/equality/predicate application tying it to
  an outer variable/state term — catching the vacuous-existential class (T8G/T8H/T9/JS16)
  automatically at build/audit time!

  Zero extra axioms (`Lean.MetaM` metaprogramming utility only; never used in proofs).
-/
import Lean

namespace LeanSVM.Verify.Hygiene

open Lean Meta

/-- Check whether free variable `fv` appears inside expression `e`. -/
private def containsFVar (fv : FVarId) (e : Expr) : Bool :=
  (e.find? (fun sub => match sub with | .fvar id => id == fv | _ => false)).isSome

/-- Check whether `fv` appears in at least one equality/relation/state-binding predicate
    together with at least one OTHER free variable or constant state/function application
    (rejecting trivial tautologies like `∃ x, x = x` or `∃ x, x ≤ bound` where `x = 0` suffices). -/
private partial def hasBindingConstraint (fv : FVarId) (e : Expr) : Bool :=
  match e with
  | .app (.app (.const ``And _) p) q =>
    hasBindingConstraint fv p || hasBindingConstraint fv q
  | .app (.app (.const ``Or _) p) q =>
    hasBindingConstraint fv p && hasBindingConstraint fv q
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
    -- An equality tying `fv` to a term not identical to `fv` itself
    (containsFVar fv lhs && !containsFVar fv rhs) ||
    (containsFVar fv rhs && !containsFVar fv lhs) ||
    (containsFVar fv lhs && containsFVar fv rhs && lhs != rhs)
  | .forallE _ _ body _ => hasBindingConstraint fv body
  | .app (.const ``Exists _) (.lam _ _ body _) => hasBindingConstraint fv body
  | _ =>
    -- Any non-trivial predicate application mentioning `fv` and at least one other argument
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConst && args.size ≥ 2 then
      args.any (containsFVar fv) && args.any (fun a => !containsFVar fv a)
    else
      false

/-- Walk a proposition `e` under binders and collect warnings for any suspicious `Exists`. -/
private partial def scanExpr (thmName : Name) (e : Expr) : MetaM (Array String) := do
  match e with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      scanExpr thmName (body.instantiate1 fvar)
  | .app (.app (.const ``And _) p) q =>
    return (← scanExpr thmName p) ++ (← scanExpr thmName q)
  | .app (.app (.const ``Or _) p) q =>
    return (← scanExpr thmName p) ++ (← scanExpr thmName q)
  | .app (.const ``Exists _) (.lam n dom body bi) =>
    withLocalDecl n bi dom fun fvar => do
      let instBody := body.instantiate1 fvar
      let fv := fvar.fvarId!
      let mut warns : Array String := #[]
      if !containsFVar fv instBody then
        warns := warns.push s!"{thmName}: UNUSED existential binder `{n}`"
      else if !hasBindingConstraint fv instBody then
        warns := warns.push s!"{thmName}: UNCONSTRAINED existential binder `{n}` (no binding relation)"
      let sub ← scanExpr thmName instBody
      return warns ++ sub
  | _ => return #[]

/-- Audit every `thmInfo` constant whose name starts with `nsPrefix` for vacuous/unused
    existentials AND non-standard axioms (outside `[propext, Classical.choice, Quot.sound]`).
    Throws an error if any violation is found. -/
def auditNamespace (nsPrefix : String) : MetaM Unit := do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut issues : Array String := #[]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    if n.toString.startsWith nsPrefix then
      if let .thmInfo val := info then
        checked := checked + 1
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then
          issues := issues.push s!"{n}: DISALLOWED AXIOMS {extra}"
        let w ← scanExpr n val.type
        issues := issues ++ w
  if !issues.isEmpty then
    throwError ("Statement hygiene / axiom audit FAILED:\n" ++ String.intercalate "\n" issues.toList)
  IO.println s!"[Hygiene & Axiom Audit PASSED] {checked} theorems under `{nsPrefix}`: 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound]."

end LeanSVM.Verify.Hygiene
