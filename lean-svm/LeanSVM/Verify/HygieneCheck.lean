/-
  LeanSVM.Verify.HygieneCheck
  **SDK-Level Build-Enforced Statement-Hygiene & Axiom Audit (`W9`)**:

  Audits EVERY theorem under `LeanSVM.Verify.` (including `CryptoPda`, `CommitLift`,
  `InputCpiSpecs`, `MessageLayer`, `ProgramDataExec`, `ChainExt`, `World`, `Cpi`,
  `Layout`, `Footprint`, `Specs`, `Memory`, `Pure`, `ProRata`, `UpgradeAuth`),
  failing the build if ANY theorem has an unused/unconstrained existential binder
  or uses any axiom outside `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Verify
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.HygieneCheck

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.")

end LeanSVM.Verify.HygieneCheck
