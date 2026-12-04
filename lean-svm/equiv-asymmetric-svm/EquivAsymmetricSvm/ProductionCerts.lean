/-
  EquivAsymmetricSvm.ProductionCerts
  Kernel-verified compiler certificates for the REAL production-path `SolanaM Unit` program
  `Examples.CertifiedCounter.entrypoint` (`Examples/CertifiedCounter.lean`), compiled via
  `LeanSVM.Compiler.compileEntrypointCertified` to the shipped 1,160-byte sBPF v3 ELF binary:

  1. `prod_certify_lowered`: `certifyLoweredProg prodRawProg = true` (kernel `decide +kernel`)
  2. `prod_validate_opt`: `validateOptProgram prodRawProg prodOptProg prodOptCert = true` (kernel `decide +kernel`, 36 pass steps)
  3. `prod_validate_refinement`: `validateProgramRefinement prodOptProg prodEntryCert [] = true` (kernel `decide +kernel`)
  4. `prod_elf_loads_and_verifies`: `Svm.Elf.load` loads `prodElfBytes` and `Svm.verify = .ok ()` (kernel `decide +kernel`)
  5. `prod_bytes_loaded_of_text`: `ProgramBytesLoaded` holds for ANY `Svm.Program` loaded from `prodElfBytes` (kernel `decide +kernel`)

  Pure kernel Lean: 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import EquivAsymmetricSvm.ProductionArtifact
import EquivAsymmetricSvm.PercolatorEndToEnd

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.OptimizeProofs
open EquivAsymmetricSvm.ProductionArtifact

/-- Link 1: Post-lowering IR well-formedness & ABI discipline verified in Lean's kernel. -/
theorem prod_certify_lowered : certifyLoweredProg prodRawProg = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Link 2: Whole-program SSA optimizer soundness verified in Lean's kernel across all 36 pass steps! -/
theorem prod_validate_opt : validateOptProgram prodRawProg prodOptProg prodOptCert = true := by
  decide +kernel

theorem prodEntryCert_locs_eq : prodEntryCert.alloc.locs = locsMapOf prodLocsList := rfl

theorem prodLocsMap_eq :
    prodLocsList.foldl (fun acc p => acc.insert p.1 p.2) ∅ = locsMapOf prodLocsList := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- Link 3: Whole-program register allocation & sBPF v3 codegen translation validation verified in Lean's kernel. -/
theorem prod_validate_refinement :
    validateProgramRefinement prodOptProg prodEntryCert [] = true := by
  have hE := validateFuncRefinementFull_eq_pure prodEntryCert_locs_eq
    prodOptProg.helpers.toList prodOptProg.entry prodEntryCert.inCert prodEntryCert.outCert
  unfold validateProgramRefinement
  rw [hE]
  decide +kernel

def prodLoadRes : Except Svm.Elf.ElfError Svm.Elf.Loaded :=
  Svm.Elf.load (Svm.Elf.configFor sbpfV3Features false) prodElfBytes

def prodProgram : Svm.Program :=
  match prodLoadRes with
  | .ok loaded => loaded.toProgram sbpfV3Features false
  | .error _ =>
    { version := .v3, text := #[], entryPc := 0, textOff := 0,
      isCalldest := fun _ => false, isSyscall := fun _ => false, vasAdjust := false }

/-- Pure kernel-reducible entry PC map (no `Std.HashMap`). -/
def prodEntryPc (_pfx : String) : Nat := 0

/-- Pure kernel-reducible block PC map (`bb0` is at PC 0 since `v0` is already in `r1`). -/
def prodBlockPc (_pfx : String) (bid : BlockId) : Nat :=
  if bid == 0 then 0 else lookupLabelPc prodLabelPcs s!"bb{bid}"

private def prodProgramView : Svm.Program where
  version := .v3
  text := prodTextWords
  entryPc := 0
  textOff := 0
  isCalldest := fun _ => false
  isSyscall := fun _ => false
  vasAdjust := false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem prodElf_kernel_bundle :
    (match Svm.Elf.load (Svm.Elf.configFor sbpfV3Features false) prodElfBytes with
     | .error _ => false
     | .ok loaded =>
       let p := loaded.toProgram sbpfV3Features false
       (loaded.version == .v3) && (loaded.entryPc == 0) &&
       (loaded.textWords == prodTextWords) && (loaded.textSz % 8 == 0) &&
       (p.version == .v3) && (!p.vasAdjust) &&
       (p.entryPc == 0) && (p.text == prodTextWords) &&
       (p.text.size != 0) &&
       verifyFromFuel p p.text.size 0) = true := by
  decide +kernel

/-- Link 4: Real shipped 1,160-byte ELF loads via `Svm.Elf.load` and passes `Svm.verify = .ok ()`! -/
theorem prod_elf_loads_and_verifies :
    ∃ loaded : Svm.Elf.Loaded,
      Svm.Elf.load (Svm.Elf.configFor sbpfV3Features false) prodElfBytes = .ok loaded ∧
      loaded.version = .v3 ∧
      loaded.entryPc = 0 ∧
      loaded.textWords = prodTextWords ∧
      loaded.textSz % 8 = 0 ∧
      prodProgram = loaded.toProgram sbpfV3Features false ∧
      prodProgram.version = .v3 ∧
      prodProgram.vasAdjust = false ∧
      prodProgram.entryPc = 0 ∧
      prodProgram.text = prodTextWords ∧
      Svm.verify prodProgram = .ok () := by
  have hB := prodElf_kernel_bundle
  cases hL : Svm.Elf.load (Svm.Elf.configFor sbpfV3Features false) prodElfBytes with
  | error e => rw [hL] at hB; cases hB
  | ok loaded =>
    rw [hL] at hB; dsimp only at hB
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at hB
    rcases hB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hLVer, hLEp⟩, hLTxt⟩, hLSz⟩, hPVer⟩, hPVas⟩, hPEp⟩, hPTxt⟩, hPSz⟩, hVFuel⟩
    have hProgEq : prodProgram = loaded.toProgram sbpfV3Features false := by
      unfold prodProgram prodLoadRes; rw [hL]
    refine ⟨loaded, rfl, hLVer, hLEp, hLTxt, hLSz, hProgEq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hProgEq]; exact hPVer
    · rw [hProgEq]; exact hPVas
    · rw [hProgEq]; exact hPEp
    · rw [hProgEq]; exact hPTxt
    · rw [hProgEq]; exact verify_ok_of_fuel _ hPSz hVFuel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem prodProgramView_bytes_checked :
    checkProgramBytesLoaded prodProgramView 0 prodOptProg prodEntryCert [] prodEntryPc prodBlockPc = true := by
  unfold checkProgramBytesLoaded checkFuncBytesLoaded checkBlockBytesLoaded
  simp only [prodOptProg, prodEntryCert, prodOptEntry, List.zip_nil_left,
    List.all_cons, List.all_nil, Bool.and_true]
  simp only [checkStmtListBytesLoaded, checkStmtBytesLoaded, checkTermBytesLoaded,
    checkCondBranchBytesLoaded, checkEdgeBytesLoaded,
    emitStmt, emitConst64, loadVReg, storeVReg,
    emitParallelLocMoves_eq_pure, entryPrologueMoveArray, edgeMoveArray, getLoc,
    prodLocsMap_eq, locsMapOf_getD, Array.toList_map]
  decide +kernel

/-- Link 5: `ProgramBytesLoaded` holds for ANY `Svm.Program` `p` with `p.version = .v3`,
    `p.entryPc = 0`, and `p.text = prodTextWords` — covering BOTH `prodProgram` AND
    `loaded.toProgram f false` for EVERY flat `Svm.FeatureSet` `f` in `Svm.SlotBank`! -/
theorem prod_bytes_loaded_of_text {p : Svm.Program}
    (hVer : p.version = .v3) (hEp : p.entryPc = 0) (hTxt : p.text = prodTextWords) :
    ProgramBytesLoaded p 0 prodOptProg prodEntryCert [] prodEntryPc prodBlockPc :=
  programBytesLoaded_congr_prog hVer hEp.symm hTxt.symm
    (checkProgramBytesLoaded_sound prodProgramView_bytes_checked)

theorem prod_program_bytes_loaded :
    ProgramBytesLoaded prodProgram 0 prodOptProg prodEntryCert [] prodEntryPc prodBlockPc := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, hEp, hTxt, _⟩
  exact prod_bytes_loaded_of_text hVer hEp hTxt

/-- Empty syscall semantics: trivially refined by EVERY `Svm.SyscallHandler σ`! -/
def emptySyscallSem (σ : Type) : IRSyscallSem σ :=
  { call := fun _ _ _ _ => none }

theorem emptySyscallSem_refines_any {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ) :
    SyscallHandlerRefinesStatic p h (emptySyscallSem σ) where
  hash_eq := fun _ _ _ _ _ _ _ hc => by cases hc
  call_refines := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => by cases hc

end EquivAsymmetricSvm
