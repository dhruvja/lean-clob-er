/-
  EquivAsymmetricSvm.ProductionEndToEnd
  REAL PRODUCTION-PATH END-TO-END ELF VERIFICATION (`Examples.CertifiedCounter.entrypoint`):

  Composes the kernel-verified certificates from `ProductionCerts` (`certifyLoweredProg`,
  `validateOptProgram` across 36 pass steps, `validateProgramRefinement`, `Svm.Elf.load` +
  `Svm.verify = .ok ()`, `checkProgramBytesLoaded = true`) with:
  1. `prod_opt_always_terminates_and_monotonic`: `evalIRProg prodOptProg` ALWAYS terminates
     for EVERY arbitrary memory `mem` and `inputPtr`, and satisfies universal monotonicity &
     exact frame safety!
  2. `prod_solanaM_exact_equiv_on_1acc`: Exact kernel proof that the REAL `SolanaM` function
     `Examples.CertifiedCounter.entrypoint` refines BOTH `prodOptProg` AND (via
     `validateOptProgram_sound`) `prodRawProg` on EVERY 1-account Solana input buffer!
  3. `prod_elf_universal_exit_monotonicity`: End-to-end safety & monotonicity on the ACTUAL
     shipped 1,160-byte ELF running under `asymmetric-research/lean-svm`'s `Svm.run` for ANY
     `Svm.SyscallHandler` (including the real `Svm.syscallHandler` used by `Svm.executeTxn`)!
  4. `prod_elf_matches_solanaM_on_1acc`: On ANY 1-account Solana input buffer, the shipped
     1,160-byte ELF running under `Svm.run` produces the EXACT return code and EXACT final
     memory of `SolanaM.runEntry (Examples.CertifiedCounter.entrypoint inputPtr) s`!
  5. `prod_elf_fault_free_increment`: Explicit **non-partial fault-freedom** (`Svm.run ≠ .fault`,
     `Svm.run ≠ .gap`, `Svm.run = .exit`) on the ACTUAL shipped 1,160-byte ELF!

  Pure kernel Lean: 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Examples.CertifiedCounter
import EquivAsymmetricSvm.ProductionCerts
import EquivAsymmetricSvm.FaultFreedom

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.OptimizeProofs
open EquivAsymmetricSvm.ProductionArtifact

/-! ### 1. Exact Sign-Extension & Block-Lookup Helpers -/

private theorem u64_le_of_not_gt (a b : UInt64) (h : ¬ a > b) : a ≤ b := by
  apply UInt64.le_iff_toNat_le.mpr
  have hN : ¬ (b.toNat < a.toNat) := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  omega

private theorem sx16_0 : signExt16 0 = 0 := by decide
private theorem sx16_8 : signExt16 8 = 8 := by decide
private theorem sx16_9 : signExt16 9 = 9 := by decide
private theorem sx16_10 : signExt16 10 = 10 := by decide
private theorem sx16_16 : signExt16 16 = 16 := by decide
private theorem sx16_24 : signExt16 24 = 24 := by decide
private theorem sx16_48 : signExt16 48 = 48 := by decide
private theorem sx16_56 : signExt16 56 = 56 := by decide
private theorem sx16_64 : signExt16 64 = 64 := by decide
private theorem sx16_72 : signExt16 72 = 72 := by decide
private theorem sx16_80 : signExt16 80 = 80 := by decide
private theorem sx16_88 : signExt16 88 = 88 := by decide
private theorem sx16_96 : signExt16 96 = 96 := by decide

private theorem sx32_0 : signExt32 0 = 0 := by decide
private theorem sx32_1 : signExt32 1 = 1 := by decide
private theorem sx32_2 : signExt32 2 = 2 := by decide
private theorem sx32_8 : signExt32 8 = 8 := by decide
private theorem sx32_9 : signExt32 9 = 9 := by decide
private theorem sx32_16 : signExt32 16 = 16 := by decide
private theorem sx32_255 : signExt32 255 = 255 := by decide
private theorem sx32_10343 : signExt32 10343 = 10343 := by decide
private theorem sx32_m1 : signExt32 (-1 : Int32) = 0xFFFFFFFFFFFFFFFF := by decide
private theorem sx32_m8 : signExt32 (-8 : Int32) = 0xFFFFFFFFFFFFFFF8 := by decide

private theorem add64_eval (a b : UInt64) : evalBinOp .add64 a b = a + b := rfl
private theorem and64_eval (a b : UInt64) : evalBinOp .and64 a b = a &&& b := rfl
private theorem u64_add_zero (x : UInt64) : x + 0 = x := by simp
private theorem bindBP0 (s : IRState) : LowerProofs.bindBlockParams #[] #[] s = s := rfl
private theorem bindBP1 (p a : VReg) (s : IRState) :
    LowerProofs.bindBlockParams #[p] #[a] s = s.setVReg p (s.vregs a) := rfl
private theorem bindBP2 (p1 p2 a1 a2 : VReg) (s : IRState) :
    LowerProofs.bindBlockParams #[p1, p2] #[a1, a2] s =
      (s.setVReg p1 (s.vregs a1)).setVReg p2 (s.vregs a2) := rfl
private theorem arrSz0 : ((#[] : Array VReg).size == (#[] : Array VReg).size) = true := rfl
private theorem arrSz1 (a b : VReg) : ((#[a] : Array VReg).size == (#[b] : Array VReg).size) = true := rfl
private theorem arrSz2 (a b c d : VReg) : ((#[a, b] : Array VReg).size == (#[c, d] : Array VReg).size) = true := rfl
private theorem add64_ne_div64 : (BinOp.add64 == BinOp.div64) = false := rfl
private theorem add64_ne_mod64 : (BinOp.add64 == BinOp.mod64) = false := rfl
private theorem add64_ne_div32 : (BinOp.add64 == BinOp.div32) = false := rfl
private theorem add64_ne_mod32 : (BinOp.add64 == BinOp.mod32) = false := rfl
private theorem and64_ne_div64 : (BinOp.and64 == BinOp.div64) = false := rfl
private theorem and64_ne_mod64 : (BinOp.and64 == BinOp.mod64) = false := rfl
private theorem and64_ne_div32 : (BinOp.and64 == BinOp.div32) = false := rfl
private theorem and64_ne_mod32 : (BinOp.and64 == BinOp.mod32) = false := rfl
private theorem evalBinImm_add64 (a : UInt64) (imm : Int32) : evalBinImm .add64 a imm = a + signExt32 imm := rfl
private theorem evalBinImm_and64 (a : UInt64) (imm : Int32) : evalBinImm .and64 a imm = a &&& signExt32 imm := rfl

private theorem prodOpt_find_0 : findBlock? prodOptEntry.blocks.toList 0 = some
    { id := 0, params := #[], stmts := #[Stmt.load .b8 1 0 0], term := .brCmpImm .ult 1 1 1 #[] 2 #[] } := rfl
private theorem prodOpt_find_1 : findBlock? prodOptEntry.blocks.toList 1 = some
    { id := 1, params := #[], stmts := #[Stmt.constImm 4 47244640256], term := .ret 4 } := rfl
private theorem prodOpt_find_2 : findBlock? prodOptEntry.blocks.toList 2 = some
    { id := 2, params := #[], stmts := #[Stmt.binImm .add64 6 0 8, Stmt.load .b1 9 0 8],
      term := .brCmpImm .ne 9 255 4 #[] 5 #[] } := rfl
private theorem prodOpt_find_3 : findBlock? prodOptEntry.blocks.toList 3 = some
    { id := 3, params := #[8], stmts := #[], term := .jmp 6 #[] } := rfl
private theorem prodOpt_find_4 : findBlock? prodOptEntry.blocks.toList 4 = some
    { id := 4, params := #[], stmts := #[Stmt.binImm .add64 13 0 16], term := .jmp 3 #[13] } := rfl
private theorem prodOpt_find_5 : findBlock? prodOptEntry.blocks.toList 5 = some
    { id := 5, params := #[], stmts := #[Stmt.load .b8 17 0 88, Stmt.binImm .add64 19 17 10343,
      Stmt.binImm .and64 21 19 (-8), Stmt.binOp .add64 22 6 21], term := .jmp 3 #[22] } := rfl
private theorem prodOpt_find_6 : findBlock? prodOptEntry.blocks.toList 6 = some
    { id := 6, params := #[], stmts := #[Stmt.binImm .add64 24 1 (-1)], term := .jmp 8 #[8, 24] } := rfl
private theorem prodOpt_find_8 : findBlock? prodOptEntry.blocks.toList 8 = some
    { id := 8, params := #[25, 26], stmts := #[], term := .brCmpImm .ne 26 0 10 #[] 17 #[] } := rfl
private theorem prodOpt_find_10 : findBlock? prodOptEntry.blocks.toList 10 = some
    { id := 10, params := #[], stmts := #[Stmt.load .b1 33 25 0], term := .brCmpImm .ne 33 255 13 #[] 14 #[] } := rfl
private theorem prodOpt_find_12 : findBlock? prodOptEntry.blocks.toList 12 = some
    { id := 12, params := #[32], stmts := #[], term := .jmp 15 #[] } := rfl
private theorem prodOpt_find_13 : findBlock? prodOptEntry.blocks.toList 13 = some
    { id := 13, params := #[], stmts := #[Stmt.binImm .add64 37 25 8], term := .jmp 12 #[37] } := rfl
private theorem prodOpt_find_14 : findBlock? prodOptEntry.blocks.toList 14 = some
    { id := 14, params := #[], stmts := #[Stmt.load .b8 41 25 80, Stmt.binImm .add64 43 41 10343,
      Stmt.binImm .and64 45 43 (-8), Stmt.binOp .add64 46 25 45], term := .jmp 12 #[46] } := rfl
private theorem prodOpt_find_15 : findBlock? prodOptEntry.blocks.toList 15 = some
    { id := 15, params := #[], stmts := #[Stmt.binImm .add64 49 26 (-1)], term := .jmp 8 #[32, 49] } := rfl
private theorem prodOpt_find_17 : findBlock? prodOptEntry.blocks.toList 17 = some
    { id := 17, params := #[], stmts := #[Stmt.load .b8 51 25 0, Stmt.load .b1 54 0 10],
      term := .brCmpImm .ne 54 0 19 #[] 20 #[] } := rfl
private theorem prodOpt_find_19 : findBlock? prodOptEntry.blocks.toList 19 = some
    { id := 19, params := #[], stmts := #[Stmt.binImm .add64 57 25 8, Stmt.binOp .add64 58 57 51,
      Stmt.load .b8 63 0 48, Stmt.load .b8 64 58 0, Stmt.cmp .eq 65 63 64],
      term := .brCmp .ne 63 64 22 #[] 23 #[] } := rfl
private theorem prodOpt_find_20 : findBlock? prodOptEntry.blocks.toList 20 = some
    { id := 20, params := #[], stmts := #[Stmt.constImm 120 17179869184], term := .ret 120 } := rfl
private theorem prodOpt_find_21 : findBlock? prodOptEntry.blocks.toList 21 = some
    { id := 21, params := #[62], stmts := #[], term := .jmp 28 #[] } := rfl
private theorem prodOpt_find_22 : findBlock? prodOptEntry.blocks.toList 22 = some
    { id := 22, params := #[], stmts := #[], term := .jmp 21 #[65] } := rfl
private theorem prodOpt_find_23 : findBlock? prodOptEntry.blocks.toList 23 = some
    { id := 23, params := #[], stmts := #[Stmt.load .b8 69 0 56, Stmt.load .b8 71 58 8, Stmt.constImm 72 0],
      term := .brCmp .ne 69 71 24 #[] 25 #[] } := rfl
private theorem prodOpt_find_24 : findBlock? prodOptEntry.blocks.toList 24 = some
    { id := 24, params := #[], stmts := #[], term := .jmp 21 #[72] } := rfl
private theorem prodOpt_find_25 : findBlock? prodOptEntry.blocks.toList 25 = some
    { id := 25, params := #[], stmts := #[Stmt.load .b8 77 0 64, Stmt.load .b8 79 58 16],
      term := .brCmp .ne 77 79 26 #[] 27 #[] } := rfl
private theorem prodOpt_find_26 : findBlock? prodOptEntry.blocks.toList 26 = some
    { id := 26, params := #[], stmts := #[], term := .jmp 21 #[72] } := rfl
private theorem prodOpt_find_27 : findBlock? prodOptEntry.blocks.toList 27 = some
    { id := 27, params := #[], stmts := #[Stmt.load .b8 84 0 72, Stmt.load .b8 86 58 24, Stmt.cmp .eq 87 84 86],
      term := .jmp 21 #[87] } := rfl
private theorem prodOpt_find_28 : findBlock? prodOptEntry.blocks.toList 28 = some
    { id := 28, params := #[], stmts := #[], term := .brCmpImm .eq 62 0 30 #[] 31 #[] } := rfl
private theorem prodOpt_find_30 : findBlock? prodOptEntry.blocks.toList 30 = some
    { id := 30, params := #[], stmts := #[Stmt.constImm 89 77309411328], term := .ret 89 } := rfl
private theorem prodOpt_find_31 : findBlock? prodOptEntry.blocks.toList 31 = some
    { id := 31, params := #[], stmts := #[Stmt.load .b8 92 0 88], term := .brCmpImm .ne 92 8 20 #[] 33 #[] } := rfl
private theorem prodOpt_find_33 : findBlock? prodOptEntry.blocks.toList 33 = some
    { id := 33, params := #[], stmts := #[Stmt.constImm 96 12884901888], term := .brCmpImm .ult 51 1 56 #[96] 35 #[] } := rfl
private theorem prodOpt_find_35 : findBlock? prodOptEntry.blocks.toList 35 = some
    { id := 35, params := #[], stmts := #[Stmt.load .b1 97 25 8], term := .brCmpImm .ne 97 1 36 #[] 37 #[] } := rfl
private theorem prodOpt_find_36 : findBlock? prodOptEntry.blocks.toList 36 = some
    { id := 36, params := #[], stmts := #[], term := .brCmpImm .ne 97 2 56 #[96] 39 #[] } := rfl
private theorem prodOpt_find_37 : findBlock? prodOptEntry.blocks.toList 37 = some
    { id := 37, params := #[], stmts := #[Stmt.load .b8 115 0 96, Stmt.binImm .add64 116 115 1],
      term := .brCmp .ugt 115 116 42 #[] 45 #[] } := rfl
private theorem prodOpt_find_39 : findBlock? prodOptEntry.blocks.toList 39 = some
    { id := 39, params := #[], stmts := #[], term := .brCmpImm .ult 51 9 56 #[96] 41 #[] } := rfl
private theorem prodOpt_find_41 : findBlock? prodOptEntry.blocks.toList 41 = some
    { id := 41, params := #[], stmts := #[Stmt.load .b8 105 25 9, Stmt.load .b8 108 0 96,
      Stmt.binOp .add64 109 108 105], term := .brCmp .ugt 108 109 42 #[] 43 #[] } := rfl
private theorem prodOpt_find_42 : findBlock? prodOptEntry.blocks.toList 42 = some
    { id := 42, params := #[], stmts := #[Stmt.constImm 111 103079215104], term := .ret 111 } := rfl
private theorem prodOpt_find_43 : findBlock? prodOptEntry.blocks.toList 43 = some
    { id := 43, params := #[], stmts := #[Stmt.store .b8 0 96 109, Stmt.constImm 112 0], term := .ret 112 } := rfl
private theorem prodOpt_find_45 : findBlock? prodOptEntry.blocks.toList 45 = some
    { id := 45, params := #[], stmts := #[Stmt.store .b8 0 96 116, Stmt.constImm 119 0], term := .ret 119 } := rfl
private theorem prodOpt_find_56 : findBlock? prodOptEntry.blocks.toList 56 = some
    { id := 56, params := #[131], stmts := #[], term := .ret 131 } := rfl

/-! ### 2. Exact Semantic Function for `bb17` (Shared by BOTH Universal Monotonicity AND `SolanaM` Equivalence!) -/

/-- Pure closed-form semantics of `prodOptEntry` starting from `bb17` (`ixLenPtr = st.vregs 25`,
    `inputPtr = st.vregs 0`, `mem = st.mem`). -/
def prodOptFrom17Spec (inputPtr ixLenPtr : UInt64) (mem : UInt64 → UInt8) : UInt64 × (UInt64 → UInt8) :=
  let ixLen := loadBytes mem ixLenPtr .b8
  let writable := loadBytes mem (inputPtr + 10) .b1
  if writable ≠ 0 then
    let progId := (ixLenPtr + 8) + ixLen
    let owned :=
      (loadBytes mem (inputPtr + 48) .b8 == loadBytes mem progId .b8) &&
      (loadBytes mem (inputPtr + 56) .b8 == loadBytes mem (progId + 8) .b8) &&
      (loadBytes mem (inputPtr + 64) .b8 == loadBytes mem (progId + 16) .b8) &&
      (loadBytes mem (inputPtr + 72) .b8 == loadBytes mem (progId + 24) .b8)
    if !owned then (77309411328, mem)
    else if loadBytes mem (inputPtr + 88) .b8 ≠ 8 then (17179869184, mem)
    else if ixLen < 1 then (12884901888, mem)
    else
      let op := loadBytes mem (ixLenPtr + 8) .b1
      if op == 1 then
        let cur := loadBytes mem (inputPtr + 96) .b8
        let next := cur + 1
        if cur > next then (103079215104, mem)
        else (0, storeBytes mem (inputPtr + 96) .b8 next)
      else if op == 2 then
        if ixLen < 9 then (12884901888, mem)
        else
          let delta := loadBytes mem (ixLenPtr + 9) .b8
          let cur := loadBytes mem (inputPtr + 96) .b8
          let next := cur + delta
          if cur > next then (103079215104, mem)
          else (0, storeBytes mem (inputPtr + 96) .b8 next)
      else (12884901888, mem)
  else (17179869184, mem)

/-- **Universal Monotonicity & Frame Safety of `prodOptFrom17Spec`**: -/
theorem prodOptFrom17Spec_monotonic (inputPtr ixLenPtr : UInt64) (mem : UInt64 → UInt8) :
    let (rv, mem') := prodOptFrom17Spec inputPtr ixLenPtr mem
    (rv ≠ 0 ∧ mem' = mem) ∨
    (rv = 0 ∧ ∃ newVal : UInt64,
       loadBytes mem (inputPtr + 96) .b8 ≤ newVal ∧
       mem' = storeBytes mem (inputPtr + 96) .b8 newVal) := by
  unfold prodOptFrom17Spec
  dsimp only
  split
  · split
    · exact Or.inl ⟨by dsimp; decide, rfl⟩
    · split
      · exact Or.inl ⟨by dsimp; decide, rfl⟩
      · split
        · exact Or.inl ⟨by dsimp; decide, rfl⟩
        · split
          · split
            · exact Or.inl ⟨by dsimp; decide, rfl⟩
            · rename_i hNotGt
              exact Or.inr ⟨rfl, _, u64_le_of_not_gt _ _ hNotGt, rfl⟩
          · split
            · split
              · exact Or.inl ⟨by dsimp; decide, rfl⟩
              · split
                · exact Or.inl ⟨by dsimp; decide, rfl⟩
                · rename_i hNotGt
                  exact Or.inr ⟨rfl, _, u64_le_of_not_gt _ _ hNotGt, rfl⟩
            · exact Or.inl ⟨by dsimp; decide, rfl⟩
  · exact Or.inl ⟨by dsimp; decide, rfl⟩

/-- Exact execution of `prodOptEntry` from `bb17`: ALWAYS halts and equals `prodOptFrom17Spec`! -/
theorem prodOpt_exec_from_17 {σ : Type} (sys : IRSyscallSem σ)
    (inputPtr : UInt64) (mem : UInt64 → UInt8) (st : IRState) (env : σ)
    (hV0 : st.vregs 0 = inputPtr) (hMem : st.mem = mem) :
    ∃ f : Nat,
      evalIRProgBlocks prodOptProg sys prodOptEntry f 17 st env =
        .halted (prodOptFrom17Spec inputPtr (st.vregs 25) mem).1
                (prodOptFrom17Spec inputPtr (st.vregs 25) mem).2 env := by
  let ixLenPtr := st.vregs 25
  let ixLen := loadBytes mem ixLenPtr .b8
  let progId := (ixLenPtr + 8) + ixLen
  -- Helpers for terminal/error blocks
  have h56 : ∀ (s : IRState) (rv : UInt64), s.vregs 131 = rv → s.mem = mem →
      evalIRProgBlocks prodOptProg sys prodOptEntry 1 56 s env = .halted rv mem env := by
    intro s rv hrv hm; unfold evalIRProgBlocks; rw [prodOpt_find_56]
    simp only [evalIRProgBlocks.evalIRProgStmts, evalIRTerm, hrv, hm]
  have h42 : ∀ (s : IRState), s.mem = mem →
      evalIRProgBlocks prodOptProg sys prodOptEntry 1 42 s env = .halted 103079215104 mem env := by
    intro s hm; unfold evalIRProgBlocks; rw [prodOpt_find_42]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg, hm]
  have h20 : ∀ (s : IRState), s.mem = mem →
      evalIRProgBlocks prodOptProg sys prodOptEntry 1 20 s env = .halted 17179869184 mem env := by
    intro s hm; unfold evalIRProgBlocks; rw [prodOpt_find_20]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg, hm]
  have h30 : ∀ (s : IRState), s.mem = mem →
      evalIRProgBlocks prodOptProg sys prodOptEntry 1 30 s env = .halted 77309411328 mem env := by
    intro s hm; unfold evalIRProgBlocks; rw [prodOpt_find_30]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg, hm]
  have h43 : ∀ (s : IRState), s.vregs 0 = inputPtr → s.mem = mem →
      evalIRProgBlocks prodOptProg sys prodOptEntry 1 43 s env =
        .halted 0 (storeBytes mem (inputPtr + 96) .b8 (s.vregs 109)) env := by
    intro s hv0 hm; unfold evalIRProgBlocks; rw [prodOpt_find_43]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg, IRState.setMem,
          sx16_96, hv0, hm]
  have h45 : ∀ (s : IRState), s.vregs 0 = inputPtr → s.mem = mem →
      evalIRProgBlocks prodOptProg sys prodOptEntry 1 45 s env =
        .halted 0 (storeBytes mem (inputPtr + 96) .b8 (s.vregs 116)) env := by
    intro s hv0 hm; unfold evalIRProgBlocks; rw [prodOpt_find_45]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg, IRState.setMem,
          sx16_96, hv0, hm]
  -- Helper from `bb21` once `s.vregs 62 = if owned then 1 else 0`
  have h21 : ∀ (s : IRState), s.vregs 0 = inputPtr → s.vregs 25 = ixLenPtr →
      s.vregs 51 = ixLen → s.mem = mem →
      s.vregs 62 = (if (loadBytes mem (inputPtr + 48) .b8 == loadBytes mem progId .b8) &&
                       (loadBytes mem (inputPtr + 56) .b8 == loadBytes mem (progId + 8) .b8) &&
                       (loadBytes mem (inputPtr + 64) .b8 == loadBytes mem (progId + 16) .b8) &&
                       (loadBytes mem (inputPtr + 72) .b8 == loadBytes mem (progId + 24) .b8)
                    then 1 else 0) →
      ∃ f, evalIRProgBlocks prodOptProg sys prodOptEntry f 21 s env =
        .halted (let owned := (loadBytes mem (inputPtr + 48) .b8 == loadBytes mem progId .b8) &&
                              (loadBytes mem (inputPtr + 56) .b8 == loadBytes mem (progId + 8) .b8) &&
                              (loadBytes mem (inputPtr + 64) .b8 == loadBytes mem (progId + 16) .b8) &&
                              (loadBytes mem (inputPtr + 72) .b8 == loadBytes mem (progId + 24) .b8)
                 if !owned then (77309411328, mem)
                 else if loadBytes mem (inputPtr + 88) .b8 ≠ 8 then (17179869184, mem)
                 else if ixLen < 1 then (12884901888, mem)
                 else
                   let op := loadBytes mem (ixLenPtr + 8) .b1
                   if op == 1 then
                     let cur := loadBytes mem (inputPtr + 96) .b8
                     let next := cur + 1
                     if cur > next then (103079215104, mem)
                     else (0, storeBytes mem (inputPtr + 96) .b8 next)
                   else if op == 2 then
                     if ixLen < 9 then (12884901888, mem)
                     else
                       let delta := loadBytes mem (ixLenPtr + 9) .b8
                       let cur := loadBytes mem (inputPtr + 96) .b8
                       let next := cur + delta
                       if cur > next then (103079215104, mem)
                       else (0, storeBytes mem (inputPtr + 96) .b8 next)
                   else (12884901888, mem)).1
                ((let owned := (loadBytes mem (inputPtr + 48) .b8 == loadBytes mem progId .b8) &&
                              (loadBytes mem (inputPtr + 56) .b8 == loadBytes mem (progId + 8) .b8) &&
                              (loadBytes mem (inputPtr + 64) .b8 == loadBytes mem (progId + 16) .b8) &&
                              (loadBytes mem (inputPtr + 72) .b8 == loadBytes mem (progId + 24) .b8)
                 if !owned then (77309411328, mem)
                 else if loadBytes mem (inputPtr + 88) .b8 ≠ 8 then (17179869184, mem)
                 else if ixLen < 1 then (12884901888, mem)
                 else
                   let op := loadBytes mem (ixLenPtr + 8) .b1
                   if op == 1 then
                     let cur := loadBytes mem (inputPtr + 96) .b8
                     let next := cur + 1
                     if cur > next then (103079215104, mem)
                     else (0, storeBytes mem (inputPtr + 96) .b8 next)
                   else if op == 2 then
                     if ixLen < 9 then (12884901888, mem)
                     else
                       let delta := loadBytes mem (ixLenPtr + 9) .b8
                       let cur := loadBytes mem (inputPtr + 96) .b8
                       let next := cur + delta
                       if cur > next then (103079215104, mem)
                       else (0, storeBytes mem (inputPtr + 96) .b8 next)
                   else (12884901888, mem)) : UInt64 × (UInt64 → UInt8)).2 env := by
    intro s hv0 hv25 hv51 hm hv62
    generalize hOwnDef : ((loadBytes mem (inputPtr + 48) .b8 == loadBytes mem progId .b8) &&
                          (loadBytes mem (inputPtr + 56) .b8 == loadBytes mem (progId + 8) .b8) &&
                          (loadBytes mem (inputPtr + 64) .b8 == loadBytes mem (progId + 16) .b8) &&
                          (loadBytes mem (inputPtr + 72) .b8 == loadBytes mem (progId + 24) .b8)) = owned at hv62 ⊢
    cases owned with
    | false =>
      have hZ : s.vregs 62 = 0 := by simpa using hv62
      refine ⟨3, ?_⟩
      unfold evalIRProgBlocks; rw [prodOpt_find_21]
      simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
        bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_28]
      simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hZ,
        beq_self_eq_true, ↓reduceIte, prodOpt_find_30, bindBP0]
      exact h30 s hm
    | true =>
      have hOne : s.vregs 62 = 1 := by simpa using hv62
      have hNZ : (s.vregs 62 == 0) = false := by rw [hOne]; rfl
      by_cases hDL : loadBytes mem (inputPtr + 88) .b8 ≠ 8
      · refine ⟨4, ?_⟩
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        unfold evalIRProgBlocks; rw [prodOpt_find_21]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_28]
        simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
          Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_31]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, ne_eq, hDL,
          ↓reduceIte, prodOpt_find_20, bindBP0]
        exact h20 _ rfl
      · by_cases hIx1 : ixLen < 1
        · refine ⟨5, ?_⟩
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1]
          unfold evalIRProgBlocks; rw [prodOpt_find_21]
          simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
            bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_28]
          simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
            Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_31]
          simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
            ↓reduceIte, prodOpt_find_33, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_33]
          simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx32_1, IRState.setVReg, hv51, decide_eq_true hIx1, ↓reduceIte, prodOpt_find_56,
            bindBP1]
          exact h56 _ _ rfl rfl
        · by_cases hOp1 : loadBytes mem (ixLenPtr + 8) .b1 = 1
          · by_cases hOv : loadBytes mem (inputPtr + 96) .b8 > loadBytes mem (inputPtr + 96) .b8 + 1
            · refine ⟨7, ?_⟩
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1, hOp1, beq_self_eq_true, hOv]
              unfold evalIRProgBlocks; rw [prodOpt_find_21]
              simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
                bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_28]
              simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
                Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_31]
              simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
                ↓reduceIte, prodOpt_find_33, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_33]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx32_1, IRState.setVReg, hv51, decide_eq_false hIx1, Bool.false_eq_true, ↓reduceIte,
                prodOpt_find_35, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_35]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_8, sx32_1, IRState.setVReg, hv25, hOp1, bne_self_eq_false, Bool.false_eq_true,
                ↓reduceIte, prodOpt_find_37, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_37]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_96, sx32_1, IRState.setVReg, hv0, decide_eq_true hOv, ↓reduceIte,
                prodOpt_find_42, bindBP0]
              exact h42 _ rfl
            · refine ⟨7, ?_⟩
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1, hOp1, beq_self_eq_true, hOv]
              unfold evalIRProgBlocks; rw [prodOpt_find_21]
              simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
                bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_28]
              simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
                Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_31]
              simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
                ↓reduceIte, prodOpt_find_33, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_33]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx32_1, IRState.setVReg, hv51, decide_eq_false hIx1, Bool.false_eq_true, ↓reduceIte,
                prodOpt_find_35, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_35]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_8, sx32_1, IRState.setVReg, hv25, hOp1, bne_self_eq_false, Bool.false_eq_true,
                ↓reduceIte, prodOpt_find_37, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_37]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_96, sx32_1, IRState.setVReg, hv0, decide_eq_false hOv,
                Bool.false_eq_true, ↓reduceIte, prodOpt_find_45, bindBP0]
              exact h45 _ (by simpa [IRState.setVReg] using hv0) rfl
          · by_cases hOp2 : loadBytes mem (ixLenPtr + 8) .b1 = 2
            · by_cases hIx9 : ixLen < 9
              · refine ⟨8, ?_⟩
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1,
                  hOp2, beq_self_eq_true, hIx9]
                unfold evalIRProgBlocks; rw [prodOpt_find_21]
                simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
                  bindBP0]
                unfold evalIRProgBlocks; rw [prodOpt_find_28]
                simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
                  Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
                unfold evalIRProgBlocks; rw [prodOpt_find_31]
                simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                  sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
                  ↓reduceIte, prodOpt_find_33, bindBP0]
                unfold evalIRProgBlocks; rw [prodOpt_find_33]
                simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                  sx32_1, IRState.setVReg, hv51, decide_eq_false hIx1, Bool.false_eq_true, ↓reduceIte,
                  prodOpt_find_35, bindBP0]
                unfold evalIRProgBlocks; rw [prodOpt_find_35]
                simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                  sx16_8, sx32_1, IRState.setVReg, hv25, bne_iff_ne, ne_eq, hOp1,
                  ↓reduceIte, prodOpt_find_36, bindBP0]
                unfold evalIRProgBlocks; rw [prodOpt_find_36]
                simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_2,
                  hOp2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  prodOpt_find_39, bindBP0]
                unfold evalIRProgBlocks; rw [prodOpt_find_39]
                simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_9,
                  IRState.setVReg, hv51, decide_eq_true hIx9, ↓reduceIte, prodOpt_find_56,
                  bindBP1]
                exact h56 _ _ rfl rfl
              · by_cases hOv : loadBytes mem (inputPtr + 96) .b8 >
                    loadBytes mem (inputPtr + 96) .b8 + loadBytes mem (ixLenPtr + 9) .b8
                · refine ⟨9, ?_⟩
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1,
                    hOp2, beq_self_eq_true, hIx9, hOv]
                  unfold evalIRProgBlocks; rw [prodOpt_find_21]
                  simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
                    bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_28]
                  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
                    Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_31]
                  simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
                    ↓reduceIte, prodOpt_find_33, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_33]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    sx32_1, IRState.setVReg, hv51, decide_eq_false hIx1, Bool.false_eq_true, ↓reduceIte,
                    prodOpt_find_35, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_35]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    sx16_8, sx32_1, IRState.setVReg, hv25, bne_iff_ne, ne_eq, hOp1,
                    ↓reduceIte, prodOpt_find_36, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_36]
                  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_2,
                    hOp2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                    prodOpt_find_39, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_39]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_9,
                    hv51, decide_eq_false hIx9, Bool.false_eq_true, ↓reduceIte,
                    prodOpt_find_41, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_41]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    add64_eval, sx16_9, sx16_96, IRState.setVReg, hv0, hv25, decide_eq_true hOv,
                    ↓reduceIte, prodOpt_find_42, bindBP0]
                  exact h42 _ rfl
                · refine ⟨9, ?_⟩
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1,
                    hOp2, beq_self_eq_true, hIx9, hOv]
                  unfold evalIRProgBlocks; rw [prodOpt_find_21]
                  simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
                    bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_28]
                  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
                    Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_31]
                  simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
                    ↓reduceIte, prodOpt_find_33, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_33]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    sx32_1, IRState.setVReg, hv51, decide_eq_false hIx1, Bool.false_eq_true, ↓reduceIte,
                    prodOpt_find_35, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_35]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    sx16_8, sx32_1, IRState.setVReg, hv25, bne_iff_ne, ne_eq, hOp1,
                    ↓reduceIte, prodOpt_find_36, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_36]
                  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_2,
                    hOp2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                    prodOpt_find_39, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_39]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_9,
                    hv51, decide_eq_false hIx9, Bool.false_eq_true, ↓reduceIte,
                    prodOpt_find_41, bindBP0]
                  unfold evalIRProgBlocks; rw [prodOpt_find_41]
                  simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                    add64_eval, sx16_9, sx16_96, IRState.setVReg, hv0, hv25, decide_eq_false hOv,
                    Bool.false_eq_true, ↓reduceIte, prodOpt_find_43, bindBP0]
                  exact h43 _ (by simpa [IRState.setVReg] using hv0) rfl
            · refine ⟨7, ?_⟩
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDL, hIx1,
                beq_false_of_ne hOp1, beq_false_of_ne hOp2]
              unfold evalIRProgBlocks; rw [prodOpt_find_21]
              simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_28,
                bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_28]
              simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hNZ,
                Bool.false_eq_true, ↓reduceIte, prodOpt_find_31, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_31]
              simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_88, sx32_8, IRState.setVReg, hv0, hm, bne_iff_ne, hDL,
                ↓reduceIte, prodOpt_find_33, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_33]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx32_1, IRState.setVReg, hv51, decide_eq_false hIx1, Bool.false_eq_true, ↓reduceIte,
                prodOpt_find_35, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_35]
              simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
                sx16_8, sx32_1, IRState.setVReg, hv25, bne_iff_ne, ne_eq, hOp1,
                ↓reduceIte, prodOpt_find_36, bindBP0]
              unfold evalIRProgBlocks; rw [prodOpt_find_36]
              simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_2,
                IRState.setVReg, bne_iff_ne, ne_eq, hOp2, ↓reduceIte,
                prodOpt_find_56, bindBP1]
              exact h56 _ _ rfl rfl
  -- Now step `bb17 → bb19 → bb23 → bb25 → bb27 → bb21`!
  unfold prodOptFrom17Spec
  dsimp only
  by_cases hWr : loadBytes mem (inputPtr + 10) .b1 ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hWr)]
    by_cases hO0 : loadBytes mem (inputPtr + 48) .b8 ≠ loadBytes mem progId .b8
    · let s17 := (st.setVReg 51 ixLen).setVReg 54 (loadBytes mem (inputPtr + 10) .b1)
      let s19 := (((((s17.setVReg 57 (ixLenPtr + 8)).setVReg 58 progId).setVReg 63
        (loadBytes mem (inputPtr + 48) .b8)).setVReg 64 (loadBytes mem progId .b8)).setVReg 65 0)
      rcases h21 (s19.setVReg 62 0) (by simp [s19, s17, IRState.setVReg, hV0])
          (by simp [s19, s17, IRState.setVReg, ixLenPtr]) (by simp [s19, s17, IRState.setVReg])
          (by simp [s19, s17, IRState.setVReg, hMem]) (by simp [s19, IRState.setVReg, beq_false_of_ne hO0]) with ⟨f, hRun⟩
      refine ⟨f + 3, ?_⟩
      unfold evalIRProgBlocks; rw [prodOpt_find_17]
      simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        sx16_0, sx16_10, sx32_0, IRState.setVReg, hV0, hMem, bne_iff_ne, ne_eq, hWr,
        ↓reduceIte, prodOpt_find_19, bindBP0,
        u64_add_zero]
      unfold evalIRProgBlocks; rw [prodOpt_find_19]
      simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        add64_eval, sx16_0, sx16_48, sx32_8, IRState.setVReg, hV0, u64_add_zero,
        progId, ixLen, ixLenPtr, beq_false_of_ne hO0, bne_iff_ne, ne_eq, hO0, Bool.false_eq_true, ↓reduceIte,
        prodOpt_find_22, bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_22]
      simp only [arrSz1, beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_21,
        bindBP1]
      simpa [s19, s17, ixLenPtr, ixLen, progId, IRState.setVReg, hMem, hO0] using hRun
    · have hO0Eq : loadBytes mem (inputPtr + 48) .b8 = loadBytes mem progId .b8 := Classical.not_not.mp hO0
      let s17 := (st.setVReg 51 ixLen).setVReg 54 (loadBytes mem (inputPtr + 10) .b1)
      let s19 := (((((s17.setVReg 57 (ixLenPtr + 8)).setVReg 58 progId).setVReg 63
        (loadBytes mem (inputPtr + 48) .b8)).setVReg 64 (loadBytes mem progId .b8)).setVReg 65 1)
      by_cases hO1 : loadBytes mem (inputPtr + 56) .b8 ≠ loadBytes mem (progId + 8) .b8
      · let s23 := (((s19.setVReg 69 (loadBytes mem (inputPtr + 56) .b8)).setVReg 71
          (loadBytes mem (progId + 8) .b8)).setVReg 72 0)
        rcases h21 (s23.setVReg 62 0) (by simp [s23, s19, s17, IRState.setVReg, hV0])
            (by simp [s23, s19, s17, IRState.setVReg, ixLenPtr]) (by simp [s23, s19, s17, IRState.setVReg])
            (by simp [s23, s19, s17, IRState.setVReg, hMem])
            (by simp [s23, IRState.setVReg, hO0Eq, beq_false_of_ne hO1]) with ⟨f, hRun⟩
        refine ⟨f + 4, ?_⟩
        unfold evalIRProgBlocks; rw [prodOpt_find_17]
        simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx16_10, sx32_0, IRState.setVReg, hV0, hMem, bne_iff_ne, ne_eq, hWr,
          ↓reduceIte, prodOpt_find_19, bindBP0,
          u64_add_zero]
        unfold evalIRProgBlocks; rw [prodOpt_find_19]
        simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          add64_eval, sx16_0, sx16_48, sx32_8, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, u64_add_zero, hO0Eq,
          beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          prodOpt_find_23, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_23]
        simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_8, sx16_56, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, bne_iff_ne, ne_eq, hO1,
          ↓reduceIte, prodOpt_find_24, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_24]
        simp only [arrSz1, beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_21,
          bindBP1]
        simpa [s23, s19, s17, ixLenPtr, ixLen, progId, hO0Eq, IRState.setVReg, hMem, hO1] using hRun
      · have hO1Eq : loadBytes mem (inputPtr + 56) .b8 = loadBytes mem (progId + 8) .b8 := Classical.not_not.mp hO1
        let s23 := (((s19.setVReg 69 (loadBytes mem (inputPtr + 56) .b8)).setVReg 71
          (loadBytes mem (progId + 8) .b8)).setVReg 72 0)
        by_cases hO2 : loadBytes mem (inputPtr + 64) .b8 ≠ loadBytes mem (progId + 16) .b8
        · let s25 := ((s23.setVReg 77 (loadBytes mem (inputPtr + 64) .b8)).setVReg 79
            (loadBytes mem (progId + 16) .b8))
          rcases h21 (s25.setVReg 62 0) (by simp [s25, s23, s19, s17, IRState.setVReg, hV0])
              (by simp [s25, s23, s19, s17, IRState.setVReg, ixLenPtr]) (by simp [s25, s23, s19, s17, IRState.setVReg])
              (by simp [s25, s23, s19, s17, IRState.setVReg, hMem])
              (by simp [s25, IRState.setVReg, hO0Eq, hO1Eq, beq_false_of_ne hO2]) with ⟨f, hRun⟩
          refine ⟨f + 5, ?_⟩
          unfold evalIRProgBlocks; rw [prodOpt_find_17]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_0, sx16_10, sx32_0, IRState.setVReg, hV0, hMem, bne_iff_ne, ne_eq, hWr,
            ↓reduceIte, prodOpt_find_19, bindBP0,
            u64_add_zero]
          unfold evalIRProgBlocks; rw [prodOpt_find_19]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            add64_eval, sx16_0, sx16_48, sx32_8, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, u64_add_zero, hO0Eq,
            beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            prodOpt_find_23, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_23]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_8, sx16_56, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, hO1Eq, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, prodOpt_find_25, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_25]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_16, sx16_64, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, bne_iff_ne, ne_eq, hO2,
            ↓reduceIte, prodOpt_find_26, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_26]
          simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_21,
            bindBP1]
          simpa [s25, s23, s19, s17, ixLenPtr, ixLen, progId, hO0Eq, hO1Eq, IRState.setVReg, hMem, hO2] using hRun
        · have hO2Eq : loadBytes mem (inputPtr + 64) .b8 = loadBytes mem (progId + 16) .b8 := Classical.not_not.mp hO2
          let s25 := ((s23.setVReg 77 (loadBytes mem (inputPtr + 64) .b8)).setVReg 79
            (loadBytes mem (progId + 16) .b8))
          let v87 : UInt64 := if loadBytes mem (inputPtr + 72) .b8 == loadBytes mem (progId + 24) .b8 then 1 else 0
          let s27 := (((s25.setVReg 84 (loadBytes mem (inputPtr + 72) .b8)).setVReg 86
            (loadBytes mem (progId + 24) .b8)).setVReg 87 v87)
          rcases h21 (s27.setVReg 62 v87) (by simp [s27, s25, s23, s19, s17, IRState.setVReg, hV0])
              (by simp [s27, s25, s23, s19, s17, IRState.setVReg, ixLenPtr]) (by simp [s27, s25, s23, s19, s17, IRState.setVReg])
              (by simp [s27, s25, s23, s19, s17, IRState.setVReg, hMem])
              (by simp [s27, v87, IRState.setVReg, hO0Eq, hO1Eq, hO2Eq]) with ⟨f, hRun⟩
          refine ⟨f + 5, ?_⟩
          unfold evalIRProgBlocks; rw [prodOpt_find_17]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_0, sx16_10, sx32_0, IRState.setVReg, hV0, hMem, bne_iff_ne, ne_eq, hWr,
            ↓reduceIte, prodOpt_find_19, bindBP0,
            u64_add_zero]
          unfold evalIRProgBlocks; rw [prodOpt_find_19]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            add64_eval, sx16_0, sx16_48, sx32_8, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, u64_add_zero, hO0Eq,
            beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            prodOpt_find_23, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_23]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_8, sx16_56, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, hO1Eq, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, prodOpt_find_25, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_25]
          simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_16, sx16_64, IRState.setVReg, hV0, progId, ixLen, ixLenPtr, hO2Eq, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, prodOpt_find_27, bindBP0]
          unfold evalIRProgBlocks; rw [prodOpt_find_27]
          simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
            sx16_24, sx16_72, IRState.setVReg, hV0, prodOpt_find_21,
            bindBP1]
          simpa [s27, s25, s23, s19, s17, v87, ixLenPtr, ixLen, progId, hO0Eq, hO1Eq, hO2Eq, IRState.setVReg, hMem] using hRun
  · simp only [hWr, ↓reduceIte]
    refine ⟨2, ?_⟩
    unfold evalIRProgBlocks; rw [prodOpt_find_17]
    simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
      sx16_0, sx16_10, sx32_0, IRState.setVReg, hV0, hMem, bne_iff_ne, hWr,
      Bool.false_eq_true, ↓reduceIte, prodOpt_find_20, bindBP0, u64_add_zero]
    exact h20 _ rfl

/-! ### 3. Link 6a: Universal Total Termination & Monotonicity of `prodOptProg` (ALL Inputs!) -/

theorem prod_opt_always_terminates_and_monotonic {σ : Type} (sys : IRSyscallSem σ)
    (inputPtr : UInt64) (mem : UInt64 → UInt8) (sp ro : UInt64) (env : σ) :
    ∃ (fuel : Nat) (rv : UInt64) (mem' : UInt64 → UInt8),
      evalIRProg prodOptProg sys fuel inputPtr mem sp ro env = .halted rv mem' env ∧
      ((rv ≠ 0 ∧ mem' = mem) ∨
       (rv = 0 ∧ ∃ newVal : UInt64,
          loadBytes mem (inputPtr + 96) .b8 ≤ newVal ∧
          mem' = storeBytes mem (inputPtr + 96) .b8 newVal)) := by
  let Post (rv : UInt64) (mem' : UInt64 → UInt8) : Prop :=
    (rv ≠ 0 ∧ mem' = mem) ∨
    (rv = 0 ∧ ∃ newVal : UInt64,
       loadBytes mem (inputPtr + 96) .b8 ≤ newVal ∧
       mem' = storeBytes mem (inputPtr + 96) .b8 newVal)
  have hFrom8 : ∀ (rem : Nat) (st : IRState),
      (st.vregs 26).toNat = rem → st.vregs 0 = inputPtr → st.mem = mem →
      ∃ (f : Nat) (rv : UInt64) (mem' : UInt64 → UInt8),
        evalIRProgBlocks prodOptProg sys prodOptEntry f 8 st env = .halted rv mem' env ∧ Post rv mem' := by
    intro rem
    induction rem with
    | zero =>
      intro st hRem hV0 hMem
      have hZ : st.vregs 26 = 0 := UInt64.toNat_inj.mp hRem
      rcases prodOpt_exec_from_17 sys inputPtr mem st env hV0 hMem with ⟨f, hRun⟩
      refine ⟨f + 1, _, _, ?_, prodOptFrom17Spec_monotonic inputPtr (st.vregs 25) mem⟩
      unfold evalIRProgBlocks; rw [prodOpt_find_8]
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hZ,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, prodOpt_find_17,
        bindBP0]
      exact hRun
    | succ r ih =>
      intro st hRem hV0 hMem
      have hNZ : st.vregs 26 ≠ 0 := fun hz => by rw [hz] at hRem; simp at hRem
      have hDec : (st.vregs 26 + 0xFFFFFFFFFFFFFFFF).toNat = r := by
        rw [UInt64.toNat_add, hRem]
        have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
        have hLt : r + 1 < 2 ^ 64 := hRem ▸ (st.vregs 26).toNat_lt
        rw [hMax]; omega
      by_cases hDup : loadBytes mem (st.vregs 25) .b1 ≠ 255
      · let s1 := (st.setVReg 33 (loadBytes mem (st.vregs 25) .b1)).setVReg 37 (st.vregs 25 + 8)
        let s2 := (s1.setVReg 32 (s1.vregs 37)).setVReg 49 (st.vregs 26 + 0xFFFFFFFFFFFFFFFF)
        let s3 := (s2.setVReg 25 (s2.vregs 32)).setVReg 26 (s2.vregs 49)
        rcases ih s3 (by simpa [s3, s2, s1, IRState.setVReg] using hDec)
            (by simp [s3, s2, s1, IRState.setVReg, hV0]) (by simp [s3, s2, s1, IRState.setVReg, hMem]) with
          ⟨f, rv, mem', hRun, hP⟩
        refine ⟨f + 5, rv, mem', ?_, hP⟩
        unfold evalIRProgBlocks; rw [prodOpt_find_8]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0,
          bne_iff_ne, ne_eq, hNZ, ↓reduceIte, prodOpt_find_10,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_10]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx32_255, IRState.setVReg, hMem, u64_add_zero, bne_iff_ne, ne_eq, hDup,
          ↓reduceIte, prodOpt_find_13, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_13]
        simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_8,
          IRState.setVReg, prodOpt_find_12, bindBP1]
        unfold evalIRProgBlocks; rw [prodOpt_find_12]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_15,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_15]
        simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
          IRState.setVReg, prodOpt_find_8, bindBP2]
        simpa [s3, s2, s1, IRState.setVReg, hMem] using hRun
      · let p46 := st.vregs 25 + ((loadBytes mem (st.vregs 25 + 80) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)
        let s1 := (((((st.setVReg 33 (loadBytes mem (st.vregs 25) .b1)).setVReg 41
          (loadBytes mem (st.vregs 25 + 80) .b8)).setVReg 43
          (loadBytes mem (st.vregs 25 + 80) .b8 + 10343)).setVReg 45
          ((loadBytes mem (st.vregs 25 + 80) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)).setVReg 46 p46)
        let s2 := (s1.setVReg 32 (s1.vregs 46)).setVReg 49 (st.vregs 26 + 0xFFFFFFFFFFFFFFFF)
        let s3 := (s2.setVReg 25 (s2.vregs 32)).setVReg 26 (s2.vregs 49)
        rcases ih s3 (by simpa [s3, s2, s1, IRState.setVReg] using hDec)
            (by simp [s3, s2, s1, IRState.setVReg, hV0]) (by simp [s3, s2, s1, IRState.setVReg, hMem]) with
          ⟨f, rv, mem', hRun, hP⟩
        refine ⟨f + 5, rv, mem', ?_, hP⟩
        unfold evalIRProgBlocks; rw [prodOpt_find_8]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0,
          bne_iff_ne, ne_eq, hNZ, ↓reduceIte, prodOpt_find_10,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_10]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx32_255, IRState.setVReg, hMem, u64_add_zero, bne_iff_ne, hDup,
          ↓reduceIte, prodOpt_find_14, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_14]
        simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, and64_ne_div64, and64_ne_mod64, and64_ne_div32, and64_ne_mod32, evalBinImm_add64, evalBinImm_and64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, add64_eval,
          sx16_80, sx32_10343, sx32_m8, IRState.setVReg, prodOpt_find_12,
          bindBP1]
        unfold evalIRProgBlocks; rw [prodOpt_find_12]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_15,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_15]
        simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
          IRState.setVReg, prodOpt_find_8, bindBP2]
        simpa [s3, s2, s1, p46, IRState.setVReg, hMem] using hRun
  let st0 := initFuncIRState prodOptEntry [inputPtr] mem sp ro
  have hSt0V0 : st0.vregs 0 = inputPtr := by simp [st0, initFuncIRState, prodOptEntry, LowerProofs.bindParallelVals, IRState.setVReg]
  have hSt0Mem : st0.mem = mem := rfl
  by_cases hLt1 : loadBytes mem inputPtr .b8 < 1
  · refine ⟨2, 47244640256, mem, ?_, Or.inl ⟨by decide, rfl⟩⟩
    unfold evalIRProg; dsimp only [prodOptProg]
    change evalIRProgBlocks prodOptProg sys prodOptEntry 2 0 st0 env = _
    unfold evalIRProgBlocks; rw [prodOpt_find_0]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
      sx16_0, sx32_1, IRState.setVReg, hSt0V0, hSt0Mem, u64_add_zero, decide_eq_true hLt1, ↓reduceIte,
      prodOpt_find_1, bindBP0]
    unfold evalIRProgBlocks; rw [prodOpt_find_1]
    simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg]
  · by_cases hDup0 : loadBytes mem (inputPtr + 8) .b1 ≠ 255
    · let s0 := (((st0.setVReg 1 (loadBytes mem inputPtr .b8)).setVReg 6 (inputPtr + 8)).setVReg 9
        (loadBytes mem (inputPtr + 8) .b1)).setVReg 13 (inputPtr + 16)
      let s1 := (s0.setVReg 8 (s0.vregs 13)).setVReg 24 (loadBytes mem inputPtr .b8 + 0xFFFFFFFFFFFFFFFF)
      let s2 := (s1.setVReg 25 (s1.vregs 8)).setVReg 26 (s1.vregs 24)
      rcases hFrom8 (s2.vregs 26).toNat s2 rfl (by simp [s2, s1, s0, IRState.setVReg, hSt0V0])
          (by simp [s2, s1, s0, IRState.setVReg, hSt0Mem]) with ⟨f, rv, mem', hRun, hP⟩
      refine ⟨f + 5, rv, mem', ?_, hP⟩
      unfold evalIRProg; dsimp only [prodOptProg]
      change evalIRProgBlocks prodOptProg sys prodOptEntry (f + 5) 0 st0 env = _
      unfold evalIRProgBlocks; rw [prodOpt_find_0]
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        sx16_0, sx32_1, IRState.setVReg, hSt0V0, hSt0Mem, u64_add_zero, decide_eq_false hLt1,
        Bool.false_eq_true, ↓reduceIte, prodOpt_find_2, bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_2]
      simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        sx16_8, sx32_8, sx32_255, IRState.setVReg, hSt0V0, bne_iff_ne, ne_eq, hDup0,
        ↓reduceIte, prodOpt_find_4, bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_4]
      simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_16,
        IRState.setVReg, hSt0V0, prodOpt_find_3, bindBP1]
      unfold evalIRProgBlocks; rw [prodOpt_find_3]
      simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_6,
        bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_6]
      simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
        IRState.setVReg, prodOpt_find_8, bindBP2]
      simpa [s2, s1, s0, IRState.setVReg, hSt0Mem] using hRun
    · let p22 := (inputPtr + 8) + ((loadBytes mem (inputPtr + 88) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)
      let s0 := (((((((st0.setVReg 1 (loadBytes mem inputPtr .b8)).setVReg 6 (inputPtr + 8)).setVReg 9
        (loadBytes mem (inputPtr + 8) .b1)).setVReg 17 (loadBytes mem (inputPtr + 88) .b8)).setVReg 19
        (loadBytes mem (inputPtr + 88) .b8 + 10343)).setVReg 21
        ((loadBytes mem (inputPtr + 88) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)).setVReg 22 p22)
      let s1 := (s0.setVReg 8 (s0.vregs 22)).setVReg 24 (loadBytes mem inputPtr .b8 + 0xFFFFFFFFFFFFFFFF)
      let s2 := (s1.setVReg 25 (s1.vregs 8)).setVReg 26 (s1.vregs 24)
      rcases hFrom8 (s2.vregs 26).toNat s2 rfl (by simp [s2, s1, s0, IRState.setVReg, hSt0V0])
          (by simp [s2, s1, s0, IRState.setVReg, hSt0Mem]) with ⟨f, rv, mem', hRun, hP⟩
      refine ⟨f + 5, rv, mem', ?_, hP⟩
      unfold evalIRProg; dsimp only [prodOptProg]
      change evalIRProgBlocks prodOptProg sys prodOptEntry (f + 5) 0 st0 env = _
      unfold evalIRProgBlocks; rw [prodOpt_find_0]
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        sx16_0, sx32_1, IRState.setVReg, hSt0V0, hSt0Mem, u64_add_zero, decide_eq_false hLt1,
        Bool.false_eq_true, ↓reduceIte, prodOpt_find_2, bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_2]
      simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        sx16_8, sx32_8, sx32_255, IRState.setVReg, hSt0V0, bne_iff_ne, hDup0,
        Bool.false_eq_true, ↓reduceIte, prodOpt_find_5, bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_5]
      simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, and64_ne_div64, and64_ne_mod64, and64_ne_div32, and64_ne_mod32, evalBinImm_add64, evalBinImm_and64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, add64_eval,
        sx16_88, sx32_10343, sx32_m8, IRState.setVReg, hSt0V0, prodOpt_find_3,
        bindBP1]
      unfold evalIRProgBlocks; rw [prodOpt_find_3]
      simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_6,
        bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_6]
      simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
        IRState.setVReg, prodOpt_find_8, bindBP2]
      simpa [s2, s1, s0, p22, IRState.setVReg, hSt0Mem] using hRun

/-! ### 4. Link 6b: Exact Bridge Between REAL `SolanaM` (`Examples.CertifiedCounter.entrypoint`) and BOTH `prodOptProg` & `prodRawProg`! -/

private theorem loadBytes_b1_eq_readU8 (s : SvmState) (a : UInt64) :
    loadBytes s.mem a .b1 = (s.readU8 a).toUInt64 := rfl

private theorem loadBytes_b8_eq_readU64 (s : SvmState) (a : UInt64) :
    loadBytes s.mem a .b8 = s.readU64 a :=
  (CompileProofs.svmState_readU64_eq_loadBytes s a).symm

private theorem ui8_toUInt64_inj {a b : UInt8} (h : a.toUInt64 = b.toUInt64) : a = b := by
  apply UInt8.toNat_inj.mp
  have h1 : a.toUInt64.toNat = a.toNat := UInt8.toNat_toUInt64 a
  have h2 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [← h1, ← h2, h]

private theorem ui8_ne_iff_toUInt64_ne (a b : UInt8) :
    (a ≠ b) ↔ (a.toUInt64 ≠ b.toUInt64) :=
  ⟨fun hne heq => hne (ui8_toUInt64_inj heq), fun hne heq => hne (congrArg UInt8.toUInt64 heq)⟩

private theorem ui8_eq_iff_toUInt64_eq (a b : UInt8) :
    (a = b) ↔ (a.toUInt64 = b.toUInt64) :=
  ⟨congrArg UInt8.toUInt64, ui8_toUInt64_inj⟩

private theorem u64_add_m1_eq_sub_1 (x : UInt64) :
    x + 0xFFFFFFFFFFFFFFFF = x - 1 := by
  apply UInt64.toBitVec_inj.mp
  have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = - (1 : BitVec 64) := by decide
  change x.toBitVec + (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = x.toBitVec - (1 : BitVec 64)
  rw [h1, BitVec.sub_eq_add_neg]

private theorem u64_add_assoc_nat (a : UInt64) (x y : UInt64) :
    (a + x) + y = a + (x + y) :=
  UInt64.add_assoc a x y

private theorem nextCursor_eval (cursor : UInt64) (s : SvmState) :
    AccountView.nextCursor cursor s =
      .ok (if s.readU8 cursor ≠ 255 then cursor + 8
           else cursor + ((s.readU64 (cursor + 80) + 10343) &&& 0xFFFFFFFFFFFFFFF8)) s := by
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 ABI.nonDupMarker ABI.accDataLenOffset
    ABI.accStrideRoundAdd ABI.align8Mask
  simp only [Bind.bind, Pure.pure, SolanaM.bind]
  by_cases h : s.readU8 cursor = 255
  · simp [SolanaM.bind, SolanaM.pure, h]
  · simp [SolanaM.pure, h]

private def skipCursorPure (mem : UInt64 → UInt8) : Nat → UInt64 → UInt64
  | 0, cursor => cursor
  | r + 1, cursor =>
    let next := if loadBytes mem cursor .b1 ≠ 255 then cursor + 8
                else cursor + ((loadBytes mem (cursor + 80) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)
    skipCursorPure mem r next

private theorem skipAccounts_eq_pure (s : SvmState) :
    ∀ (rem : Nat) (n cursor : UInt64),
      n.toNat = rem →
      Input.skipAccounts cursor n s = .ok (skipCursorPure s.mem rem cursor) s := by
  intro rem
  induction rem with
  | zero =>
    intro n cursor hn
    have hz : n = 0 := UInt64.toNat_inj.mp hn
    rw [hz]; unfold Input.skipAccounts; simp [skipCursorPure, Pure.pure, SolanaM.pure]
  | succ r ih =>
    intro n cursor hn
    have hnz : n ≠ 0 := fun hz => by rw [hz] at hn; simp at hn
    have hDec : (n - 1).toNat = r := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le]
      · omega
      · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)
    unfold Input.skipAccounts
    simp only [hnz, ↓reduceDIte, Bind.bind, SolanaM.bind, nextCursor_eval]
    rw [ih (n - 1) _ hDec]
    simp only [skipCursorPure, loadBytes_b1_eq_readU8, loadBytes_b8_eq_readU64]
    by_cases hD : s.readU8 cursor = 255
    · have hD64 : (s.readU8 cursor).toUInt64 = 255 := by rw [hD]; rfl
      simp [hD]
    · have hD64 : (s.readU8 cursor).toUInt64 ≠ 255 := (ui8_ne_iff_toUInt64_ne _ 255).mp hD
      simp [hD, hD64]

private theorem processCertifiedCounter_eq_prodOptFrom17Spec
    (inputPtr after : UInt64) (s : SvmState) :
    let (rv, s') := SolanaM.runEntry
      (Examples.CertifiedCounter.processCertifiedCounter
        (inputPtr + 8) ((after + 8) + s.readU64 after) (after + 8) (s.readU64 after)) s
    let (rvSpec, memSpec) := prodOptFrom17Spec inputPtr after s.mem
    rv = rvSpec ∧ s'.mem = memSpec ∧ s'.toMeta = s.toMeta := by
  dsimp only
  unfold SolanaM.runEntry Examples.CertifiedCounter.processCertifiedCounter prodOptFrom17Spec
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.readDataU64 AccountView.writeDataU64 pubkeyEq checkedAdd64
    loadU8 loadU64 rawLoadU8 rawLoadU64 rawStoreU64
    ABI.accIsWritableOffset ABI.accOwnerOffset ABI.accDataLenOffset ABI.accDataOffset
    Err.invalidAccountData Err.illegalOwner Err.invalidInstructionData Err.arithmeticOverflow
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    loadBytes_b1_eq_readU8, loadBytes_b8_eq_readU64]
  have ha10 : (inputPtr + 8) + 2 = inputPtr + 10 := by rw [u64_add_assoc_nat]; rfl
  have ha48 : (inputPtr + 8) + 40 = inputPtr + 48 := by rw [u64_add_assoc_nat]; rfl
  have ha56 : (inputPtr + 48) + 8 = inputPtr + 56 := by rw [u64_add_assoc_nat]; rfl
  have ha64 : (inputPtr + 48) + 16 = inputPtr + 64 := by rw [u64_add_assoc_nat]; rfl
  have ha72 : (inputPtr + 48) + 24 = inputPtr + 72 := by rw [u64_add_assoc_nat]; rfl
  have ha88 : (inputPtr + 8) + 80 = inputPtr + 88 := by rw [u64_add_assoc_nat]; rfl
  have ha96 : (inputPtr + 8) + (88 + 0) = inputPtr + 96 := by rw [u64_add_assoc_nat]; rfl
  have ha8_0 : (after + 8) + 0 = after + 8 := by simp
  have ha8_1 : (after + 8) + 1 = after + 9 := by rw [u64_add_assoc_nat]; rfl
  rw [ha10, ha48, ha56, ha64, ha72, ha88, ha96, ha8_0, ha8_1]
  have hWrIff : (s.readU8 (inputPtr + 10) ≠ 0) ↔ ((s.readU8 (inputPtr + 10)).toUInt64 ≠ 0) :=
    ui8_ne_iff_toUInt64_ne _ 0
  by_cases hWr : s.readU8 (inputPtr + 10) ≠ 0
  · have hWr64 : (s.readU8 (inputPtr + 10)).toUInt64 ≠ 0 := hWrIff.mp hWr
    simp only [hWr, hWr64, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, SolanaM.pure]
    generalize hPDef : after + 8 + s.readU64 after = progId
    by_cases hO0 : s.readU64 (inputPtr + 48) = s.readU64 progId
    · by_cases hO1 : s.readU64 (inputPtr + 56) = s.readU64 (progId + 8)
      · by_cases hO2 : s.readU64 (inputPtr + 64) = s.readU64 (progId + 16)
        · by_cases hO3 : s.readU64 (inputPtr + 72) = s.readU64 (progId + 24)
          · simp only [hO0, hO1, hO2, hO3, not_true_eq_false,
              beq_self_eq_true, Bool.and_self, ↓reduceIte, SolanaM.pure, SolanaM.bind]
            by_cases hDL : s.readU64 (inputPtr + 88) = 8
            · simp only [hDL, beq_self_eq_true, ↓reduceIte, SolanaM.pure]
              by_cases hIx1 : s.readU64 after ≥ 1
              · have hNotLt1 : ¬ (s.readU64 after < 1) := fun hlt =>
                  Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hIx1) (UInt64.lt_iff_toNat_lt.mp hlt)
                simp only [hIx1, hNotLt1, decide_true, ↓reduceIte, SolanaM.pure]
                by_cases hOp1 : s.readU8 (after + 8) = 1
                · have hOp1_64 : (s.readU8 (after + 8)).toUInt64 = 1 :=
                    (ui8_eq_iff_toUInt64_eq _ 1).mp hOp1
                  simp only [hOp1, beq_self_eq_true, ↓reduceIte, SolanaM.pure, SolanaM.bind]
                  by_cases hOvf : s.readU64 (inputPtr + 96) + 1 ≥ s.readU64 (inputPtr + 96)
                  · have hNotGt : ¬ (s.readU64 (inputPtr + 96) > s.readU64 (inputPtr + 96) + 1) := fun hgt =>
                      Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hOvf) (UInt64.lt_iff_toNat_lt.mp hgt)
                    simp only [hOvf, hNotGt, decide_true, ↓reduceIte, SolanaM.pure,
                      CompileProofs.svmState_writeU64_eq_storeBytes]
                    exact ⟨rfl, rfl, rfl⟩
                  · have hGt : s.readU64 (inputPtr + 96) > s.readU64 (inputPtr + 96) + 1 :=
                      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun hle =>
                        hOvf (UInt64.le_iff_toNat_le.mpr hle)))
                    simp only [hOvf, hGt, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
                    simp
                · have hOp1_64 : (s.readU8 (after + 8)).toUInt64 ≠ 1 :=
                    (ui8_ne_iff_toUInt64_ne _ 1).mp hOp1
                  simp only [beq_false_of_ne hOp1, beq_false_of_ne hOp1_64,
                    Bool.false_eq_true, ↓reduceIte]
                  by_cases hOp2 : s.readU8 (after + 8) = 2
                  · have hOp2_64 : (s.readU8 (after + 8)).toUInt64 = 2 :=
                      (ui8_eq_iff_toUInt64_eq _ 2).mp hOp2
                    simp only [hOp2, beq_self_eq_true, ↓reduceIte, SolanaM.pure, SolanaM.bind]
                    by_cases hIx9 : s.readU64 after ≥ 9
                    · have hNotLt9 : ¬ (s.readU64 after < 9) := fun hlt =>
                        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hIx9) (UInt64.lt_iff_toNat_lt.mp hlt)
                      simp only [hIx9, hNotLt9, decide_true, ↓reduceIte, SolanaM.pure]
                      by_cases hOvf : s.readU64 (inputPtr + 96) + s.readU64 (after + 9) ≥ s.readU64 (inputPtr + 96)
                      · have hNotGt : ¬ (s.readU64 (inputPtr + 96) > s.readU64 (inputPtr + 96) + s.readU64 (after + 9)) := fun hgt =>
                          Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hOvf) (UInt64.lt_iff_toNat_lt.mp hgt)
                        simp only [hOvf, hNotGt, decide_true, ↓reduceIte, SolanaM.pure,
                          CompileProofs.svmState_writeU64_eq_storeBytes]
                        exact ⟨rfl, rfl, rfl⟩
                      · have hGt : s.readU64 (inputPtr + 96) > s.readU64 (inputPtr + 96) + s.readU64 (after + 9) :=
                          UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun hle =>
                            hOvf (UInt64.le_iff_toNat_le.mpr hle)))
                        simp only [hOvf, hGt, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
                        simp
                    · have hLt9 : s.readU64 after < 9 :=
                        UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun hle =>
                          hIx9 (UInt64.le_iff_toNat_le.mpr hle)))
                      simp only [hIx9, hLt9, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
                      simp
                  · have hOp2_64 : (s.readU8 (after + 8)).toUInt64 ≠ 2 :=
                      (ui8_ne_iff_toUInt64_ne _ 2).mp hOp2
                    simp only [beq_false_of_ne hOp2, beq_false_of_ne hOp2_64, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
                    simp
              · have hLt1 : s.readU64 after < 1 :=
                  UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun hle =>
                    hIx1 (UInt64.le_iff_toNat_le.mpr hle)))
                simp only [hIx1, hLt1, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
                simp
            · simp only [beq_false_of_ne hDL, hDL, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
              simp
          · simp only [hO0, hO1, hO2, not_true_eq_false, beq_self_eq_true,
              beq_false_of_ne hO3, Bool.and_false, Bool.false_eq_true, ↓reduceIte, SolanaM.pure, SolanaM.bind, SolanaM.fail]
            simp
        · simp only [hO0, hO1, not_true_eq_false, beq_self_eq_true,
            beq_false_of_ne hO2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            not_false_eq_true, hO2, SolanaM.pure, SolanaM.bind, SolanaM.fail]
          simp
      · simp only [hO0, not_true_eq_false, beq_self_eq_true,
          beq_false_of_ne hO1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          not_false_eq_true, hO1, SolanaM.pure, SolanaM.bind, SolanaM.fail]
        simp
    · simp only [beq_false_of_ne hO0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        not_false_eq_true, hO0, SolanaM.pure, SolanaM.fail]
      simp
  · have hWr64 : ¬ ((s.readU8 (inputPtr + 10)).toUInt64 ≠ 0) := fun h => hWr (hWrIff.mpr h)
    simp only [hWr, hWr64, bne_iff_ne, ↓reduceIte, SolanaM.fail]
    simp

/-- **HEADLINE REAL-`SolanaM` EQUIVALENCE THEOREM (`prod_solanaM_exact_equiv_all_inputs`)**:
    For **EVERY** `inputPtr sp : UInt64` and **EVERY** `s : SvmState` (ZERO restrictions on
    `numAccounts`, duplicate markers, or memory contents!), letting
    `(rv, s') := SolanaM.runEntry (Examples.CertifiedCounter.entrypoint inputPtr) s`:
    1. `s'.toMeta = s.toMeta` (zero syscalls/logs),
    2. **Optimized IR exactness**: `evalIRProg prodOptProg` halts with EXACT `(rv, s'.mem, s'.toMeta)`
       under ANY `sys : IRSyscallSem σ` (and specifically `CompileProofs.solanaSyscallSem`),
    3. **Raw lowered IR exactness** (via `validateOptProgram_sound` + `prod_validate_opt` across
       all 36 pass steps!): `evalIRProg prodRawProg CompileProofs.solanaSyscallSem` ALSO halts
       with EXACT `(rv, s'.mem, s'.toMeta)`! -/
theorem prod_solanaM_exact_equiv_all_inputs
    (inputPtr sp : UInt64) (s : SvmState) :
    let (rv, s') := SolanaM.runEntry (Examples.CertifiedCounter.entrypoint inputPtr) s
    s'.toMeta = s.toMeta ∧
    (∀ {σ : Type} (sys : IRSyscallSem σ) (env : σ),
      ∃ fuelOpt : Nat,
        evalIRProg prodOptProg sys fuelOpt inputPtr s.mem sp 0 env = .halted rv s'.mem env) ∧
    (∃ fuelRaw : Nat,
      evalIRProg prodRawProg CompileProofs.solanaSyscallSem fuelRaw inputPtr s.mem sp 0 s.toMeta =
        .halted rv s'.mem s'.toMeta) := by
  have hFrom8Exact : ∀ {σ : Type} (sys : IRSyscallSem σ) (env : σ)
      (rem : Nat) (st : IRState),
      (st.vregs 26).toNat = rem → st.vregs 0 = inputPtr → st.mem = s.mem →
      ∃ f : Nat,
        evalIRProgBlocks prodOptProg sys prodOptEntry f 8 st env =
          .halted (prodOptFrom17Spec inputPtr (skipCursorPure s.mem rem (st.vregs 25)) s.mem).1
                  (prodOptFrom17Spec inputPtr (skipCursorPure s.mem rem (st.vregs 25)) s.mem).2 env := by
    intro σ sys env rem
    induction rem with
    | zero =>
      intro st hRem hV0 hMem
      have hZ : st.vregs 26 = 0 := UInt64.toNat_inj.mp hRem
      rcases prodOpt_exec_from_17 sys inputPtr s.mem st env hV0 hMem with ⟨f, hRun⟩
      refine ⟨f + 1, ?_⟩
      unfold evalIRProgBlocks; rw [prodOpt_find_8]
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0, hZ,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, prodOpt_find_17,
        bindBP0, skipCursorPure]
      exact hRun
    | succ r ih =>
      intro st hRem hV0 hMem
      have hNZ : st.vregs 26 ≠ 0 := fun hz => by rw [hz] at hRem; simp at hRem
      have hDec : (st.vregs 26 + 0xFFFFFFFFFFFFFFFF).toNat = r := by
        rw [UInt64.toNat_add, hRem]
        have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
        have hLt : r + 1 < 2 ^ 64 := hRem ▸ (st.vregs 26).toNat_lt
        rw [hMax]; omega
      by_cases hDup : loadBytes s.mem (st.vregs 25) .b1 ≠ 255
      · let s1 := (st.setVReg 33 (loadBytes s.mem (st.vregs 25) .b1)).setVReg 37 (st.vregs 25 + 8)
        let s2 := (s1.setVReg 32 (s1.vregs 37)).setVReg 49 (st.vregs 26 + 0xFFFFFFFFFFFFFFFF)
        let s3 := (s2.setVReg 25 (s2.vregs 32)).setVReg 26 (s2.vregs 49)
        rcases ih s3 (by simpa [s3, s2, s1, IRState.setVReg] using hDec)
            (by simp [s3, s2, s1, IRState.setVReg, hV0]) (by simp [s3, s2, s1, IRState.setVReg, hMem]) with
          ⟨f, hRun⟩
        refine ⟨f + 5, ?_⟩
        unfold evalIRProgBlocks; rw [prodOpt_find_8]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0,
          bne_iff_ne, ne_eq, hNZ, ↓reduceIte, prodOpt_find_10,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_10]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx32_255, IRState.setVReg, hMem, u64_add_zero, bne_iff_ne, ne_eq, hDup,
          ↓reduceIte, prodOpt_find_13, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_13]
        simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_8,
          IRState.setVReg, prodOpt_find_12, bindBP1]
        unfold evalIRProgBlocks; rw [prodOpt_find_12]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_15,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_15]
        simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
          IRState.setVReg, prodOpt_find_8, bindBP2]
        have hS3_25 : s3.vregs 25 = st.vregs 25 + 8 := by simp [s3, s2, s1, IRState.setVReg]
        rw [hS3_25] at hRun
        simpa [skipCursorPure, hDup, s3, s2, s1, IRState.setVReg, hMem] using hRun
      · let p46 := st.vregs 25 + ((loadBytes s.mem (st.vregs 25 + 80) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)
        let s1 := (((((st.setVReg 33 (loadBytes s.mem (st.vregs 25) .b1)).setVReg 41
          (loadBytes s.mem (st.vregs 25 + 80) .b8)).setVReg 43
          (loadBytes s.mem (st.vregs 25 + 80) .b8 + 10343)).setVReg 45
          ((loadBytes s.mem (st.vregs 25 + 80) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)).setVReg 46 p46)
        let s2 := (s1.setVReg 32 (s1.vregs 46)).setVReg 49 (st.vregs 26 + 0xFFFFFFFFFFFFFFFF)
        let s3 := (s2.setVReg 25 (s2.vregs 32)).setVReg 26 (s2.vregs 49)
        rcases ih s3 (by simpa [s3, s2, s1, IRState.setVReg] using hDec)
            (by simp [s3, s2, s1, IRState.setVReg, hV0]) (by simp [s3, s2, s1, IRState.setVReg, hMem]) with
          ⟨f, hRun⟩
        refine ⟨f + 5, ?_⟩
        unfold evalIRProgBlocks; rw [prodOpt_find_8]
        simp only [beq_self_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, CmpOp.evalU64, sx32_0,
          bne_iff_ne, ne_eq, hNZ, ↓reduceIte, prodOpt_find_10,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_10]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx32_255, IRState.setVReg, hMem, u64_add_zero, bne_iff_ne, hDup,
          ↓reduceIte, prodOpt_find_14, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_14]
        simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, and64_ne_div64, and64_ne_mod64, and64_ne_div32, and64_ne_mod32, evalBinImm_add64, evalBinImm_and64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, add64_eval,
          sx16_80, sx32_10343, sx32_m8, IRState.setVReg, prodOpt_find_12,
          bindBP1]
        unfold evalIRProgBlocks; rw [prodOpt_find_12]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_15,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_15]
        simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
          IRState.setVReg, prodOpt_find_8, bindBP2]
        have hS3_25 : s3.vregs 25 = p46 := by simp [s3, s2, s1, IRState.setVReg]
        rw [hS3_25] at hRun
        simpa [skipCursorPure, hDup, p46, s3, s2, s1, IRState.setVReg, hMem] using hRun
  -- Now prove the `SolanaM` evaluation matches `evalIRProg prodOptProg` in ALL cases!
  have hMain :
      let (rv, s') := SolanaM.runEntry (Examples.CertifiedCounter.entrypoint inputPtr) s
      s'.toMeta = s.toMeta ∧
      (∀ {σ : Type} (sys : IRSyscallSem σ) (env : σ),
        ∃ fuelOpt : Nat,
          evalIRProg prodOptProg sys fuelOpt inputPtr s.mem sp 0 env = .halted rv s'.mem env) := by
    dsimp only
    by_cases hLt1 : s.readU64 inputPtr < 1
    · have hNotGe1 : ¬ (s.readU64 inputPtr ≥ 1) := fun hge =>
        Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hge) (UInt64.lt_iff_toNat_lt.mp hLt1)
      have hRunSol : SolanaM.runEntry (Examples.CertifiedCounter.entrypoint inputPtr) s =
          (47244640256, s) := by
        unfold SolanaM.runEntry Examples.CertifiedCounter.entrypoint Input.parse1 Input.numAccounts
          rawLoadU64 Err.notEnoughAccountKeys
        simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, hNotGe1]
      rw [hRunSol]
      refine ⟨rfl, fun {σ} sys env => ⟨2, ?_⟩⟩
      let st0 := initFuncIRState prodOptEntry [inputPtr] s.mem sp 0
      have hSt0V0 : st0.vregs 0 = inputPtr := by
        simp [st0, initFuncIRState, prodOptEntry, LowerProofs.bindParallelVals, IRState.setVReg]
      have hSt0Mem : st0.mem = s.mem := rfl
      unfold evalIRProg; dsimp only [prodOptProg]
      change evalIRProgBlocks prodOptProg sys prodOptEntry 2 0 st0 env = _
      unfold evalIRProgBlocks; rw [prodOpt_find_0]
      simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
        sx16_0, sx32_1, IRState.setVReg, hSt0V0, hSt0Mem, u64_add_zero, loadBytes_b8_eq_readU64,
        decide_eq_true hLt1, ↓reduceIte, prodOpt_find_1, bindBP0]
      unfold evalIRProgBlocks; rw [prodOpt_find_1]
      simp [st0, initFuncIRState, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, IRState.setVReg]
    · have hGe1 : s.readU64 inputPtr ≥ 1 :=
        UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => hLt1 (UInt64.lt_iff_toNat_lt.mpr hlt)))
      let after0 : UInt64 :=
        if s.readU8 (inputPtr + 8) ≠ 255 then (inputPtr + 8) + 8
        else (inputPtr + 8) + ((s.readU64 ((inputPtr + 8) + 80) + 10343) &&& 0xFFFFFFFFFFFFFFF8)
      let after : UInt64 := skipCursorPure s.mem (s.readU64 inputPtr - 1).toNat after0
      have hRunSol : SolanaM.runEntry (Examples.CertifiedCounter.entrypoint inputPtr) s =
          SolanaM.runEntry (Examples.CertifiedCounter.processCertifiedCounter
            (inputPtr + 8) ((after + 8) + s.readU64 after) (after + 8) (s.readU64 after)) s := by
        unfold SolanaM.runEntry Examples.CertifiedCounter.entrypoint Input.parse1 Input.numAccounts
          Input.firstAccount rawLoadU64
        simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
          hGe1, decide_true, ↓reduceIte, nextCursor_eval, skipAccounts_eq_pure s _ _ _ rfl]
        rfl
      rw [hRunSol]
      have hProc := processCertifiedCounter_eq_prodOptFrom17Spec inputPtr after s
      dsimp only at hProc
      rcases hProc with ⟨hRv, hMemEq, hMetaEq⟩
      refine ⟨hMetaEq, fun {σ} sys env => ?_⟩
      let st0 := initFuncIRState prodOptEntry [inputPtr] s.mem sp 0
      have hSt0V0 : st0.vregs 0 = inputPtr := by
        simp [st0, initFuncIRState, prodOptEntry, LowerProofs.bindParallelVals, IRState.setVReg]
      have hSt0Mem : st0.mem = s.mem := rfl
      have hSubEq : s.readU64 inputPtr + 0xFFFFFFFFFFFFFFFF = s.readU64 inputPtr - 1 :=
        u64_add_m1_eq_sub_1 _
      by_cases hDup0 : s.readU8 (inputPtr + 8) ≠ 255
      · have hDup0_64 : loadBytes s.mem (inputPtr + 8) .b1 ≠ 255 := by
          rw [loadBytes_b1_eq_readU8]; exact (ui8_ne_iff_toUInt64_ne _ 255).mp hDup0
        have hAfter0 : after0 = inputPtr + 16 := by
          dsimp only [after0]; rw [ite_eq_left_of_eq_true _ _ (eq_true hDup0), u64_add_assoc_nat]; rfl
        let s0 := (((st0.setVReg 1 (loadBytes s.mem inputPtr .b8)).setVReg 6 (inputPtr + 8)).setVReg 9
          (loadBytes s.mem (inputPtr + 8) .b1)).setVReg 13 (inputPtr + 16)
        let s1 := (s0.setVReg 8 (s0.vregs 13)).setVReg 24 (loadBytes s.mem inputPtr .b8 + 0xFFFFFFFFFFFFFFFF)
        let s2 := (s1.setVReg 25 (s1.vregs 8)).setVReg 26 (s1.vregs 24)
        have hS2_26 : (s2.vregs 26).toNat = (s.readU64 inputPtr - 1).toNat := by
          simp [s2, s1, s0, IRState.setVReg, loadBytes_b8_eq_readU64, hSubEq]
        have hS2_25 : s2.vregs 25 = after0 := by simp [s2, s1, s0, IRState.setVReg, hAfter0]
        rcases hFrom8Exact sys env (s.readU64 inputPtr - 1).toNat s2 hS2_26
            (by simp [s2, s1, s0, IRState.setVReg, hSt0V0])
            (by simp [s2, s1, s0, IRState.setVReg, hSt0Mem]) with ⟨f, hRun⟩
        rw [hS2_25] at hRun
        refine ⟨f + 5, ?_⟩
        rw [hRv, hMemEq]
        unfold evalIRProg; dsimp only [prodOptProg]
        change evalIRProgBlocks prodOptProg sys prodOptEntry (f + 5) 0 st0 env = _
        unfold evalIRProgBlocks; rw [prodOpt_find_0]
        simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx32_1, IRState.setVReg, hSt0V0, hSt0Mem, u64_add_zero, loadBytes_b8_eq_readU64,
          decide_eq_false hLt1, Bool.false_eq_true, ↓reduceIte, prodOpt_find_2,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_2]
        simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_8, sx32_8, sx32_255, IRState.setVReg, hSt0V0, bne_iff_ne, ne_eq,
          hDup0_64, ↓reduceIte, prodOpt_find_4, bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_4]
        simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_16,
          IRState.setVReg, hSt0V0, prodOpt_find_3, bindBP1]
        unfold evalIRProgBlocks; rw [prodOpt_find_3]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_6,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_6]
        simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
          IRState.setVReg, prodOpt_find_8, bindBP2]
        simpa [s2, s1, s0, loadBytes_b8_eq_readU64, IRState.setVReg, hSt0Mem] using hRun
      · have hDup0_64 : ¬ (loadBytes s.mem (inputPtr + 8) .b1 ≠ 255) := by
          rw [loadBytes_b1_eq_readU8]; exact fun h => hDup0 ((ui8_ne_iff_toUInt64_ne _ 255).mpr h)
        have ha88 : (inputPtr + 8) + 80 = inputPtr + 88 := by rw [u64_add_assoc_nat]; rfl
        let p22 := (inputPtr + 8) + ((loadBytes s.mem (inputPtr + 88) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)
        have hAfter0 : after0 = p22 := by
          simp only [after0, hDup0, ↓reduceIte, ha88, p22, loadBytes_b8_eq_readU64]
        let s0 := (((((((st0.setVReg 1 (loadBytes s.mem inputPtr .b8)).setVReg 6 (inputPtr + 8)).setVReg 9
          (loadBytes s.mem (inputPtr + 8) .b1)).setVReg 17 (loadBytes s.mem (inputPtr + 88) .b8)).setVReg 19
          (loadBytes s.mem (inputPtr + 88) .b8 + 10343)).setVReg 21
          ((loadBytes s.mem (inputPtr + 88) .b8 + 10343) &&& 0xFFFFFFFFFFFFFFF8)).setVReg 22 p22)
        let s1 := (s0.setVReg 8 (s0.vregs 22)).setVReg 24 (loadBytes s.mem inputPtr .b8 + 0xFFFFFFFFFFFFFFFF)
        let s2 := (s1.setVReg 25 (s1.vregs 8)).setVReg 26 (s1.vregs 24)
        have hS2_26 : (s2.vregs 26).toNat = (s.readU64 inputPtr - 1).toNat := by
          simp [s2, s1, s0, IRState.setVReg, loadBytes_b8_eq_readU64, hSubEq]
        have hS2_25 : s2.vregs 25 = after0 := by simp [s2, s1, s0, IRState.setVReg, hAfter0]
        rcases hFrom8Exact sys env (s.readU64 inputPtr - 1).toNat s2 hS2_26
            (by simp [s2, s1, s0, IRState.setVReg, hSt0V0])
            (by simp [s2, s1, s0, IRState.setVReg, hSt0Mem]) with ⟨f, hRun⟩
        rw [hS2_25] at hRun
        refine ⟨f + 5, ?_⟩
        rw [hRv, hMemEq]
        unfold evalIRProg; dsimp only [prodOptProg]
        change evalIRProgBlocks prodOptProg sys prodOptEntry (f + 5) 0 st0 env = _
        unfold evalIRProgBlocks; rw [prodOpt_find_0]
        simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_0, sx32_1, IRState.setVReg, hSt0V0, hSt0Mem, u64_add_zero, loadBytes_b8_eq_readU64,
          decide_eq_false hLt1, Bool.false_eq_true, ↓reduceIte, prodOpt_find_2,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_2]
        simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, CmpOp.evalU64,
          sx16_8, sx32_8, sx32_255, IRState.setVReg, hSt0V0, bne_iff_ne,
          hDup0_64, Bool.false_eq_true, ↓reduceIte, prodOpt_find_5,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_5]
        simp only [arrSz1, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, and64_ne_div64, and64_ne_mod64, and64_ne_div32, and64_ne_mod32, evalBinImm_add64, evalBinImm_and64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, add64_eval,
          sx16_88, sx32_10343, sx32_m8, IRState.setVReg, hSt0V0, prodOpt_find_3,
          bindBP1]
        unfold evalIRProgBlocks; rw [prodOpt_find_3]
        simp only [beq_self_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, evalIRTerm, prodOpt_find_6,
          bindBP0]
        unfold evalIRProgBlocks; rw [prodOpt_find_6]
        simp only [arrSz2, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, evalIRProgBlocks.evalIRProgStmts, add64_ne_div64, add64_ne_mod64, add64_ne_div32, add64_ne_mod32, evalBinImm_add64, Bool.false_or, Bool.false_and, evalIRStmt, evalIRTerm, sx32_m1,
          IRState.setVReg, prodOpt_find_8, bindBP2]
        simpa [s2, s1, s0, p22, loadBytes_b8_eq_readU64, IRState.setVReg, hSt0Mem] using hRun
  rcases hMain with ⟨hMeta, hOpt⟩
  refine ⟨hMeta, hOpt, ?_⟩
  rcases hOpt CompileProofs.solanaSyscallSem s.toMeta with ⟨fuelOpt, hOptSol⟩
  exact (validateOptProgram_sound CompileProofs.solanaSyscallSem solanaSyscallSem_memsetSpec
    prodRawProg prodOptProg prodOptCert prod_validate_opt).2.1
    fuelOpt inputPtr s.mem sp 0 s.toMeta _ _ _ (by rw [hMeta]; exact hOptSol)

/-- **HEADLINE REAL-`SolanaM` → SHIPPED 1,160-BYTE ELF THEOREM (`prod_elf_matches_solanaM_all_inputs`)**:
    For **EVERY** `Svm.Program` `p` loaded from the actual shipped 1,160-byte `prodElfBytes`
    (`p.version = .v3`, `p.entryPc = 0`, `p.text = prodTextWords`), **EVERY** `Svm.SyscallHandler σ`,
    **EVERY** `s : SvmState`, and **EVERY** halting execution
    `Svm.run p h { toMachine := m0, cu } env = .exit sFinal envFinal` starting from `mst0.mem = s.mem`:
    1. `envFinal = env`,
    2. `sFinal.toMachine.getReg 0 = (SolanaM.runEntry (Examples.CertifiedCounter.entrypoint r1) s).1`,
    3. Every non-stack Solana byte of `sFinal` agrees BIT-FOR-BIT with
       `(SolanaM.runEntry (Examples.CertifiedCounter.entrypoint r1) s).2.mem`! -/
theorem prod_elf_matches_solanaM_all_inputs {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (hVer : p.version = .v3) (hEp : p.entryPc = 0) (hTxt : p.text = prodTextWords)
    (s : SvmState) (mst0 : MachState) (m0 : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hMem0 : mst0.mem = s.mem)
    (hPc0 : m0.pc = p.entryPc)
    (hFr0 : m0.frames = [])
    (hRo0 : mst0.rodataBase = 0)
    (hRef0 : MachRefinesSvm p mst0 m0)
    (hWf0 : WellFormedSvmMem p.memCfg m0.mem)
    (hRun : Svm.run p h { toMachine := m0, cu := cu } env = .exit sFinal envFinal) :
    let (rv, s') := SolanaM.runEntry (Examples.CertifiedCounter.entrypoint (mst0.regs Reg.r1)) s
    envFinal = env ∧
    sFinal.toMachine.getReg ⟨0, by decide⟩ = rv ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sFinal.toMachine ∧
      WellFormedSvmMem p.memCfg sFinal.toMachine.mem ∧
      MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) s'.mem mst'.mem := by
  dsimp only
  let sys := emptySyscallSem σ
  rcases (prod_solanaM_exact_equiv_all_inputs (mst0.regs Reg.r1) (mst0.regs Reg.r10) s).2.1 sys env with
    ⟨fuel, hEval⟩
  have hLoaded := prod_bytes_loaded_of_text hVer hEp hTxt
  have hNoSpill : NoSpillsProg prodOptProg (fun _ => (0, 0)) := fun _ _ => Nat.le_refl 0
  have hSafe : TraceSpillSafe prodOptProg sys (fun _ => (0, 0)) fuel prodOptProg.entry 0
      (initFuncIRState prodOptProg.entry [mst0.regs Reg.r1] s.mem (mst0.regs Reg.r10) 0) env 0 (fun _ => False) :=
    traceSpillSafe_of_noSpills_leafHelpers prodOptProg sys (fun _ => (0, 0))
      hNoSpill (fun _ hm => by cases hm) fuel prodOptProg.entry 0
      (initFuncIRState prodOptProg.entry [mst0.regs Reg.r1] s.mem (mst0.regs Reg.r10) 0) env 0 (fun _ => False)
      (List.mem_cons_self ..) (fun _ hF => hF) ⟨by decide, Or.inr (by decide)⟩
  exact evalIRProg_refines_svm_exit_static p h prodOptProg sys prodEntryCert []
    prodEntryPc prodBlockPc (fun _ => (0, 0)) fuel (mst0.regs Reg.r1) (mst0.regs Reg.r10) 0
    s.mem _ env env _ mst0 m0 cu sFinal envFinal
    (emptySyscallSem_refines_any p h) prod_validate_refinement hLoaded
    rfl (fun _ _ hm => by cases hm) rfl hEval hSafe
    hPc0 hFr0 hMem0 rfl rfl hRo0 hRef0 hWf0 hRun

/-! ### 5. Link 7a: End-to-End Shipped ELF Safety & Monotonicity Under `Svm.run`! -/

/-- **HEADLINE PRODUCTION-PATH ELF THEOREM (`prod_elf_universal_exit_monotonicity`)**:
    For **ANY** sBPF v3 `Svm.Program` `p` loaded from the actual shipped 1,160-byte ELF
    (`p.version = .v3`, `p.entryPc = 0`, `p.text = prodTextWords` — covering `prodProgram` AND
    `loaded.toProgram f false` for EVERY flat `Svm.FeatureSet` `f` in `Svm.SlotBank`!),
    **ANY** host `Svm.SyscallHandler σ` (including `asymmetric-research/lean-svm`'s real
    `Svm.syscallHandler`), **ANY** `WellFormedSvmMem` initial machine `m0` at `p.entryPc`
    with `m0.frames = []`, and **ANY** halting execution `Svm.run p h { toMachine := m0, cu } env = .exit sFinal envFinal`:
    1. `envFinal = env` (zero syscalls invoked),
    2. **If `sFinal.getReg 0 ≠ 0`**: EVERY non-stack byte in `sFinal.mem` is bit-for-bit identical
       to `m0.mem`!
    3. **If `sFinal.getReg 0 = 0`**: there exists `newVal : UInt64` with
       `loadBytes mem0 (r1 + 96) .b8 ≤ newVal` such that EVERY non-stack byte in `sFinal.mem`
       matches `storeBytes mem0 (r1 + 96) .b8 newVal` bit-for-bit! -/
theorem prod_elf_universal_exit_monotonicity {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (hVer : p.version = .v3) (hEp : p.entryPc = 0) (hTxt : p.text = prodTextWords)
    (mst0 : MachState) (m0 : Svm.Machine) (cu : Nat) (env : σ)
    (sFinal : Svm.VmState) (envFinal : σ)
    (hPc0 : m0.pc = p.entryPc)
    (hFr0 : m0.frames = [])
    (hRo0 : mst0.rodataBase = 0)
    (hRef0 : MachRefinesSvm p mst0 m0)
    (hWf0 : WellFormedSvmMem p.memCfg m0.mem)
    (hRun : Svm.run p h { toMachine := m0, cu := cu } env = .exit sFinal envFinal) :
    envFinal = env ∧
    ∃ mst' : MachState,
      MachRefinesSvm p mst' sFinal.toMachine ∧
      WellFormedSvmMem p.memCfg sFinal.toMachine.mem ∧
      ((sFinal.toMachine.getReg ⟨0, by decide⟩ ≠ 0 ∧
          MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10)) mst0.mem mst'.mem) ∨
       (sFinal.toMachine.getReg ⟨0, by decide⟩ = 0 ∧
          ∃ newVal : UInt64,
            loadBytes mst0.mem (mst0.regs Reg.r1 + 96) .b8 ≤ newVal ∧
            MemAgreeOutside (anyStackFrame (mst0.regs Reg.r10))
              (storeBytes mst0.mem (mst0.regs Reg.r1 + 96) .b8 newVal) mst'.mem)) := by
  let sys := emptySyscallSem σ
  rcases prod_opt_always_terminates_and_monotonic sys (mst0.regs Reg.r1) mst0.mem (mst0.regs Reg.r10) 0 env with
    ⟨fuel, rv, irMem', hEval, hPost⟩
  have hLoaded := prod_bytes_loaded_of_text hVer hEp hTxt
  have hNoSpill : NoSpillsProg prodOptProg (fun _ => (0, 0)) := fun _ _ => Nat.le_refl 0
  have hSafe : TraceSpillSafe prodOptProg sys (fun _ => (0, 0)) fuel prodOptProg.entry 0
      (initFuncIRState prodOptProg.entry [mst0.regs Reg.r1] mst0.mem (mst0.regs Reg.r10) 0) env 0 (fun _ => False) :=
    traceSpillSafe_of_noSpills_leafHelpers prodOptProg sys (fun _ => (0, 0))
      hNoSpill (fun _ hm => by cases hm) fuel prodOptProg.entry 0
      (initFuncIRState prodOptProg.entry [mst0.regs Reg.r1] mst0.mem (mst0.regs Reg.r10) 0) env 0 (fun _ => False)
      (List.mem_cons_self ..) (fun _ hF => hF) ⟨by decide, Or.inr (by decide)⟩
  rcases evalIRProg_refines_svm_exit_static p h prodOptProg sys prodEntryCert []
      prodEntryPc prodBlockPc (fun _ => (0, 0)) fuel (mst0.regs Reg.r1) (mst0.regs Reg.r10) 0
      mst0.mem irMem' env env rv mst0 m0 cu sFinal envFinal
      (emptySyscallSem_refines_any p h) prod_validate_refinement hLoaded
      rfl (fun _ _ hm => by cases hm) rfl hEval hSafe
      hPc0 hFr0 rfl rfl rfl hRo0 hRef0 hWf0 hRun with
    ⟨hEnvFin, hR0Fin, mst', hRef', hWf', hMem'⟩
  refine ⟨hEnvFin, mst', hRef', hWf', ?_⟩
  rcases hPost with ⟨hNe, rfl⟩ | ⟨rfl, newVal, hLe, rfl⟩
  · exact Or.inl ⟨by rw [hR0Fin]; exact hNe, hMem'⟩
  · exact Or.inr ⟨hR0Fin, newVal, hLe, hMem'⟩

end EquivAsymmetricSvm
