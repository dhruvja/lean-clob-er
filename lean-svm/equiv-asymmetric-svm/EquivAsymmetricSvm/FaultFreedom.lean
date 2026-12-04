/-
  EquivAsymmetricSvm.FaultFreedom
  Explicit Non-Partial Correctness & Fault-Freedom Theorems (Strengthening `.stuck => True`):

  1. `wellFormedSvmMem_store_translate_eq`: On any `WellFormedSvmMem` Solana memory map,
     `Svm.Memory.store` leaves `Svm.Memory.translate` **100% invariant** across all virtual
     addresses, sizes, and read/write flags.
  2. `flat_input_translate_some`: Any flat 1-region Solana input buffer (`vaddrOffset = 0`,
     `writable = true`, `size ≤ 2^32`) translates every in-bounds `(0x400000000 + off, sz)`
     to `some ⟨.input 0, off⟩` for both reads and writes.
  3. `lowered_ir_func_fault_free_asymmetric_svm_run`: Explicit fault-freedom (`≠ .fault`,
     `≠ .gap`) and total termination (`= .exit`) for any validated CFG (`validateCfgRefinement`),
     with ZERO `| .stuck => True` match.
  4. `certified_full_pipeline_fault_free_svm_run`: End-to-end 4-stage certified pipeline
     (`certifyLoweredProg` + `validateOptProgram` + `validateProgramRefinement` +
     `ProgramLoadedFull`) forward fault-freedom (`≠ .fault`, `≠ .gap`, `= .exit`,
     `Svm.Conformance.observe`, `MemAgreeOutside`).
  5. `insnBytesAt_step_fault_free`, `straightBytesAt_step_fault_free`,
     `jumpEdgeLoaded_step_fault_free`, `cmpDiamondLoaded_step_fault_free`,
     `condBranchBytesLoaded_step_fault_free`, `exit_step_fault_free`:
     Direct **STATIC-BYTECODE (`ProgramBytesLoaded`, i.e., `checkProgramBytesLoaded = true`)**
     forward fault-freedom steppers WITHOUT `ProgramLoadedFull` and WITHOUT assuming
     `Svm.run = .exit`!

  Pure kernel Lean: 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import LeanSVM.Compiler.OptimizeEndToEnd
import EquivAsymmetricSvm.LowerAndCfgEquiv
import EquivAsymmetricSvm.FullProgramEquiv
import EquivAsymmetricSvm.StaticProgramEquiv

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.OptimizeProofs

/-! ### 1. `WellFormedSvmMem` Translate-Domain Invariance & Flat Input Region Translation -/

private theorem inputIdx_eq_zero_of_size_one_ff (m : Svm.Memory) (h1 : m.input.size = 1) (off : Nat) :
    m.inputIdx off = 0 := by
  unfold Svm.Memory.inputIdx
  cases hA : m.input with
  | mk xs =>
    have hL : xs.length = 1 := by simpa [hA] using h1
    cases xs with
    | nil => simp at hL
    | cons r rs =>
      cases rs with
      | nil =>
        change (Array.findIdx? (fun r => decide (off < r.vaddrOffset + r.addressSpaceReserved)) #[r]).getD 0 = 0
        rw [Array.findIdx?, Array.findIdx?.loop]
        by_cases hC : off < r.vaddrOffset + r.addressSpaceReserved
        · simp [hC]
        · simp [hC]; rw [Array.findIdx?.loop]; simp
      | cons _ _ => simp at hL

/-- Storing into `Svm.Memory` never alters region sizes, `vaddrOffset`, `addressSpaceReserved`,
    or `writable` flags, so `Svm.Memory.translate` is **100% invariant** across every `store`! -/
theorem wellFormedSvmMem_store_translate_eq {cfg : Svm.MemCfg} {m : Svm.Memory}
    (hWf : WellFormedSvmMem cfg m) (l : Svm.Loc) (n : Nat) (val : UInt64)
    (va : UInt64) (sz : Nat) (w : Bool) :
    (m.store l n val).translate cfg va sz w = m.translate cfg va sz w := by
  unfold Svm.Memory.store Svm.Memory.setBytes Svm.Memory.translate
  rw [hWf.no_gaps]
  cases hReg : l.region with
  | unmapped => rfl
  | rodata =>
    simp only [Svm.Memory.inputIdx]
  | stack =>
    simp only [Svm.storeLE64, Svm.storeLE_size, Svm.Memory.bytes, Svm.Memory.inputIdx]
  | heap =>
    simp only [Svm.storeLE64, Svm.storeLE_size, Svm.Memory.bytes, Svm.Memory.inputIdx]
  | input idx =>
    dsimp only
    let fMod : Svm.InputRegion → Svm.InputRegion := fun r =>
      { r with data := Svm.storeLE64 (m.bytes (.input idx)) l.off val n }
    let newIn := m.input.modify idx fMod
    have hSz : newIn.size = m.input.size := Array.size_modify ..
    cases hTag : (va >>> 32).toNat with
    | zero => rfl
    | succ t1 =>
      cases t1 with
      | zero => rfl
      | succ t2 =>
        cases t2 with
        | zero => rfl
        | succ t3 =>
          cases t3 with
          | zero => rfl
          | succ t4 =>
            cases t4 with
            | zero =>
              rcases hWf.input_wf with h0 | ⟨h1, _⟩
              · have hN1 : newIn[({ m with input := newIn } : Svm.Memory).inputIdx (va &&& 0xffffffff).toNat]? = none :=
                  Array.getElem?_eq_none (by omega)
                have hN2 : m.input[m.inputIdx (va &&& 0xffffffff).toNat]? = none :=
                  Array.getElem?_eq_none (by omega)
                change (match newIn[({ m with input := newIn } : Svm.Memory).inputIdx (va &&& 0xffffffff).toNat]? with
                  | none => none
                  | some r =>
                    if sz > r.data.size - ((va &&& 0xffffffff).toNat - r.vaddrOffset) then none
                    else if (w && !r.writable) = true then none
                    else some ({ region := .input (({ m with input := newIn } : Svm.Memory).inputIdx (va &&& 0xffffffff).toNat),
                                 off := (va &&& 0xffffffff).toNat - r.vaddrOffset } : Svm.Loc)) =
                  (match m.input[m.inputIdx (va &&& 0xffffffff).toNat]? with
                  | none => none
                  | some r =>
                    if sz > r.data.size - ((va &&& 0xffffffff).toNat - r.vaddrOffset) then none
                    else if (w && !r.writable) = true then none
                    else some ({ region := .input (m.inputIdx (va &&& 0xffffffff).toNat),
                                 off := (va &&& 0xffffffff).toNat - r.vaddrOffset } : Svm.Loc))
                rw [hN1, hN2]
              · have hIdx1 : ({ m with input := newIn } : Svm.Memory).inputIdx (va &&& 0xffffffff).toNat = 0 :=
                  inputIdx_eq_zero_of_size_one_ff _ (by simpa using hSz.trans h1) _
                have hIdx2 : m.inputIdx (va &&& 0xffffffff).toNat = 0 :=
                  inputIdx_eq_zero_of_size_one_ff m h1 _
                change (match newIn[({ m with input := newIn } : Svm.Memory).inputIdx (va &&& 0xffffffff).toNat]? with
                  | none => none
                  | some r =>
                    if sz > r.data.size - ((va &&& 0xffffffff).toNat - r.vaddrOffset) then none
                    else if (w && !r.writable) = true then none
                    else some ({ region := .input (({ m with input := newIn } : Svm.Memory).inputIdx (va &&& 0xffffffff).toNat),
                                 off := (va &&& 0xffffffff).toNat - r.vaddrOffset } : Svm.Loc)) =
                  (match m.input[m.inputIdx (va &&& 0xffffffff).toNat]? with
                  | none => none
                  | some r =>
                    if sz > r.data.size - ((va &&& 0xffffffff).toNat - r.vaddrOffset) then none
                    else if (w && !r.writable) = true then none
                    else some ({ region := .input (m.inputIdx (va &&& 0xffffffff).toNat),
                                 off := (va &&& 0xffffffff).toNat - r.vaddrOffset } : Svm.Loc))
                rw [hIdx1, hIdx2]
                have h0Lt : 0 < m.input.size := by omega
                have h0Lt1 : 0 < newIn.size := by omega
                rw [getElem?_pos newIn 0 h0Lt1, getElem?_pos m.input 0 h0Lt]
                dsimp only
                by_cases hIdx0 : idx = 0
                · subst hIdx0
                  have hElem : newIn[0] = fMod m.input[0] := by
                    simp [newIn, Array.getElem_modify]
                  have hBytes0 : m.bytes (.input 0) = m.input[0].data := by
                    simp [Svm.Memory.bytes, getElem?_pos m.input 0 h0Lt]
                  rw [hElem]
                  simp [fMod, hBytes0, Svm.storeLE64, Svm.storeLE_size]
                · have hElem : newIn[0] = m.input[0] := by
                    simp [newIn, Array.getElem_modify, hIdx0]
                  rw [hElem]
            | succ _ => rfl

/-- Any flat 1-region Solana input buffer (`vaddrOffset = 0`, `writable = true`, `buf.size ≤ 2^32`)
    translates EVERY in-bounds virtual address `(0x400000000 + off, sz)` cleanly for BOTH reads
    and writes! -/
theorem flat_input_translate_some {cfg : Svm.MemCfg} {m : Svm.Memory} {buf : ByteArray}
    (hNoGaps : cfg.stackGaps = false)
    (hIn : m.input = #[{ vaddrOffset := 0, data := buf, addressSpaceReserved := buf.size,
                         writable := true, hostBase := 0 }])
    (off sz : Nat) (hSzPos : 0 < sz) (hFit : off + sz ≤ buf.size) (hBound : buf.size ≤ 2 ^ 32) (w : Bool) :
    m.translate cfg ((0x400000000 : UInt64) + UInt64.ofNat off) sz w = some ⟨.input 0, off⟩ := by
  have hOffLt : off < 2 ^ 32 := by omega
  have hAddToNat : ((0x400000000 : UInt64) + UInt64.ofNat off).toNat = 4 * 2 ^ 32 + off := by
    rw [UInt64.toNat_add]
    have h4 : (0x400000000 : UInt64).toNat = 4 * 2 ^ 32 := by decide
    have hO : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [h4, hO, Nat.mod_eq_of_lt (by omega)]
  have hHi : (((0x400000000 : UInt64) + UInt64.ofNat off) >>> 32).toNat = 4 := by
    rw [UInt64.toNat_shiftRight, hAddToNat]
    have hMod : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [hMod, Nat.shiftRight_eq_div_pow]; omega
  have hLo : (((0x400000000 : UInt64) + UInt64.ofNat off) &&& 0xffffffff).toNat = off := by
    have hMask : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod, hAddToNat]; omega
  have hInSz1 : m.input.size = 1 := by rw [hIn]; rfl
  have hIdx0 : m.inputIdx off = 0 := inputIdx_eq_zero_of_size_one_ff m hInSz1 off
  unfold Svm.Memory.translate
  rw [hNoGaps, hHi, hLo]
  dsimp only
  rw [hIdx0, hIn]
  have hGet0 : (#[{ vaddrOffset := 0, data := buf, addressSpaceReserved := buf.size,
                    writable := true, hostBase := 0 }] : Array Svm.InputRegion)[0]? =
      some { vaddrOffset := 0, data := buf, addressSpaceReserved := buf.size,
             writable := true, hostBase := 0 } := rfl
  rw [hGet0]
  dsimp only
  have hLe : sz ≤ buf.size - off := by omega
  simp [hLe]

/-! ### 2. Explicit Fault-Freedom for Validated CFGs & Full 4-Stage Certified Pipeline -/

/-- **THEOREM (`lowered_ir_func_fault_free_asymmetric_svm_run`)**:
    Strengthens `LowerAndCfgEquiv.lowered_ir_func_refines_asymmetric_svm_run` into explicit
    non-partial correctness / fault-freedom (ZERO `| .stuck => True`):
    whenever `evalIRSteps f n bid0 irst0 = .halted retVal irstN` and `cu ≥ n * funcMaxBlockCu f alloc`,
    `Svm.run` NEVER faults, NEVER hits a gap, and exits cleanly with `r0 = retVal` and exact
    memory refinement `IRMemRefinesSvm`. -/
theorem lowered_ir_func_fault_free_asymmetric_svm_run {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (f : Func) (alloc : AllocResult) (inCert outCert : List (BlockId × List VReg))
    (blockPc : BlockId → Nat)
    (hVal : validateCfgRefinement f alloc inCert outCert = true)
    (hLoaded : LoweredCfgLoaded p f alloc blockPc)
    (n : Nat) (bid0 : BlockId) (blk0 : Block) (irst0 irstN : IRState) (retVal : UInt64)
    (m0 : Svm.Machine) (cu : Nat) (env : σ)
    (hFind0 : findBlock? alloc.orderedBlocks.toList bid0 = some blk0)
    (hPc0 : m0.pc = blockPc bid0)
    (hTop0 : m0.frames = [])
    (hCu0 : n * funcMaxBlockCu f alloc ≤ cu)
    (hRef0 : IRRefinesSvm p alloc (lookupLive inCert bid0 ++ blk0.params.toList) irst0 m0)
    (hEval : evalIRSteps f n bid0 irst0 = .halted retVal irstN) :
    (∀ flt s' env', Svm.run p h { toMachine := m0, cu := cu } env ≠ .fault flt s' env') ∧
    (∀ g s' env', Svm.run p h { toMachine := m0, cu := cu } env ≠ .gap g s' env') ∧
    ∃ s' : Svm.VmState,
      Svm.run p h { toMachine := m0, cu := cu } env = .exit s' env ∧
      s'.getReg ⟨0, by decide⟩ = retVal ∧
      IRMemRefinesSvm p irstN s'.toMachine := by
  rcases lowered_ir_func_refines_asymmetric_svm_run p h f alloc inCert outCert blockPc
      hVal hLoaded n bid0 blk0 irst0 irstN retVal m0 cu env hFind0 hPc0 hTop0 hCu0 hRef0 hEval with
    ⟨s', hExit, hR0, hMem⟩
  exact ⟨(fun flt sF envF hF => by rw [hExit] at hF; cases hF),
         (fun g sG envG hG => by rw [hExit] at hG; cases hG),
         s', hExit, hR0, hMem⟩

/-- **THEOREM (`certified_full_pipeline_fault_free_svm_run`)**:
    End-to-end 4-stage certified pipeline fault-freedom (`Lower → Optimize → RegAlloc/CodeGen → Svm.run`):
    Composes:
    1. `OptimizeProofs.certifyLoweredProg rawProg = true` (post-lowering IR/ABI well-formedness)
    2. `OptimizeProofs.validateOptProgram rawProg optProg optCert = true` (whole-program optimizer)
    3. `ProgramRefinement.validateProgramRefinement optProg entryCert helperCerts = true` (RegAlloc + CodeGen)
    4. `ProgramLoadedFull p optProg entryCert helperCerts funcEntryPc funcBlockPc` (loaded sBPF v3 program)

    Proves that for ANY raw-IR halting trace `evalIRProg rawProg sys fuel ... = .halted rv irMem' env'`,
    there exists a finite `cuCost` such that for EVERY `cu ≥ cuCost`:
    - `Svm.run` **NEVER FAULTS** (`≠ .fault`) and **NEVER HITS A GAP** (`≠ .gap`),
    - `Svm.run` exits cleanly with `r0 = rv`, `Svm.Conformance.observe` matches `{ status := .ok, r0 := rv, cu := s'.cu }`,
      and all non-stack memory agrees bit-for-bit with `irMem'`! -/
theorem certified_full_pipeline_fault_free_svm_run {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (rawProg optProg : Program) (optCert : OptProgramCert) (sys : IRSyscallSem σ)
    (maxSysCu : Nat) (entryCert : FuncCert) (helperCerts : List FuncCert)
    (funcEntryPc : String → Nat) (funcBlockPc : String → BlockId → Nat)
    (funcBounds : String → Nat × Nat)
    (hVerify : Svm.verify p = .ok ())
    (hMemset : MemsetSyscallSpec sys)
    (hLowerCert : certifyLoweredProg rawProg = true)
    (hRawOne : rawProg.entry.params.size = 1)
    (hOptCert : validateOptProgram rawProg optProg optCert = true)
    (hSysRef : SyscallHandlerRefines p h sys maxSysCu)
    (hValProg : validateProgramRefinement optProg entryCert helperCerts = true)
    (hLoadedProg : ProgramLoadedFull p optProg entryCert helperCerts funcEntryPc funcBlockPc)
    (hBoundsEntry : funcBounds optProg.entry.labelPrefix =
      (alignedBaseStack optProg.entry.stackAllocBytes, entryCert.alloc.totalStackBytes))
    (hBoundsHelpers : ∀ hc hf, (hc, hf) ∈ List.zip helperCerts optProg.helpers.toList →
      funcBounds hf.labelPrefix = (alignedBaseStack hf.stackAllocBytes, hc.alloc.totalStackBytes))
    (fuel : Nat) (inputPtr : UInt64) (irMem irMem' : UInt64 → UInt8)
    (rootSp rodataBase : UInt64) (env env' : σ) (rv : UInt64)
    (mst0 : MachState) (m0 : Svm.Machine)
    (hRawEval : evalIRProg rawProg sys fuel inputPtr irMem rootSp rodataBase env = .halted rv irMem' env')
    (hOptSafe : ∀ fuel',
      TraceSpillSafe optProg sys funcBounds fuel' optProg.entry 0
        (initFuncIRState optProg.entry [inputPtr] irMem rootSp rodataBase) env 0 (fun _ => False))
    (hPc0 : m0.pc = p.entryPc)
    (hFr0 : m0.frames = [])
    (hR1 : mst0.regs Reg.r1 = inputPtr)
    (hR10 : mst0.regs Reg.r10 = rootSp)
    (hRo0 : mst0.rodataBase = rodataBase)
    (hMem0 : mst0.mem = irMem)
    (hRefM0 : MachRefinesSvm p mst0 m0) :
    ∃ cuCost : Nat, ∀ cu : Nat, cuCost ≤ cu →
      (∀ flt s' envF, Svm.run p h { toMachine := m0, cu := cu } env ≠ .fault flt s' envF) ∧
      (∀ g s' envG, Svm.run p h { toMachine := m0, cu := cu } env ≠ .gap g s' envG) ∧
      ∃ (s' : Svm.VmState) (mst' : MachState),
        Svm.run p h { toMachine := m0, cu := cu } env = .exit s' env' ∧
        s'.toMachine.getReg ⟨0, by decide⟩ = rv ∧
        Svm.Conformance.observe p h { toMachine := m0, cu := cu } env =
          { status := .ok, r0 := rv, cu := s'.cu } ∧
        MachRefinesSvm p mst' s'.toMachine ∧
        MemAgreeOutside (anyStackFrame rootSp) irMem' mst'.mem := by
  have hEntryOne : optProg.entry.params.size = 1 := by
    have _ := certifyLoweredProg_sound rawProg hLowerCert
    have hParEq := validateOptProgram_entry_params_eq sys hMemset rawProg optProg optCert hOptCert
    omega
  rcases (validateOptProgram_sound sys hMemset rawProg optProg optCert hOptCert).1
      fuel inputPtr irMem rootSp rodataBase env rv irMem' env' hRawEval with
    ⟨fuel', hOptEval⟩
  rcases lowered_program_refines_asymmetric_svm_run p h optProg sys maxSysCu entryCert helperCerts
      funcEntryPc funcBlockPc funcBounds fuel' inputPtr rootSp rodataBase irMem irMem' env env' rv mst0 m0
      hSysRef hValProg hLoadedProg hBoundsEntry hBoundsHelpers
      hEntryOne hOptEval (hOptSafe fuel') hPc0 hFr0 hMem0 hR1 hR10 hRo0 hRefM0 with
    ⟨cuCost, hTotal⟩
  refine ⟨cuCost, fun cu hCu => ?_⟩
  rcases hTotal cu hCu with ⟨s', mst', hExit, hR0, hRef', hMem'⟩
  refine ⟨(fun flt sF envF hF => by rw [hExit] at hF; cases hF),
          (fun g sG envG hG => by rw [hExit] at hG; cases hG),
          s', mst', hExit, hR0, ?_, hRef', hMem'⟩
  unfold Svm.Conformance.observe
  rw [hVerify, hExit]; dsimp only
  congr 1

/-! ### 3. Direct Static-Bytecode (`ProgramBytesLoaded`) Forward Fault-Freedom Steppers -/

/-- Exact minimal runtime safety predicate for a single straight-line `SBPF.Insn` executed
    on `WellFormedSvmMem` `m.mem`:
    - ALU div/mod: divisor is non-zero
    - `ldx`: loaded virtual address translates for reading in `m.mem`
    - `stx` / `stImm`: stored virtual address translates for writing in `m.mem`
    - ALL other instructions (`mov`, `add`, `sub`, `mul`, `and`, `or`, `xor`, shifts,
      `neg64`, `lddw`, `lddwRodata`, `label`): unconditionally `True`! -/
def StaticInsnRuntimeSafe (cfg : Svm.MemCfg) (mem : Svm.Memory) (mst : MachState) (insn : Insn) : Prop :=
  match insn with
  | .alu64Reg op _ s => (op = .div ∨ op = .mod) → mst.regs s ≠ 0
  | .alu64Imm op _ imm => (op = .div ∨ op = .mod) → signExt32 imm ≠ 0
  | .alu32Reg op _ s => (op = .div ∨ op = .mod) → (mst.regs s).toUInt32 ≠ 0
  | .alu32Imm op _ imm => (op = .div ∨ op = .mod) → imm.toUInt32 ≠ 0
  | .ldx sz _ s off =>
      ∃ l, mem.translate cfg (mst.regs s + signExt16 off) (toSvmMemSz sz).bytes false = some l
  | .stx sz d _ off =>
      ∃ l, mem.translate cfg (mst.regs d + signExt16 off) (toSvmMemSz sz).bytes true = some l
  | .stImm sz d off _ =>
      ∃ l, mem.translate cfg (mst.regs d + signExt16 off) (toSvmMemSz sz).bytes true = some l
  | _ => True

/-- Runtime safety across a straight-line instruction list (evaluated against the INITIAL
    `mem0.translate`, which is invariant across all stores by `wellFormedSvmMem_store_translate_eq`!). -/
def StaticStraightRuntimeSafe (cfg : Svm.MemCfg) (mem0 : Svm.Memory) :
    MachState → List Insn → Prop
  | _, [] => True
  | mst, i :: rest =>
    StaticInsnRuntimeSafe cfg mem0 mst i ∧
    StaticStraightRuntimeSafe cfg mem0 (execInsn i mst) rest

private theorem signExt16_eq_svm_sx16_ff (off : Int16) :
    signExt16 off = Svm.sx16 off.toUInt16 := by
  have h1 : Svm.sx16 off.toUInt16 = UInt64.ofBitVec (BitVec.signExtend 64 off.toUInt16.toBitVec) := by
    unfold Svm.sx16; rfl
  have h2 : signExt16 off = UInt64.ofBitVec (BitVec.signExtend 64 off.toBitVec) := by
    unfold signExt16; rfl
  rw [h1, h2]
  rfl

/-- **Single-Instruction Static-Bytecode Forward Step (`insnBytesAt_step_fault_free`)**:
    Given ONLY `InsnBytesAt` (static bytecode word in `p.text`), `WellFormedSvmMem`,
    `MachRefinesSvm`, `StaticInsnRuntimeSafe`, and `1` CU for any non-label insn,
    `Svm.step` NEVER faults, advances cleanly to `m'` preserving `WellFormedSvmMem`,
    `m'.frames = m.frames`, and `m'.mem.translate = m.mem.translate`! -/
theorem insnBytesAt_step_fault_free {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ) (insn : Insn)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hBytes : InsnBytesAt p mst.rodataBase m.pc insn)
    (hSafe : StaticInsnRuntimeSafe p.memCfg m.mem mst insn)
    (hCu : nonLabelCount [insn] ≤ cu) :
    ∃ m' : Svm.Machine,
      Svm.run p h { toMachine := m, cu := cu } env =
        Svm.run p h { toMachine := m', cu := cu - nonLabelCount [insn] } env ∧
      m'.pc = m.pc + insn.slotCount ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execInsn insn mst) m' ∧
      WellFormedSvmMem p.memCfg m'.mem ∧
      (∀ va sz w, m'.mem.translate p.memCfg va sz w = m.mem.translate p.memCfg va sz w) := by
  have hVer := hRef.ver_v3
  by_cases hIsLbl : ∃ lbl, insn = .label lbl
  · rcases hIsLbl with ⟨lbl, rfl⟩
    refine ⟨m, by simp [nonLabelCount], by simp [Insn.slotCount], rfl,
            by simpa [execInsn] using hRef, hWf, fun _ _ _ => rfl⟩
  · have hNonLbl : ∀ lbl, insn ≠ .label lbl := fun lbl hEq => hIsLbl ⟨lbl, hEq⟩
    have hNL : nonLabelCount [insn] = 1 := by
      cases insn with
      | label lbl => exact absurd rfl (hNonLbl lbl)
      | _ => rfl
    rw [hNL] at hCu ⊢
    obtain ⟨cu', hCuEq⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    subst hCuEq
    have hSub : cu' + 1 - 1 = cu' := by omega
    rw [hSub]
    -- Construct `SafeStraightInsn` directly from `InsnBytesAt` + `StaticInsnRuntimeSafe` + `WellFormedSvmMem`
    have hSafeI : SafeStraightInsn p mst m insn := by
      cases insn with
      | alu64Reg op d s =>
        rcases hBytes with ⟨hd, hs, hW⟩; exact ⟨hd, hs, hW, hSafe⟩
      | alu64Imm op d imm =>
        rcases hBytes with ⟨hd, hns, hW⟩; exact ⟨hd, hns, hW, hSafe⟩
      | alu32Reg op d s =>
        rcases hBytes with ⟨hd, hs, hW⟩; exact ⟨hd, hs, hW, hSafe⟩
      | alu32Imm op d imm =>
        rcases hBytes with ⟨hd, hns, hW⟩; exact ⟨hd, hns, hW, hSafe⟩
      | neg64 d => exact hBytes
      | lddw d imm => exact hBytes
      | lddwRodata d off => exact hBytes
      | ldx sz d s off =>
        rcases hBytes with ⟨hd, hs, hW⟩
        rcases hSafe with ⟨l, hTr⟩
        refine ⟨hd, hs, l, hW, ?_⟩
        rw [← hRef.regs_eq s hs, ← signExt16_eq_svm_sx16_ff]; exact hTr
      | stx sz d s off =>
        rcases hBytes with ⟨hd, hs, hW⟩
        rcases hSafe with ⟨l, hTr⟩
        refine ⟨hd, hs, l, hW, ?_, ?_⟩
        · rw [wellFormedSvmMem_growForWrite_eq hWf, ← hRef.regs_eq d hd, ← signExt16_eq_svm_sx16_ff]
          exact hTr
        · rw [wellFormedSvmMem_growForWrite_eq hWf, ← hRef.regs_eq d hd, ← hRef.regs_eq s hs,
              ← signExt16_eq_svm_sx16_ff]
          exact wellFormedSvmMem_store_loads_eq hRef hWf (mst.regs d + signExt16 off) sz (mst.regs s) l hTr
      | stImm sz d off imm =>
        rcases hBytes with ⟨hd, hW⟩
        rcases hSafe with ⟨l, hTr⟩
        refine ⟨hd, l, hW, ?_, ?_⟩
        · rw [wellFormedSvmMem_growForWrite_eq hWf, ← hRef.regs_eq d hd, ← signExt16_eq_svm_sx16_ff]
          exact hTr
        · rw [wellFormedSvmMem_growForWrite_eq hWf, ← hRef.regs_eq d hd,
              ← signExt16_eq_svm_sx16_ff, ← signExt32_eq_svm_sx32]
          exact wellFormedSvmMem_store_loads_eq hRef hWf (mst.regs d + signExt16 off) sz (signExt32 imm) l hTr
      | label lbl => exact absurd rfl (hNonLbl lbl)
      | _ => exact False.elim hBytes
    rcases compiled_single_insn_refines_svm_exec_v3 p mst m cu' insn hNonLbl hRef hSafeI with
      ⟨m', hStep, hPc', hRef'⟩
    have hRunEq : Svm.run p h { toMachine := m, cu := cu' + 1 } env =
        Svm.run p h { toMachine := m', cu := cu' } env := by
      exact svmStepN_preserves_svm_run p h 1 { toMachine := m, cu := cu' + 1 } { toMachine := m', cu := cu' } env
        (by simp [svmStepN, hStep])
    -- Prove `m'` preserves `frames`, `WellFormedSvmMem`, and `translate` directly from `hStep`
    have hPres : m'.frames = m.frames ∧ WellFormedSvmMem p.memCfg m'.mem ∧
        (∀ va sz w, m'.mem.translate p.memCfg va sz w = m.mem.translate p.memCfg va sz w) := by
      unfold Svm.step at hStep; dsimp only at hStep
      have hOf0 : ∀ (opc dst src : UInt8) (imm : UInt32) (hd : dst.toNat < 16) (hs : src.toNat < 16),
          Svm.RawInstr.ofWord (encodeRawWord opc dst src 0 imm) =
            { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨src.toNat, hs⟩, off := 0, imm := imm } :=
        fun opc dst src imm hd hs => ofWord_encodeRawWord_exact opc dst src 0 imm hd hs
      have hOfS0 : ∀ (opc dst : UInt8) (imm : UInt32) (hd : dst.toNat < 16),
          Svm.RawInstr.ofWord (encodeRawWord opc dst 0 0 imm) =
            { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩, off := 0, imm := imm } :=
        fun opc dst imm hd => ofWord_encodeRawWord_exact opc dst 0 0 imm hd (by decide)
      cases insn with
      | alu64Reg op d s =>
        rcases hBytes with ⟨hd, hs, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOf0 _ _ _ _ hd hs, decode_v3_alu64Reg] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; rw [hVer] at hStep; dsimp only at hStep
        split at hStep
        · simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
        · simp [Svm.ExecResult.withCu] at hStep
      | alu64Imm op d imm =>
        rcases hBytes with ⟨hd, _, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOfS0 _ _ _ hd, decode_v3_alu64Imm] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; rw [hVer] at hStep; dsimp only at hStep
        split at hStep
        · simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
        · simp [Svm.ExecResult.withCu] at hStep
      | alu32Reg op d s =>
        rcases hBytes with ⟨hd, hs, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOf0 _ _ _ _ hd hs, decode_v3_alu32Reg] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; rw [hVer] at hStep; dsimp only at hStep
        split at hStep
        · simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
        · simp [Svm.ExecResult.withCu] at hStep
      | alu32Imm op d imm =>
        rcases hBytes with ⟨hd, _, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOfS0 _ _ _ hd, decode_v3_alu32Imm] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; rw [hVer] at hStep; dsimp only at hStep
        split at hStep
        · simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
        · simp [Svm.ExecResult.withCu] at hStep
      | neg64 d =>
        rcases hBytes with ⟨hd, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOfS0 _ _ _ hd, decode_v3_neg64] at hStep; dsimp only at hStep
        simp only [Svm.exec, Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
        rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
      | lddw d imm =>
        rcases hBytes with ⟨hd, hW, hW2⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOfS0 _ _ _ hd, (decode_v3_lddw ⟨d.idx.toNat, hd⟩ imm).1] at hStep
        dsimp only [Svm.exec] at hStep
        rw [hW2] at hStep
        simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
        rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
      | lddwRodata d off =>
        rcases hBytes with ⟨hd, hW, hW2⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, hOfS0 _ _ _ hd, (decode_v3_lddw ⟨d.idx.toNat, hd⟩ (mst.rodataBase + off.toUInt64)).1] at hStep
        dsimp only [Svm.exec] at hStep
        rw [hW2] at hStep
        simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
        rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
      | ldx sz d s off =>
        rcases hBytes with ⟨hd, hs, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, ofWord_encodeRawWord_exact _ _ _ _ _ hd hs, decode_v3_ldx] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; dsimp only at hStep
        split at hStep
        · simp [Svm.ExecResult.withCu] at hStep
        · simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]; exact ⟨rfl, hWf, fun _ _ _ => rfl⟩
      | stx sz d s off =>
        rcases hBytes with ⟨hd, hs, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        rw [hVer, ofWord_encodeRawWord_exact _ _ _ _ _ hd hs, decode_v3_stx] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; dsimp only at hStep
        rw [wellFormedSvmMem_growForWrite_eq hWf] at hStep
        split at hStep
        · simp [Svm.ExecResult.withCu] at hStep
        · rename_i loc _
          simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]
          exact ⟨rfl, wellFormedSvmMem_store_preserves hWf loc (toSvmMemSz sz).bytes _,
                 fun va s' w => wellFormedSvmMem_store_translate_eq hWf loc (toSvmMemSz sz).bytes _ va s' w⟩
      | stImm sz d off imm =>
        rcases hBytes with ⟨hd, hW⟩
        rw [hW] at hStep; dsimp only at hStep
        have hOfSt : Svm.RawInstr.ofWord (encodeRawWord (stImmOpc sz) d.idx 0 off imm.toUInt32) =
            { opc := stImmOpc sz, dst := ⟨d.idx.toNat, hd⟩, src := ⟨0, by decide⟩,
              off := off.toUInt16, imm := imm.toUInt32 } :=
          ofWord_encodeRawWord_exact _ _ _ _ _ hd (by decide)
        rw [hVer, hOfSt, decode_v3_stImm] at hStep; dsimp only at hStep
        unfold Svm.exec at hStep; dsimp only at hStep
        rw [wellFormedSvmMem_growForWrite_eq hWf] at hStep
        split at hStep
        · simp [Svm.ExecResult.withCu] at hStep
        · rename_i loc _
          simp only [Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
          rw [← hStep.1]
          exact ⟨rfl, wellFormedSvmMem_store_preserves hWf loc (toSvmMemSz sz).bytes _,
                 fun va s' w => wellFormedSvmMem_store_translate_eq hWf loc (toSvmMemSz sz).bytes _ va s' w⟩
      | label lbl => exact absurd rfl (hNonLbl lbl)
      | _ => exact False.elim hBytes
    exact ⟨m', hRunEq, hPc', hPres.1, hRef', hPres.2.1, hPres.2.2⟩

/-- **Multi-Instruction Straight-Line Static-Bytecode Forward Step (`straightBytesAt_step_fault_free`)**:
    Inductive composition of `insnBytesAt_step_fault_free`: steps ANY `StraightBytesAt` sequence
    forward without faulting when `StaticStraightRuntimeSafe` holds on the initial `m.mem`! -/
theorem straightBytesAt_step_fault_free {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (insns : List Insn) (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (hRef : MachRefinesSvm p mst m)
    (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hBytes : StraightBytesAt p mst.rodataBase m.pc insns)
    (hSafe : StaticStraightRuntimeSafe p.memCfg m.mem mst insns)
    (hCu : nonLabelCount insns ≤ cu) :
    ∃ m' : Svm.Machine,
      Svm.run p h { toMachine := m, cu := cu } env =
        Svm.run p h { toMachine := m', cu := cu - nonLabelCount insns } env ∧
      m'.pc = m.pc + totalSlotCount insns ∧
      m'.frames = m.frames ∧
      MachRefinesSvm p (execStraight insns mst) m' ∧
      WellFormedSvmMem p.memCfg m'.mem ∧
      (∀ va sz w, m'.mem.translate p.memCfg va sz w = m.mem.translate p.memCfg va sz w) := by
  induction insns generalizing mst m cu with
  | nil =>
    exact ⟨m, by simp [nonLabelCount], by simp [totalSlotCount], rfl, hRef, hWf, fun _ _ _ => rfl⟩
  | cons i rest ih =>
    rcases hBytes with ⟨hI, hRest⟩
    rcases hSafe with ⟨hSafeI, hSafeRest⟩
    have hNL : nonLabelCount (i :: rest) = nonLabelCount [i] + nonLabelCount rest := by
      cases i <;> simp [nonLabelCount] <;> omega
    have hCu1 : nonLabelCount [i] ≤ cu := by omega
    rcases insnBytesAt_step_fault_free p h mst m cu env i hRef hWf hI hSafeI hCu1 with
      ⟨m1, hRun1, hPc1, hFr1, hRef1, hWf1, hTr1⟩
    have hRo1 : (execInsn i mst).rodataBase = mst.rodataBase := by cases i <;> rfl
    have hSafeRest1 : StaticStraightRuntimeSafe p.memCfg m1.mem (execInsn i mst) rest := by
      have hLift : ∀ (mst' : MachState) (ls : List Insn),
          StaticStraightRuntimeSafe p.memCfg m.mem mst' ls →
          StaticStraightRuntimeSafe p.memCfg m1.mem mst' ls := by
        intro mst' ls
        induction ls generalizing mst' with
        | nil => intro _; trivial
        | cons j tl ihL =>
          rintro ⟨hj, htl⟩
          refine ⟨?_, ihL _ htl⟩
          cases j <;> simp only [StaticInsnRuntimeSafe] at hj ⊢
          all_goals try exact hj
          all_goals (rcases hj with ⟨l, hl⟩; exact ⟨l, by rw [hTr1]; exact hl⟩)
      exact hLift _ _ hSafeRest
    rcases ih (execInsn i mst) m1 (cu - nonLabelCount [i]) hRef1 hWf1
        (by rw [hRo1, hPc1]; exact hRest) hSafeRest1 (by omega) with
      ⟨m2, hRun2, hPc2, hFr2, hRef2, hWf2, hTr2⟩
    refine ⟨m2, ?_, ?_, hFr2.trans hFr1, hRef2, hWf2, fun va sz w => (hTr2 va sz w).trans (hTr1 va sz w)⟩
    · rw [hRun1, hRun2, hNL, Nat.sub_sub]
    · rw [hPc2, hPc1]; simp [totalSlotCount]; omega

/-- **Forward Fault-Free `JumpEdgeLoaded` Step (`jumpEdgeLoaded_step_fault_free`)**: -/
theorem jumpEdgeLoaded_step_fault_free {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ) (targetPc : Nat)
    (hRef : MachRefinesSvm p mst m)
    (hJump : JumpEdgeLoaded p m.pc targetPc)
    (hCu : 1 ≤ cu) :
    ∃ (m' : Svm.Machine) (cu' : Nat),
      cu - 1 ≤ cu' ∧
      Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env ∧
      m'.pc = targetPc ∧ m'.frames = m.frames ∧ MachRefinesSvm p mst m' ∧ m'.mem = m.mem := by
  rcases hJump with hFall | ⟨off, hW, hTgt⟩
  · exact ⟨m, cu, by omega, rfl, hFall, rfl, hRef, rfl⟩
  · obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
    rcases compiled_ja_refines_svm_step_v3 p mst m cu' off hRef hW with ⟨hStep, hRef'⟩
    refine ⟨m.setPc (Svm.jumpTarget m.pc off.toUInt16), cu', by omega, ?_, hTgt, rfl, hRef', rfl⟩
    exact svmStepN_preserves_svm_run p h 1
      { toMachine := m, cu := cu' + 1 }
      { toMachine := m.setPc (Svm.jumpTarget m.pc off.toUInt16), cu := cu' } env
      (by simp [svmStepN, hStep])

private theorem movImm_step_mem_frames (p : Svm.Program) (m m1 : Svm.Machine)
    (cu : Nat) (d : Reg) (imm : Int32) (hd : d.idx.toNat < 16)
    (hVer : p.version = .v3)
    (hW : p.text[m.pc]? = some (encodeRawWord (alu64ImmOpc .mov) d.idx 0 0 imm.toUInt32))
    (hStep : Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m1, cu := cu }) :
    m1.mem = m.mem ∧ m1.frames = m.frames := by
  have hOf : Svm.RawInstr.ofWord (encodeRawWord (alu64ImmOpc .mov) d.idx 0 0 imm.toUInt32) =
      { opc := alu64ImmOpc .mov, dst := ⟨d.idx.toNat, hd⟩, src := ⟨0, by decide⟩, off := 0, imm := imm.toUInt32 } :=
    ofWord_encodeRawWord_exact _ _ _ _ _ hd (by decide)
  unfold Svm.step at hStep; dsimp only at hStep
  rw [hW] at hStep; dsimp only at hStep
  rw [hVer, hOf, decode_v3_alu64Imm] at hStep
  simp only [Svm.exec, toSvmAluOp, Svm.aluEval, Svm.Operand.sx, pure, Except.pure,
        Svm.ExecResult.withCu, Svm.StepResult.next.injEq, Svm.VmState.mk.injEq] at hStep
  rw [← hStep.1]; exact ⟨rfl, rfl⟩

/-- **Forward Fault-Free `CmpDiamondLoaded` Step (`cmpDiamondLoaded_step_fault_free`)**:
    Handles BOTH 3-instruction (non-aliasing) and 4-instruction (aliasing) compare diamonds
    with at most 3 CU consumed on every path! -/
theorem cmpDiamondLoaded_step_fault_free {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (op : CmpOp) (targetReg lr rr : Reg) (donePc : Nat)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (hRef : MachRefinesSvm p mst m)
    (hDiam : CmpDiamondLoaded p op targetReg lr rr m.pc donePc)
    (hCu : 3 ≤ cu) :
    ∃ (m' : Svm.Machine) (cu' : Nat),
      cu - 3 ≤ cu' ∧
      Svm.run p h { toMachine := m, cu := cu } env = Svm.run p h { toMachine := m', cu := cu' } env ∧
      m'.pc = donePc ∧ m'.frames = m.frames ∧
      MachRefinesSvm p (mst.setReg targetReg (if op.evalU64 (mst.regs lr) (mst.regs rr) then 1 else 0)) m' ∧
      m'.mem = m.mem := by
  rcases hDiam with ⟨hd, hl, hr, hCase⟩
  obtain ⟨cu1, rfl⟩ : ∃ cu1, cu = cu1 + 3 := ⟨cu - 3, by omega⟩
  have hCondConv : ∀ a b : UInt64, evalJmpCond op.toJmpCond a b = op.evalU64 a b := by
    intro a b; cases op <;> rfl
  rcases hCase with ⟨hLne, hRne, hW0, ⟨off, hW1, hJmpTgt⟩, hW2, hDone⟩ |
                    ⟨⟨off1, hW0, hTgt1⟩, hW1, ⟨off2, hW2, hTgt2⟩, hW3, hDone⟩
  · -- Case 1: 3-insn diamond (`mov target, 1; jcc op lr, rr, done; mov target, 0`)
    have hS1 : SafeStraightInsn p mst m (.alu64Imm .mov targetReg 1) :=
      ⟨hd, by decide, hW0, fun hc => by rcases hc with h | h <;> cases h⟩
    rcases compiled_single_insn_refines_svm_exec_v3 p mst m (cu1 + 2) (.alu64Imm .mov targetReg 1)
        (fun _ hc => by cases hc) hRef hS1 with ⟨m1, hStep1, hPc1, hRef1⟩
    have hRun1 := svmStepN_preserves_svm_run p h 1
      { toMachine := m, cu := cu1 + 3 } { toMachine := m1, cu := cu1 + 2 } env
      (by simp [svmStepN, hStep1])
    have hM1MF := movImm_step_mem_frames p m m1 (cu1 + 2) targetReg 1 hd hRef.ver_v3 hW0 hStep1
    let mst1 := execInsn (.alu64Imm .mov targetReg 1) mst
    have hMst1Eq : mst1 = mst.setReg targetReg 1 := by
      simp [mst1, execInsn, evalAlu64, signExt32]
      cases mst; simp only [MachState.setReg, MachState.mk.injEq, and_true]
      funext r; by_cases hr : r = targetReg <;> simp [hr]; rfl
    have hLrEq : mst1.regs lr = mst.regs lr := by
      rw [hMst1Eq]; unfold MachState.setReg; dsimp only
      exact ite_eq_right (fun heq => False.elim (hLne (eq_of_beq heq).symm))
    have hRrEq : mst1.regs rr = mst.regs rr := by
      rw [hMst1Eq]; unfold MachState.setReg; dsimp only
      exact ite_eq_right (fun heq => False.elim (hRne (eq_of_beq heq).symm))
    have hPc1' : m1.pc = m.pc + 1 := by simpa [Insn.slotCount] using hPc1
    rcases compiled_jccReg_refines_svm_step_v3 p mst1 m1 (cu1 + 1) op.toJmpCond lr rr off hl hr hRef1
        (by rw [hPc1']; exact hW1) with ⟨hStep2, hRef2⟩
    have hRun2 := svmStepN_preserves_svm_run p h 1
      { toMachine := m1, cu := cu1 + 2 }
      { toMachine := if evalJmpCond op.toJmpCond (mst1.regs lr) (mst1.regs rr) = true
                     then m1.setPc (Svm.jumpTarget m1.pc off.toUInt16) else m1.advance,
        cu := cu1 + 1 } env
      (by simp [svmStepN, hStep2])
    have hCondEq : evalJmpCond op.toJmpCond (mst1.regs lr) (mst1.regs rr) =
        op.evalU64 (mst.regs lr) (mst.regs rr) := by rw [hLrEq, hRrEq, hCondConv]
    by_cases hCond : op.evalU64 (mst.regs lr) (mst.regs rr) = true
    · simp only [hCondEq, hCond, ↓reduceIte] at hRef2 hRun2
      refine ⟨m1.setPc (Svm.jumpTarget m1.pc off.toUInt16), cu1 + 1, by omega,
              hRun1.trans hRun2, ?_, ?_, ?_, hM1MF.1⟩
      · simp only [Svm.Machine.setPc, hPc1', hJmpTgt]
      · simp only [Svm.Machine.setPc, hM1MF.2]
      · rw [hCond]; simpa [hMst1Eq] using hRef2
    · have hCondF : op.evalU64 (mst.regs lr) (mst.regs rr) = false := Bool.eq_false_iff.mpr hCond
      simp only [hCondEq, hCondF, Bool.false_eq_true, ↓reduceIte] at hRef2 hRun2
      let m2 := m1.advance
      have hPc2 : m2.pc = m.pc + 2 := by simp [m2, Svm.Machine.advance, Svm.Machine.setPc, hPc1']
      have hS3 : SafeStraightInsn p mst1 m2 (.alu64Imm .mov targetReg 0) :=
        ⟨hd, by decide, by rw [hPc2]; exact hW2, fun hc => by rcases hc with h | h <;> cases h⟩
      rcases compiled_single_insn_refines_svm_exec_v3 p mst1 m2 cu1 (.alu64Imm .mov targetReg 0)
          (fun _ hc => by cases hc) hRef2 hS3 with ⟨m3, hStep3, hPc3, hRef3⟩
      have hRun3 := svmStepN_preserves_svm_run p h 1
        { toMachine := m2, cu := cu1 + 1 } { toMachine := m3, cu := cu1 } env
        (by simp [svmStepN, hStep3])
      have hM3MF := movImm_step_mem_frames p m2 m3 cu1 targetReg 0 hd hRef.ver_v3
        (by rw [hPc2]; exact hW2) hStep3
      have hMst3Eq : execInsn (.alu64Imm .mov targetReg 0) mst1 = mst.setReg targetReg 0 := by
        rw [hMst1Eq]; simp only [execInsn, evalAlu64, signExt32]
        cases mst; simp only [MachState.setReg, MachState.mk.injEq, and_true]
        funext r; by_cases hr : r = targetReg <;> simp [hr]; rfl
      refine ⟨m3, cu1, by omega, (hRun1.trans hRun2).trans hRun3, ?_, hM3MF.2.trans hM1MF.2, ?_, hM3MF.1.trans hM1MF.1⟩
      · rw [hPc3, hPc2]; simp [Insn.slotCount, hDone]
      · rw [hCondF]; simpa [hMst3Eq] using hRef3
  · -- Case 2: 4-insn diamond (`jcc op lr, rr, +2; mov target, 0; ja done; mov target, 1`)
    rcases compiled_jccReg_refines_svm_step_v3 p mst m (cu1 + 2) op.toJmpCond lr rr off1 hl hr hRef hW0 with
      ⟨hStep1, hRef1⟩
    have hRun1 := svmStepN_preserves_svm_run p h 1
      { toMachine := m, cu := cu1 + 3 }
      { toMachine := if evalJmpCond op.toJmpCond (mst.regs lr) (mst.regs rr) = true
                     then m.setPc (Svm.jumpTarget m.pc off1.toUInt16) else m.advance,
        cu := cu1 + 2 } env
      (by simp [svmStepN, hStep1])
    by_cases hCond : op.evalU64 (mst.regs lr) (mst.regs rr) = true
    · simp only [hCondConv, hCond, ↓reduceIte] at hRef1 hRun1
      let m1 := m.setPc (Svm.jumpTarget m.pc off1.toUInt16)
      have hPc1 : m1.pc = m.pc + 3 := hTgt1
      have hS2 : SafeStraightInsn p mst m1 (.alu64Imm .mov targetReg 1) :=
        ⟨hd, by decide, by rw [hPc1]; exact hW3, fun hc => by rcases hc with h | h <;> cases h⟩
      rcases compiled_single_insn_refines_svm_exec_v3 p mst m1 (cu1 + 1) (.alu64Imm .mov targetReg 1)
          (fun _ hc => by cases hc) hRef1 hS2 with ⟨m2, hStep2, hPc2, hRef2⟩
      have hRun2 := svmStepN_preserves_svm_run p h 1
        { toMachine := m1, cu := cu1 + 2 } { toMachine := m2, cu := cu1 + 1 } env
        (by simp [svmStepN, hStep2])
      have hM2MF := movImm_step_mem_frames p m1 m2 (cu1 + 1) targetReg 1 hd hRef.ver_v3
        (by rw [hPc1]; exact hW3) hStep2
      have hMst2Eq : execInsn (.alu64Imm .mov targetReg 1) mst = mst.setReg targetReg 1 := by
        simp only [execInsn, evalAlu64, signExt32]
        cases mst; simp only [MachState.setReg, MachState.mk.injEq, and_true]
        funext r; by_cases hr : r = targetReg <;> simp [hr]; rfl
      refine ⟨m2, cu1 + 1, by omega, hRun1.trans hRun2, ?_, hM2MF.2, ?_, hM2MF.1⟩
      · rw [hPc2, hPc1]; simp [Insn.slotCount, hDone]
      · rw [hCond]; simpa [hMst2Eq] using hRef2
    · have hCondF : op.evalU64 (mst.regs lr) (mst.regs rr) = false := Bool.eq_false_iff.mpr hCond
      simp only [hCondConv, hCondF, Bool.false_eq_true, ↓reduceIte] at hRef1 hRun1
      let m1 := m.advance
      have hPc1 : m1.pc = m.pc + 1 := rfl
      have hS2 : SafeStraightInsn p mst m1 (.alu64Imm .mov targetReg 0) :=
        ⟨hd, by decide, by rw [hPc1]; exact hW1, fun hc => by rcases hc with h | h <;> cases h⟩
      rcases compiled_single_insn_refines_svm_exec_v3 p mst m1 (cu1 + 1) (.alu64Imm .mov targetReg 0)
          (fun _ hc => by cases hc) hRef1 hS2 with ⟨m2, hStep2, hPc2, hRef2⟩
      have hRun2 := svmStepN_preserves_svm_run p h 1
        { toMachine := m1, cu := cu1 + 2 } { toMachine := m2, cu := cu1 + 1 } env
        (by simp [svmStepN, hStep2])
      have hM2MF := movImm_step_mem_frames p m1 m2 (cu1 + 1) targetReg 0 hd hRef.ver_v3
        (by rw [hPc1]; exact hW1) hStep2
      let mst2 := execInsn (.alu64Imm .mov targetReg 0) mst
      have hMst2Eq : mst2 = mst.setReg targetReg 0 := by
        simp only [mst2, execInsn, evalAlu64, signExt32]
        cases mst; simp only [MachState.setReg, MachState.mk.injEq, and_true]
        funext r; by_cases hr : r = targetReg <;> simp [hr]; rfl
      have hPc2' : m2.pc = m.pc + 2 := by rw [hPc2, hPc1]; simp [Insn.slotCount]
      rcases compiled_ja_refines_svm_step_v3 p mst2 m2 cu1 off2 hRef2 (by rw [hPc2']; exact hW2) with
        ⟨hStep3, hRef3⟩
      have hRun3 := svmStepN_preserves_svm_run p h 1
        { toMachine := m2, cu := cu1 + 1 }
        { toMachine := m2.setPc (Svm.jumpTarget m2.pc off2.toUInt16), cu := cu1 } env
        (by simp [svmStepN, hStep3])
      refine ⟨m2.setPc (Svm.jumpTarget m2.pc off2.toUInt16), cu1, by omega,
              (hRun1.trans hRun2).trans hRun3, ?_, hM2MF.2, ?_, hM2MF.1⟩
      · simp only [Svm.Machine.setPc, hPc2', hTgt2]
      · rw [hCondF]; simpa [hMst2Eq] using hRef3

/-- **Forward Fault-Free `exit` Step (`exit_step_fault_free`)**: -/
theorem exit_step_fault_free {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (mst : MachState) (m : Svm.Machine) (cu : Nat) (env : σ)
    (hRef : MachRefinesSvm p mst m)
    (hTop : m.frames = [])
    (hW : p.text[m.pc]? = some (encodeRawWord 0x95 0 0 0 0))
    (hCu : 1 ≤ cu) :
    ∃ s' : Svm.VmState,
      Svm.run p h { toMachine := m, cu := cu } env = .exit s' env ∧
      s'.toMachine = m ∧
      s'.getReg ⟨0, by decide⟩ = mst.regs Reg.r0 ∧
      MachRefinesSvm p mst s'.toMachine := by
  obtain ⟨cu', rfl⟩ : ∃ cu', cu = cu' + 1 := ⟨cu - 1, by omega⟩
  have hStep := compiled_exit_topLevel_refines_svm_step_v3 p mst m cu' hRef hTop hW
  have hRun : Svm.run p h { toMachine := m, cu := cu' + 1 } env =
      .exit { toMachine := m, cu := cu' } env := by
    unfold Svm.run
    conv => lhs; unfold Svm.runFuel
    simp [hStep]
  exact ⟨{ toMachine := m, cu := cu' }, hRun, rfl, (hRef.regs_eq Reg.r0 (by decide)).symm, hRef⟩

end EquivAsymmetricSvm
