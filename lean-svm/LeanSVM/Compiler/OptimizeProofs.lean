/-
  LeanSVM.Compiler.OptimizeProofs
  Formally verified whole-pass optimization & post-lowering translation validation for `SbfIR`:
    1. Post-lowering IR well-formedness & ABI certificate (`certifyLoweredProg`, `certifyLoweredProg_sound`)
    2. Unconditional interprocedural dead-helper elimination soundness (`removeDeadHelpers_evalIRProg_sound`)
    3. Universal same-program → interprocedural whole-program lifting (`lift_sameProg_to_interproc`)
    4. Sound per-pass translation validators with pure-kernel Lean 4 proofs over `evalIRProgBlocks`:
       - `checkForwardOptStep` (`forwardOptPass`: const/alias/range/addOff/stackOff/cmpDef dataflow,
         algebraic & power-of-2 strength reduction, `VRange` ALU32→64 & mask elim, local ALU/load CSE,
         store-to-load forwarding, `sol_memset_` inline expansion, compare-branch fusion)
       - `checkJumpThreadStep` (`jumpThreadPass`: constant-edge threading & dispatch inlining)
       - `checkDceStep` (`dcePass`: dead pure stmt & dead block-param elimination, preserving all side effects)
       - `checkCfgCleanupStep` (`cfgCleanupPass`: forwarding collapse, const/var-return tail merge, BFS pruning)
       - `checkSwitchDispatchStep` (`switchDispatchPass`: linear `==` chain → O(log N) balanced BST)
    5. End-to-end whole-program certified optimizer validation (`validateOptProgram`, `validateOptProgram_sound`)
       wired directly into `Certify.compileEntrypointCertified` (`--certify`), plus concrete non-vacuity
       witness theorems!

  Axiom footprint: strictly `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `bv_decide`, 0 warnings).
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.Optimize
import LeanSVM.Compiler.Validate
import LeanSVM.Compiler.Proofs
import LeanSVM.Compiler.LowerProofs
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Compiler.CompileProofs

namespace LeanSVM.Compiler.OptimizeProofs

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

/-! ## 1. Post-Lowering IR Well-Formedness & Syscall ABI Validator (`certifyLoweredProg`) -/

/-- Decidable check that a single lowered `Func` satisfies all structural, SSA, ABI, and
    stack-frame invariants required before optimization and code generation. -/
def checkLoweredFunc (helpers : List Func) (isEntry : Bool) (f : Func) : Bool :=
  (if isEntry then f.params.size ≤ 1 else f.params.size ≤ 5) &&
  f.stackAllocBytes ≤ 4096 &&
  checkBlocksCFG f.params f.blocks.toList &&
  (match findBlock? f.blocks.toList 0 with
   | some b0 => b0.params.isEmpty
   | none => false) &&
  f.blocks.toList.all fun blk =>
    blk.term.edges.all (fun (tgt, _) => tgt != 0) &&
    blk.stmts.toList.all fun s =>
      match s with
      | .syscall _ _ args => args.size ≤ 5
      | .call _ lbl args =>
        args.size ≤ 5 &&
        match findHelper? helpers lbl with
        | some hf => args.size == hf.params.size
        | none => false
      | _ => true

/-- Decidable post-lowering structural, SSA, and ABI validator run by `--certify` on the raw
    `SbfIR.Program` emitted by `Lower.lowerEntrypoint` before `Optimize` runs. -/
def certifyLoweredProg (prog : Program) : Bool :=
  checkProgramCFG prog &&
  checkLoweredFunc prog.helpers.toList true prog.entry &&
  prog.helpers.toList.all (checkLoweredFunc prog.helpers.toList false)

/-- **THEOREM (`certifyLoweredProg` Soundness)**:
    Whenever `certifyLoweredProg prog = true`:
    1. `prog` passes `checkProgramCFG` (unique block IDs, strict SSA unique-def, exact edge arities,
       legal shift & non-zero div/mod immediates, unique helper labels, all calls resolve).
    2. Entry takes `≤ 1` parameter (`input : Ptr`), every helper takes `≤ 5` parameters, every
       function's user stack allocation is `≤ 4096` bytes, block `0` exists with empty block
       parameters and has no incoming back-edges.
    3. Every `.syscall` passes `≤ 5` arguments and every `.call` matches its helper's exact arity. -/
theorem certifyLoweredProg_sound (prog : Program) (h : certifyLoweredProg prog = true) :
    checkProgramCFG prog = true ∧
    prog.entry.params.size ≤ 1 ∧
    prog.entry.stackAllocBytes ≤ 4096 ∧
    (∃ b0, findBlock? prog.entry.blocks.toList 0 = some b0 ∧ b0.params.isEmpty = true) ∧
    (∀ hf ∈ prog.helpers.toList,
      hf.params.size ≤ 5 ∧
      hf.stackAllocBytes ≤ 4096 ∧
      checkBlocksCFG hf.params hf.blocks.toList = true ∧
      (∃ b0, findBlock? hf.blocks.toList 0 = some b0 ∧ b0.params.isEmpty = true)) ∧
    (∀ f ∈ prog.entry :: prog.helpers.toList, ∀ blk ∈ f.blocks.toList,
      (∀ e ∈ blk.term.edges, e.1 ≠ 0) ∧
      (∀ s ∈ blk.stmts.toList,
        (∀ d? sym args, s = .syscall d? sym args → args.size ≤ 5) ∧
        (∀ d? lbl args, s = .call d? lbl args →
          args.size ≤ 5 ∧ ∃ hf, findHelper? prog.helpers.toList lbl = some hf ∧ args.size = hf.params.size))) := by
  unfold certifyLoweredProg at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hCfg, hEntry⟩, hHelpers⟩
  have extractFunc : ∀ isEntry (f : Func), checkLoweredFunc prog.helpers.toList isEntry f = true →
      (if isEntry then f.params.size ≤ 1 else f.params.size ≤ 5) ∧
      f.stackAllocBytes ≤ 4096 ∧
      checkBlocksCFG f.params f.blocks.toList = true ∧
      (∃ b0, findBlock? f.blocks.toList 0 = some b0 ∧ b0.params.isEmpty = true) ∧
      (∀ blk ∈ f.blocks.toList,
        (∀ e ∈ blk.term.edges, e.1 ≠ 0) ∧
        (∀ s ∈ blk.stmts.toList,
          (∀ d? sym args, s = .syscall d? sym args → args.size ≤ 5) ∧
          (∀ d? lbl args, s = .call d? lbl args →
            args.size ≤ 5 ∧ ∃ hf, findHelper? prog.helpers.toList lbl = some hf ∧ args.size = hf.params.size))) := by
    intro isEntry f hf
    unfold checkLoweredFunc at hf
    simp only [Bool.and_eq_true, List.all_eq_true] at hf
    rcases hf with ⟨⟨⟨⟨hPar, hStk⟩, hBlkCfg⟩, hB0⟩, hBlks⟩
    refine ⟨?_, decide_eq_true_eq.mp hStk, hBlkCfg, ?_, ?_⟩
    · cases isEntry with
      | true => exact decide_eq_true_eq.mp hPar
      | false => exact decide_eq_true_eq.mp hPar
    · cases hFind : findBlock? f.blocks.toList 0 with
      | none => rw [hFind] at hB0; cases hB0
      | some b0 => rw [hFind] at hB0; exact ⟨b0, rfl, hB0⟩
    · intro blk hblk
      have hb := hBlks blk hblk
      refine ⟨fun e he => ?_, fun s hs => ⟨?_, ?_⟩⟩
      · exact bne_iff_ne.mp (hb.1 e he)
      · intro d? sym args hEq; subst hEq
        have := hb.2 _ hs; exact decide_eq_true_eq.mp this
      · intro d? lbl args hEq; subst hEq
        have hs' := hb.2 _ hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
        refine ⟨hs'.1, ?_⟩
        cases hF : findHelper? prog.helpers.toList lbl with
        | none => have := hs'.2; rw [hF] at this; cases this
        | some cal =>
          have := hs'.2; rw [hF] at this
          exact ⟨cal, rfl, beq_iff_eq.mp this⟩
  have hE := extractFunc true prog.entry hEntry
  refine ⟨hCfg, hE.1, hE.2.1, hE.2.2.2.1, ?_, ?_⟩
  · intro hf hMem
    have hH := extractFunc false hf (hHelpers hf hMem)
    exact ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hMem
    · exact hE.2.2.2.2
    · exact (extractFunc false f (hHelpers f hMem)).2.2.2.2

/-! ## 2. `sol_memset_` Syscall Specification & `solanaSyscallSem` Compatibility -/

/-- Exact byte-write specification of Solana's `sol_memset_` syscall for small constant lengths (`≤ 40` B),
    required by `forwardOptPass`'s inline `sol_memset_` expansion. -/
def MemsetSyscallSpec {σ : Type} (sys : IRSyscallSem σ) : Prop :=
  ∀ (dst val len r4 r5 : UInt64) (mem : UInt64 → UInt8) (env : σ),
    len.toNat ≤ 40 →
    sys.call "sol_memset_" (dst, val, len, r4, r5) mem env =
      some (0, fun a =>
        if (a - dst).toNat < len.toNat then val.toUInt8 else mem a, env)

private theorem sysMemset_loop_spec (dst val len : UInt64) (hLen : len.toNat ≤ 40) :
    ∀ (i : Nat) (_hi : i ≤ len.toNat) (s : SvmState),
      (sysMemset.loop dst val len i s).toMeta = s.toMeta ∧
      ∀ a : UInt64,
        (sysMemset.loop dst val len i s).mem a =
          if len.toNat - i ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat then val.toUInt8 else s.mem a := by
  intro i
  induction i with
  | zero =>
    intro hi s
    refine ⟨rfl, fun a => ?_⟩
    unfold sysMemset.loop
    split
    · omega
    · rfl
  | succ n ih =>
    intro hi s
    unfold sysMemset.loop
    have hRec := ih (by omega) (s.writeU8 (dst + (len.toNat - (n + 1)).toUInt64) val.toUInt8)
    refine ⟨hRec.1, fun a => ?_⟩
    rw [hRec.2 a]
    have hIdxLt : len.toNat - (n + 1) < 2 ^ 64 := by omega
    have hOffToNat : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) := by
      change (len.toNat - (n + 1)) % 2 ^ 64 = len.toNat - (n + 1)
      exact Nat.mod_eq_of_lt hIdxLt
    have hEqIff : a = dst + (len.toNat - (n + 1)).toUInt64 ↔ (a - dst).toNat = len.toNat - (n + 1) := by
      constructor
      · intro heq; subst heq
        have hsub : dst + (len.toNat - (n + 1)).toUInt64 - dst = (len.toNat - (n + 1)).toUInt64 := by
          apply UInt64.toBitVec_inj.mp
          rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm]
          exact BitVec.add_sub_cancel _ _
        rw [hsub, hOffToNat]
      · intro hsub
        have h1 : a - dst = (len.toNat - (n + 1)).toUInt64 := UInt64.toNat_inj.mp (by rw [hsub, hOffToNat])
        have h2 := congrArg (dst + ·) h1
        have h3 : dst + (a - dst) = a := by
          apply UInt64.toBitVec_inj.mp
          rw [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.add_comm]
          exact BitVec.sub_add_cancel _ _
        simpa [h3] using h2
    by_cases hRange : len.toNat - n ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat
    · have hOuter : len.toNat - (n + 1) ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat := by omega
      simp [hRange, hOuter]
    · simp only [hRange, ↓reduceIte]
      unfold SvmState.writeU8; dsimp only
      by_cases hCur : (a - dst).toNat = len.toNat - (n + 1)
      · have hEq := hEqIff.mpr hCur
        have hOuter : len.toNat - (n + 1) ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat := by omega
        rw [ite_eq_left_iff.mpr (fun hn => absurd hOuter hn), hEq, beq_self_eq_true]; rfl
      · have hNe : a ≠ dst + (len.toNat - (n + 1)).toUInt64 := fun heq => hCur (hEqIff.mp heq)
        have hNotOuter : ¬ (len.toNat - (n + 1) ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat) := by omega
        rw [beq_false_of_ne hNe]
        simp only [Bool.false_eq_true, hNotOuter, ↓reduceIte]

/-- **THEOREM (`solanaSyscallSem` satisfies `MemsetSyscallSpec`)**:
    `CompileProofs.solanaSyscallSem` (wrapping `LeanSVM.sysMemset`) satisfies `MemsetSyscallSpec`! -/
theorem solanaSyscallSem_memsetSpec : MemsetSyscallSpec CompileProofs.solanaSyscallSem := by
  intro dst val len r4 r5 mem env hLen
  unfold CompileProofs.solanaSyscallSem sysMemset
  dsimp only
  have ⟨hMeta, hMem⟩ := sysMemset_loop_spec dst val len hLen len.toNat (Nat.le_refl _) (SvmState.ofMemMeta mem env)
  have hMetaEq : (sysMemset.loop dst val len len.toNat (SvmState.ofMemMeta mem env)).toMeta = env := by
    rw [hMeta, SvmState.toMeta_ofMemMeta]
  have hMemEq : (sysMemset.loop dst val len len.toNat (SvmState.ofMemMeta mem env)).mem =
      fun a => if (a - dst).toNat < len.toNat then val.toUInt8 else mem a := by
    funext a
    have ha := hMem a
    simp only [Nat.sub_self, Nat.zero_le, true_and, SvmState.mem_ofMemMeta] at ha
    exact ha
  rw [hMetaEq, hMemEq]
  rfl

/-! ## 3. Unconditional Dead-Helper Elimination Soundness (`removeDeadHelpers_evalIRProg_sound`) -/

private theorem findHelper_of_reachable (prog : Program) (lbl : String)
    (hReach : CallReachable prog lbl) :
    findHelper? (removeDeadHelpers prog).helpers.toList lbl = findHelper? prog.helpers.toList lbl := by
  have hKeep := (removeDeadHelpers_sound prog).2.2
  unfold removeDeadHelpers findHelper?
  dsimp only
  rw [Array.toList_filter]
  let pred : Func → Bool := fun h =>
    (expandReachableLabels prog.helpers.toList prog.helpers.toList.length
      (addUniqueLabels [] prog.entry.calledLabels)).contains h.labelPrefix
  change List.find? (fun h => h.labelPrefix == lbl) (List.filter pred prog.helpers.toList) =
    List.find? (fun h => h.labelPrefix == lbl) prog.helpers.toList
  have hSub : ∀ h ∈ prog.helpers.toList, h.labelPrefix = lbl → pred h = true := by
    intro h hm hEq
    have hIn : h ∈ (removeDeadHelpers prog).helpers.toList := hKeep h hm (hEq ▸ hReach)
    unfold removeDeadHelpers at hIn; dsimp only at hIn
    rw [Array.toList_filter] at hIn
    exact (List.mem_filter.mp hIn).2
  generalize prog.helpers.toList = hs at hSub ⊢
  induction hs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.find?_cons]
    cases hx : (x.labelPrefix == lbl) with
    | true =>
      have hxEq : x.labelPrefix = lbl := beq_iff_eq.mp hx
      have hPred : pred x = true := hSub x (List.mem_cons_self ..) hxEq
      simp only [hPred, ↓reduceIte, List.find?_cons, hx]
    | false =>
      cases hPred : pred x with
      | true =>
        simp only [↓reduceIte, List.find?_cons, hx]
        exact ih (fun h hm => hSub h (List.mem_cons_of_mem _ hm))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (fun h hm => hSub h (List.mem_cons_of_mem _ hm))

private theorem callReachable_of_stmt_mem (prog : Program) (f : Func)
    (hf : f = prog.entry ∨ (f ∈ prog.helpers.toList ∧ CallReachable prog f.labelPrefix))
    (blk : Block) (hblk : blk ∈ f.blocks.toList)
    (d? : Option VReg) (lbl : String) (args : Array VReg)
    (hs : Stmt.call d? lbl args ∈ blk.stmts.toList) :
    CallReachable prog lbl := by
  have hCalled : lbl ∈ f.calledLabels := by
    unfold Func.calledLabels
    rw [List.mem_flatMap]
    refine ⟨blk, hblk, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨.call d? lbl args, hs, rfl⟩
  rcases hf with rfl | ⟨hMem, hReach⟩
  · exact CallReachable.direct lbl hCalled
  · exact CallReachable.step f lbl hMem hReach hCalled

private theorem evalIRProgBlocks_removeDeadHelpers {σ : Type} (prog : Program) (sys : IRSyscallSem σ) :
    ∀ (fuel : Nat) (f : Func)
      (_hf : f = prog.entry ∨ (f ∈ prog.helpers.toList ∧ CallReachable prog f.labelPrefix))
      (bid : BlockId) (irst : IRState) (env : σ),
      evalIRProgBlocks (removeDeadHelpers prog) sys f fuel bid irst env =
        evalIRProgBlocks prog sys f fuel bid irst env := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; unfold evalIRProgBlocks; rfl
  | succ k ih =>
    intro f hf bid irst env
    unfold evalIRProgBlocks
    cases hFind : findBlock? f.blocks.toList bid with
    | none => rfl
    | some blk =>
      dsimp only
      have hBlkMem : blk ∈ f.blocks.toList := List.mem_of_find?_eq_some hFind
      have hStmts : ∀ (ss : List Stmt), (∀ s ∈ ss, s ∈ blk.stmts.toList) →
          ∀ (st : IRState) (e : σ),
            evalIRProgBlocks.evalIRProgStmts (removeDeadHelpers prog) sys k ss st e =
              evalIRProgBlocks.evalIRProgStmts prog sys k ss st e := by
        intro ss
        induction ss with
        | nil => intro _ _ _; unfold evalIRProgBlocks.evalIRProgStmts; rfl
        | cons s rest ihs =>
          intro hSub st e
          have hsMem : s ∈ blk.stmts.toList := hSub s (List.mem_cons_self ..)
          have hRestSub : ∀ x ∈ rest, x ∈ blk.stmts.toList := fun x hx => hSub x (List.mem_cons_of_mem _ hx)
          unfold evalIRProgBlocks.evalIRProgStmts
          cases s with
          | syscall dst? sym args =>
            dsimp only
            cases sys.call sym (evalCallArgs st args) st.mem e with
            | none => rfl
            | some res => exact ihs hRestSub _ _
          | call dst? fnLabel args =>
            dsimp only
            have hReach := callReachable_of_stmt_mem prog f hf blk hBlkMem dst? fnLabel args hsMem
            rw [findHelper_of_reachable prog fnLabel hReach]
            cases hCal : findHelper? prog.helpers.toList fnLabel with
            | none => rfl
            | some cal =>
              dsimp only
              split
              · have hCalMem : cal ∈ prog.helpers.toList := List.mem_of_find?_eq_some hCal
                have hCalLbl : cal.labelPrefix = fnLabel :=
                  beq_iff_eq.mp (List.find?_some (p := fun h : Func => h.labelPrefix == fnLabel) hCal)
                have hCalReach : CallReachable prog cal.labelPrefix := hCalLbl.symm ▸ hReach
                rw [ih cal (Or.inr ⟨hCalMem, hCalReach⟩) 0 _ e]
                cases evalIRProgBlocks prog sys cal k 0
                  (initFuncIRState cal (args.toList.map st.vregs) st.mem (st.stackPtr + 4096) st.rodataBase) e with
                | stuck => rfl
                | halted rv mem' env' => exact ihs hRestSub _ _
              · rfl
          | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
          | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
          | storeStackImm _ _ _ | stackAddr _ _ =>
            dsimp only
            cases evalIRStmt _ st with
            | none => rfl
            | some st1 => exact ihs hRestSub st1 e
      rw [hStmts blk.stmts.toList (fun _ hx => hx) irst env]
      cases evalIRProgBlocks.evalIRProgStmts prog sys k blk.stmts.toList irst env with
      | none => rfl
      | some res =>
        rcases res with ⟨irst1, env1⟩
        dsimp only
        cases evalIRTerm blk.term irst1 with
        | ret v => rfl
        | trap => rfl
        | jump tgt args =>
          dsimp only
          cases findBlock? f.blocks.toList tgt with
          | none => rfl
          | some tb =>
            dsimp only
            split
            · exact ih f hf tgt (bindBlockParams tb.params args irst1) env1
            · rfl

/-- **THEOREM (`removeDeadHelpers` Whole-Program Semantic Equivalence)**:
    Removing unreachable helpers via `Optimize.removeDeadHelpers` preserves EXACT `evalIRProg`
    semantics (same fuel, same return value, same memory, same host environment) for EVERY
    `Program`, EVERY host `IRSyscallSem`, and EVERY input! -/
theorem removeDeadHelpers_evalIRProg_sound {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (fuel : Nat) (inputPtr : UInt64) (mem : UInt64 → UInt8) (sp ro : UInt64) (env : σ) :
    evalIRProg (removeDeadHelpers prog) sys fuel inputPtr mem sp ro env =
      evalIRProg prog sys fuel inputPtr mem sp ro env := by
  unfold evalIRProg
  exact evalIRProgBlocks_removeDeadHelpers prog sys fuel prog.entry (Or.inl rfl) 0 _ env

/-! ## 4. Universal Same-Program → Interprocedural Whole-Program Lifting -/

/-- Forward semantic refinement of a single function (`f1` refined by `f2`) inside a fixed host
    program `prog` (for helper resolution). -/
def FuncSimForward {σ : Type} (prog1 prog2 : Program) (sys : IRSyscallSem σ)
    (f1 f2 : Func) : Prop :=
  ∀ (fuel : Nat) (args : List UInt64) (mem : UInt64 → UInt8) (sp ro : UInt64) (env : σ)
    (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
    evalIRProgBlocks prog1 sys f1 fuel 0 (initFuncIRState f1 args mem sp ro) env = .halted rv mem' env' →
    ∃ fuel', evalIRProgBlocks prog2 sys f2 fuel' 0 (initFuncIRState f2 args mem sp ro) env = .halted rv mem' env'

/-- Bidirectional semantic equivalence between `f1` and `f2` across ALL host helper tables `P`. -/
def FuncSameProgEquiv {σ : Type} (sys : IRSyscallSem σ) (f1 f2 : Func) : Prop :=
  ∀ (P : Program), FuncSimForward P P sys f1 f2 ∧ FuncSimForward P P sys f2 f1

theorem FuncSameProgEquiv.refl {σ : Type} (sys : IRSyscallSem σ) (f : Func) :
    FuncSameProgEquiv sys f f :=
  fun _ => ⟨fun fuel _ _ _ _ _ _ _ _ h => ⟨fuel, h⟩, fun fuel _ _ _ _ _ _ _ _ h => ⟨fuel, h⟩⟩

theorem FuncSameProgEquiv.trans {σ : Type} {sys : IRSyscallSem σ} {f1 f2 f3 : Func}
    (h12 : FuncSameProgEquiv sys f1 f2) (h23 : FuncSameProgEquiv sys f2 f3) :
    FuncSameProgEquiv sys f1 f3 := by
  intro P
  constructor
  · intro fuel args mem sp ro env rv mem' env' h
    rcases (h12 P).1 fuel args mem sp ro env rv mem' env' h with ⟨f', hf'⟩
    exact (h23 P).1 f' args mem sp ro env rv mem' env' hf'
  · intro fuel args mem sp ro env rv mem' env' h
    rcases (h23 P).2 fuel args mem sp ro env rv mem' env' h with ⟨f', hf'⟩
    exact (h12 P).2 f' args mem sp ro env rv mem' env' hf'

theorem evalIRProgStmts_fuel_mono {σ : Type} (prog : Program) (sys : IRSyscallSem σ)
    (ss : List Stmt) (n m : Nat) (hnm : n ≤ m) (st st' : IRState) (env env' : σ)
    (h : evalIRProgBlocks.evalIRProgStmts prog sys n ss st env = some (st', env')) :
    evalIRProgBlocks.evalIRProgStmts prog sys m ss st env = some (st', env') := by
  induction ss generalizing st env with
  | nil => unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; exact h
  | cons s rest ih =>
    unfold evalIRProgBlocks.evalIRProgStmts at h ⊢
    cases s with
    | syscall dst? sym args =>
      dsimp only at h ⊢
      cases hCall : sys.call sym (evalCallArgs st args) st.mem env with
      | none => rw [hCall] at h; cases h
      | some res =>
        rw [hCall] at h; exact ih _ _ h
    | call dst? lbl args =>
      dsimp only at h ⊢
      cases hF : findHelper? prog.helpers.toList lbl with
      | none => rw [hF] at h; cases h
      | some hf =>
        rw [hF] at h; dsimp only at h ⊢
        split at h
        · rename_i hAr
          simp only [hAr, ↓reduceIte]
          cases hRun : evalIRProgBlocks prog sys hf n 0
              (initFuncIRState hf (args.toList.map st.vregs) st.mem (st.stackPtr + 4096) st.rodataBase) env with
          | stuck => rw [hRun] at h; cases h
          | halted rv1 mem1 env1 =>
            rw [hRun] at h
            have hMono := (CompileProofs.evalIRProgBlocks_fuel_mono prog sys n m hnm).1 hf 0 _ env rv1 mem1 env1 hRun
            rw [hMono]
            exact ih _ _ h
        · cases h
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
    | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
    | storeStackImm _ _ _ | stackAddr _ _ =>
      dsimp only at h ⊢
      cases hS : evalIRStmt _ st with
      | none => rw [hS] at h; cases h
      | some st1 => rw [hS] at h; exact ih st1 env h

/-- **THEOREM (`lift_sameProg_to_interproc` — Universal Interprocedural Lifting)**:
    If every helper in `P1.helpers` has a semantically equivalent counterpart in `P2.helpers`
    (with matching `labelPrefix` and `params.size`) and `P1.entry` is semantically equivalent to
    `P2.entry` (each proved only for fixed host helper tables via `FuncSameProgEquiv`), then
    `evalIRProg P1` is refined by `evalIRProg P2` across arbitrary interprocedural call depths! -/
theorem lift_sameProg_to_interproc_forward {σ : Type} (sys : IRSyscallSem σ)
    (P1 P2 : Program)
    (hEntry : ∀ P, FuncSimForward P P sys P1.entry P2.entry)
    (hHelpers : ∀ lbl h1, findHelper? P1.helpers.toList lbl = some h1 →
      ∃ h2, findHelper? P2.helpers.toList lbl = some h2 ∧
        h2.params.size = h1.params.size ∧
        (∀ P, FuncSimForward P P sys h1 h2)) :
    ∀ (fuel : Nat) (inputPtr : UInt64) (mem : UInt64 → UInt8) (sp ro : UInt64) (env : σ)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      evalIRProg P1 sys fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg P2 sys fuel' inputPtr mem sp ro env = .halted rv mem' env' := by
  have hSwap : ∀ (fuel : Nat) (g : Func) (bid : BlockId) (st : IRState) (env : σ)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      evalIRProgBlocks P1 sys g fuel bid st env = .halted rv mem' env' →
      ∃ fuel', evalIRProgBlocks P2 sys g fuel' bid st env = .halted rv mem' env' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ h; unfold evalIRProgBlocks at h; cases h
    | succ k ih =>
      intro g bid st env rv mem' env' h
      unfold evalIRProgBlocks at h
      cases hFind : findBlock? g.blocks.toList bid with
      | none => rw [hFind] at h; cases h
      | some blk =>
        rw [hFind] at h; dsimp only at h
        cases hSt : evalIRProgBlocks.evalIRProgStmts P1 sys k blk.stmts.toList st env with
        | none => rw [hSt] at h; cases h
        | some res =>
          rw [hSt] at h; dsimp only at h
          rcases res with ⟨st1, env1⟩
          have hStLift : ∀ (ss : List Stmt) (s0 s1 : IRState) (e0 e1 : σ),
              evalIRProgBlocks.evalIRProgStmts P1 sys k ss s0 e0 = some (s1, e1) →
              ∃ fSt, evalIRProgBlocks.evalIRProgStmts P2 sys fSt ss s0 e0 = some (s1, e1) := by
            intro ss
            induction ss with
            | nil =>
              intro s0 s1 e0 e1 hss
              unfold evalIRProgBlocks.evalIRProgStmts at hss
              cases hss
              exact ⟨0, by unfold evalIRProgBlocks.evalIRProgStmts; rfl⟩
            | cons s rest ihr =>
              intro s0 s1 e0 e1 hss
              unfold evalIRProgBlocks.evalIRProgStmts at hss
              cases s with
              | syscall dst? sym args =>
                dsimp only at hss
                cases hC : sys.call sym (evalCallArgs s0 args) s0.mem e0 with
                | none => rw [hC] at hss; cases hss
                | some cRes =>
                  rw [hC] at hss; dsimp only at hss
                  rcases ihr _ s1 _ e1 hss with ⟨fR, hfR⟩
                  exact ⟨fR, by unfold evalIRProgBlocks.evalIRProgStmts; dsimp only; rw [hC]; exact hfR⟩
              | call dst? lbl args =>
                dsimp only at hss
                cases hF1 : findHelper? P1.helpers.toList lbl with
                | none => rw [hF1] at hss; cases hss
                | some h1 =>
                  rw [hF1] at hss; dsimp only at hss
                  split at hss
                  · rename_i hAr1
                    cases hRun1 : evalIRProgBlocks P1 sys h1 k 0
                        (initFuncIRState h1 (args.toList.map s0.vregs) s0.mem (s0.stackPtr + 4096) s0.rodataBase) e0 with
                    | stuck => rw [hRun1] at hss; cases hss
                    | halted rv1 mem1 env1' =>
                      rw [hRun1] at hss; dsimp only at hss
                      rcases ih h1 0 _ e0 rv1 mem1 env1' hRun1 with ⟨fA, hfA⟩
                      rcases hHelpers lbl h1 hF1 with ⟨h2, hF2, hParEq, hSim12⟩
                      rcases hSim12 P2 fA (args.toList.map s0.vregs) s0.mem (s0.stackPtr + 4096) s0.rodataBase e0
                          rv1 mem1 env1' hfA with ⟨fB, hfB⟩
                      rcases ihr _ s1 _ e1 hss with ⟨fC, hfC⟩
                      let fMax := max fB fC
                      refine ⟨fMax, ?_⟩
                      unfold evalIRProgBlocks.evalIRProgStmts; dsimp only
                      rw [hF2]; dsimp only
                      have hAr2 : (args.size == h2.params.size) = true := by
                        rw [hParEq]; exact hAr1
                      simp only [hAr2, ↓reduceIte]
                      have hRun2 := (CompileProofs.evalIRProgBlocks_fuel_mono P2 sys fB fMax (Nat.le_max_left ..)).1 h2 0 _ e0
                        rv1 mem1 env1' hfB
                      rw [hRun2]; dsimp only
                      exact evalIRProgStmts_fuel_mono P2 sys rest fC fMax (Nat.le_max_right ..) _ s1 _ e1 hfC
                  · cases hss
              | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
              | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
              | storeStackImm _ _ _ | stackAddr _ _ =>
                dsimp only at hss
                cases hE : evalIRStmt _ s0 with
                | none => rw [hE] at hss; cases hss
                | some s0' =>
                  rw [hE] at hss; dsimp only at hss
                  rcases ihr s0' s1 e0 e1 hss with ⟨fR, hfR⟩
                  exact ⟨fR, by unfold evalIRProgBlocks.evalIRProgStmts; dsimp only; rw [hE]; exact hfR⟩
          rcases hStLift blk.stmts.toList st st1 env env1 hSt with ⟨fSt, hfSt⟩
          dsimp only at h
          cases hT : evalIRTerm blk.term st1 with
          | ret v =>
            rw [hT] at h; cases h
            refine ⟨fSt + 1, ?_⟩
            unfold evalIRProgBlocks; rw [hFind]; dsimp only; rw [hfSt]; dsimp only; rw [hT]
          | trap => rw [hT] at h; cases h
          | jump tgt args =>
            rw [hT] at h; dsimp only at h
            cases hTb : findBlock? g.blocks.toList tgt with
            | none => rw [hTb] at h; cases h
            | some tb =>
              rw [hTb] at h; dsimp only at h
              split at h
              · rename_i hAr
                rcases ih g tgt (bindBlockParams tb.params args st1) env1 rv mem' env' h with ⟨fNext, hfNext⟩
                let fMax := max fSt fNext
                refine ⟨fMax + 1, ?_⟩
                unfold evalIRProgBlocks; rw [hFind]; dsimp only
                rw [evalIRProgStmts_fuel_mono P2 sys blk.stmts.toList fSt fMax (Nat.le_max_left ..) st st1 env env1 hfSt]
                dsimp only; rw [hT]; dsimp only; rw [hTb]; dsimp only; simp only [hAr, ↓reduceIte]
                exact (CompileProofs.evalIRProgBlocks_fuel_mono P2 sys fNext fMax (Nat.le_max_right ..)).1 g tgt _ env1
                  rv mem' env' hfNext
              · cases h
  intro fuel inputPtr mem sp ro env rv mem' env' h
  unfold evalIRProg at h ⊢
  rcases hSwap fuel P1.entry 0 (initFuncIRState P1.entry [inputPtr] mem sp ro) env rv mem' env' h with ⟨f1, hf1⟩
  exact hEntry P2 f1 [inputPtr] mem sp ro env rv mem' env' hf1

/-! ## 5. DCE Pass Translation Validator (`checkDceStep`, `checkDceStep_sound`) -/

/-- State agreement on a set of live `VReg`s plus identical memory, stack pointer, and `.rodata`. -/
def VRegsAgreeOn (live : List VReg) (st1 st2 : IRState) : Prop :=
  st1.mem = st2.mem ∧
  st1.stackPtr = st2.stackPtr ∧
  st1.rodataBase = st2.rodataBase ∧
  ∀ v ∈ live, st1.vregs v = st2.vregs v

/-- State agreement outside a set of dead/private `VReg`s. -/
def VRegsAgreeOutside (dead : List VReg) (st1 st2 : IRState) : Prop :=
  st1.mem = st2.mem ∧
  st1.stackPtr = st2.stackPtr ∧
  st1.rodataBase = st2.rodataBase ∧
  ∀ v, v ∉ dead → st1.vregs v = st2.vregs v

/-- List-based DCE keep predicate matching `Optimize.dceKeepStmt`. -/
def dceKeepStmtList (live : List VReg) (s : Stmt) : Bool :=
  if s.hasSideEffect then true
  else match s.defReg? with
    | some d => live.contains d
    | none => true

/-- Filter edge arguments according to target block parameters that are in `live`. -/
def filterArgsByLive (live : List VReg) : List VReg → List VReg → List VReg
  | [], _ => []
  | _, [] => []
  | p :: ps, a :: as =>
    if live.contains p then a :: filterArgsByLive live ps as
    else filterArgsByLive live ps as

/-- Filter terminator edge arguments using `blocks` and `live`. -/
def filterTermByLive (blocks : List Block) (live : List VReg) (t : Term) : Term :=
  let filtEdge (tgt : BlockId) (args : Array VReg) : Array VReg :=
    match findBlock? blocks tgt with
    | some tb => (filterArgsByLive live tb.params.toList args.toList).toArray
    | none => args
  match t with
  | .jmp tgt args => .jmp tgt (filtEdge tgt args)
  | .br c t ta e ea => .br c t (filtEdge t ta) e (filtEdge e ea)
  | .brCmp op l r t ta e ea => .brCmp op l r t (filtEdge t ta) e (filtEdge e ea)
  | .brCmpImm op l imm t ta e ea => .brCmpImm op l imm t (filtEdge t ta) e (filtEdge e ea)
  | other => other

/-- Pure, total translation validator for `Optimize.dcePass` given candidate `live : List VReg`. -/
def checkDceStep (f f' : Func) (live : List VReg) : Bool :=
  (f.params == f'.params) &&
  checkBlocksCFG f.params f.blocks.toList &&
  checkBlocksCFG f'.params f'.blocks.toList &&
  (f.blocks.size == f'.blocks.size) &&
  (List.zip f.blocks.toList f'.blocks.toList).all fun (b, b') =>
    (b.id == b'.id) &&
    (b'.params.toList == b.params.toList.filter (live.contains ·)) &&
    decide (b'.stmts.toList = b.stmts.toList.filter (dceKeepStmtList live)) &&
    (b'.stmts.toList.all fun s => s.usedRegs.toList.all (live.contains ·)) &&
    decide (b'.term = filterTermByLive f.blocks.toList live b.term) &&
    (b'.term.usedRegs.toList.all (live.contains ·))

private theorem evalIRStmt_pure_of_noSideEffect (s : Stmt) (hNoSE : s.hasSideEffect = false)
    (st : IRState) :
    ∃ v, (match s.defReg? with | some d => evalIRStmt s st = some (st.setVReg d v) | none => False) := by
  cases s with
  | constImm d val => exact ⟨val, rfl⟩
  | constRodata d off => exact ⟨st.rodataBase + off.toUInt64, rfl⟩
  | mov d src => exact ⟨st.vregs src, rfl⟩
  | binOp op d l r =>
    simp only [Stmt.hasSideEffect] at hNoSE
    refine ⟨evalBinOp op (st.vregs l) (st.vregs r), ?_⟩
    unfold evalIRStmt Stmt.defReg?
    have h1 : (op == .div64 || op == .mod64) = false := by
      cases op <;> simp [BinOp.mayTrap] at hNoSE <;> rfl
    have h2 : (op == .div32 || op == .mod32) = false := by
      cases op <;> simp [BinOp.mayTrap] at hNoSE <;> rfl
    simp [h1, h2]
  | binImm op d l imm =>
    simp only [Stmt.hasSideEffect, Bool.and_eq_false_iff] at hNoSE
    refine ⟨evalBinImm op (st.vregs l) imm, ?_⟩
    unfold evalIRStmt Stmt.defReg?
    rcases hNoSE with hNotTrap | hNe0
    · have h1 : (op == .div64 || op == .mod64) = false := by
        cases op <;> simp [BinOp.mayTrap] at hNotTrap <;> rfl
      have h2 : (op == .div32 || op == .mod32) = false := by
        cases op <;> simp [BinOp.mayTrap] at hNotTrap <;> rfl
      simp [h1, h2]
    · have hne : imm ≠ 0 := fun h => by subst h; simp at hNe0
      have hseNe : signExt32 imm ≠ 0 := fun hz => hne (by
        unfold signExt32 at hz
        have hlo : (-2147483648 : Int) ≤ imm.toInt := imm.le_toInt
        have hhi : imm.toInt ≤ 2147483647 := by have := imm.toInt_lt; omega
        have hZero : Int64.ofInt imm.toInt = 0 :=
          Int64.toBitVec_inj.mp (congrArg UInt64.toBitVec hz)
        have hti : (Int64.ofInt imm.toInt).toInt = imm.toInt := by
          have hsz : Int64.size = 18446744073709551616 := rfl
          rw [Int64.toInt_ofInt, Int.bmod_def, hsz]
          omega
        have h32 : imm.toInt = 0 := by rw [← hti, hZero]; rfl
        exact Int32.toInt_inj.mp h32)
      have hu32Ne : imm.toUInt32 ≠ 0 := fun hz => hne (by
        have hbv : imm.toBitVec = 0 := congrArg UInt32.toBitVec hz
        exact Int32.toBitVec_inj.mp hbv)
      simp [beq_false_of_ne hseNe, beq_false_of_ne hu32Ne]
  | neg64 d src => exact ⟨0 - st.vregs src, rfl⟩
  | cmp op d l r => exact ⟨if op.evalU64 (st.vregs l) (st.vregs r) then 1 else 0, rfl⟩
  | stackAddr d off => exact ⟨st.stackPtr + signExt16 off, rfl⟩
  | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _
  | syscall _ _ _ | call _ _ _ =>
    simp [Stmt.hasSideEffect] at hNoSE
  | loadStack sz d off => exact ⟨loadBytes st.mem (st.stackPtr + signExt16 off) sz, rfl⟩

private theorem evalIRStmt_agreeOn (live : List VReg) (s : Stmt) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOn live st1 st2)
    (hUses : ∀ u ∈ s.usedRegs.toList, u ∈ live) :
    match evalIRStmt s st1, evalIRStmt s st2 with
    | none, none => True
    | some st1', some st2' => VRegsAgreeOn live st1' st2'
    | _, _ => False := by
  rcases hAgree with ⟨hMem, hSp, hRo, hVr⟩
  have hSetVReg : ∀ (d : VReg) (v : UInt64),
      VRegsAgreeOn live (st1.setVReg d v) (st2.setVReg d v) := fun d v =>
    ⟨hMem, hSp, hRo, fun u hu => by
      by_cases hud : u = d
      · subst hud; simp
      · simp [hud, hVr u hu]⟩
  have hSetMem : ∀ (m : UInt64 → UInt8),
      VRegsAgreeOn live (st1.setMem m) (st2.setMem m) := fun m =>
    ⟨rfl, hSp, hRo, hVr⟩
  cases s with
  | constImm d val => exact hSetVReg d val
  | constRodata d off => simp only [evalIRStmt, hRo]; exact hSetVReg d _
  | mov d src =>
    have hs : st1.vregs src = st2.vregs src := hVr src (hUses src (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hs]; exact hSetVReg d _
  | binOp op d l r =>
    have hl : st1.vregs l = st2.vregs l := hVr l (hUses l (by simp [Stmt.usedRegs]))
    have hr : st1.vregs r = st2.vregs r := hVr r (hUses r (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hl, hr]
    by_cases h1 : ((op == .div64 || op == .mod64) && st2.vregs r == 0) = true
    · simp [h1]
    · by_cases h2 : ((op == .div32 || op == .mod32) && (st2.vregs r).toUInt32 == 0) = true
      · simp [h1, h2]
      · simp only [h1, h2]; exact hSetVReg d _
  | binImm op d l imm =>
    have hl : st1.vregs l = st2.vregs l := hVr l (hUses l (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hl]
    by_cases h1 : ((op == .div64 || op == .mod64) && signExt32 imm == 0) = true
    · simp [h1]
    · by_cases h2 : ((op == .div32 || op == .mod32) && imm.toUInt32 == 0) = true
      · simp [h1, h2]
      · simp only [h1, h2]; exact hSetVReg d _
  | neg64 d src =>
    have hs : st1.vregs src = st2.vregs src := hVr src (hUses src (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hs]; exact hSetVReg d _
  | cmp op d l r =>
    have hl : st1.vregs l = st2.vregs l := hVr l (hUses l (by simp [Stmt.usedRegs]))
    have hr : st1.vregs r = st2.vregs r := hVr r (hUses r (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hl, hr]; exact hSetVReg d _
  | load sz d base off =>
    have hb : st1.vregs base = st2.vregs base := hVr base (hUses base (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hb]; exact hSetVReg d _
  | store sz base off val =>
    have hb : st1.vregs base = st2.vregs base := hVr base (hUses base (by simp [Stmt.usedRegs]))
    have hv : st1.vregs val = st2.vregs val := hVr val (hUses val (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hb, hv]; exact hSetMem _
  | storeImm sz base off imm =>
    have hb : st1.vregs base = st2.vregs base := hVr base (hUses base (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hb]; exact hSetMem _
  | loadStack sz d off =>
    simp only [evalIRStmt, hMem, hSp]; exact hSetVReg d _
  | storeStack sz off val =>
    have hv : st1.vregs val = st2.vregs val := hVr val (hUses val (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hSp, hv]; exact hSetMem _
  | storeStackImm sz off imm =>
    simp only [evalIRStmt, hMem, hSp]; exact hSetMem _
  | stackAddr d off =>
    simp only [evalIRStmt, hSp]; exact hSetVReg d _
  | syscall _ _ _ | call _ _ _ => trivial

private theorem evalCallArgs_agreeOn (live : List VReg) (args : Array VReg) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOn live st1 st2) (hUses : ∀ u ∈ args.toList, u ∈ live) :
    evalCallArgs st1 args = evalCallArgs st2 args := by
  have hElem : ∀ (i : Nat), (if h : i < args.size then st1.vregs args[i] else 0) =
                            (if h : i < args.size then st2.vregs args[i] else 0) := fun i => by
    by_cases hi : i < args.size
    · simp only [hi, ↓reduceDIte]
      exact hAgree.2.2.2 args[i] (hUses args[i] (Array.getElem_mem_toList hi))
    · simp only [hi, ↓reduceDIte]
  unfold evalCallArgs
  simp only [Prod.mk.injEq]
  exact ⟨hElem 0, hElem 1, hElem 2, hElem 3, hElem 4⟩

private def filterValsByLive (live : List VReg) : List VReg → List UInt64 → List UInt64
  | [], _ => []
  | _, [] => []
  | p :: ps, v :: vs =>
    if live.contains p then v :: filterValsByLive live ps vs
    else filterValsByLive live ps vs

private theorem filterArgsByLive_map_eq (live : List VReg) (qs bs : List VReg)
    (st1 st2 : IRState) (hAgree : VRegsAgreeOn live st1 st2)
    (hArgLive : ∀ u ∈ filterArgsByLive live qs bs, u ∈ live) :
    (filterArgsByLive live qs bs).map st2.vregs =
      filterValsByLive live qs (bs.map st1.vregs) := by
  induction qs generalizing bs with
  | nil => cases bs <;> rfl
  | cons q qs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [filterArgsByLive, List.map_cons, filterValsByLive]
      cases hq : live.contains q with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih bs (fun u hu => hArgLive u (by simp only [filterArgsByLive, hq, Bool.false_eq_true, ↓reduceIte]; exact hu))
      | true =>
        simp only [↓reduceIte, List.map_cons]
        have hbMem : b ∈ live := hArgLive b (by simp only [filterArgsByLive, hq, ↓reduceIte]; exact List.mem_cons_self ..)
        have hbEq : st2.vregs b = st1.vregs b := (hAgree.2.2.2 b hbMem).symm
        rw [hbEq]
        congr 1
        exact ih bs (fun u hu => hArgLive u (by simp only [filterArgsByLive, hq, ↓reduceIte]; exact List.mem_cons_of_mem _ hu))

private theorem bindParallelVals_filterLive_agree (live : List VReg)
    (qs : List VReg) (vs1 vs2 : List UInt64) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOn live st1 st2)
    (hLen : qs.length = vs1.length)
    (hFilt : vs2 = filterValsByLive live qs vs1) :
    VRegsAgreeOn live
      (bindParallelVals st1 (qs.zip vs1))
      (bindParallelVals st2 ((qs.filter (live.contains ·)).zip vs2)) := by
  induction qs generalizing vs1 vs2 st1 st2 with
  | nil =>
    cases vs1 with
    | nil =>
      subst hFilt
      simpa [filterValsByLive, bindParallelVals] using hAgree
    | cons _ _ => simp at hLen
  | cons q qs ih =>
    cases vs1 with
    | nil => simp at hLen
    | cons v vs1 =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [List.zip_cons_cons, bindParallelVals, List.filter_cons]
      cases hq : live.contains q with
      | false =>
        have hFilt' : vs2 = filterValsByLive live qs vs1 := by
          simp only [filterValsByLive, hq, Bool.false_eq_true, ↓reduceIte] at hFilt
          exact hFilt
        have hAgree' : VRegsAgreeOn live (st1.setVReg q v) st2 :=
          ⟨hAgree.1, hAgree.2.1, hAgree.2.2.1, fun u hu => by
            have hne : u ≠ q := fun heq => by
              subst heq; have := List.contains_iff_mem.mpr hu; rw [hq] at this; cases this
            rw [IRState.setVReg_ne _ _ _ _ hne]; exact hAgree.2.2.2 u hu⟩
        simpa [hq] using ih vs1 vs2 (st1.setVReg q v) st2 hAgree' hLen hFilt'
      | true =>
        have hFilt' : vs2 = v :: filterValsByLive live qs vs1 := by
          simp only [filterValsByLive, hq, ↓reduceIte] at hFilt
          exact hFilt
        subst hFilt'
        have hAgree' : VRegsAgreeOn live (st1.setVReg q v) (st2.setVReg q v) :=
          ⟨hAgree.1, hAgree.2.1, hAgree.2.2.1, fun u hu => by
            by_cases heq : u = q
            · subst heq; simp
            · rw [IRState.setVReg_ne _ _ _ _ heq, IRState.setVReg_ne _ _ _ _ heq]; exact hAgree.2.2.2 u hu⟩
        simpa [hq, List.zip_cons_cons, bindParallelVals] using
          ih vs1 (filterValsByLive live qs vs1) (st1.setVReg q v) (st2.setVReg q v) hAgree' hLen rfl

private theorem filterArgsByLive_length (live : List VReg) (qs bs : List VReg) (hLen : qs.length = bs.length) :
    (qs.filter (live.contains ·)).length = (filterArgsByLive live qs bs).length := by
  induction qs generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons q qs ih =>
    cases bs with
    | nil => simp at hLen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [List.filter_cons, filterArgsByLive]
      cases live.contains q with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih bs hLen
      | true => simp only [↓reduceIte, List.length_cons]; rw [ih bs hLen]

private theorem bindBlockParams_filterLive_agree (live : List VReg) (ps args : Array VReg)
    (st1 st2 : IRState) (hAgree : VRegsAgreeOn live st1 st2)
    (hLen : ps.size = args.size)
    (hArgLive : ∀ u ∈ filterArgsByLive live ps.toList args.toList, u ∈ live) :
    VRegsAgreeOn live
      (LowerProofs.bindBlockParams ps args st1)
      (LowerProofs.bindBlockParams (ps.toList.filter (live.contains ·)).toArray
                       (filterArgsByLive live ps.toList args.toList).toArray st2) := by
  unfold LowerProofs.bindBlockParams
  have hLenL : ps.toList.length = (args.toList.map st1.vregs).length := by
    simp [hLen]
  have hMap := filterArgsByLive_map_eq live ps.toList args.toList st1 st2 hAgree hArgLive
  have hRes := bindParallelVals_filterLive_agree live ps.toList
    (args.toList.map st1.vregs) ((filterArgsByLive live ps.toList args.toList).map st2.vregs)
    st1 st2 hAgree hLenL hMap
  simpa using hRes

theorem findBlock_zip_corresp (bs1 bs2 : List Block)
    (hLen : bs1.length = bs2.length)
    (hIds : ∀ p ∈ bs1.zip bs2, p.1.id = p.2.id)
    (bid : BlockId) :
    (findBlock? bs1 bid = none ∧ findBlock? bs2 bid = none) ∨
    (∃ b1 b2, (b1, b2) ∈ bs1.zip bs2 ∧ findBlock? bs1 bid = some b1 ∧ findBlock? bs2 bid = some b2) := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons _ _ => simp at hLen
  | cons b1 r1 ih =>
    cases bs2 with
    | nil => simp at hLen
    | cons b2 r2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      have hid : b1.id = b2.id := hIds (b1, b2) (List.mem_cons_self ..)
      have hRest : ∀ p ∈ r1.zip r2, p.1.id = p.2.id := fun p hp => hIds p (List.mem_cons_of_mem _ hp)
      unfold findBlock?
      simp only [List.find?_cons, hid]
      cases hEq : (b2.id == bid) with
      | true =>
        exact Or.inr ⟨b1, b2, List.mem_cons_self .., rfl, rfl⟩
      | false =>
        rcases ih r2 hLen hRest with ⟨hn1, hn2⟩ | ⟨x1, x2, hmem, hf1, hf2⟩
        · exact Or.inl ⟨hn1, hn2⟩
        · exact Or.inr ⟨x1, x2, List.mem_cons_of_mem _ hmem, hf1, hf2⟩

theorem checkBlocksCFG_edge_arity (params : Array VReg) (blocks : List Block)
    (hCfg : checkBlocksCFG params blocks = true)
    (blk : Block) (hblk : blk ∈ blocks) (tgt : BlockId) (args : Array VReg)
    (hEdge : (tgt, args) ∈ blk.term.edges) :
    ∃ tb, findBlock? blocks tgt = some tb ∧ tb.params.size = args.size := by
  unfold checkBlocksCFG at hCfg
  simp only [Bool.and_eq_true, List.all_eq_true] at hCfg
  have hEdges := (hCfg.2 blk hblk).2 (tgt, args) hEdge
  cases hF : findBlock? blocks tgt with
  | none => rw [hF] at hEdges; cases hEdges
  | some tb =>
    rw [hF] at hEdges
    exact ⟨tb, rfl, (beq_iff_eq.mp hEdges).symm⟩

private theorem evalIRProgStmts_dce_sim {σ : Type} (P : Program) (sys : IRSyscallSem σ)
    (live : List VReg) (k : Nat) :
    ∀ (ss : List Stmt) (st1 st2 : IRState) (env : σ),
      VRegsAgreeOn live st1 st2 →
      (∀ s ∈ ss.filter (dceKeepStmtList live), ∀ u ∈ s.usedRegs.toList, u ∈ live) →
      (∀ st1' env',
        evalIRProgBlocks.evalIRProgStmts P sys k ss st1 env = some (st1', env') →
        ∃ st2', evalIRProgBlocks.evalIRProgStmts P sys k (ss.filter (dceKeepStmtList live)) st2 env = some (st2', env') ∧
                VRegsAgreeOn live st1' st2') ∧
      (∀ st2' env',
        evalIRProgBlocks.evalIRProgStmts P sys k (ss.filter (dceKeepStmtList live)) st2 env = some (st2', env') →
        ∃ st1', evalIRProgBlocks.evalIRProgStmts P sys k ss st1 env = some (st1', env') ∧
                VRegsAgreeOn live st1' st2') := by
  intro ss
  induction ss with
  | nil =>
    intro st1 st2 env hAgree _
    constructor
    · intro st1' env' h
      unfold evalIRProgBlocks.evalIRProgStmts at h; cases h
      exact ⟨st2, by unfold evalIRProgBlocks.evalIRProgStmts; rfl, hAgree⟩
    · intro st2' env' h
      unfold evalIRProgBlocks.evalIRProgStmts at h; cases h
      exact ⟨st1, by unfold evalIRProgBlocks.evalIRProgStmts; rfl, hAgree⟩
  | cons s rest ih =>
    intro st1 st2 env hAgree hUses
    cases hKeep : dceKeepStmtList live s with
    | false =>
      have hRestUses : ∀ x ∈ rest.filter (dceKeepStmtList live), ∀ u ∈ x.usedRegs.toList, u ∈ live := by
        simpa [List.filter_cons, hKeep] using hUses
      unfold dceKeepStmtList at hKeep
      cases hSE : s.hasSideEffect with
      | true => rw [hSE] at hKeep; simp at hKeep
      | false =>
        rw [hSE] at hKeep; simp only [Bool.false_eq_true, ↓reduceIte] at hKeep
        have ⟨v, hv⟩ := evalIRStmt_pure_of_noSideEffect s hSE st1
        cases hDef : s.defReg? with
        | none => rw [hDef] at hKeep; cases hKeep
        | some d =>
          rw [hDef] at hKeep hv
          dsimp only at hKeep hv
          have hdNotLive : d ∉ live := fun hmem => by
            have := List.contains_iff_mem.mpr hmem; rw [hKeep] at this; cases this
          have hAgree1 : VRegsAgreeOn live (st1.setVReg d v) st2 :=
            ⟨hAgree.1, hAgree.2.1, hAgree.2.2.1, fun u hu => by
              have hne : u ≠ d := fun heq => hdNotLive (heq ▸ hu)
              rw [IRState.setVReg_ne _ _ _ _ hne]; exact hAgree.2.2.2 u hu⟩
          have hStep : evalIRProgBlocks.evalIRProgStmts P sys k (s :: rest) st1 env =
              evalIRProgBlocks.evalIRProgStmts P sys k rest (st1.setVReg d v) env := by
            cases s <;> simp [Stmt.hasSideEffect] at hSE <;>
              (conv => lhs; unfold evalIRProgBlocks.evalIRProgStmts) <;> dsimp only <;> rw [hv]
          have hFilt : (s :: rest).filter (dceKeepStmtList live) = rest.filter (dceKeepStmtList live) := by
            simp only [List.filter_cons, dceKeepStmtList, hSE, hDef, hKeep, Bool.false_eq_true, ↓reduceIte]
          have hIH := ih (st1.setVReg d v) st2 env hAgree1 hRestUses
          constructor
          · intro st1' env' h
            rw [hStep] at h; rw [hFilt]
            exact hIH.1 st1' env' h
          · intro st2' env' h
            rw [hFilt] at h; rw [hStep]
            exact hIH.2 st2' env' h
    | true =>
      have hFilt : (s :: rest).filter (dceKeepStmtList live) = s :: rest.filter (dceKeepStmtList live) := by
        simp [hKeep]
      have hsUses : ∀ u ∈ s.usedRegs.toList, u ∈ live :=
        hUses s (by rw [hFilt]; exact List.mem_cons_self ..)
      have hRestUses : ∀ x ∈ rest.filter (dceKeepStmtList live), ∀ u ∈ x.usedRegs.toList, u ∈ live :=
        fun x hx => hUses x (by rw [hFilt]; exact List.mem_cons_of_mem _ hx)
      rw [hFilt]
      cases s with
      | syscall dst? sym args =>
        have hArgs : evalCallArgs st1 args = evalCallArgs st2 args :=
          evalCallArgs_agreeOn live args st1 st2 hAgree (by simpa [Stmt.usedRegs] using hsUses)
        have hMemEq : st1.mem = st2.mem := hAgree.1
        have hAgreeAfter : ∀ (rv : UInt64) (mem1 : UInt64 → UInt8),
            VRegsAgreeOn live
              (match dst? with | some d => (st1.setMem mem1).setVReg d rv | none => st1.setMem mem1)
              (match dst? with | some d => (st2.setMem mem1).setVReg d rv | none => st2.setMem mem1) := by
          intro rv mem1
          cases dst? with
          | none => exact ⟨rfl, hAgree.2.1, hAgree.2.2.1, hAgree.2.2.2⟩
          | some d =>
            refine ⟨rfl, hAgree.2.1, hAgree.2.2.1, fun u hu => ?_⟩
            by_cases heq : u = d
            · subst heq; simp
            · simp [heq, hAgree.2.2.2 u hu]
        constructor
        · intro st1' env' h
          unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
          rw [← hArgs, ← hMemEq]
          cases hCall : sys.call sym (evalCallArgs st1 args) st1.mem env with
          | none => rw [hCall] at h; cases h
          | some res =>
            rcases res with ⟨rv, mem1, env1⟩
            rw [hCall] at h; dsimp only at h ⊢
            cases dst? with
            | none => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).1 st1' env' h
            | some d => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).1 st1' env' h
        · intro st2' env' h
          unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
          rw [hArgs, hMemEq]
          cases hCall : sys.call sym (evalCallArgs st2 args) st2.mem env with
          | none => rw [hCall] at h; cases h
          | some res =>
            rcases res with ⟨rv, mem1, env1⟩
            rw [hCall] at h; dsimp only at h ⊢
            cases dst? with
            | none => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).2 st2' env' h
            | some d => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).2 st2' env' h
      | call dst? lbl args =>
        have hArgMap : args.toList.map st1.vregs = args.toList.map st2.vregs := by
          apply List.map_congr_left
          intro u hu
          exact hAgree.2.2.2 u (hsUses u (by simpa [Stmt.usedRegs] using hu))
        have hInitEq : ∀ hf : Func,
            initFuncIRState hf (args.toList.map st1.vregs) st1.mem (st1.stackPtr + 4096) st1.rodataBase =
            initFuncIRState hf (args.toList.map st2.vregs) st2.mem (st2.stackPtr + 4096) st2.rodataBase := fun hf => by
          rw [hArgMap, hAgree.1, hAgree.2.1, hAgree.2.2.1]
        have hAgreeAfter : ∀ (rv : UInt64) (mem1 : UInt64 → UInt8),
            VRegsAgreeOn live
              (match dst? with | some d => (st1.setMem mem1).setVReg d rv | none => st1.setMem mem1)
              (match dst? with | some d => (st2.setMem mem1).setVReg d rv | none => st2.setMem mem1) := by
          intro rv mem1
          cases dst? with
          | none => exact ⟨rfl, hAgree.2.1, hAgree.2.2.1, hAgree.2.2.2⟩
          | some d =>
            refine ⟨rfl, hAgree.2.1, hAgree.2.2.1, fun u hu => ?_⟩
            by_cases heq : u = d
            · subst heq; simp
            · simp [heq, hAgree.2.2.2 u hu]
        constructor
        · intro st1' env' h
          unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
          cases hF : findHelper? P.helpers.toList lbl with
          | none => rw [hF] at h; cases h
          | some hf =>
            rw [hF] at h; dsimp only at h ⊢
            split at h
            · rename_i hAr
              simp only [hAr, ↓reduceIte]
              rw [← hInitEq hf]
              cases hRun : evalIRProgBlocks P sys hf k 0
                  (initFuncIRState hf (args.toList.map st1.vregs) st1.mem (st1.stackPtr + 4096) st1.rodataBase) env with
              | stuck => rw [hRun] at h; cases h
              | halted rv mem1 env1 =>
                rw [hRun] at h; dsimp only at h ⊢
                cases dst? with
                | none => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).1 st1' env' h
                | some d => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).1 st1' env' h
            · cases h
        · intro st2' env' h
          unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
          cases hF : findHelper? P.helpers.toList lbl with
          | none => rw [hF] at h; cases h
          | some hf =>
            rw [hF] at h; dsimp only at h ⊢
            split at h
            · rename_i hAr
              simp only [hAr, ↓reduceIte]
              rw [hInitEq hf]
              cases hRun : evalIRProgBlocks P sys hf k 0
                  (initFuncIRState hf (args.toList.map st2.vregs) st2.mem (st2.stackPtr + 4096) st2.rodataBase) env with
              | stuck => rw [hRun] at h; cases h
              | halted rv mem1 env1 =>
                rw [hRun] at h; dsimp only at h ⊢
                cases dst? with
                | none => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).2 st2' env' h
                | some d => exact (ih _ _ env1 (hAgreeAfter rv mem1) hRestUses).2 st2' env' h
            · cases h
      | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
      | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
      | storeStackImm _ _ _ | stackAddr _ _ =>
        have hAg := evalIRStmt_agreeOn live _ st1 st2 hAgree hsUses
        constructor
        · intro st1' env' h
          unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
          cases h1 : evalIRStmt _ st1 with
          | none => rw [h1] at h; cases h
          | some st1a =>
            rw [h1] at h hAg
            cases h2 : evalIRStmt _ st2 with
            | none => rw [h2] at hAg; cases hAg
            | some st2a =>
              rw [h2] at hAg
              exact (ih st1a st2a env hAg hRestUses).1 st1' env' h
        · intro st2' env' h
          unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
          cases h2 : evalIRStmt _ st2 with
          | none => rw [h2] at h; cases h
          | some st2a =>
            rw [h2] at h hAg
            cases h1 : evalIRStmt _ st1 with
            | none => rw [h1] at hAg; cases hAg
            | some st1a =>
              rw [h1] at hAg
              exact (ih st1a st2a env hAg hRestUses).2 st2' env' h

private theorem evalIRTerm_filterLive_sim (blocks : List Block) (live : List VReg)
    (t : Term) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOn live st1 st2)
    (hUses : ∀ u ∈ (filterTermByLive blocks live t).usedRegs.toList, u ∈ live) :
    match evalIRTerm t st1, evalIRTerm (filterTermByLive blocks live t) st2 with
    | .ret v1, .ret v2 => v1 = v2
    | .trap, .trap => True
    | .jump tgt1 a1, .jump tgt2 a2 =>
        tgt1 = tgt2 ∧
        (tgt1, a1) ∈ t.edges ∧
        (∀ u ∈ a2.toList, u ∈ live) ∧
        a2 = match findBlock? blocks tgt1 with
             | some tb => (filterArgsByLive live tb.params.toList a1.toList).toArray
             | none => a1
    | _, _ => False := by
  cases t with
  | ret v =>
    have hv : st1.vregs v = st2.vregs v := hAgree.2.2.2 v (hUses v (by simp [filterTermByLive, Term.usedRegs]))
    simp [filterTermByLive, evalIRTerm, hv]
  | unreach => simp [filterTermByLive, evalIRTerm]
  | jmp tgt args =>
    unfold filterTermByLive evalIRTerm; dsimp only
    exact ⟨rfl, by simp [Term.edges], fun u hu => hUses u (by simpa [filterTermByLive, Term.usedRegs] using hu), rfl⟩
  | br c t ta e ea =>
    have hc : st1.vregs c = st2.vregs c := hAgree.2.2.2 c (hUses c (by
      simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]
      left; left; simp))
    unfold filterTermByLive evalIRTerm; dsimp only; rw [hc]
    cases hcond : (st2.vregs c != 0) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨trivial, by simp [Term.edges], fun u hu => hUses u (by
        simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; left; right; exact hu), trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, by simp [Term.edges], fun u hu => hUses u (by
        simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; right; exact hu), trivial⟩
  | brCmp op l r t ta e ea =>
    have hl : st1.vregs l = st2.vregs l := hAgree.2.2.2 l (hUses l (by
      simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; left; left; simp))
    have hr : st1.vregs r = st2.vregs r := hAgree.2.2.2 r (hUses r (by
      simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; left; left; simp))
    unfold filterTermByLive evalIRTerm; dsimp only; rw [hl, hr]
    cases hcond : op.evalU64 (st2.vregs l) (st2.vregs r) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨trivial, by simp [Term.edges], fun u hu => hUses u (by
        simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; left; right; exact hu), trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, by simp [Term.edges], fun u hu => hUses u (by
        simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; right; exact hu), trivial⟩
  | brCmpImm op l imm t ta e ea =>
    have hl : st1.vregs l = st2.vregs l := hAgree.2.2.2 l (hUses l (by
      simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; left; left; simp))
    unfold filterTermByLive evalIRTerm; dsimp only; rw [hl]
    cases hcond : op.evalU64 (st2.vregs l) (signExt32 imm) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨trivial, by simp [Term.edges], fun u hu => hUses u (by
        simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; left; right; exact hu), trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, by simp [Term.edges], fun u hu => hUses u (by
        simp only [filterTermByLive, Term.usedRegs, Array.toList_append, List.mem_append]; right; exact hu), trivial⟩

/-- **THEOREM (`checkDceStep` Soundness)**:
    Whenever `checkDceStep f f' live = true`, `f` and `f'` are bidirectionally semantically
    equivalent (`FuncSameProgEquiv`) across ALL host helper tables `P` and ALL syscall models `sys`! -/
theorem checkDceStep_sound {σ : Type} (sys : IRSyscallSem σ) (f f' : Func) (live : List VReg)
    (hCheck : checkDceStep f f' live = true) :
    FuncSameProgEquiv sys f f' := by
  unfold checkDceStep at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨hPar, hCfg1⟩, hCfg2⟩, hSz⟩, hBlks⟩
  have hLen : f.blocks.toList.length = f'.blocks.toList.length := by simpa using hSz
  have hIds : ∀ p ∈ f.blocks.toList.zip f'.blocks.toList, p.1.id = p.2.id := fun p hp =>
    (hBlks p hp).1.1.1.1.1
  have hSim : ∀ (P : Program) (fuel : Nat) (bid : BlockId) (st1 st2 : IRState) (env : σ),
      VRegsAgreeOn live st1 st2 →
      (∀ rv mem' env',
        evalIRProgBlocks P sys f fuel bid st1 env = .halted rv mem' env' →
        evalIRProgBlocks P sys f' fuel bid st2 env = .halted rv mem' env') ∧
      (∀ rv mem' env',
        evalIRProgBlocks P sys f' fuel bid st2 env = .halted rv mem' env' →
        evalIRProgBlocks P sys f fuel bid st1 env = .halted rv mem' env') := by
    intro P fuel
    induction fuel with
    | zero =>
      intro bid st1 st2 env _
      exact ⟨fun _ _ _ h => (by unfold evalIRProgBlocks at h; cases h),
             fun _ _ _ h => (by unfold evalIRProgBlocks at h; cases h)⟩
    | succ k ih =>
      intro bid st1 st2 env hAgree
      rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds bid with
        ⟨hn1, hn2⟩ | ⟨b1, b2, hMem, hf1, hf2⟩
      · exact ⟨fun _ _ _ h => (by unfold evalIRProgBlocks at h; rw [hn1] at h; cases h),
               fun _ _ _ h => (by unfold evalIRProgBlocks at h; rw [hn2] at h; cases h)⟩
      · have hPair := hBlks (b1, b2) hMem
        rcases hPair with ⟨⟨⟨⟨⟨_, hBPar⟩, hBStmts⟩, hSUses⟩, hBTerm⟩, hTUses⟩
        have hSUses' : ∀ s ∈ b1.stmts.toList.filter (dceKeepStmtList live), ∀ u ∈ s.usedRegs.toList, u ∈ live := by
          intro s hs u hu
          rw [← hBStmts] at hs
          exact List.contains_iff_mem.mp (hSUses s hs u hu)
        have hTUses' : ∀ u ∈ (filterTermByLive f.blocks.toList live b1.term).usedRegs.toList, u ∈ live := by
          intro u hu
          rw [← hBTerm] at hu
          exact List.contains_iff_mem.mp (hTUses u hu)
        have hStmtsSim := evalIRProgStmts_dce_sim P sys live k b1.stmts.toList st1 st2 env hAgree hSUses'
        have hb1Mem : b1 ∈ f.blocks.toList := List.mem_of_find?_eq_some hf1
        constructor
        · intro rv mem' env' h
          unfold evalIRProgBlocks at h ⊢
          rw [hf1] at h; rw [hf2]; dsimp only at h ⊢
          cases hRun1 : evalIRProgBlocks.evalIRProgStmts P sys k b1.stmts.toList st1 env with
          | none => rw [hRun1] at h; cases h
          | some res1 =>
            rcases res1 with ⟨st1a, env1⟩
            rw [hRun1] at h; dsimp only at h
            rcases hStmtsSim.1 st1a env1 hRun1 with ⟨st2a, hRun2, hAgreeA⟩
            rw [hBStmts, hRun2]; dsimp only
            have hTermSim := evalIRTerm_filterLive_sim f.blocks.toList live b1.term st1a st2a hAgreeA hTUses'
            rw [hBTerm]
            cases hT1 : evalIRTerm b1.term st1a with
            | ret v1 =>
              rw [hT1] at h hTermSim; cases h
              cases hT2 : evalIRTerm (filterTermByLive f.blocks.toList live b1.term) st2a with
              | ret v2 => rw [hT2] at hTermSim; rw [hTermSim, hAgreeA.1]
              | trap | jump _ _ => rw [hT2] at hTermSim; cases hTermSim
            | trap => rw [hT1] at h; cases h
            | jump tgt1 a1 =>
              rw [hT1] at h hTermSim; dsimp only at h
              cases hT2 : evalIRTerm (filterTermByLive f.blocks.toList live b1.term) st2a with
              | ret _ | trap => rw [hT2] at hTermSim; cases hTermSim
              | jump tgt2 a2 =>
                rw [hT2] at hTermSim
                rcases hTermSim with ⟨rfl, hEdge1, ha2Live, ha2Eq⟩
                dsimp only
                rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds tgt1 with
                  ⟨htn1, _⟩ | ⟨tb1, tb2, hTMem, htf1, htf2⟩
                · rw [htn1] at h; cases h
                · rw [htf1] at h ha2Eq; rw [htf2]; dsimp only at h ⊢
                  have hTbPar : tb2.params.toList = tb1.params.toList.filter (live.contains ·) :=
                    (hBlks (tb1, tb2) hTMem).1.1.1.1.2
                  split at h
                  · rename_i hAr1
                    have hAr1Eq : tb1.params.size = a1.size := (beq_iff_eq.mp hAr1).symm
                    have hAr2Eq : a2.size = tb2.params.size := by
                      have hL := filterArgsByLive_length live tb1.params.toList a1.toList (by simpa using hAr1Eq)
                      rw [← hTbPar] at hL
                      have ha2L : a2.size = (filterArgsByLive live tb1.params.toList a1.toList).length := by
                        rw [ha2Eq]; simp
                      have htb2L : tb2.params.size = tb2.params.toList.length := by simp
                      omega
                    simp only [hAr2Eq, beq_self_eq_true, ↓reduceIte]
                    have hBindAgree : VRegsAgreeOn live
                        (bindBlockParams tb1.params a1 st1a)
                        (bindBlockParams tb2.params a2 st2a) := by
                      have hArgLive : ∀ u ∈ filterArgsByLive live tb1.params.toList a1.toList, u ∈ live := by
                        intro u hu; exact ha2Live u (by rw [ha2Eq]; simpa using hu)
                      have hB := bindBlockParams_filterLive_agree live tb1.params a1 st1a st2a hAgreeA hAr1Eq hArgLive
                      have htb2Eq : tb2.params = (tb1.params.toList.filter (live.contains ·)).toArray := by
                        have := congrArg List.toArray hTbPar; simpa using this
                      rw [htb2Eq, ha2Eq]; exact hB
                    exact (ih tgt1 _ _ env1 hBindAgree).1 rv mem' env' h
                  · cases h
        · intro rv mem' env' h
          unfold evalIRProgBlocks at h ⊢
          rw [hf2] at h; rw [hf1]; dsimp only at h ⊢
          rw [hBStmts] at h
          cases hRun2 : evalIRProgBlocks.evalIRProgStmts P sys k (b1.stmts.toList.filter (dceKeepStmtList live)) st2 env with
          | none => rw [hRun2] at h; cases h
          | some res2 =>
            rcases res2 with ⟨st2a, env1⟩
            rw [hRun2] at h; dsimp only at h
            rcases hStmtsSim.2 st2a env1 hRun2 with ⟨st1a, hRun1, hAgreeA⟩
            rw [hRun1]; dsimp only
            have hTermSim := evalIRTerm_filterLive_sim f.blocks.toList live b1.term st1a st2a hAgreeA hTUses'
            rw [hBTerm] at h
            cases hT2 : evalIRTerm (filterTermByLive f.blocks.toList live b1.term) st2a with
            | ret v2 =>
              rw [hT2] at h hTermSim; cases h
              cases hT1 : evalIRTerm b1.term st1a with
              | ret v1 => rw [hT1] at hTermSim; rw [hTermSim, hAgreeA.1]
              | trap | jump _ _ => rw [hT1] at hTermSim; cases hTermSim
            | trap => rw [hT2] at h; cases h
            | jump tgt2 a2 =>
              rw [hT2] at h hTermSim; dsimp only at h
              cases hT1 : evalIRTerm b1.term st1a with
              | ret _ | trap => rw [hT1] at hTermSim; cases hTermSim
              | jump tgt1 a1 =>
                rw [hT1] at hTermSim
                rcases hTermSim with ⟨rfl, hEdge1, ha2Live, ha2Eq⟩
                dsimp only
                rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds tgt1 with
                  ⟨_, htn2⟩ | ⟨tb1, tb2, hTMem, htf1, htf2⟩
                · rw [htn2] at h; cases h
                · rw [htf2] at h; rw [htf1] at ha2Eq ⊢; dsimp only at h ⊢
                  have hTbPar : tb2.params.toList = tb1.params.toList.filter (live.contains ·) :=
                    (hBlks (tb1, tb2) hTMem).1.1.1.1.2
                  rcases checkBlocksCFG_edge_arity f.params f.blocks.toList hCfg1 b1 hb1Mem tgt1 a1 hEdge1 with
                    ⟨tb1', htf1', hAr1Eq⟩
                  rw [htf1] at htf1'; cases htf1'
                  split at h
                  · simp only [hAr1Eq.symm, beq_self_eq_true, ↓reduceIte]
                    have hBindAgree : VRegsAgreeOn live
                        (bindBlockParams tb1.params a1 st1a)
                        (bindBlockParams tb2.params a2 st2a) := by
                      have hArgLive : ∀ u ∈ filterArgsByLive live tb1.params.toList a1.toList, u ∈ live := by
                        intro u hu; exact ha2Live u (by rw [ha2Eq]; simpa using hu)
                      have hB := bindBlockParams_filterLive_agree live tb1.params a1 st1a st2a hAgreeA hAr1Eq hArgLive
                      have htb2Eq : tb2.params = (tb1.params.toList.filter (live.contains ·)).toArray := by
                        have := congrArg List.toArray hTbPar; simpa using this
                      rw [htb2Eq, ha2Eq]; exact hB
                    exact (ih tgt1 _ _ env1 hBindAgree).2 rv mem' env' h
                  · cases h
  intro P
  have hInitEq : ∀ args mem sp ro, initFuncIRState f args mem sp ro = initFuncIRState f' args mem sp ro := by
    intro args mem sp ro; unfold initFuncIRState; rw [hPar]
  constructor
  · intro fuel args mem sp ro env rv mem' env' h
    refine ⟨fuel, ?_⟩
    rw [← hInitEq]
    exact (hSim P fuel 0 _ _ env ⟨rfl, rfl, rfl, fun _ _ => rfl⟩).1 rv mem' env' h
  · intro fuel args mem sp ro env rv mem' env' h
    refine ⟨fuel, ?_⟩
    rw [hInitEq]
    exact (hSim P fuel 0 _ _ env ⟨rfl, rfl, rfl, fun _ _ => rfl⟩).2 rv mem' env' h

/-- Untrusted certificate producer for `checkDceStep`: computes the exact live `VReg` set of `f`. -/
def computeDceLive (f : Func) : List VReg := Id.run do
  let mut used : Std.HashSet VReg := {}
  for blk in f.blocks do
    for r in blk.term.usedRegs do
      used := used.insert r
    for s in blk.stmts do
      if s.hasSideEffect then
        for r in s.usedRegs do
          used := used.insert r
  let mut maxSteps := 2
  for blk in f.blocks do maxSteps := maxSteps + blk.stmts.size
  for _ in [0:maxSteps] do
    let mut progress := false
    for blk in f.blocks do
      for s in blk.stmts do
        if let some d := s.defReg? then
          if used.contains d then
            for r in s.usedRegs do
              if !used.contains r then
                used := used.insert r
                progress := true
    if !progress then break
  return used.toList

/-! ## 6. CFG Cleanup Pass Translation Validator (`checkCfgCleanupStep`, `checkCfgCleanupStep_sound`) -/

private theorem evalIRStmt_agreeOutside (dead : List VReg) (s : Stmt) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOutside dead st1 st2)
    (hUses : ∀ u ∈ s.usedRegs.toList, u ∉ dead) :
    match evalIRStmt s st1, evalIRStmt s st2 with
    | none, none => True
    | some st1', some st2' => VRegsAgreeOutside dead st1' st2'
    | _, _ => False := by
  rcases hAgree with ⟨hMem, hSp, hRo, hVr⟩
  have hSetVReg : ∀ (d : VReg) (v : UInt64),
      VRegsAgreeOutside dead (st1.setVReg d v) (st2.setVReg d v) := fun d v =>
    ⟨hMem, hSp, hRo, fun u hu => by
      by_cases hud : u = d
      · subst hud; simp
      · simp [hud, hVr u hu]⟩
  have hSetMem : ∀ (m : UInt64 → UInt8),
      VRegsAgreeOutside dead (st1.setMem m) (st2.setMem m) := fun m =>
    ⟨rfl, hSp, hRo, hVr⟩
  cases s with
  | constImm d val => exact hSetVReg d val
  | constRodata d off => simp only [evalIRStmt, hRo]; exact hSetVReg d _
  | mov d src =>
    have hs : st1.vregs src = st2.vregs src := hVr src (hUses src (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hs]; exact hSetVReg d _
  | binOp op d l r =>
    have hl : st1.vregs l = st2.vregs l := hVr l (hUses l (by simp [Stmt.usedRegs]))
    have hr : st1.vregs r = st2.vregs r := hVr r (hUses r (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hl, hr]
    by_cases h1 : ((op == .div64 || op == .mod64) && st2.vregs r == 0) = true
    · simp [h1]
    · by_cases h2 : ((op == .div32 || op == .mod32) && (st2.vregs r).toUInt32 == 0) = true
      · simp [h1, h2]
      · simp only [h1, h2]; exact hSetVReg d _
  | binImm op d l imm =>
    have hl : st1.vregs l = st2.vregs l := hVr l (hUses l (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hl]
    by_cases h1 : ((op == .div64 || op == .mod64) && signExt32 imm == 0) = true
    · simp [h1]
    · by_cases h2 : ((op == .div32 || op == .mod32) && imm.toUInt32 == 0) = true
      · simp [h1, h2]
      · simp only [h1, h2]; exact hSetVReg d _
  | neg64 d src =>
    have hs : st1.vregs src = st2.vregs src := hVr src (hUses src (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hs]; exact hSetVReg d _
  | cmp op d l r =>
    have hl : st1.vregs l = st2.vregs l := hVr l (hUses l (by simp [Stmt.usedRegs]))
    have hr : st1.vregs r = st2.vregs r := hVr r (hUses r (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hl, hr]; exact hSetVReg d _
  | load sz d base off =>
    have hb : st1.vregs base = st2.vregs base := hVr base (hUses base (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hb]; exact hSetVReg d _
  | store sz base off val =>
    have hb : st1.vregs base = st2.vregs base := hVr base (hUses base (by simp [Stmt.usedRegs]))
    have hv : st1.vregs val = st2.vregs val := hVr val (hUses val (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hb, hv]; exact hSetMem _
  | storeImm sz base off imm =>
    have hb : st1.vregs base = st2.vregs base := hVr base (hUses base (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hb]; exact hSetMem _
  | loadStack sz d off =>
    simp only [evalIRStmt, hMem, hSp]; exact hSetVReg d _
  | storeStack sz off val =>
    have hv : st1.vregs val = st2.vregs val := hVr val (hUses val (by simp [Stmt.usedRegs]))
    simp only [evalIRStmt, hMem, hSp, hv]; exact hSetMem _
  | storeStackImm sz off imm =>
    simp only [evalIRStmt, hMem, hSp]; exact hSetMem _
  | stackAddr d off =>
    simp only [evalIRStmt, hSp]; exact hSetVReg d _
  | syscall _ _ _ | call _ _ _ => trivial

private theorem evalCallArgs_agreeOutside (dead : List VReg) (args : Array VReg) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOutside dead st1 st2) (hUses : ∀ u ∈ args.toList, u ∉ dead) :
    evalCallArgs st1 args = evalCallArgs st2 args := by
  have hElem : ∀ (i : Nat), (if h : i < args.size then st1.vregs args[i] else 0) =
                            (if h : i < args.size then st2.vregs args[i] else 0) := fun i => by
    by_cases hi : i < args.size
    · simp only [hi, ↓reduceDIte]
      exact hAgree.2.2.2 args[i] (hUses args[i] (Array.getElem_mem_toList hi))
    · simp only [hi, ↓reduceDIte]
  unfold evalCallArgs
  simp only [Prod.mk.injEq]
  exact ⟨hElem 0, hElem 1, hElem 2, hElem 3, hElem 4⟩

private theorem evalIRProgStmts_agreeOutside {σ : Type} (P : Program) (sys : IRSyscallSem σ)
    (dead : List VReg) (k : Nat) :
    ∀ (ss : List Stmt) (st1 st2 : IRState) (env : σ),
      VRegsAgreeOutside dead st1 st2 →
      (∀ s ∈ ss, ∀ u ∈ s.usedRegs.toList, u ∉ dead) →
      (∀ st1' env',
        evalIRProgBlocks.evalIRProgStmts P sys k ss st1 env = some (st1', env') →
        ∃ st2', evalIRProgBlocks.evalIRProgStmts P sys k ss st2 env = some (st2', env') ∧
                VRegsAgreeOutside dead st1' st2') ∧
      (∀ st2' env',
        evalIRProgBlocks.evalIRProgStmts P sys k ss st2 env = some (st2', env') →
        ∃ st1', evalIRProgBlocks.evalIRProgStmts P sys k ss st1 env = some (st1', env') ∧
                VRegsAgreeOutside dead st1' st2') := by
  intro ss
  induction ss with
  | nil =>
    intro st1 st2 env hAgree _
    exact ⟨fun st1' env' h => (by unfold evalIRProgBlocks.evalIRProgStmts at h; cases h;
                                   exact ⟨st2, by unfold evalIRProgBlocks.evalIRProgStmts; rfl, hAgree⟩),
           fun st2' env' h => (by unfold evalIRProgBlocks.evalIRProgStmts at h; cases h;
                                   exact ⟨st1, by unfold evalIRProgBlocks.evalIRProgStmts; rfl, hAgree⟩)⟩
  | cons s rest ih =>
    intro st1 st2 env hAgree hUses
    have hsUses : ∀ u ∈ s.usedRegs.toList, u ∉ dead := hUses s (List.mem_cons_self ..)
    have hRestUses : ∀ x ∈ rest, ∀ u ∈ x.usedRegs.toList, u ∉ dead := fun x hx => hUses x (List.mem_cons_of_mem _ hx)
    cases s with
    | syscall dst? sym args =>
      have hArgs := evalCallArgs_agreeOutside dead args st1 st2 hAgree (by simpa [Stmt.usedRegs] using hsUses)
      have hMemEq := hAgree.1
      have hAfter : ∀ (rv : UInt64) (mem1 : UInt64 → UInt8),
          VRegsAgreeOutside dead
            (match dst? with | some d => (st1.setMem mem1).setVReg d rv | none => st1.setMem mem1)
            (match dst? with | some d => (st2.setMem mem1).setVReg d rv | none => st2.setMem mem1) := by
        intro rv mem1
        cases dst? with
        | none => exact ⟨rfl, hAgree.2.1, hAgree.2.2.1, hAgree.2.2.2⟩
        | some d =>
          refine ⟨rfl, hAgree.2.1, hAgree.2.2.1, fun u hu => ?_⟩
          by_cases heq : u = d
          · subst heq; simp
          · simp [heq, hAgree.2.2.2 u hu]
      constructor
      · intro st1' env' h
        unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
        rw [← hArgs, ← hMemEq]
        cases hCall : sys.call sym (evalCallArgs st1 args) st1.mem env with
        | none => rw [hCall] at h; cases h
        | some res =>
          rcases res with ⟨rv, mem1, env1⟩
          rw [hCall] at h; dsimp only at h ⊢
          cases dst? with
          | none => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).1 st1' env' h
          | some d => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).1 st1' env' h
      · intro st2' env' h
        unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
        rw [hArgs, hMemEq]
        cases hCall : sys.call sym (evalCallArgs st2 args) st2.mem env with
        | none => rw [hCall] at h; cases h
        | some res =>
          rcases res with ⟨rv, mem1, env1⟩
          rw [hCall] at h; dsimp only at h ⊢
          cases dst? with
          | none => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).2 st2' env' h
          | some d => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).2 st2' env' h
    | call dst? lbl args =>
      have hArgMap : args.toList.map st1.vregs = args.toList.map st2.vregs := by
        apply List.map_congr_left
        intro u hu; exact hAgree.2.2.2 u (hsUses u (by simpa [Stmt.usedRegs] using hu))
      have hInitEq : ∀ hf : Func,
          initFuncIRState hf (args.toList.map st1.vregs) st1.mem (st1.stackPtr + 4096) st1.rodataBase =
          initFuncIRState hf (args.toList.map st2.vregs) st2.mem (st2.stackPtr + 4096) st2.rodataBase := fun hf => by
        rw [hArgMap, hAgree.1, hAgree.2.1, hAgree.2.2.1]
      have hAfter : ∀ (rv : UInt64) (mem1 : UInt64 → UInt8),
          VRegsAgreeOutside dead
            (match dst? with | some d => (st1.setMem mem1).setVReg d rv | none => st1.setMem mem1)
            (match dst? with | some d => (st2.setMem mem1).setVReg d rv | none => st2.setMem mem1) := by
        intro rv mem1
        cases dst? with
        | none => exact ⟨rfl, hAgree.2.1, hAgree.2.2.1, hAgree.2.2.2⟩
        | some d =>
          refine ⟨rfl, hAgree.2.1, hAgree.2.2.1, fun u hu => ?_⟩
          by_cases heq : u = d
          · subst heq; simp
          · simp [heq, hAgree.2.2.2 u hu]
      constructor
      · intro st1' env' h
        unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
        cases hF : findHelper? P.helpers.toList lbl with
        | none => rw [hF] at h; cases h
        | some hf =>
          rw [hF] at h; dsimp only at h ⊢
          split at h
          · rename_i hAr; simp only [hAr, ↓reduceIte]; rw [← hInitEq hf]
            cases hRun : evalIRProgBlocks P sys hf k 0
                (initFuncIRState hf (args.toList.map st1.vregs) st1.mem (st1.stackPtr + 4096) st1.rodataBase) env with
            | stuck => rw [hRun] at h; cases h
            | halted rv mem1 env1 =>
              rw [hRun] at h; dsimp only at h ⊢
              cases dst? with
              | none => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).1 st1' env' h
              | some d => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).1 st1' env' h
          · cases h
      · intro st2' env' h
        unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
        cases hF : findHelper? P.helpers.toList lbl with
        | none => rw [hF] at h; cases h
        | some hf =>
          rw [hF] at h; dsimp only at h ⊢
          split at h
          · rename_i hAr; simp only [hAr, ↓reduceIte]; rw [hInitEq hf]
            cases hRun : evalIRProgBlocks P sys hf k 0
                (initFuncIRState hf (args.toList.map st2.vregs) st2.mem (st2.stackPtr + 4096) st2.rodataBase) env with
            | stuck => rw [hRun] at h; cases h
            | halted rv mem1 env1 =>
              rw [hRun] at h; dsimp only at h ⊢
              cases dst? with
              | none => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).2 st2' env' h
              | some d => exact (ih _ _ env1 (hAfter rv mem1) hRestUses).2 st2' env' h
          · cases h
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
    | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
    | storeStackImm _ _ _ | stackAddr _ _ =>
      have hAg := evalIRStmt_agreeOutside dead _ st1 st2 hAgree hsUses
      constructor
      · intro st1' env' h
        unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
        cases h1 : evalIRStmt _ st1 with
        | none => rw [h1] at h; cases h
        | some st1a =>
          rw [h1] at h hAg
          cases h2 : evalIRStmt _ st2 with
          | none => rw [h2] at hAg; cases hAg
          | some st2a => rw [h2] at hAg; exact (ih st1a st2a env hAg hRestUses).1 st1' env' h
      · intro st2' env' h
        unfold evalIRProgBlocks.evalIRProgStmts at h ⊢; dsimp only at h ⊢
        cases h2 : evalIRStmt _ st2 with
        | none => rw [h2] at h; cases h
        | some st2a =>
          rw [h2] at h hAg
          cases h1 : evalIRStmt _ st1 with
          | none => rw [h1] at hAg; cases hAg
          | some st1a => rw [h1] at hAg; exact (ih st1a st2a env hAg hRestUses).2 st2' env' h

private theorem bindParallelVals_agreeOutside (dead : List VReg)
    (qs : List VReg) (vs : List UInt64) (st1 st2 : IRState)
    (hAgree : VRegsAgreeOutside dead st1 st2) :
    VRegsAgreeOutside dead (bindParallelVals st1 (qs.zip vs)) (bindParallelVals st2 (qs.zip vs)) := by
  induction qs generalizing vs st1 st2 with
  | nil => exact hAgree
  | cons q qs ih =>
    cases vs with
    | nil => exact hAgree
    | cons v vs =>
      simp only [List.zip_cons_cons, bindParallelVals]
      refine ih vs (st1.setVReg q v) (st2.setVReg q v) ⟨hAgree.1, hAgree.2.1, hAgree.2.2.1, fun u hu => ?_⟩
      by_cases heq : u = q
      · subst heq; simp
      · rw [IRState.setVReg_ne _ _ _ _ heq, IRState.setVReg_ne _ _ _ _ heq]; exact hAgree.2.2.2 u hu

private theorem bindParallelVals_only_writes_params (dead : List VReg)
    (qs : List VReg) (vs : List UInt64) (st : IRState)
    (hDead : ∀ p ∈ qs, p ∈ dead) :
    VRegsAgreeOutside dead (bindParallelVals st (qs.zip vs)) st := by
  induction qs generalizing vs st with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons q qs ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons v vs =>
      simp only [List.zip_cons_cons, bindParallelVals]
      have hRec := ih vs (st.setVReg q v) (fun p hp => hDead p (List.mem_cons_of_mem _ hp))
      have hqDead : q ∈ dead := hDead q (List.mem_cons_self ..)
      refine ⟨by simp, by simp, by simp, fun u hu => ?_⟩
      rw [hRec.2.2.2 u hu]
      have hne : u ≠ q := fun heq => hu (heq ▸ hqDead)
      exact IRState.setVReg_ne _ _ _ _ hne

theorem bindParallelVals_vregs_not_mem (qs : List VReg) (vs : List UInt64) (st : IRState)
    (u : VReg) (hu : u ∉ qs) :
    (bindParallelVals st (qs.zip vs)).vregs u = st.vregs u := by
  induction qs generalizing vs st with
  | nil => rfl
  | cons q qs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.zip_cons_cons, bindParallelVals]
      have hne : u ≠ q := fun heq => hu (heq ▸ List.mem_cons_self ..)
      have hnot : u ∉ qs := fun hm => hu (List.mem_cons_of_mem _ hm)
      rw [ih vs (st.setVReg q v) hnot, IRState.setVReg_ne _ _ _ _ hne]

private theorem bindParallelVals_map_self (qs : List VReg) (vs : List UInt64) (st : IRState)
    (hLen : qs.length = vs.length) (hNoDup : listNoDup qs = true) :
    qs.map (bindParallelVals st (qs.zip vs)).vregs = vs := by
  induction qs generalizing vs st with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons q qs ih =>
    cases vs with
    | nil => simp at hLen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
      have hqNot : q ∉ qs := fun hm => by
        have := List.contains_iff_mem.mpr hm; rw [hNoDup.1] at this; cases this
      simp only [List.zip_cons_cons, bindParallelVals, List.map_cons]
      congr 1
      · rw [bindParallelVals_vregs_not_mem qs vs (st.setVReg q v) q hqNot]; simp
      · exact ih vs (st.setVReg q v) hLen hNoDup.2

/-- Check if `b` is a constant-return block `b(): d = constImm cv; ret d`. -/
def isConstRetBlock (b : Block) : Option UInt64 :=
  if b.params.isEmpty then
    match b.stmts.toList, b.term with
    | [.constImm d cv], .ret rv => if d == rv then some cv else none
    | _, _ => none
  else none

/-- Check if `b` is an empty variable-return block `b(): ret rv`. -/
def isVarRetBlock (b : Block) : Option VReg :=
  if b.params.isEmpty && b.stmts.isEmpty then
    match b.term with
    | .ret rv => some rv
    | _ => none
  else none

/-- Check if `b` is a 1-param shared return block `b(p): ret p`. -/
def isSharedRetBlock (b : Block) : Bool :=
  b.stmts.isEmpty &&
  match b.params.toList, b.term with
  | [p], .ret rv => p == rv
  | _, _ => false

/-- Check a single terminal target pair `(t, a) ↦ (t', a')` after forwarding resolution. -/
def checkCfgTarget (bs1 bs2 : List Block) (dead : List VReg)
    (t : BlockId) (a : Array VReg) (t' : BlockId) (a' : Array VReg) : Bool :=
  if t == t' && a == a' && (findBlock? bs1 t).isSome && (findBlock? bs2 t').isSome &&
     a.toList.all (fun u => !dead.contains u) then
    true
  else
    match findBlock? bs1 t, findBlock? bs2 t' with
    | some b1, some b2 =>
      if a.isEmpty && a'.isEmpty then
        match isConstRetBlock b1, isConstRetBlock b2 with
        | some cv1, some cv2 => cv1 == cv2
        | _, _ => false
      else if a.isEmpty && isSharedRetBlock b2 then
        match isVarRetBlock b1 with
        | some rv => !dead.contains rv && decide (a' = #[rv])
        | none => false
      else false
    | _, _ => false

/-- Check an edge `(t, a) ↦ (t', a')` modulo up to `fuel` trivial forwarding hops in `bs1`. -/
def checkFwdChain (bs1 bs2 : List Block) (dead : List VReg) :
    Nat → BlockId → Array VReg → BlockId → Array VReg → Bool
  | 0, t, a, t', a' => checkCfgTarget bs1 bs2 dead t a t' a'
  | n + 1, t, a, t', a' =>
    if checkCfgTarget bs1 bs2 dead t a t' a' then true
    else
      match findBlock? bs1 t with
      | some bk =>
        match bk.term with
        | .jmp nxt nArgs =>
          bk.stmts.isEmpty &&
          decide (nArgs = bk.params) &&
          listNoDup bk.params.toList &&
          (a.size == bk.params.size) &&
          bk.params.toList.all (dead.contains ·) &&
          checkFwdChain bs1 bs2 dead n nxt a t' a'
        | _ => false
      | none => false

/-- Check terminator correspondence for `cfgCleanupPass`. -/
def checkCfgTerm (bs1 bs2 : List Block) (dead : List VReg) (t1 t2 : Term) : Bool :=
  match t1, t2 with
  | .ret v1, .ret v2 => v1 == v2 && !dead.contains v1
  | .unreach, .unreach => true
  | .jmp tgt1 a1, .jmp tgt2 a2 =>
    checkFwdChain bs1 bs2 dead 16 tgt1 a1 tgt2 a2
  | .br c1 t1 ta1 e1 ea1, .br c2 t2 ta2 e2 ea2 =>
    c1 == c2 && !dead.contains c1 &&
    checkFwdChain bs1 bs2 dead 16 t1 ta1 t2 ta2 &&
    checkFwdChain bs1 bs2 dead 16 e1 ea1 e2 ea2
  | .brCmp op1 l1 r1 t1 ta1 e1 ea1, .brCmp op2 l2 r2 t2 ta2 e2 ea2 =>
    decide (op1 = op2) && l1 == l2 && r1 == r2 && !dead.contains l1 && !dead.contains r1 &&
    checkFwdChain bs1 bs2 dead 16 t1 ta1 t2 ta2 &&
    checkFwdChain bs1 bs2 dead 16 e1 ea1 e2 ea2
  | .brCmpImm op1 l1 i1 t1 ta1 e1 ea1, .brCmpImm op2 l2 i2 t2 ta2 e2 ea2 =>
    decide (op1 = op2) && l1 == l2 && i1 == i2 && !dead.contains l1 &&
    checkFwdChain bs1 bs2 dead 16 t1 ta1 t2 ta2 &&
    checkFwdChain bs1 bs2 dead 16 e1 ea1 e2 ea2
  | _, _ => false

/-- Pure, total translation validator for `Optimize.cfgCleanupPass` given candidate `dead : List VReg`. -/
def checkCfgCleanupStep (f f' : Func) (dead : List VReg) : Bool :=
  (f.params == f'.params) &&
  checkBlocksCFG f.params f.blocks.toList &&
  checkBlocksCFG f'.params f'.blocks.toList &&
  (findBlock? f.blocks.toList 0).isSome &&
  (findBlock? f'.blocks.toList 0).isSome &&
  f'.blocks.toList.all fun b' =>
    match findBlock? f.blocks.toList b'.id with
    | some b =>
      (b.params == b'.params) &&
      decide (b.stmts = b'.stmts) &&
      b'.stmts.toList.all (fun s => s.usedRegs.toList.all (fun u => !dead.contains u)) &&
      checkCfgTerm f.blocks.toList f'.blocks.toList dead b.term b'.term
    | none =>
      (b'.id != 0) && isSharedRetBlock b'

private theorem eval_constRetBlock {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func)
    (bid : BlockId) (b : Block) (cv : UInt64) (st : IRState) (env : σ)
    (hFind : findBlock? f.blocks.toList bid = some b)
    (hConst : isConstRetBlock b = some cv) :
    ∀ k, evalIRProgBlocks P sys f (k + 1) bid st env = .halted cv st.mem env := by
  intro k
  unfold isConstRetBlock at hConst
  split at hConst
  · cases hSt : b.stmts.toList with
    | nil => rw [hSt] at hConst; dsimp only at hConst; cases hConst
    | cons s ss =>
      cases ss with
      | cons _ _ => simp [hSt] at hConst
      | nil =>
        cases s with
        | constImm d v =>
          cases hTm : b.term with
          | ret rv =>
            rw [hSt, hTm] at hConst; dsimp only at hConst
            split at hConst
            · rename_i hdr; cases hConst
              have hdEq : d = rv := beq_iff_eq.mp hdr
              unfold evalIRProgBlocks; rw [hFind]; dsimp only; rw [hSt]
              unfold evalIRProgBlocks.evalIRProgStmts; dsimp only [evalIRStmt]
              unfold evalIRProgBlocks.evalIRProgStmts; dsimp only
              rw [hTm]; simp [evalIRTerm, hdEq]
            · cases hConst
          | jmp _ _ | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ | unreach =>
            rw [hSt, hTm] at hConst; dsimp only at hConst; cases hConst
        | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
        | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
        | storeStackImm _ _ _ | stackAddr _ _ | syscall _ _ _ | call _ _ _ =>
          rw [hSt] at hConst; dsimp only at hConst; cases hConst
  · cases hConst

private theorem eval_varRetBlock {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func)
    (bid : BlockId) (b : Block) (rv : VReg) (st : IRState) (env : σ)
    (hFind : findBlock? f.blocks.toList bid = some b)
    (hVar : isVarRetBlock b = some rv) :
    ∀ k, evalIRProgBlocks P sys f (k + 1) bid st env = .halted (st.vregs rv) st.mem env := by
  intro k
  unfold isVarRetBlock at hVar
  split at hVar
  · rename_i hPE
    simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hPE
    have hSt : b.stmts.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hPE.2)
    cases hTm : b.term with
    | ret r =>
      rw [hTm] at hVar; cases hVar
      unfold evalIRProgBlocks; rw [hFind]; dsimp only; rw [hSt]
      unfold evalIRProgBlocks.evalIRProgStmts; dsimp only
      rw [hTm]; rfl
    | jmp _ _ | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ | unreach =>
      rw [hTm] at hVar; cases hVar
  · cases hVar

private theorem eval_sharedRetBlock {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func)
    (bid : BlockId) (b : Block) (arg : VReg) (st : IRState) (env : σ)
    (hFind : findBlock? f.blocks.toList bid = some b)
    (hSh : isSharedRetBlock b = true) :
    b.params.size = 1 ∧
    ∀ k, evalIRProgBlocks P sys f (k + 1) bid (LowerProofs.bindBlockParams b.params #[arg] st) env =
         .halted (st.vregs arg) st.mem env := by
  unfold isSharedRetBlock at hSh
  simp only [Bool.and_eq_true] at hSh
  rcases hSh with ⟨hStE, hPT⟩
  have hSt : b.stmts.toList = [] := List.eq_nil_of_length_eq_zero (by
    simpa [Array.isEmpty_iff_size_eq_zero] using hStE)
  cases hPL : b.params.toList with
  | nil => rw [hPL] at hPT; cases hPT
  | cons p ps =>
    cases ps with
    | cons _ _ => rw [hPL] at hPT; cases hPT
    | nil =>
      cases hTm : b.term with
      | ret r =>
        rw [hPL, hTm] at hPT
        have hpr : p = r := beq_iff_eq.mp hPT
        have hSz : b.params.size = 1 := by
          have : b.params.toList.length = 1 := by rw [hPL]; rfl
          simpa using this
        refine ⟨hSz, fun k => ?_⟩
        unfold evalIRProgBlocks; rw [hFind]; dsimp only; rw [hSt]
        unfold evalIRProgBlocks.evalIRProgStmts; dsimp only
        rw [hTm]; unfold evalIRTerm LowerProofs.bindBlockParams; rw [hPL]
        simp [bindParallelVals, hpr]
      | jmp _ _ | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ | unreach =>
        rw [hPL, hTm] at hPT; cases hPT

/-- **THEOREM (`checkCfgCleanupStep` Soundness)**:
    Whenever `checkCfgCleanupStep f f' dead = true`, `f` and `f'` are bidirectionally
    semantically equivalent (`FuncSameProgEquiv`) across ALL host helper tables `P` and
    ALL syscall models `sys`! -/
theorem checkCfgCleanupStep_sound {σ : Type} (sys : IRSyscallSem σ) (f f' : Func) (dead : List VReg)
    (hCheck : checkCfgCleanupStep f f' dead = true) :
    FuncSameProgEquiv sys f f' := by
  unfold checkCfgCleanupStep at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hPar, hCfg1⟩, hCfg2⟩, h01⟩, h02⟩, hBlks'⟩
  have hMatchPair : ∀ (bid : BlockId) (b1 b2 : Block),
      findBlock? f.blocks.toList bid = some b1 →
      findBlock? f'.blocks.toList bid = some b2 →
      b1.params = b2.params ∧ b1.stmts = b2.stmts ∧
      (∀ s ∈ b2.stmts.toList, ∀ u ∈ s.usedRegs.toList, u ∉ dead) ∧
      checkCfgTerm f.blocks.toList f'.blocks.toList dead b1.term b2.term = true := by
    intro bid b1 b2 hf1 hf2
    have hb2Mem : b2 ∈ f'.blocks.toList := List.mem_of_find?_eq_some hf2
    have hb2Id : b2.id = bid := beq_iff_eq.mp (List.find?_some (p := fun b : Block => b.id == bid) hf2)
    have hP := hBlks' b2 hb2Mem
    rw [hb2Id, hf1] at hP
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hP
    refine ⟨hP.1.1.1, hP.1.1.2, fun s hs u hu => fun hmem => ?_, hP.2⟩
    have := List.contains_iff_mem.mpr hmem
    rw [hP.1.2 s hs u hu] at this; cases this
  -- Helper: stepping across `checkFwdChain` in the forward (`f → f'`) direction
  have hFwdForward : ∀ (P : Program) (depth : Nat) (t t' : BlockId) (a a' : Array VReg)
      (vs : List UInt64) (st1 st2 : IRState) (env : σ) (k : Nat) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      checkFwdChain f.blocks.toList f'.blocks.toList dead depth t a t' a' = true →
      VRegsAgreeOutside dead st1 st2 →
      vs.length = a.size →
      ((∀ u ∈ a.toList, u ∉ dead) → vs = a.toList.map st2.vregs) →
      (∀ (bid : BlockId) (b1 b2 : Block) (s1 s2 : IRState) (e : σ) (k' : Nat),
        k' ≤ k → findBlock? f.blocks.toList bid = some b1 → findBlock? f'.blocks.toList bid = some b2 →
        VRegsAgreeOutside dead s1 s2 →
        evalIRProgBlocks P sys f k' bid s1 e = .halted rv mem' env' →
        ∃ fuel2, evalIRProgBlocks P sys f' fuel2 bid s2 e = .halted rv mem' env') →
      (match findBlock? f.blocks.toList t with
       | none => IRProgOutcome.stuck
       | some tb => if a.size == tb.params.size then
                      evalIRProgBlocks P sys f k t (bindParallelVals st1 (tb.params.toList.zip vs)) env
                    else .stuck) = .halted rv mem' env' →
      ∃ fuel2,
        (match findBlock? f'.blocks.toList t' with
         | none => IRProgOutcome.stuck
         | some tb' => if a'.size == tb'.params.size then
                         evalIRProgBlocks P sys f' fuel2 t' (LowerProofs.bindBlockParams tb'.params a' st2) env
                       else .stuck) = .halted rv mem' env' := by
    intro P depth
    induction depth with
    | zero =>
      intro t t' a a' vs st1 st2 env k rv mem' env' hCh hAg hVsLen hVsMap hIH hRun
      unfold checkFwdChain checkCfgTarget at hCh
      split at hCh
      · rename_i hSame
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, List.all_eq_true, Bool.not_eq_true'] at hSame
        rcases hSame with ⟨⟨⟨⟨rfl, rfl⟩, ⟨b1, hf1⟩⟩, ⟨b2, hf2⟩⟩, hANotDead⟩
        rw [hf1] at hRun; dsimp only at hRun
        split at hRun
        · rename_i hAr
          have hParEq : b1.params = b2.params := (hMatchPair t b1 b2 hf1 hf2).1
          have hAr2 : (a.size == b2.params.size) = true := by rw [← hParEq]; exact hAr
          have hVsEq : vs = a.toList.map st2.vregs := hVsMap fun u hu hm => by
            have := List.contains_iff_mem.mpr hm; rw [hANotDead u hu] at this; cases this
          have hBindAg : VRegsAgreeOutside dead
              (bindParallelVals st1 (b1.params.toList.zip vs))
              (LowerProofs.bindBlockParams b2.params a st2) := by
            unfold LowerProofs.bindBlockParams; rw [hVsEq, hParEq]
            exact bindParallelVals_agreeOutside dead b2.params.toList (a.toList.map st2.vregs) st1 st2 hAg
          rcases hIH t b1 b2 _ _ env k (Nat.le_refl k) hf1 hf2 hBindAg hRun with ⟨fuel2, hF2⟩
          refine ⟨fuel2, ?_⟩
          rw [hf2]; dsimp only; simp only [hAr2, ↓reduceIte]; exact hF2
        · cases hRun
      · cases hf1 : findBlock? f.blocks.toList t with
        | none => rw [hf1] at hRun; cases hRun
        | some b1 =>
          rw [hf1] at hCh hRun
          cases hf2 : findBlock? f'.blocks.toList t' with
          | none => rw [hf2] at hCh; cases hCh
          | some b2 =>
            rw [hf2] at hCh; dsimp only at hCh hRun
            split at hCh
            · rename_i hEmpties
              simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hEmpties
              cases hC1 : isConstRetBlock b1 with
              | none => rw [hC1] at hCh; cases hCh
              | some cv1 =>
                rw [hC1] at hCh
                cases hC2 : isConstRetBlock b2 with
                | none => rw [hC2] at hCh; cases hCh
                | some cv2 =>
                  rw [hC2] at hCh
                  have hCvEq : cv1 = cv2 := beq_iff_eq.mp hCh
                  split at hRun
                  · cases k with
                    | zero => unfold evalIRProgBlocks at hRun; cases hRun
                    | succ k' =>
                      rw [eval_constRetBlock P sys f t b1 cv1 _ env hf1 hC1 k'] at hRun
                      cases hRun
                      have hb2Par : b2.params.size = 0 := by
                        unfold isConstRetBlock at hC2; split at hC2
                        · rename_i he; exact Array.isEmpty_iff_size_eq_zero.mp he
                        · cases hC2
                      refine ⟨1, ?_⟩
                      dsimp only
                      simp only [hEmpties.2, hb2Par, beq_self_eq_true, ↓reduceIte]
                      rw [eval_constRetBlock P sys f' t' b2 cv2 _ env hf2 hC2 0]
                      simp [LowerProofs.bindBlockParams, hCvEq, hAg.1]
                  · cases hRun
            · split at hCh
              · rename_i hSh
                simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hSh
                cases hV1 : isVarRetBlock b1 with
                | none => rw [hV1] at hCh; cases hCh
                | some rvar =>
                  rw [hV1] at hCh
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCh
                  rcases hCh with ⟨hRvNotDead, rfl⟩
                  split at hRun
                  · cases k with
                    | zero => unfold evalIRProgBlocks at hRun; cases hRun
                    | succ k' =>
                      rw [eval_varRetBlock P sys f t b1 rvar _ env hf1 hV1 k'] at hRun
                      cases hRun
                      have hb1Par : b1.params.toList = [] := List.eq_nil_of_length_eq_zero (by
                        unfold isVarRetBlock at hV1; split at hV1
                        · rename_i hpe; simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hpe; simpa using hpe.1
                        · cases hV1)
                      have ⟨hb2Sz, hShEval⟩ := eval_sharedRetBlock P sys f' t' b2 rvar st2 env hf2 hSh.2
                      have hRvEq : st1.vregs rvar = st2.vregs rvar :=
                        hAg.2.2.2 rvar (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hRvNotDead] at this; cases this)
                      refine ⟨1, ?_⟩
                      dsimp only
                      rw [hb2Sz]
                      rw [hShEval 0]
                      simp [hb1Par, bindParallelVals, hRvEq, hAg.1]
                  · cases hRun
              · cases hCh
    | succ d ihd =>
      intro t t' a a' vs st1 st2 env k rv mem' env' hCh hAg hVsLen hVsMap hIH hRun
      unfold checkFwdChain at hCh
      split at hCh
      · rename_i hBase
        exact ihd t t' a a' vs st1 st2 env k rv mem' env'
          (by cases d <;> simp [checkFwdChain, hBase]) hAg hVsLen hVsMap hIH hRun
      · cases hf1 : findBlock? f.blocks.toList t with
        | none => rw [hf1] at hCh; cases hCh
        | some bk =>
          rw [hf1] at hCh hRun; dsimp only at hCh hRun
          cases hTm : bk.term with
          | jmp nxt nArgs =>
            rw [hTm] at hCh
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hCh
            rcases hCh with ⟨⟨⟨⟨⟨hStE, hNArgs⟩, hND⟩, hASz⟩, hBkDead⟩, hNext⟩
            simp only [hASz, beq_self_eq_true, ↓reduceIte] at hRun
            cases k with
            | zero => unfold evalIRProgBlocks at hRun; cases hRun
            | succ k' =>
              unfold evalIRProgBlocks at hRun; rw [hf1] at hRun; dsimp only at hRun
              have hStNil : bk.stmts.toList = [] := List.eq_nil_of_length_eq_zero (by
                simpa [Array.isEmpty_iff_size_eq_zero] using hStE)
              rw [hStNil] at hRun
              unfold evalIRProgBlocks.evalIRProgStmts at hRun; dsimp only at hRun
              rw [hTm, hNArgs] at hRun; unfold evalIRTerm at hRun; dsimp only at hRun
              let st1' := bindParallelVals st1 (bk.params.toList.zip vs)
              have hDeadP : ∀ p ∈ bk.params.toList, p ∈ dead := fun p hp => List.contains_iff_mem.mp (hBkDead p hp)
              have hAg' : VRegsAgreeOutside dead st1' st2 :=
                have h1 := bindParallelVals_only_writes_params dead bk.params.toList vs st1 hDeadP
                ⟨h1.1.trans hAg.1, h1.2.1.trans hAg.2.1, h1.2.2.1.trans hAg.2.2.1,
                 fun u hu => (h1.2.2.2 u hu).trans (hAg.2.2.2 u hu)⟩
              have hBkLen : bk.params.toList.length = vs.length := by
                have : bk.params.toList.length = bk.params.size := by simp
                omega
              have hMapBk : bk.params.toList.map st1'.vregs = vs :=
                bindParallelVals_map_self bk.params.toList vs st1 hBkLen hND
              have hBindRewrite : ∀ (ps : Array VReg),
                  LowerProofs.bindBlockParams ps bk.params st1' = bindParallelVals st1' (ps.toList.zip vs) := fun ps => by
                unfold LowerProofs.bindBlockParams; rw [hMapBk]
              have hRun' : (match findBlock? f.blocks.toList nxt with
                  | none => IRProgOutcome.stuck
                  | some tb => if a.size == tb.params.size then
                                 evalIRProgBlocks P sys f k' nxt (bindParallelVals st1' (tb.params.toList.zip vs)) env
                               else .stuck) = .halted rv mem' env' := by
                cases hFn : findBlock? f.blocks.toList nxt with
                | none => rw [hFn] at hRun; cases hRun
                | some tb =>
                  rw [hFn] at hRun; dsimp only at hRun ⊢
                  rw [hASz]; rw [hBindRewrite tb.params] at hRun; exact hRun
              exact ihd nxt t' a a' vs st1' st2 env k' rv mem' env' hNext hAg' hVsLen hVsMap
                (fun bid b1 b2 s1 s2 e m hm => hIH bid b1 b2 s1 s2 e m (Nat.le_trans hm (Nat.le_succ k'))) hRun'
          | ret _ | unreach | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
            rw [hTm] at hCh; cases hCh
  -- Helper: stepping across `checkFwdChain` in the backward (`f' → f`) direction
  have hFwdBackward : ∀ (P : Program) (depth : Nat) (t t' : BlockId) (a a' : Array VReg)
      (vs : List UInt64) (st1 st2 : IRState) (env : σ) (k : Nat) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      checkFwdChain f.blocks.toList f'.blocks.toList dead depth t a t' a' = true →
      VRegsAgreeOutside dead st1 st2 →
      vs.length = a.size →
      ((∀ u ∈ a.toList, u ∉ dead) → vs = a.toList.map st2.vregs) →
      (∀ (bid : BlockId) (b1 b2 : Block) (s1 s2 : IRState) (e : σ) (k' : Nat),
        k' ≤ k → findBlock? f.blocks.toList bid = some b1 → findBlock? f'.blocks.toList bid = some b2 →
        VRegsAgreeOutside dead s1 s2 →
        evalIRProgBlocks P sys f' k' bid s2 e = .halted rv mem' env' →
        ∃ fuel1, evalIRProgBlocks P sys f fuel1 bid s1 e = .halted rv mem' env') →
      (match findBlock? f'.blocks.toList t' with
       | none => IRProgOutcome.stuck
       | some tb' => if a'.size == tb'.params.size then
                       evalIRProgBlocks P sys f' k t' (LowerProofs.bindBlockParams tb'.params a' st2) env
                     else .stuck) = .halted rv mem' env' →
      ∃ fuel1,
        (match findBlock? f.blocks.toList t with
         | none => IRProgOutcome.stuck
         | some tb => if a.size == tb.params.size then
                        evalIRProgBlocks P sys f fuel1 t (bindParallelVals st1 (tb.params.toList.zip vs)) env
                      else .stuck) = .halted rv mem' env' := by
    intro P depth
    induction depth with
    | zero =>
      intro t t' a a' vs st1 st2 env k rv mem' env' hCh hAg hVsLen hVsMap hIH hRun
      unfold checkFwdChain checkCfgTarget at hCh
      split at hCh
      · rename_i hSame
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, List.all_eq_true, Bool.not_eq_true'] at hSame
        rcases hSame with ⟨⟨⟨⟨rfl, rfl⟩, ⟨b1, hf1⟩⟩, ⟨b2, hf2⟩⟩, hANotDead⟩
        rw [hf2] at hRun; dsimp only at hRun
        split at hRun
        · rename_i hAr
          have hParEq : b1.params = b2.params := (hMatchPair t b1 b2 hf1 hf2).1
          have hAr1 : (a.size == b1.params.size) = true := by rw [hParEq]; exact hAr
          have hVsEq : vs = a.toList.map st2.vregs := hVsMap fun u hu hm => by
            have := List.contains_iff_mem.mpr hm; rw [hANotDead u hu] at this; cases this
          have hBindAg : VRegsAgreeOutside dead
              (bindParallelVals st1 (b1.params.toList.zip vs))
              (LowerProofs.bindBlockParams b2.params a st2) := by
            unfold LowerProofs.bindBlockParams; rw [hVsEq, hParEq]
            exact bindParallelVals_agreeOutside dead b2.params.toList (a.toList.map st2.vregs) st1 st2 hAg
          rcases hIH t b1 b2 _ _ env k (Nat.le_refl k) hf1 hf2 hBindAg hRun with ⟨fuel1, hF1⟩
          refine ⟨fuel1, ?_⟩
          rw [hf1]; dsimp only; simp only [hAr1, ↓reduceIte]; exact hF1
        · cases hRun
      · cases hf1 : findBlock? f.blocks.toList t with
        | none => rw [hf1] at hCh; cases hCh
        | some b1 =>
          rw [hf1] at hCh
          cases hf2 : findBlock? f'.blocks.toList t' with
          | none => rw [hf2] at hCh; cases hCh
          | some b2 =>
            rw [hf2] at hCh hRun; dsimp only at hCh hRun
            split at hCh
            · rename_i hEmpties
              simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hEmpties
              cases hC1 : isConstRetBlock b1 with
              | none => rw [hC1] at hCh; cases hCh
              | some cv1 =>
                rw [hC1] at hCh
                cases hC2 : isConstRetBlock b2 with
                | none => rw [hC2] at hCh; cases hCh
                | some cv2 =>
                  rw [hC2] at hCh
                  have hCvEq : cv1 = cv2 := beq_iff_eq.mp hCh
                  split at hRun
                  · cases k with
                    | zero => unfold evalIRProgBlocks at hRun; cases hRun
                    | succ k' =>
                      rw [eval_constRetBlock P sys f' t' b2 cv2 _ env hf2 hC2 k'] at hRun
                      cases hRun
                      have hb1Par : b1.params.size = 0 := by
                        unfold isConstRetBlock at hC1; split at hC1
                        · rename_i he; exact Array.isEmpty_iff_size_eq_zero.mp he
                        · cases hC1
                      refine ⟨1, ?_⟩
                      dsimp only
                      simp only [hEmpties.1, hb1Par, beq_self_eq_true, ↓reduceIte]
                      rw [eval_constRetBlock P sys f t b1 cv1 _ env hf1 hC1 0]
                      simp [LowerProofs.bindBlockParams, hCvEq, hAg.1]
                  · cases hRun
            · split at hCh
              · rename_i hSh
                simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hSh
                cases hV1 : isVarRetBlock b1 with
                | none => rw [hV1] at hCh; cases hCh
                | some rvar =>
                  rw [hV1] at hCh
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCh
                  rcases hCh with ⟨hRvNotDead, rfl⟩
                  split at hRun
                  · cases k with
                    | zero => unfold evalIRProgBlocks at hRun; cases hRun
                    | succ k' =>
                      have ⟨_, hShEval⟩ := eval_sharedRetBlock P sys f' t' b2 rvar st2 env hf2 hSh.2
                      rw [hShEval k'] at hRun
                      cases hRun
                      have hb1ParSz : b1.params.size = 0 := by
                        unfold isVarRetBlock at hV1; split at hV1
                        · rename_i hpe; simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hpe; exact hpe.1
                        · cases hV1
                      have hb1ParNil : b1.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hb1ParSz)
                      have hRvEq : st1.vregs rvar = st2.vregs rvar :=
                        hAg.2.2.2 rvar (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hRvNotDead] at this; cases this)
                      refine ⟨1, ?_⟩
                      dsimp only
                      simp only [hSh.1, hb1ParSz, beq_self_eq_true, ↓reduceIte]
                      rw [eval_varRetBlock P sys f t b1 rvar _ env hf1 hV1 0]
                      simp [hb1ParNil, bindParallelVals, hRvEq, hAg.1]
                  · cases hRun
              · cases hCh
    | succ d ihd =>
      intro t t' a a' vs st1 st2 env k rv mem' env' hCh hAg hVsLen hVsMap hIH hRun
      unfold checkFwdChain at hCh
      split at hCh
      · rename_i hBase
        exact ihd t t' a a' vs st1 st2 env k rv mem' env'
          (by cases d <;> simp [checkFwdChain, hBase]) hAg hVsLen hVsMap hIH hRun
      · cases hf1 : findBlock? f.blocks.toList t with
        | none => rw [hf1] at hCh; cases hCh
        | some bk =>
          rw [hf1] at hCh; dsimp only at hCh
          cases hTm : bk.term with
          | jmp nxt nArgs =>
            rw [hTm] at hCh
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hCh
            rcases hCh with ⟨⟨⟨⟨⟨hStE, hNArgs⟩, hND⟩, hASz⟩, hBkDead⟩, hNext⟩
            let st1' := bindParallelVals st1 (bk.params.toList.zip vs)
            have hDeadP : ∀ p ∈ bk.params.toList, p ∈ dead := fun p hp => List.contains_iff_mem.mp (hBkDead p hp)
            have hAg' : VRegsAgreeOutside dead st1' st2 :=
              have h1 := bindParallelVals_only_writes_params dead bk.params.toList vs st1 hDeadP
              ⟨h1.1.trans hAg.1, h1.2.1.trans hAg.2.1, h1.2.2.1.trans hAg.2.2.1,
               fun u hu => (h1.2.2.2 u hu).trans (hAg.2.2.2 u hu)⟩
            rcases ihd nxt t' a a' vs st1' st2 env k rv mem' env' hNext hAg' hVsLen hVsMap hIH hRun with ⟨fuel1, hF1⟩
            refine ⟨fuel1 + 1, ?_⟩
            dsimp only; simp only [hASz, beq_self_eq_true, ↓reduceIte]
            unfold evalIRProgBlocks; rw [hf1]; dsimp only
            have hStNil : bk.stmts.toList = [] := List.eq_nil_of_length_eq_zero (by
              simpa [Array.isEmpty_iff_size_eq_zero] using hStE)
            rw [hStNil]; unfold evalIRProgBlocks.evalIRProgStmts; dsimp only
            rw [hTm, hNArgs]; unfold evalIRTerm; dsimp only
            have hBkLen : bk.params.toList.length = vs.length := by
              rw [hVsLen, hASz]; simp
            have hMapBk : bk.params.toList.map st1'.vregs = vs :=
              bindParallelVals_map_self bk.params.toList vs st1 hBkLen hND
            cases hFn : findBlock? f.blocks.toList nxt with
            | none => rw [hFn] at hF1; cases hF1
            | some tb =>
              rw [hFn] at hF1; dsimp only at hF1 ⊢
              rw [← hASz]
              have hBindEq : LowerProofs.bindBlockParams tb.params bk.params st1' =
                  bindParallelVals st1' (tb.params.toList.zip vs) := by
                unfold LowerProofs.bindBlockParams; rw [hMapBk]
              rw [hBindEq]; exact hF1
          | ret _ | unreach | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
            rw [hTm] at hCh; cases hCh
  -- Helper: terminator evaluation correspondence for `checkCfgTerm`
  have hTermSim : ∀ (t1 t2 : Term) (st1 st2 : IRState),
      checkCfgTerm f.blocks.toList f'.blocks.toList dead t1 t2 = true →
      VRegsAgreeOutside dead st1 st2 →
      match evalIRTerm t1 st1, evalIRTerm t2 st2 with
      | .ret v1, .ret v2 => v1 = v2
      | .trap, .trap => True
      | .jump tgt1 a1, .jump tgt2 a2 =>
          checkFwdChain f.blocks.toList f'.blocks.toList dead 16 tgt1 a1 tgt2 a2 = true
      | _, _ => False := by
    intro t1 t2 st1 st2 hT hAg
    cases t1 with
    | jmp tgt1 a1 =>
      cases t2 with
      | jmp tgt2 a2 => exact hT
      | _ => cases hT
    | br c1 t1 ta1 e1 ea1 =>
      cases t2 with
      | br c2 t2 ta2 e2 ea2 =>
        unfold checkCfgTerm at hT
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT
        rcases hT with ⟨⟨⟨rfl, hnd⟩, hT1⟩, hT2⟩
        have hc : st1.vregs c1 = st2.vregs c1 :=
          hAg.2.2.2 c1 (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hnd] at this; cases this)
        unfold evalIRTerm; dsimp only; rw [hc]
        cases (st2.vregs c1 != 0) <;> simp [hT1, hT2]
      | _ => cases hT
    | brCmp op1 l1 r1 t1 ta1 e1 ea1 =>
      cases t2 with
      | brCmp op2 l2 r2 t2 ta2 e2 ea2 =>
        unfold checkCfgTerm at hT
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hT
        rcases hT with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd1⟩, hnd2⟩, hT1⟩, hT2⟩
        have hl : st1.vregs l1 = st2.vregs l1 :=
          hAg.2.2.2 l1 (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hnd1] at this; cases this)
        have hr : st1.vregs r1 = st2.vregs r1 :=
          hAg.2.2.2 r1 (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hnd2] at this; cases this)
        unfold evalIRTerm; dsimp only; rw [hl, hr]
        cases op1.evalU64 (st2.vregs l1) (st2.vregs r1) <;> simp [hT1, hT2]
      | _ => cases hT
    | brCmpImm op1 l1 i1 t1 ta1 e1 ea1 =>
      cases t2 with
      | brCmpImm op2 l2 i2 t2 ta2 e2 ea2 =>
        unfold checkCfgTerm at hT
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hT
        rcases hT with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd1⟩, hT1⟩, hT2⟩
        have hl : st1.vregs l1 = st2.vregs l1 :=
          hAg.2.2.2 l1 (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hnd1] at this; cases this)
        unfold evalIRTerm; dsimp only; rw [hl]
        cases op1.evalU64 (st2.vregs l1) (signExt32 i1) <;> simp [hT1, hT2]
      | _ => cases hT
    | ret v1 =>
      cases t2 with
      | ret v2 =>
        unfold checkCfgTerm at hT
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT
        rcases hT with ⟨rfl, hnd⟩
        exact hAg.2.2.2 v1 (fun hm => by have := List.contains_iff_mem.mpr hm; rw [hnd] at this; cases this)
      | _ => cases hT
    | unreach =>
      cases t2 with
      | unreach => trivial
      | _ => cases hT
  -- Forward block simulation (`f → f'`)
  have hSimFwd : ∀ (P : Program) (fuel : Nat) (bid : BlockId) (b1 b2 : Block) (st1 st2 : IRState) (env : σ)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      findBlock? f.blocks.toList bid = some b1 →
      findBlock? f'.blocks.toList bid = some b2 →
      VRegsAgreeOutside dead st1 st2 →
      evalIRProgBlocks P sys f fuel bid st1 env = .halted rv mem' env' →
      ∃ fuel2, evalIRProgBlocks P sys f' fuel2 bid st2 env = .halted rv mem' env' := by
    intro P fuel
    induction fuel using Nat.strongRecOn with
    | ind n ih =>
      intro bid b1 b2 st1 st2 env rv mem' env' hf1 hf2 hAg hRun
      cases n with
      | zero => unfold evalIRProgBlocks at hRun; cases hRun
      | succ k =>
        have ⟨_, hStmtsEq, hUses, hTmCheck⟩ := hMatchPair bid b1 b2 hf1 hf2
        unfold evalIRProgBlocks at hRun; rw [hf1] at hRun; dsimp only at hRun
        cases hS1 : evalIRProgBlocks.evalIRProgStmts P sys k b1.stmts.toList st1 env with
        | none => rw [hS1] at hRun; cases hRun
        | some res1 =>
          rcases res1 with ⟨st1a, env1⟩
          rw [hS1] at hRun; dsimp only at hRun
          rw [hStmtsEq] at hS1
          rcases (evalIRProgStmts_agreeOutside P sys dead k b2.stmts.toList st1 st2 env hAg hUses).1 st1a env1 hS1 with
            ⟨st2a, hS2, hAgA⟩
          have hTS := hTermSim b1.term b2.term st1a st2a hTmCheck hAgA
          cases hT1 : evalIRTerm b1.term st1a with
          | ret v1 =>
            rw [hT1] at hRun hTS; cases hRun
            cases hT2 : evalIRTerm b2.term st2a with
            | ret v2 =>
              rw [hT2] at hTS
              refine ⟨k + 1, ?_⟩
              unfold evalIRProgBlocks; rw [hf2]; dsimp only; rw [hS2]; dsimp only; rw [hT2, hTS, hAgA.1]
            | trap | jump _ _ => rw [hT2] at hTS; cases hTS
          | trap => rw [hT1] at hRun; cases hRun
          | jump tgt1 a1 =>
            rw [hT1] at hRun hTS; dsimp only at hRun
            cases hT2 : evalIRTerm b2.term st2a with
            | ret _ | trap => rw [hT2] at hTS; cases hTS
            | jump tgt2 a2 =>
              rw [hT2] at hTS
              have hVsMap : (∀ u ∈ a1.toList, u ∉ dead) → a1.toList.map st1a.vregs = a1.toList.map st2a.vregs := by
                intro hall; apply List.map_congr_left; intro u hu; exact hAgA.2.2.2 u (hall u hu)
              have hRun' : (match findBlock? f.blocks.toList tgt1 with
                  | none => IRProgOutcome.stuck
                  | some tb => if a1.size == tb.params.size then
                                 evalIRProgBlocks P sys f k tgt1 (bindParallelVals st1a (tb.params.toList.zip (a1.toList.map st1a.vregs))) env1
                               else .stuck) = .halted rv mem' env' := hRun
              rcases hFwdForward P 16 tgt1 tgt2 a1 a2 (a1.toList.map st1a.vregs) st1a st2a env1 k rv mem' env'
                hTS hAgA (by simp) hVsMap
                (fun b' b1' b2' s1' s2' e' m' hm' => ih m' (Nat.lt_succ_of_le hm') b' b1' b2' s1' s2' e' rv mem' env')
                hRun' with ⟨fuel2, hF2⟩
              let fMax := max k fuel2
              refine ⟨fMax + 1, ?_⟩
              unfold evalIRProgBlocks; rw [hf2]; dsimp only
              rw [evalIRProgStmts_fuel_mono P sys b2.stmts.toList k fMax (Nat.le_max_left ..) st2 st2a env env1 hS2]
              dsimp only; rw [hT2]; dsimp only
              cases hFt2 : findBlock? f'.blocks.toList tgt2 with
              | none => rw [hFt2] at hF2; cases hF2
              | some tb2 =>
                rw [hFt2] at hF2; dsimp only at hF2 ⊢
                split at hF2
                · rename_i hAr2; simp only [hAr2, ↓reduceIte]
                  exact (CompileProofs.evalIRProgBlocks_fuel_mono P sys fuel2 fMax (Nat.le_max_right ..)).1 f' tgt2 _ env1 rv mem' env' hF2
                · cases hF2
  -- Backward block simulation (`f' → f`)
  have hSimBwd : ∀ (P : Program) (fuel : Nat) (bid : BlockId) (b1 b2 : Block) (st1 st2 : IRState) (env : σ)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      findBlock? f.blocks.toList bid = some b1 →
      findBlock? f'.blocks.toList bid = some b2 →
      VRegsAgreeOutside dead st1 st2 →
      evalIRProgBlocks P sys f' fuel bid st2 env = .halted rv mem' env' →
      ∃ fuel1, evalIRProgBlocks P sys f fuel1 bid st1 env = .halted rv mem' env' := by
    intro P fuel
    induction fuel using Nat.strongRecOn with
    | ind n ih =>
      intro bid b1 b2 st1 st2 env rv mem' env' hf1 hf2 hAg hRun
      cases n with
      | zero => unfold evalIRProgBlocks at hRun; cases hRun
      | succ k =>
        have ⟨_, hStmtsEq, hUses, hTmCheck⟩ := hMatchPair bid b1 b2 hf1 hf2
        unfold evalIRProgBlocks at hRun; rw [hf2] at hRun; dsimp only at hRun
        cases hS2 : evalIRProgBlocks.evalIRProgStmts P sys k b2.stmts.toList st2 env with
        | none => rw [hS2] at hRun; cases hRun
        | some res2 =>
          rcases res2 with ⟨st2a, env1⟩
          rw [hS2] at hRun; dsimp only at hRun
          rcases (evalIRProgStmts_agreeOutside P sys dead k b2.stmts.toList st1 st2 env hAg hUses).2 st2a env1 hS2 with
            ⟨st1a, hS1, hAgA⟩
          have hTS := hTermSim b1.term b2.term st1a st2a hTmCheck hAgA
          cases hT2 : evalIRTerm b2.term st2a with
          | ret v2 =>
            rw [hT2] at hRun hTS; cases hRun
            cases hT1 : evalIRTerm b1.term st1a with
            | ret v1 =>
              rw [hT1] at hTS
              refine ⟨k + 1, ?_⟩
              unfold evalIRProgBlocks; rw [hf1]; dsimp only; rw [hStmtsEq, hS1]; dsimp only; rw [hT1, hTS, hAgA.1]
            | trap | jump _ _ => rw [hT1] at hTS; cases hTS
          | trap => rw [hT2] at hRun; cases hRun
          | jump tgt2 a2 =>
            rw [hT2] at hRun hTS; dsimp only at hRun
            cases hT1 : evalIRTerm b1.term st1a with
            | ret _ | trap => rw [hT1] at hTS; cases hTS
            | jump tgt1 a1 =>
              rw [hT1] at hTS
              have hVsMap : (∀ u ∈ a1.toList, u ∉ dead) → a1.toList.map st1a.vregs = a1.toList.map st2a.vregs := by
                intro hall; apply List.map_congr_left; intro u hu; exact hAgA.2.2.2 u (hall u hu)
              rcases hFwdBackward P 16 tgt1 tgt2 a1 a2 (a1.toList.map st1a.vregs) st1a st2a env1 k rv mem' env'
                hTS hAgA (by simp) hVsMap
                (fun b' b1' b2' s1' s2' e' m' hm' => ih m' (Nat.lt_succ_of_le hm') b' b1' b2' s1' s2' e' rv mem' env')
                hRun with ⟨fuel1, hF1⟩
              let fMax := max k fuel1
              refine ⟨fMax + 1, ?_⟩
              unfold evalIRProgBlocks; rw [hf1]; dsimp only; rw [hStmtsEq]
              rw [evalIRProgStmts_fuel_mono P sys b2.stmts.toList k fMax (Nat.le_max_left ..) st1 st1a env env1 hS1]
              dsimp only; rw [hT1]; dsimp only
              cases hFt1 : findBlock? f.blocks.toList tgt1 with
              | none => rw [hFt1] at hF1; cases hF1
              | some tb1 =>
                rw [hFt1] at hF1; dsimp only at hF1 ⊢
                split at hF1
                · rename_i hAr1; simp only [hAr1, ↓reduceIte]
                  have hB1 : LowerProofs.bindBlockParams tb1.params a1 st1a =
                      bindParallelVals st1a (tb1.params.toList.zip (a1.toList.map st1a.vregs)) := rfl
                  rw [hB1]
                  exact (CompileProofs.evalIRProgBlocks_fuel_mono P sys fuel1 fMax (Nat.le_max_right ..)).1 f tgt1 _ env1 rv mem' env' hF1
                · cases hF1
  rcases Option.isSome_iff_exists.mp h01 with ⟨b01, hf01⟩
  rcases Option.isSome_iff_exists.mp h02 with ⟨b02, hf02⟩
  intro P
  have hInitEq : ∀ args mem sp ro, initFuncIRState f args mem sp ro = initFuncIRState f' args mem sp ro := by
    intro args mem sp ro; unfold initFuncIRState; rw [hPar]
  constructor
  · intro fuel args mem sp ro env rv mem' env' h
    rw [← hInitEq]
    exact hSimFwd P fuel 0 b01 b02 _ _ env rv mem' env' hf01 hf02 ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ h
  · intro fuel args mem sp ro env rv mem' env' h
    rw [hInitEq]
    exact hSimBwd P fuel 0 b01 b02 _ _ env rv mem' env' hf01 hf02 ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ h

/-- Untrusted certificate producer for `checkCfgCleanupStep`: collects block parameters of `f`
    that are never used in `f'` (and not function parameters). -/
def computeCfgDead (f f' : Func) : List VReg := Id.run do
  let mut used' : Std.HashSet VReg := {}
  for p in f.params do used' := used'.insert p
  for b in f'.blocks do
    for s in b.stmts do
      for u in s.usedRegs do used' := used'.insert u
    for u in b.term.usedRegs do used' := used'.insert u
  let mut dead : Array VReg := #[]
  let mut seen : Std.HashSet VReg := {}
  for b in f.blocks do
    for p in b.params do
      if !used'.contains p && !seen.contains p then
        seen := seen.insert p
        dead := dead.push p
  return dead.toList

/-! ## 7. Jump-Threading Pass Translation Validator (`checkJumpThreadStep`, `checkJumpThreadStep_sound`) -/

/-- State satisfies a list of constant-value facts `(r, v)`. -/
def StSatisfiesConsts (cs : List (VReg × UInt64)) (st : IRState) : Prop :=
  ∀ p ∈ cs, st.vregs p.1 = p.2

/-- Lookup per-block constant facts (empty if absent). -/
def lookupConsts (m : List (BlockId × List (VReg × UInt64))) (bid : BlockId) : List (VReg × UInt64) :=
  match m.find? (fun p => p.1 == bid) with
  | some (_, cs) => cs
  | none => []

/-- Abstract transfer of constant facts through a single `Stmt`. -/
def stepConstsStmt (cs : List (VReg × UInt64)) (s : Stmt) : List (VReg × UInt64) :=
  match s with
  | .constImm d v => (d, v) :: cs.filter (fun p => p.1 != d)
  | _ =>
    match s.defReg? with
    | some d => cs.filter (fun p => p.1 != d)
    | none => cs

/-- Abstract transfer of constant facts through a statement list. -/
def stepConstsStmts (cs : List (VReg × UInt64)) (ss : List Stmt) : List (VReg × UInt64) :=
  ss.foldl stepConstsStmt cs

/-- Check whether `cs` entails `(r, v)`. -/
def constsHas (cs : List (VReg × UInt64)) (r : VReg) (v : UInt64) : Bool :=
  cs.any (fun p => p.1 == r && p.2 == v)

/-- Check that an edge `(tgt, args)` preserves `tgtCs` under `bindBlockParams tb.params args`. -/
def checkConstEdge (cs : List (VReg × UInt64)) (tbParams args : List VReg)
    (tgtCs : List (VReg × UInt64)) : Bool :=
  listNoDup tbParams &&
  (tbParams.length == args.length) &&
  tgtCs.all fun (r, v) =>
    if tbParams.contains r then
      match (tbParams.zip args).find? (fun pa => pa.1 == r) with
      | some (_, a) => constsHas cs a v
      | none => false
    else
      constsHas cs r v

/-- Check that `b` is a 1-param empty dispatch block `b(p): brCmpImm op p imm tBlk #[] eBlk #[]`. -/
def isDispatchBlock (b : Block) : Option (VReg × CmpOp × Int32 × BlockId × BlockId) :=
  if b.id != 0 && b.stmts.isEmpty then
    match b.params.toList, b.term with
    | [p], .brCmpImm op l imm tBlk ta eBlk ea =>
      if l == p && ta.isEmpty && ea.isEmpty && tBlk != b.id && eBlk != b.id then
        some (p, op, imm, tBlk, eBlk)
      else none
    | _, _ => none
  else none

/-- Check that a single outgoing edge `(t1, a1) ↦ (t2, a2)` is either unchanged or Rule-1
    constant-threaded through a verified dispatch block. -/
def checkJtEdge (blocks : List Block) (endCs : List (VReg × UInt64)) (dParams : List VReg)
    (t1 : BlockId) (a1 : Array VReg) (t2 : BlockId) (a2 : Array VReg) : Bool :=
  if t1 == t2 && a1 == a2 then true
  else
    match a1.toList, a2.toList, findBlock? blocks t1 with
    | [arg], [], some tb =>
      match isDispatchBlock tb with
      | some (p, op, imm, tBlk, eBlk) =>
        dParams.contains p &&
        (endCs.any fun (r, cv) =>
          r == arg && t2 == (if op.evalU64 cv (signExt32 imm) then tBlk else eBlk))
      | none => false
    | _, _, _ => false

/-- Check terminator rewrite for `jumpThreadPass` (unchanged, Rule 1 const edge, or Rule 2 jmp-to-dispatch). -/
def checkJtTerm (blocks : List Block) (endCs : List (VReg × UInt64)) (dParams : List VReg)
    (blkId : BlockId) (t1 t2 : Term) : Bool :=
  match t1, t2 with
  | .ret v1, .ret v2 => v1 == v2
  | .unreach, .unreach => true
  | .jmp tgt1 a1, .jmp tgt2 a2 =>
    checkJtEdge blocks endCs dParams tgt1 a1 tgt2 a2
  | .jmp tgt1 a1, .brCmpImm op2 l2 imm2 tBlk2 ta2 eBlk2 ea2 =>
    match a1.toList, findBlock? blocks tgt1 with
    | [arg], some tb =>
      tgt1 != blkId &&
      match isDispatchBlock tb with
      | some (p, op, imm, tBlk, eBlk) =>
        dParams.contains p &&
        l2 == arg && decide (op2 = op) && imm2 == imm &&
        tBlk2 == tBlk && ta2.isEmpty && eBlk2 == eBlk && ea2.isEmpty
      | none => false
    | _, _ => false
  | .br c1 t1 ta1 e1 ea1, .br c2 t2 ta2 e2 ea2 =>
    c1 == c2 &&
    checkJtEdge blocks endCs dParams t1 ta1 t2 ta2 &&
    checkJtEdge blocks endCs dParams e1 ea1 e2 ea2
  | .brCmp op1 l1 r1 t1 ta1 e1 ea1, .brCmp op2 l2 r2 t2 ta2 e2 ea2 =>
    decide (op1 = op2) && l1 == l2 && r1 == r2 &&
    checkJtEdge blocks endCs dParams t1 ta1 t2 ta2 &&
    checkJtEdge blocks endCs dParams e1 ea1 e2 ea2
  | .brCmpImm op1 l1 i1 t1 ta1 e1 ea1, .brCmpImm op2 l2 i2 t2 ta2 e2 ea2 =>
    decide (op1 = op2) && l1 == l2 && i1 == i2 &&
    checkJtEdge blocks endCs dParams t1 ta1 t2 ta2 &&
    checkJtEdge blocks endCs dParams e1 ea1 e2 ea2
  | _, _ => false

/-- Pure, total translation validator for `Optimize.jumpThreadPass` given candidate per-block
    constant invariant `constMap` and dispatch-parameter list `dParams`. -/
def checkJumpThreadStep (f f' : Func)
    (constMap : List (BlockId × List (VReg × UInt64))) (dParams : List VReg) : Bool :=
  (f.params == f'.params) &&
  checkBlocksCFG f.params f.blocks.toList &&
  checkBlocksCFG f'.params f'.blocks.toList &&
  (f.blocks.size == f'.blocks.size) &&
  (lookupConsts constMap 0).isEmpty &&
  (List.zip f.blocks.toList f'.blocks.toList).all fun (b, b') =>
    let endCs := stepConstsStmts (lookupConsts constMap b.id) b.stmts.toList
    (b.id == b'.id) &&
    (b.params == b'.params) &&
    decide (b.stmts = b'.stmts) &&
    -- Every used reg in `b.stmts` and `b.term` is outside `dParams` unless it is in `b.params`
    b.stmts.toList.all (fun s => s.usedRegs.toList.all fun u => !dParams.contains u || b.params.contains u) &&
    b.term.usedRegs.toList.all (fun u => !dParams.contains u || b.params.contains u) &&
    -- Constant invariant is inductive on all edges of `b.term`
    b.term.edges.all (fun (tgt, args) =>
      match findBlock? f.blocks.toList tgt with
      | some tb => checkConstEdge endCs tb.params.toList args.toList (lookupConsts constMap tgt)
      | none => false) &&
    checkJtTerm f.blocks.toList endCs dParams b.id b.term b'.term

private theorem constsHas_sound (cs : List (VReg × UInt64)) (st : IRState) (r : VReg) (v : UInt64)
    (hSat : StSatisfiesConsts cs st) (hHas : constsHas cs r v = true) :
    st.vregs r = v := by
  unfold constsHas at hHas
  rcases List.any_eq_true.mp hHas with ⟨p, hpMem, hpEq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hpEq
  have := hSat p hpMem
  rw [hpEq.1, hpEq.2] at this
  exact this

private theorem stepConstsStmt_sound (s : Stmt) (cs : List (VReg × UInt64)) (st st' : IRState)
    (hSat : StSatisfiesConsts cs st) (hStep : evalIRStmt s st = some st') :
    StSatisfiesConsts (stepConstsStmt cs s) st' := by
  have hFilter : ∀ (d : VReg) (val : UInt64),
      StSatisfiesConsts (cs.filter (fun p => p.1 != d)) (st.setVReg d val) := by
    intro d val p hp
    have ⟨hpMem, hpNe⟩ := List.mem_filter.mp hp
    have hne : p.1 ≠ d := bne_iff_ne.mp hpNe
    rw [IRState.setVReg_ne _ _ _ _ hne]
    exact hSat p hpMem
  cases s with
  | constImm d val =>
    unfold evalIRStmt at hStep; cases hStep
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpRest
    · simp
    · exact hFilter d val p hpRest
  | constRodata d off =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | mov d src =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | binOp op d l r =>
    unfold evalIRStmt at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hStep; exact hFilter d _
  | binImm op d l imm =>
    unfold evalIRStmt at hStep; dsimp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hStep; exact hFilter d _
  | neg64 d src =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | cmp op d l r =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | load sz d base off =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | loadStack sz d off =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | stackAddr d off =>
    unfold evalIRStmt at hStep; cases hStep; exact hFilter d _
  | store sz base off val =>
    unfold evalIRStmt at hStep; cases hStep; exact hSat
  | storeImm sz base off imm =>
    unfold evalIRStmt at hStep; cases hStep; exact hSat
  | storeStack sz off val =>
    unfold evalIRStmt at hStep; cases hStep; exact hSat
  | storeStackImm sz off imm =>
    unfold evalIRStmt at hStep; cases hStep; exact hSat
  | syscall _ _ _ | call _ _ _ =>
    unfold evalIRStmt at hStep; cases hStep

private theorem stepConstsStmts_evalIRProgStmts {σ : Type} (P : Program) (sys : IRSyscallSem σ)
    (k : Nat) (ss : List Stmt) (cs : List (VReg × UInt64)) (st st' : IRState) (env env' : σ)
    (hSat : StSatisfiesConsts cs st)
    (hRun : evalIRProgBlocks.evalIRProgStmts P sys k ss st env = some (st', env')) :
    StSatisfiesConsts (stepConstsStmts cs ss) st' := by
  induction ss generalizing cs st env with
  | nil =>
    unfold evalIRProgBlocks.evalIRProgStmts at hRun; cases hRun; exact hSat
  | cons s rest ih =>
    unfold evalIRProgBlocks.evalIRProgStmts at hRun
    cases s with
    | syscall dst? sym args =>
      dsimp only at hRun
      cases hCall : sys.call sym (evalCallArgs st args) st.mem env with
      | none => rw [hCall] at hRun; cases hRun
      | some res =>
        rcases res with ⟨rv, mem1, env1⟩
        rw [hCall] at hRun; dsimp only at hRun
        cases dst? with
        | none =>
          have hSat1 : StSatisfiesConsts (stepConstsStmt cs (.syscall none sym args)) (st.setMem mem1) := hSat
          exact ih _ _ env1 hSat1 hRun
        | some d =>
          have hSat1 : StSatisfiesConsts (stepConstsStmt cs (.syscall (some d) sym args)) ((st.setMem mem1).setVReg d rv) := by
            intro p hp
            have ⟨hpMem, hpNe⟩ := List.mem_filter.mp hp
            rw [IRState.setVReg_ne _ _ _ _ (bne_iff_ne.mp hpNe)]
            exact hSat p hpMem
          exact ih _ _ env1 hSat1 hRun
    | call dst? lbl args =>
      dsimp only at hRun
      cases hF : findHelper? P.helpers.toList lbl with
      | none => rw [hF] at hRun; cases hRun
      | some hf =>
        rw [hF] at hRun; dsimp only at hRun
        split at hRun
        · cases hR : evalIRProgBlocks P sys hf k 0
              (initFuncIRState hf (args.toList.map st.vregs) st.mem (st.stackPtr + 4096) st.rodataBase) env with
          | stuck => rw [hR] at hRun; cases hRun
          | halted rv mem1 env1 =>
            rw [hR] at hRun; dsimp only at hRun
            cases dst? with
            | none =>
              have hSat1 : StSatisfiesConsts (stepConstsStmt cs (.call none lbl args)) (st.setMem mem1) := hSat
              exact ih _ _ env1 hSat1 hRun
            | some d =>
              have hSat1 : StSatisfiesConsts (stepConstsStmt cs (.call (some d) lbl args)) ((st.setMem mem1).setVReg d rv) := by
                intro p hp
                have ⟨hpMem, hpNe⟩ := List.mem_filter.mp hp
                rw [IRState.setVReg_ne _ _ _ _ (bne_iff_ne.mp hpNe)]
                exact hSat p hpMem
              exact ih _ _ env1 hSat1 hRun
        · cases hRun
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _ | cmp _ _ _ _
    | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _ | loadStack _ _ _ | storeStack _ _ _
    | storeStackImm _ _ _ | stackAddr _ _ =>
      dsimp only at hRun
      cases hS : evalIRStmt _ st with
      | none => rw [hS] at hRun; cases hRun
      | some st1 =>
        rw [hS] at hRun
        exact ih _ st1 env (stepConstsStmt_sound _ cs st st1 hSat hS) hRun

theorem bindParallelVals_find_vreg (qs : List VReg) (vs : List UInt64) (st : IRState)
    (r : VReg) (v : UInt64)
    (hLen : qs.length = vs.length) (hNoDup : listNoDup qs = true)
    (hFind : (qs.zip vs).find? (fun p => p.1 == r) = some (r, v)) :
    (bindParallelVals st (qs.zip vs)).vregs r = v := by
  induction qs generalizing vs st with
  | nil => simp at hFind
  | cons q qs ih =>
    cases vs with
    | nil => simp at hLen
    | cons w vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
      simp only [List.zip_cons_cons, List.find?_cons, bindParallelVals] at hFind ⊢
      cases hqr : (q == r) with
      | true =>
        rw [hqr] at hFind; cases hFind
        have hqNot : r ∉ qs := fun hm => by
          have := List.contains_iff_mem.mpr hm; rw [hNoDup.1] at this; cases this
        rw [bindParallelVals_vregs_not_mem qs vs (st.setVReg r v) r hqNot]
        simp
      | false =>
        rw [hqr] at hFind
        exact ih vs (st.setVReg q w) hLen hNoDup.2 hFind

theorem find_zip_map (qs bs : List VReg) (f : VReg → UInt64) (r a : VReg)
    (hFind : (qs.zip bs).find? (fun p => p.1 == r) = some (r, a)) :
    (qs.zip (bs.map f)).find? (fun p => p.1 == r) = some (r, f a) := by
  induction qs generalizing bs with
  | nil => simp at hFind
  | cons q qs ih =>
    cases bs with
    | nil => simp at hFind
    | cons b bs =>
      simp only [List.zip_cons_cons, List.map_cons, List.find?_cons] at hFind ⊢
      cases hqr : (q == r) with
      | true => rw [hqr] at hFind; cases hFind; rfl
      | false => rw [hqr] at hFind; exact ih bs hFind

private theorem checkConstEdge_sound (cs tgtCs : List (VReg × UInt64))
    (tbParams args : Array VReg) (st : IRState)
    (hSat : StSatisfiesConsts cs st)
    (hEdge : checkConstEdge cs tbParams.toList args.toList tgtCs = true) :
    StSatisfiesConsts tgtCs (LowerProofs.bindBlockParams tbParams args st) := by
  unfold checkConstEdge at hEdge
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hEdge
  rcases hEdge with ⟨⟨hND, hLen⟩, hAll⟩
  intro ⟨r, v⟩ hMem
  have hP := hAll (r, v) hMem
  unfold LowerProofs.bindBlockParams
  cases hIn : tbParams.toList.contains r with
  | false =>
    simp only [hIn, Bool.false_eq_true, ↓reduceIte] at hP
    have hNotIn : r ∉ tbParams.toList := fun hm => by
      have := List.contains_iff_mem.mpr hm; rw [hIn] at this; cases this
    rw [bindParallelVals_vregs_not_mem tbParams.toList (args.toList.map st.vregs) st r hNotIn]
    exact constsHas_sound cs st r v hSat hP
  | true =>
    simp only [hIn, ↓reduceIte] at hP
    cases hF : (tbParams.toList.zip args.toList).find? (fun pa => pa.1 == r) with
    | none => rw [hF] at hP; cases hP
    | some pa =>
      rcases pa with ⟨r', a⟩
      rw [hF] at hP
      have hrEq : r' = r := beq_iff_eq.mp (List.find?_some (p := fun pa : VReg × VReg => pa.1 == r) hF)
      subst hrEq
      have haVal : st.vregs a = v := constsHas_sound cs st a v hSat hP
      have hFMap := find_zip_map tbParams.toList args.toList st.vregs r' a hF
      rw [haVal] at hFMap
      exact bindParallelVals_find_vreg tbParams.toList (args.toList.map st.vregs) st r' v
        (by simp [hLen]) hND hFMap

private theorem eval_dispatchBlock {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func)
    (bid : BlockId) (b : Block) (p : VReg) (op : CmpOp) (imm : Int32) (tBlk eBlk : BlockId)
    (arg : VReg) (st : IRState) (env : σ)
    (hFind : findBlock? f.blocks.toList bid = some b)
    (hDisp : isDispatchBlock b = some (p, op, imm, tBlk, eBlk)) :
    b.params.size = 1 ∧
    ∀ k, evalIRProgBlocks P sys f (k + 1) bid (LowerProofs.bindBlockParams b.params #[arg] st) env =
      let chosen := if op.evalU64 (st.vregs arg) (signExt32 imm) then tBlk else eBlk
      match findBlock? f.blocks.toList chosen with
      | none => .stuck
      | some tb =>
        if (0 == tb.params.size) then
          evalIRProgBlocks P sys f k chosen (st.setVReg p (st.vregs arg)) env
        else .stuck := by
  unfold isDispatchBlock at hDisp
  split at hDisp
  · rename_i hIdSt
    simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hIdSt
    have hStNil : b.stmts.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hIdSt.2)
    cases hPL : b.params.toList with
    | nil => rw [hPL] at hDisp; cases hDisp
    | cons p0 ps =>
      cases ps with
      | cons _ _ => simp [hPL] at hDisp
      | nil =>
        cases hTm : b.term with
        | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
          rw [hPL, hTm] at hDisp; dsimp only at hDisp
          split at hDisp
          · rename_i hCond; cases hDisp
            simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hCond
            rcases hCond with ⟨⟨⟨⟨hLP, hTa⟩, hEa⟩, _⟩, _⟩
            have hSz : b.params.size = 1 := by
              have : b.params.toList.length = 1 := by rw [hPL]; rfl
              simpa using this
            have hTaNil : ta0.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hTa)
            have hEaNil : ea0.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hEa)
            refine ⟨hSz, fun k => ?_⟩
            conv => lhs; unfold evalIRProgBlocks
            rw [hFind]; dsimp only; rw [hStNil]
            unfold evalIRProgBlocks.evalIRProgStmts; dsimp only
            rw [hTm]; unfold evalIRTerm LowerProofs.bindBlockParams; rw [hPL]
            simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
                       bindParallelVals]
            rw [hLP]
            have hSelf : (st.setVReg p (st.vregs arg)).vregs p = st.vregs arg := by simp
            rw [hSelf]
            cases op.evalU64 (st.vregs arg) (signExt32 imm) <;>
              (simp only [↓reduceIte, Bool.false_eq_true, hTa, hEa, hTaNil, hEaNil,
                          List.map_nil, List.zip_nil_right, bindParallelVals]; rfl)
          · cases hDisp
        | jmp _ _ | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | ret _ | unreach =>
          rw [hPL, hTm] at hDisp; cases hDisp
  · cases hDisp

private theorem bindParallelVals_eq_of_mem (qs : List VReg) (vs : List UInt64) (st1 st2 : IRState)
    (hLen : qs.length = vs.length) (u : VReg) (hu : u ∈ qs) :
    (bindParallelVals st1 (qs.zip vs)).vregs u = (bindParallelVals st2 (qs.zip vs)).vregs u := by
  induction qs generalizing vs st1 st2 with
  | nil => cases hu
  | cons q qs ih =>
    cases vs with
    | nil => simp at hLen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [List.zip_cons_cons, bindParallelVals]
      by_cases hIn : u ∈ qs
      · exact ih vs (st1.setVReg q v) (st2.setVReg q v) hLen hIn
      · have huEq : u = q := by
          rcases List.mem_cons.mp hu with rfl | hrest
          · rfl
          · exact absurd hrest hIn
        subst huEq
        rw [bindParallelVals_vregs_not_mem qs vs (st1.setVReg u v) u hIn,
            bindParallelVals_vregs_not_mem qs vs (st2.setVReg u v) u hIn]
        simp

/-- **THEOREM (`checkJumpThreadStep` Soundness)**:
    Whenever `checkJumpThreadStep f f' constMap dParams = true`, `f` and `f'` are
    bidirectionally semantically equivalent (`FuncSameProgEquiv`) across ALL host helper tables
    `P` and ALL syscall models `sys`! -/
theorem checkJumpThreadStep_sound {σ : Type} (sys : IRSyscallSem σ) (f f' : Func)
    (constMap : List (BlockId × List (VReg × UInt64))) (dParams : List VReg)
    (hCheck : checkJumpThreadStep f f' constMap dParams = true) :
    FuncSameProgEquiv sys f f' := by
  unfold checkJumpThreadStep at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hPar, hCfg1⟩, hCfg2⟩, hSz⟩, h0Cs⟩, hBlks⟩
  have hLen : f.blocks.toList.length = f'.blocks.toList.length := by simpa using hSz
  have hIds : ∀ p ∈ f.blocks.toList.zip f'.blocks.toList, p.1.id = p.2.id := fun p hp =>
    (hBlks p hp).1.1.1.1.1.1
  let deadFor (b : Block) : List VReg := dParams.filter (fun u => !b.params.contains u)
  have hNotDeadFor : ∀ (b : Block) (u : VReg), (!dParams.contains u || b.params.contains u) = true → u ∉ deadFor b := by
    intro b u h hm
    have ⟨hInD, hNotP⟩ := List.mem_filter.mp hm
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with hND | hP
    · have := List.contains_iff_mem.mpr hInD; rw [hND] at this; cases this
    · rw [hP] at hNotP; cases hNotP
  have hAgreeBind : ∀ (b tb : Block) (a : Array VReg) (st1 st2 : IRState),
      VRegsAgreeOutside (deadFor b) st1 st2 →
      tb.params.size = a.size →
      (∀ u ∈ a.toList, u ∉ deadFor b) →
      VRegsAgreeOutside (deadFor tb)
        (LowerProofs.bindBlockParams tb.params a st1)
        (LowerProofs.bindBlockParams tb.params a st2) := by
    intro b tb a st1 st2 hAg hAr hA
    have hMap : a.toList.map st1.vregs = a.toList.map st2.vregs := by
      apply List.map_congr_left; intro u hu; exact hAg.2.2.2 u (hA u hu)
    unfold LowerProofs.bindBlockParams; rw [hMap]
    refine ⟨by simp [hAg.1], by simp [hAg.2.1], by simp [hAg.2.2.1], fun u hu => ?_⟩
    by_cases hInTb : u ∈ tb.params.toList
    · exact bindParallelVals_eq_of_mem tb.params.toList (a.toList.map st2.vregs) st1 st2 (by simp [hAr]) u hInTb
    · rw [bindParallelVals_vregs_not_mem tb.params.toList _ st1 u hInTb,
          bindParallelVals_vregs_not_mem tb.params.toList _ st2 u hInTb]
      have huNotD : u ∉ dParams := fun hInD => hu (List.mem_filter.mpr ⟨hInD, by
        cases hc : tb.params.contains u with
        | false => rfl
        | true => exact absurd (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc)) hInTb⟩)
      exact hAg.2.2.2 u (fun hInB => huNotD (List.mem_filter.mp hInB).1)
  have hAgreeSetDParam : ∀ (b tb : Block) (p : VReg) (v : UInt64) (st1 st2 : IRState),
      VRegsAgreeOutside (deadFor b) st1 st2 →
      p ∈ dParams → tb.params.size = 0 →
      VRegsAgreeOutside (deadFor tb) (st1.setVReg p v) st2 := by
    intro b tb p v st1 st2 hAg hpD hTb0
    have hTbNil : tb.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hTb0)
    refine ⟨hAg.1, hAg.2.1, hAg.2.2.1, fun u hu => ?_⟩
    have huNotD : u ∉ dParams := fun hInD => hu (List.mem_filter.mpr ⟨hInD, by
      cases hc : tb.params.contains u with
      | false => rfl
      | true =>
        have : u ∈ tb.params.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc)
        rw [hTbNil] at this; cases this⟩)
    have hne : u ≠ p := fun heq => huNotD (heq ▸ hpD)
    rw [IRState.setVReg_ne _ _ _ _ hne]
    exact hAg.2.2.2 u (fun hInB => huNotD (List.mem_filter.mp hInB).1)
  -- Helper: get block invariants for any `(b1, b2)` from `hBlks`
  have hPairProps : ∀ (bid : BlockId) (b1 b2 : Block),
      (b1, b2) ∈ f.blocks.toList.zip f'.blocks.toList →
      findBlock? f.blocks.toList bid = some b1 →
      let endCs := stepConstsStmts (lookupConsts constMap bid) b1.stmts.toList
      b1.params = b2.params ∧ b1.stmts = b2.stmts ∧
      (∀ s ∈ b1.stmts.toList, ∀ u ∈ s.usedRegs.toList, u ∉ deadFor b1) ∧
      (∀ u ∈ b1.term.usedRegs.toList, u ∉ deadFor b1) ∧
      (∀ tgt args, (tgt, args) ∈ b1.term.edges →
        ∃ tb, findBlock? f.blocks.toList tgt = some tb ∧
              checkConstEdge endCs tb.params.toList args.toList (lookupConsts constMap tgt) = true) ∧
      checkJtTerm f.blocks.toList endCs dParams bid b1.term b2.term = true := by
    intro bid b1 b2 hMem hf1
    have hId1 : b1.id = bid := beq_iff_eq.mp (List.find?_some (p := fun b : Block => b.id == bid) hf1)
    have hP := hBlks (b1, b2) hMem
    dsimp only at hP
    rw [hId1] at hP
    simp only [decide_eq_true_eq] at hP
    rcases hP with ⟨⟨⟨⟨⟨⟨_, hBP⟩, hBS⟩, hSU⟩, hTU⟩, hCE⟩, hJT⟩
    refine ⟨hBP, hBS, fun s hs u hu => hNotDeadFor b1 u (hSU s hs u hu),
            fun u hu => hNotDeadFor b1 u (hTU u hu), fun tgt args hE => ?_, hJT⟩
    have hC := hCE (tgt, args) hE
    cases hFt : findBlock? f.blocks.toList tgt with
    | none => rw [hFt] at hC; cases hC
    | some tb => rw [hFt] at hC; exact ⟨tb, rfl, hC⟩
  -- Helper: edge stepping for `checkJtEdge` in BOTH directions!
  have hEdgeForward : ∀ (P : Program) (b1 : Block) (endCs : List (VReg × UInt64))
      (t1 t2 : BlockId) (a1 a2 : Array VReg) (st1 st2 : IRState) (env : σ) (k : Nat)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      checkJtEdge f.blocks.toList endCs dParams t1 a1 t2 a2 = true →
      VRegsAgreeOutside (deadFor b1) st1 st2 →
      StSatisfiesConsts endCs st1 →
      (∀ u ∈ a1.toList, u ∉ deadFor b1) →
      (∃ tb, findBlock? f.blocks.toList t1 = some tb ∧
             checkConstEdge endCs tb.params.toList a1.toList (lookupConsts constMap t1) = true) →
      (∀ (bid : BlockId) (bb1 bb2 : Block) (s1 s2 : IRState) (e : σ) (k' : Nat),
        k' ≤ k → findBlock? f.blocks.toList bid = some bb1 → findBlock? f'.blocks.toList bid = some bb2 →
        VRegsAgreeOutside (deadFor bb1) s1 s2 → StSatisfiesConsts (lookupConsts constMap bid) s1 →
        evalIRProgBlocks P sys f k' bid s1 e = .halted rv mem' env' →
        ∃ fuel2, evalIRProgBlocks P sys f' fuel2 bid s2 e = .halted rv mem' env') →
      (match findBlock? f.blocks.toList t1 with
       | none => IRProgOutcome.stuck
       | some tb => if a1.size == tb.params.size then
                      evalIRProgBlocks P sys f k t1 (LowerProofs.bindBlockParams tb.params a1 st1) env
                    else .stuck) = .halted rv mem' env' →
      ∃ fuel2,
        (match findBlock? f'.blocks.toList t2 with
         | none => IRProgOutcome.stuck
         | some tb' => if a2.size == tb'.params.size then
                         evalIRProgBlocks P sys f' fuel2 t2 (LowerProofs.bindBlockParams tb'.params a2 st2) env
                       else .stuck) = .halted rv mem' env' := by
    intro P b1 endCs t1 t2 a1 a2 st1 st2 env k rv mem' env' hJE hAg hSat hA1 hCE1 hIH hRun
    unfold checkJtEdge at hJE
    split at hJE
    · rename_i hSame
      simp only [Bool.and_eq_true, beq_iff_eq] at hSame
      rcases hSame with ⟨rfl, rfl⟩
      rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds t1 with
        ⟨hn1, _⟩ | ⟨tb1, tb2, hTMem, htf1, htf2⟩
      · rw [hn1] at hRun; cases hRun
      · rw [htf1] at hRun; dsimp only at hRun
        rcases hCE1 with ⟨tb1', htf1', hCe⟩
        rw [htf1] at htf1'; cases htf1'
        have hParEq : tb1.params = tb2.params := (hPairProps t1 tb1 tb2 hTMem htf1).1
        split at hRun
        · rename_i hAr
          have hArEq : tb1.params.size = a1.size := (beq_iff_eq.mp hAr).symm
          have hAr2 : (a1.size == tb2.params.size) = true := by rw [← hParEq]; exact hAr
          have hAgNext := hAgreeBind b1 tb1 a1 st1 st2 hAg hArEq hA1
          have hSatNext := checkConstEdge_sound endCs (lookupConsts constMap t1) tb1.params a1 st1 hSat hCe
          rcases hIH t1 tb1 tb2 _ _ env k (Nat.le_refl k) htf1 htf2 hAgNext hSatNext hRun with ⟨fuel2, hF2⟩
          refine ⟨fuel2, ?_⟩
          rw [htf2]; dsimp only; simp only [hAr2, ↓reduceIte]; rw [← hParEq]; exact hF2
        · cases hRun
    · cases ha1L : a1.toList with
      | nil => simp [ha1L] at hJE
      | cons arg rest1 =>
        cases rest1 with
        | cons _ _ => simp [ha1L] at hJE
        | nil =>
          cases ha2L : a2.toList with
          | cons _ _ => simp [ha1L, ha2L] at hJE
          | nil =>
            rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds t1 with
              ⟨hn1, _⟩ | ⟨tb1, tb2, hTMem, htf1, _⟩
            · rw [hn1] at hRun; cases hRun
            · rw [ha1L, ha2L, htf1] at hJE; dsimp only at hJE
              cases hDisp : isDispatchBlock tb1 with
              | none => rw [hDisp] at hJE; cases hJE
              | some dinfo =>
                rcases dinfo with ⟨p, op, imm, tBlk, eBlk⟩
                rw [hDisp] at hJE
                simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hJE
                rcases hJE with ⟨hpD, ⟨⟨r, cv⟩, hRCvMem, hREq, hT2Eq⟩⟩
                subst hREq
                have hpInD : p ∈ dParams := List.contains_iff_mem.mp hpD
                have hArgVal : st1.vregs r = cv := hSat (r, cv) hRCvMem
                have ha1Eq : a1 = #[r] := by
                  have := congrArg List.toArray ha1L; simpa using this
                have ha2Eq : a2 = #[] := by
                  have := congrArg List.toArray ha2L; simpa using this
                subst ha1Eq; subst ha2Eq
                have ⟨hTb1Sz, hDispEval⟩ := eval_dispatchBlock P sys f t1 tb1 p op imm tBlk eBlk r st1 env htf1 hDisp
                rw [htf1] at hRun; dsimp only at hRun
                rw [hTb1Sz] at hRun
                have h11 : (#[r].size == 1) = true := rfl
                rw [h11] at hRun; simp only [↓reduceIte] at hRun
                cases k with
                | zero => unfold evalIRProgBlocks at hRun; cases hRun
                | succ k' =>
                  rw [hDispEval k'] at hRun
                  dsimp only at hRun
                  rw [hArgVal] at hRun
                  rw [← hT2Eq] at hRun
                  rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds t2 with
                    ⟨hn2, _⟩ | ⟨cb1, cb2, hCMem, hcf1, hcf2⟩
                  · rw [hn2] at hRun; cases hRun
                  · rw [hcf1] at hRun; dsimp only at hRun
                    split at hRun
                    · rename_i hCbAr
                      have hCb0 : cb1.params.size = 0 := (beq_iff_eq.mp hCbAr).symm
                      have hCbParEq : cb1.params = cb2.params := (hPairProps t2 cb1 cb2 hCMem hcf1).1
                      have hAgNext := hAgreeSetDParam b1 cb1 p (st1.vregs r) st1 st2 hAg hpInD hCb0
                      -- Prove `StSatisfiesConsts (lookupConsts constMap t2) (st1.setVReg p (st1.vregs r))`
                      rcases hCE1 with ⟨tb1', htf1', hCe1⟩
                      rw [htf1] at htf1'; cases htf1'
                      have hSatT1 := checkConstEdge_sound endCs (lookupConsts constMap t1) tb1.params #[r] st1 hSat hCe1
                      have hBindT1 : LowerProofs.bindBlockParams tb1.params #[r] st1 = st1.setVReg p (st1.vregs r) := by
                        unfold isDispatchBlock at hDisp
                        split at hDisp
                        · cases hPL : tb1.params.toList with
                          | nil => rw [hPL] at hDisp; cases hDisp
                          | cons p0 ps =>
                            cases ps with
                            | cons _ _ => simp [hPL] at hDisp
                            | nil =>
                              cases hTm : tb1.term with
                              | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                                rw [hPL, hTm] at hDisp; dsimp only at hDisp
                                split at hDisp
                                · cases hDisp; unfold LowerProofs.bindBlockParams; rw [hPL]; rfl
                                · cases hDisp
                              | _ => rw [hPL, hTm] at hDisp; cases hDisp
                        · cases hDisp
                      rw [hBindT1] at hSatT1
                      have hT1Props := hPairProps t1 tb1 tb2 hTMem htf1
                      have hT1StmtsNil : tb1.stmts.toList = [] := by
                        unfold isDispatchBlock at hDisp; split at hDisp
                        · rename_i hi; simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hi
                          exact List.eq_nil_of_length_eq_zero (by simpa using hi.2)
                        · cases hDisp
                      have hT2Edge : (t2, #[]) ∈ tb1.term.edges := by
                        unfold isDispatchBlock at hDisp; split at hDisp
                        · cases hPL : tb1.params.toList with
                          | nil => rw [hPL] at hDisp; cases hDisp
                          | cons p0 ps =>
                            cases ps with
                            | cons _ _ => simp [hPL] at hDisp
                            | nil =>
                              cases hTm : tb1.term with
                              | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                                rw [hPL, hTm] at hDisp; dsimp only at hDisp
                                split at hDisp
                                · rename_i hc; cases hDisp
                                  simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hc
                                  have hta : ta0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.1.2
                                  have hea : ea0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.2
                                  subst hta; subst hea; rw [hT2Eq]
                                  cases op.evalU64 cv (signExt32 imm) <;> simp [Term.edges]
                                · cases hDisp
                              | _ => rw [hPL, hTm] at hDisp; cases hDisp
                        · cases hDisp
                      rcases hT1Props.2.2.2.2.1 t2 #[] hT2Edge with ⟨cb1', hcf1', hCe2⟩
                      rw [hcf1] at hcf1'; cases hcf1'
                      rw [hT1StmtsNil] at hCe2
                      have hSatT2 := checkConstEdge_sound (lookupConsts constMap t1) (lookupConsts constMap t2)
                        cb1.params #[] (st1.setVReg p (st1.vregs r)) hSatT1 hCe2
                      have hBindCb1 : LowerProofs.bindBlockParams cb1.params #[] (st1.setVReg p (st1.vregs r)) =
                          st1.setVReg p (st1.vregs r) := by
                        unfold LowerProofs.bindBlockParams
                        have hNil : cb1.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb0)
                        rw [hNil]; rfl
                      rw [hBindCb1] at hSatT2
                      rw [← hArgVal] at hRun
                      rcases hIH t2 cb1 cb2 _ st2 env k' (Nat.le_succ k') hcf1 hcf2 hAgNext hSatT2 hRun with ⟨fuel2, hF2⟩
                      refine ⟨fuel2, ?_⟩
                      rw [hcf2]; dsimp only
                      have hCb20 : cb2.params.size = 0 := by rw [← hCbParEq]; exact hCb0
                      have hBindCb2 : LowerProofs.bindBlockParams cb2.params #[] st2 = st2 := by
                        unfold LowerProofs.bindBlockParams
                        have hNil : cb2.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb20)
                        rw [hNil]; rfl
                      rw [hCb20, hBindCb2]; exact hF2
                    · cases hRun
  -- Helper: edge stepping for `checkJtEdge` in the backward (`f' → f`) direction!
  have hEdgeBackward : ∀ (P : Program) (b1 : Block) (endCs : List (VReg × UInt64))
      (t1 t2 : BlockId) (a1 a2 : Array VReg) (st1 st2 : IRState) (env : σ) (k : Nat)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      checkJtEdge f.blocks.toList endCs dParams t1 a1 t2 a2 = true →
      VRegsAgreeOutside (deadFor b1) st1 st2 →
      StSatisfiesConsts endCs st1 →
      (∀ u ∈ a1.toList, u ∉ deadFor b1) →
      (∃ tb, findBlock? f.blocks.toList t1 = some tb ∧
             checkConstEdge endCs tb.params.toList a1.toList (lookupConsts constMap t1) = true) →
      (∀ (bid : BlockId) (bb1 bb2 : Block) (s1 s2 : IRState) (e : σ) (k' : Nat),
        k' ≤ k → findBlock? f.blocks.toList bid = some bb1 → findBlock? f'.blocks.toList bid = some bb2 →
        VRegsAgreeOutside (deadFor bb1) s1 s2 → StSatisfiesConsts (lookupConsts constMap bid) s1 →
        evalIRProgBlocks P sys f' k' bid s2 e = .halted rv mem' env' →
        ∃ fuel1, evalIRProgBlocks P sys f fuel1 bid s1 e = .halted rv mem' env') →
      (match findBlock? f'.blocks.toList t2 with
       | none => IRProgOutcome.stuck
       | some tb' => if a2.size == tb'.params.size then
                       evalIRProgBlocks P sys f' k t2 (LowerProofs.bindBlockParams tb'.params a2 st2) env
                     else .stuck) = .halted rv mem' env' →
      ∃ fuel1,
        (match findBlock? f.blocks.toList t1 with
         | none => IRProgOutcome.stuck
         | some tb => if a1.size == tb.params.size then
                        evalIRProgBlocks P sys f fuel1 t1 (LowerProofs.bindBlockParams tb.params a1 st1) env
                      else .stuck) = .halted rv mem' env' := by
    intro P b1 endCs t1 t2 a1 a2 st1 st2 env k rv mem' env' hJE hAg hSat hA1 hCE1 hIH hRun
    unfold checkJtEdge at hJE
    split at hJE
    · rename_i hSame
      simp only [Bool.and_eq_true, beq_iff_eq] at hSame
      rcases hSame with ⟨rfl, rfl⟩
      rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds t1 with
        ⟨_, hn2⟩ | ⟨tb1, tb2, hTMem, htf1, htf2⟩
      · rw [hn2] at hRun; cases hRun
      · rw [htf2] at hRun; dsimp only at hRun
        rcases hCE1 with ⟨tb1', htf1', hCe⟩
        rw [htf1] at htf1'; cases htf1'
        have hParEq : tb1.params = tb2.params := (hPairProps t1 tb1 tb2 hTMem htf1).1
        split at hRun
        · rename_i hAr2
          have hArEq : tb1.params.size = a1.size := by rw [hParEq]; exact (beq_iff_eq.mp hAr2).symm
          have hAr1 : (a1.size == tb1.params.size) = true := by rw [hParEq]; exact hAr2
          have hAgNext := hAgreeBind b1 tb1 a1 st1 st2 hAg hArEq hA1
          have hSatNext := checkConstEdge_sound endCs (lookupConsts constMap t1) tb1.params a1 st1 hSat hCe
          rw [← hParEq] at hRun
          rcases hIH t1 tb1 tb2 _ _ env k (Nat.le_refl k) htf1 htf2 hAgNext hSatNext hRun with ⟨fuel1, hF1⟩
          refine ⟨fuel1, ?_⟩
          rw [htf1]; dsimp only; simp only [hAr1, ↓reduceIte]; exact hF1
        · cases hRun
    · cases ha1L : a1.toList with
      | nil => simp [ha1L] at hJE
      | cons arg rest1 =>
        cases rest1 with
        | cons _ _ => simp [ha1L] at hJE
        | nil =>
          cases ha2L : a2.toList with
          | cons _ _ => simp [ha1L, ha2L] at hJE
          | nil =>
            rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds t1 with
              ⟨hn1, _⟩ | ⟨tb1, tb2, hTMem, htf1, _⟩
            · rw [ha1L, ha2L, hn1] at hJE; cases hJE
            · rw [ha1L, ha2L, htf1] at hJE; dsimp only at hJE
              cases hDisp : isDispatchBlock tb1 with
              | none => rw [hDisp] at hJE; cases hJE
              | some dinfo =>
                rcases dinfo with ⟨p, op, imm, tBlk, eBlk⟩
                rw [hDisp] at hJE
                simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hJE
                rcases hJE with ⟨hpD, ⟨⟨r, cv⟩, hRCvMem, hREq, hT2Eq⟩⟩
                subst hREq
                have hpInD : p ∈ dParams := List.contains_iff_mem.mp hpD
                have hArgVal : st1.vregs r = cv := hSat (r, cv) hRCvMem
                have ha1Eq : a1 = #[r] := by have := congrArg List.toArray ha1L; simpa using this
                have ha2Eq : a2 = #[] := by have := congrArg List.toArray ha2L; simpa using this
                subst ha1Eq; subst ha2Eq
                rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds t2 with
                  ⟨_, hn2⟩ | ⟨cb1, cb2, hCMem, hcf1, hcf2⟩
                · rw [hn2] at hRun; cases hRun
                · rw [hcf2] at hRun; dsimp only at hRun
                  split at hRun
                  · rename_i hCb2Ar
                    have hCb20 : cb2.params.size = 0 := (beq_iff_eq.mp hCb2Ar).symm
                    have hCbParEq : cb1.params = cb2.params := (hPairProps t2 cb1 cb2 hCMem hcf1).1
                    have hCb0 : cb1.params.size = 0 := by rw [hCbParEq]; exact hCb20
                    have hBindCb2 : LowerProofs.bindBlockParams cb2.params #[] st2 = st2 := by
                      unfold LowerProofs.bindBlockParams
                      have hNil : cb2.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb20)
                      rw [hNil]; rfl
                    rw [hBindCb2] at hRun
                    have hAgNext := hAgreeSetDParam b1 cb1 p (st1.vregs r) st1 st2 hAg hpInD hCb0
                    rcases hCE1 with ⟨tb1', htf1', hCe1⟩
                    rw [htf1] at htf1'; cases htf1'
                    have hSatT1 := checkConstEdge_sound endCs (lookupConsts constMap t1) tb1.params #[r] st1 hSat hCe1
                    have hBindT1 : LowerProofs.bindBlockParams tb1.params #[r] st1 = st1.setVReg p (st1.vregs r) := by
                      unfold isDispatchBlock at hDisp; split at hDisp
                      · cases hPL : tb1.params.toList with
                        | nil => rw [hPL] at hDisp; cases hDisp
                        | cons p0 ps =>
                          cases ps with
                          | cons _ _ => simp [hPL] at hDisp
                          | nil =>
                            cases hTm : tb1.term with
                            | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                              rw [hPL, hTm] at hDisp; dsimp only at hDisp
                              split at hDisp
                              · cases hDisp; unfold LowerProofs.bindBlockParams; rw [hPL]; rfl
                              · cases hDisp
                            | _ => rw [hPL, hTm] at hDisp; cases hDisp
                      · cases hDisp
                    rw [hBindT1] at hSatT1
                    have hT1Props := hPairProps t1 tb1 tb2 hTMem htf1
                    have hT1StmtsNil : tb1.stmts.toList = [] := by
                      unfold isDispatchBlock at hDisp; split at hDisp
                      · rename_i hi; simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hi
                        exact List.eq_nil_of_length_eq_zero (by simpa using hi.2)
                      · cases hDisp
                    have hT2Edge : (t2, #[]) ∈ tb1.term.edges := by
                      unfold isDispatchBlock at hDisp; split at hDisp
                      · cases hPL : tb1.params.toList with
                        | nil => rw [hPL] at hDisp; cases hDisp
                        | cons p0 ps =>
                          cases ps with
                          | cons _ _ => simp [hPL] at hDisp
                          | nil =>
                            cases hTm : tb1.term with
                            | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                              rw [hPL, hTm] at hDisp; dsimp only at hDisp
                              split at hDisp
                              · rename_i hc; cases hDisp
                                simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hc
                                have hta : ta0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.1.2
                                have hea : ea0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.2
                                subst hta; subst hea; rw [hT2Eq]
                                cases op.evalU64 cv (signExt32 imm) <;> simp [Term.edges]
                              · cases hDisp
                            | _ => rw [hPL, hTm] at hDisp; cases hDisp
                      · cases hDisp
                    rcases hT1Props.2.2.2.2.1 t2 #[] hT2Edge with ⟨cb1', hcf1', hCe2⟩
                    rw [hcf1] at hcf1'; cases hcf1'
                    rw [hT1StmtsNil] at hCe2
                    have hSatT2 := checkConstEdge_sound (lookupConsts constMap t1) (lookupConsts constMap t2)
                      cb1.params #[] (st1.setVReg p (st1.vregs r)) hSatT1 hCe2
                    have hBindCb1 : LowerProofs.bindBlockParams cb1.params #[] (st1.setVReg p (st1.vregs r)) =
                        st1.setVReg p (st1.vregs r) := by
                      unfold LowerProofs.bindBlockParams
                      have hNil : cb1.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb0)
                      rw [hNil]; rfl
                    rw [hBindCb1] at hSatT2
                    rcases hIH t2 cb1 cb2 _ st2 env k (Nat.le_refl k) hcf1 hcf2 hAgNext hSatT2 hRun with ⟨fuel1, hF1⟩
                    have ⟨hTb1Sz, hDispEval⟩ := eval_dispatchBlock P sys f t1 tb1 p op imm tBlk eBlk r st1 env htf1 hDisp
                    refine ⟨fuel1 + 1, ?_⟩
                    rw [htf1]; dsimp only; rw [hTb1Sz]
                    have h11 : (#[r].size == 1) = true := rfl
                    rw [h11]; simp only [↓reduceIte]
                    rw [hDispEval fuel1]; dsimp only; rw [hArgVal, ← hT2Eq, hcf1]; dsimp only
                    rw [hCb0]; simp only [beq_self_eq_true, ↓reduceIte]; rw [← hArgVal]; exact hF1
                  · cases hRun
  -- Forward block simulation (`f → f'`)
  have hSimFwd : ∀ (P : Program) (fuel : Nat) (bid : BlockId) (b1 b2 : Block) (st1 st2 : IRState) (env : σ)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      findBlock? f.blocks.toList bid = some b1 →
      findBlock? f'.blocks.toList bid = some b2 →
      VRegsAgreeOutside (deadFor b1) st1 st2 →
      StSatisfiesConsts (lookupConsts constMap bid) st1 →
      evalIRProgBlocks P sys f fuel bid st1 env = .halted rv mem' env' →
      ∃ fuel2, evalIRProgBlocks P sys f' fuel2 bid st2 env = .halted rv mem' env' := by
    intro P fuel
    induction fuel using Nat.strongRecOn with
    | ind n ih =>
      intro bid b1 b2 st1 st2 env rv mem' env' hf1 hf2 hAg hSat hRun
      cases n with
      | zero => unfold evalIRProgBlocks at hRun; cases hRun
      | succ k =>
        rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds bid with
          ⟨hn1, _⟩ | ⟨b1', b2', hMem, hf1', hf2'⟩
        · rw [hn1] at hf1; cases hf1
        · rw [hf1] at hf1'; cases hf1'; rw [hf2] at hf2'; cases hf2'
          have ⟨hBP, hBS, hSU, hTU, hCE, hJT⟩ := hPairProps bid b1 b2 hMem hf1
          unfold evalIRProgBlocks at hRun; rw [hf1] at hRun; dsimp only at hRun
          cases hS1 : evalIRProgBlocks.evalIRProgStmts P sys k b1.stmts.toList st1 env with
          | none => rw [hS1] at hRun; cases hRun
          | some res1 =>
            rcases res1 with ⟨st1a, env1⟩
            rw [hS1] at hRun; dsimp only at hRun
            rcases (evalIRProgStmts_agreeOutside P sys (deadFor b1) k b1.stmts.toList st1 st2 env hAg hSU).1 st1a env1 hS1 with
              ⟨st2a, hS2, hAgA⟩
            have hSatA := stepConstsStmts_evalIRProgStmts P sys k b1.stmts.toList (lookupConsts constMap bid) st1 st1a env env1 hSat hS1
            have finishJump : ∀ (t1 t2 : BlockId) (a1 a2 : Array VReg),
                checkJtEdge f.blocks.toList (stepConstsStmts (lookupConsts constMap bid) b1.stmts.toList) dParams t1 a1 t2 a2 = true →
                (∀ u ∈ a1.toList, u ∉ deadFor b1) →
                (t1, a1) ∈ b1.term.edges →
                (match findBlock? f.blocks.toList t1 with
                 | none => IRProgOutcome.stuck
                 | some tb => if a1.size == tb.params.size then
                                evalIRProgBlocks P sys f k t1 (LowerProofs.bindBlockParams tb.params a1 st1a) env1
                              else .stuck) = .halted rv mem' env' →
                evalIRTerm b2.term st2a = .jump t2 a2 →
                ∃ fuel2, evalIRProgBlocks P sys f' fuel2 bid st2 env = .halted rv mem' env' := by
              intro t1 t2 a1 a2 hJE hA1 hE1 hR hT2
              rcases hEdgeForward P b1 _ t1 t2 a1 a2 st1a st2a env1 k rv mem' env' hJE hAgA hSatA hA1 (hCE t1 a1 hE1)
                (fun b' bb1 bb2 s1 s2 e m hm => ih m (Nat.lt_succ_of_le hm) b' bb1 bb2 s1 s2 e rv mem' env') hR with ⟨fuel2, hF2⟩
              let fMax := max k fuel2
              refine ⟨fMax + 1, ?_⟩
              unfold evalIRProgBlocks; rw [hf2]; dsimp only; rw [← hBS]
              rw [evalIRProgStmts_fuel_mono P sys b1.stmts.toList k fMax (Nat.le_max_left ..) st2 st2a env env1 hS2]
              dsimp only; rw [hT2]; dsimp only
              cases hFt2 : findBlock? f'.blocks.toList t2 with
              | none => rw [hFt2] at hF2; cases hF2
              | some tb2 =>
                rw [hFt2] at hF2; dsimp only at hF2 ⊢
                split at hF2
                · rename_i hAr2; simp only [hAr2, ↓reduceIte]
                  exact (CompileProofs.evalIRProgBlocks_fuel_mono P sys fuel2 fMax (Nat.le_max_right ..)).1 f' t2 _ env1 rv mem' env' hF2
                · cases hF2
            cases hTm1 : b1.term with
            | ret v1 =>
              rw [hTm1] at hJT hRun hTU
              cases hTm2 : b2.term with
              | ret v2 =>
                rw [hTm2] at hJT; unfold checkJtTerm at hJT; dsimp only at hJT
                have hvEq : v1 = v2 := beq_iff_eq.mp hJT; subst hvEq
                unfold evalIRTerm at hRun; dsimp only at hRun; cases hRun
                have hVal : st1a.vregs v1 = st2a.vregs v1 := hAgA.2.2.2 v1 (hTU v1 (by simp [Term.usedRegs]))
                refine ⟨k + 1, ?_⟩
                unfold evalIRProgBlocks; rw [hf2]; dsimp only; rw [← hBS, hS2]; dsimp only; rw [hTm2]; unfold evalIRTerm; dsimp only
                rw [hVal, hAgA.1]
              | _ => rw [hTm2] at hJT; cases hJT
            | unreach => rw [hTm1] at hRun; unfold evalIRTerm at hRun; cases hRun
            | jmp tgt1 a1 =>
              rw [hTm1] at hJT hRun hTU hCE
              cases hTm2 : b2.term with
              | jmp tgt2 a2 =>
                rw [hTm2] at hJT; unfold checkJtTerm at hJT; dsimp only at hJT
                exact finishJump tgt1 tgt2 a1 a2 hJT (fun u hu => hTU u (by simpa [Term.usedRegs] using hu))
                  (by rw [hTm1]; simp [Term.edges]) (by unfold evalIRTerm at hRun; exact hRun) (by rw [hTm2]; rfl)
              | brCmpImm op2 l2 imm2 tBlk2 ta2 eBlk2 ea2 =>
                -- Rule 2: `jmp tgt1 #[arg]` rewritten to `brCmpImm op arg imm tBlk #[] eBlk #[]`!
                rw [hTm2] at hJT; unfold checkJtTerm at hJT; dsimp only at hJT
                cases ha1L : a1.toList with
                | nil => rw [ha1L] at hJT; cases hJT
                | cons arg rest1 =>
                  cases rest1 with
                  | cons _ _ => rw [ha1L] at hJT; cases hJT
                  | nil =>
                    rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds tgt1 with
                      ⟨hn1, _⟩ | ⟨tb1, tb2, hTMem, htf1, _⟩
                    · rw [ha1L, hn1] at hJT; cases hJT
                    · rw [ha1L, htf1] at hJT; dsimp only at hJT
                      cases hDisp : isDispatchBlock tb1 with
                      | none => rw [hDisp] at hJT; simp at hJT
                      | some dinfo =>
                        rcases dinfo with ⟨p, op, imm, tBlk, eBlk⟩
                        rw [hDisp] at hJT
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff_size_eq_zero] at hJT
                        rcases hJT with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hpD, hL2⟩, hOp2⟩, hImm2⟩, hT2⟩, hTa2⟩, hE2⟩, hEa2⟩⟩
                        rw [hL2, hOp2, hImm2, hT2, hE2] at hTm2
                        have hpInD : p ∈ dParams := List.contains_iff_mem.mp hpD
                        have ha1Eq : a1 = #[arg] := by have := congrArg List.toArray ha1L; simpa using this
                        have hTa2Eq : ta2 = #[] := Array.eq_empty_of_size_eq_zero hTa2
                        have hEa2Eq : ea2 = #[] := Array.eq_empty_of_size_eq_zero hEa2
                        subst ha1Eq; subst hTa2Eq; subst hEa2Eq
                        have ⟨hTb1Sz, hDispEval⟩ := eval_dispatchBlock P sys f tgt1 tb1 p op imm tBlk eBlk arg st1a env1 htf1 hDisp
                        unfold evalIRTerm at hRun; dsimp only at hRun
                        rw [htf1] at hRun; dsimp only at hRun; rw [hTb1Sz] at hRun
                        have h11 : (#[arg].size == 1) = true := rfl
                        rw [h11] at hRun; simp only [↓reduceIte] at hRun
                        cases k with
                        | zero => unfold evalIRProgBlocks at hRun; cases hRun
                        | succ k' =>
                          rw [hDispEval k'] at hRun; dsimp only at hRun
                          let chosen := if op.evalU64 (st1a.vregs arg) (signExt32 imm) then tBlk else eBlk
                          rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds chosen with
                            ⟨hnc, _⟩ | ⟨cb1, cb2, hCMem, hcf1, hcf2⟩
                          · rw [hnc] at hRun; cases hRun
                          · rw [hcf1] at hRun; dsimp only at hRun
                            split at hRun
                            · rename_i hCbAr
                              have hCb0 : cb1.params.size = 0 := (beq_iff_eq.mp hCbAr).symm
                              have hCbParEq : cb1.params = cb2.params := (hPairProps chosen cb1 cb2 hCMem hcf1).1
                              have hAgNext := hAgreeSetDParam b1 cb1 p (st1a.vregs arg) st1a st2a hAgA hpInD hCb0
                              rcases hCE tgt1 #[arg] (by simp [Term.edges]) with ⟨tb1', htf1', hCe1⟩
                              rw [htf1] at htf1'; cases htf1'
                              have hSatT1 := checkConstEdge_sound _ (lookupConsts constMap tgt1) tb1.params #[arg] st1a hSatA hCe1
                              have hBindT1 : LowerProofs.bindBlockParams tb1.params #[arg] st1a = st1a.setVReg p (st1a.vregs arg) := by
                                unfold isDispatchBlock at hDisp; split at hDisp
                                · cases hPL : tb1.params.toList with
                                  | nil => rw [hPL] at hDisp; cases hDisp
                                  | cons p0 ps =>
                                    cases ps with
                                    | cons _ _ => simp [hPL] at hDisp
                                    | nil =>
                                      cases hTm : tb1.term with
                                      | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                                        rw [hPL, hTm] at hDisp; dsimp only at hDisp
                                        split at hDisp
                                        · cases hDisp; unfold LowerProofs.bindBlockParams; rw [hPL]; rfl
                                        · cases hDisp
                                      | _ => rw [hPL, hTm] at hDisp; cases hDisp
                                · cases hDisp
                              rw [hBindT1] at hSatT1
                              have hT1Props := hPairProps tgt1 tb1 tb2 hTMem htf1
                              have hT1StmtsNil : tb1.stmts.toList = [] := by
                                unfold isDispatchBlock at hDisp; split at hDisp
                                · rename_i hi; simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hi
                                  exact List.eq_nil_of_length_eq_zero (by simpa using hi.2)
                                · cases hDisp
                              have hChosenEdge : (chosen, #[]) ∈ tb1.term.edges := by
                                unfold isDispatchBlock at hDisp; split at hDisp
                                · cases hPL : tb1.params.toList with
                                  | nil => rw [hPL] at hDisp; cases hDisp
                                  | cons p0 ps =>
                                    cases ps with
                                    | cons _ _ => simp [hPL] at hDisp
                                    | nil =>
                                      cases hTm : tb1.term with
                                      | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                                        rw [hPL, hTm] at hDisp; dsimp only at hDisp
                                        split at hDisp
                                        · rename_i hc; cases hDisp
                                          simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hc
                                          have hta : ta0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.1.2
                                          have hea : ea0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.2
                                          subst hta; subst hea
                                          change ((if op.evalU64 (st1a.vregs arg) (signExt32 imm) then tBlk else eBlk), #[]) ∈ _
                                          cases op.evalU64 (st1a.vregs arg) (signExt32 imm) <;> simp [Term.edges]
                                        · cases hDisp
                                      | _ => rw [hPL, hTm] at hDisp; cases hDisp
                                · cases hDisp
                              rcases hT1Props.2.2.2.2.1 chosen #[] hChosenEdge with ⟨cb1', hcf1', hCe2⟩
                              rw [hcf1] at hcf1'; cases hcf1'
                              rw [hT1StmtsNil] at hCe2
                              have hSatT2 := checkConstEdge_sound (lookupConsts constMap tgt1) (lookupConsts constMap chosen)
                                cb1.params #[] (st1a.setVReg p (st1a.vregs arg)) hSatT1 hCe2
                              have hBindCb1 : LowerProofs.bindBlockParams cb1.params #[] (st1a.setVReg p (st1a.vregs arg)) =
                                  st1a.setVReg p (st1a.vregs arg) := by
                                unfold LowerProofs.bindBlockParams
                                have hNil : cb1.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb0)
                                rw [hNil]; rfl
                              rw [hBindCb1] at hSatT2
                              rcases ih k' (Nat.lt_trans (Nat.lt_succ_self k') (Nat.lt_succ_self (k' + 1))) chosen cb1 cb2 _ st2a env1 rv mem' env'
                                hcf1 hcf2 hAgNext hSatT2 hRun with ⟨fuel2, hF2⟩
                              have hArgEq : st1a.vregs arg = st2a.vregs arg :=
                                hAgA.2.2.2 arg (hTU arg (by simp [Term.usedRegs]))
                              let fMax := max (k' + 1) fuel2
                              refine ⟨fMax + 1, ?_⟩
                              unfold evalIRProgBlocks; rw [hf2]; dsimp only; rw [← hBS]
                              rw [evalIRProgStmts_fuel_mono P sys b1.stmts.toList (k' + 1) fMax (Nat.le_max_left ..) st2 st2a env env1 hS2]
                              dsimp only; rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hArgEq]
                              have hTermChosen : (if op.evalU64 (st1a.vregs arg) (signExt32 imm) = true then
                                  IRTermResult.jump tBlk #[] else IRTermResult.jump eBlk #[]) = IRTermResult.jump chosen #[] := by
                                change _ = IRTermResult.jump (if op.evalU64 (st1a.vregs arg) (signExt32 imm) then tBlk else eBlk) #[]
                                cases op.evalU64 (st1a.vregs arg) (signExt32 imm) <;> rfl
                              rw [hTermChosen]; dsimp only; rw [hcf2]; dsimp only
                              have hCb20 : cb2.params.size = 0 := by rw [← hCbParEq]; exact hCb0
                              have hBindCb2 : LowerProofs.bindBlockParams cb2.params #[] st2a = st2a := by
                                unfold LowerProofs.bindBlockParams
                                have hNil : cb2.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb20)
                                rw [hNil]; rfl
                              rw [hCb20, hBindCb2]
                              exact (CompileProofs.evalIRProgBlocks_fuel_mono P sys fuel2 fMax (Nat.le_max_right ..)).1 f' chosen st2a env1 rv mem' env' hF2
                            · cases hRun
              | _ => rw [hTm2] at hJT; cases hJT
            | br c1 t1 ta1 e1 ea1 =>
              rw [hTm1] at hJT hRun hTU hCE
              cases hTm2 : b2.term with
              | br c2 t2 ta2 e2 ea2 =>
                rw [hTm2] at hJT; unfold checkJtTerm at hJT; dsimp only at hJT
                simp only [Bool.and_eq_true, beq_iff_eq] at hJT
                rcases hJT with ⟨⟨rfl, hJT1⟩, hJT2⟩
                have hcEq : st1a.vregs c1 = st2a.vregs c1 := hAgA.2.2.2 c1 (hTU c1 (by simp [Term.usedRegs]))
                unfold evalIRTerm at hRun; dsimp only at hRun
                cases hcond : (st1a.vregs c1 != 0) with
                | true =>
                  rw [hcond] at hRun; simp only [↓reduceIte] at hRun
                  exact finishJump t1 t2 ta1 ta2 hJT1
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hcEq, hcond]; rfl)
                | false =>
                  rw [hcond] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  exact finishJump e1 e2 ea1 ea2 hJT2
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hcEq, hcond]; rfl)
              | _ => rw [hTm2] at hJT; cases hJT
            | brCmp op1 l1 r1 t1 ta1 e1 ea1 =>
              rw [hTm1] at hJT hRun hTU hCE
              cases hTm2 : b2.term with
              | brCmp op2 l2 r2 t2 ta2 e2 ea2 =>
                rw [hTm2] at hJT; unfold checkJtTerm at hJT; dsimp only at hJT
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hJT
                rcases hJT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hJT1⟩, hJT2⟩
                have hlEq : st1a.vregs l1 = st2a.vregs l1 := hAgA.2.2.2 l1 (hTU l1 (by simp [Term.usedRegs]))
                have hrEq : st1a.vregs r1 = st2a.vregs r1 := hAgA.2.2.2 r1 (hTU r1 (by simp [Term.usedRegs]))
                unfold evalIRTerm at hRun; dsimp only at hRun
                cases hcond : op1.evalU64 (st1a.vregs l1) (st1a.vregs r1) with
                | true =>
                  rw [hcond] at hRun; simp only [↓reduceIte] at hRun
                  exact finishJump t1 t2 ta1 ta2 hJT1
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hlEq, ← hrEq, hcond]; rfl)
                | false =>
                  rw [hcond] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  exact finishJump e1 e2 ea1 ea2 hJT2
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hlEq, ← hrEq, hcond]; rfl)
              | _ => rw [hTm2] at hJT; cases hJT
            | brCmpImm op1 l1 i1 t1 ta1 e1 ea1 =>
              rw [hTm1] at hJT hRun hTU hCE
              cases hTm2 : b2.term with
              | brCmpImm op2 l2 i2 t2 ta2 e2 ea2 =>
                rw [hTm2] at hJT; unfold checkJtTerm at hJT; dsimp only at hJT
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hJT
                rcases hJT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hJT1⟩, hJT2⟩
                have hlEq : st1a.vregs l1 = st2a.vregs l1 := hAgA.2.2.2 l1 (hTU l1 (by simp [Term.usedRegs]))
                unfold evalIRTerm at hRun; dsimp only at hRun
                cases hcond : op1.evalU64 (st1a.vregs l1) (signExt32 i1) with
                | true =>
                  rw [hcond] at hRun; simp only [↓reduceIte] at hRun
                  exact finishJump t1 t2 ta1 ta2 hJT1
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hlEq, hcond]; rfl)
                | false =>
                  rw [hcond] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  exact finishJump e1 e2 ea1 ea2 hJT2
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm2]; unfold evalIRTerm; dsimp only; rw [← hlEq, hcond]; rfl)
              | _ => rw [hTm2] at hJT; cases hJT
  -- Backward block simulation (`f' → f`)
  have hSimBwd : ∀ (P : Program) (fuel : Nat) (bid : BlockId) (b1 b2 : Block) (st1 st2 : IRState) (env : σ)
      (rv : UInt64) (mem' : UInt64 → UInt8) (env' : σ),
      findBlock? f.blocks.toList bid = some b1 →
      findBlock? f'.blocks.toList bid = some b2 →
      VRegsAgreeOutside (deadFor b1) st1 st2 →
      StSatisfiesConsts (lookupConsts constMap bid) st1 →
      evalIRProgBlocks P sys f' fuel bid st2 env = .halted rv mem' env' →
      ∃ fuel1, evalIRProgBlocks P sys f fuel1 bid st1 env = .halted rv mem' env' := by
    intro P fuel
    induction fuel using Nat.strongRecOn with
    | ind n ih =>
      intro bid b1 b2 st1 st2 env rv mem' env' hf1 hf2 hAg hSat hRun
      cases n with
      | zero => unfold evalIRProgBlocks at hRun; cases hRun
      | succ k =>
        rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds bid with
          ⟨hn1, _⟩ | ⟨b1', b2', hMem, hf1', hf2'⟩
        · rw [hn1] at hf1; cases hf1
        · rw [hf1] at hf1'; cases hf1'; rw [hf2] at hf2'; cases hf2'
          have ⟨hBP, hBS, hSU, hTU, hCE, hJT⟩ := hPairProps bid b1 b2 hMem hf1
          unfold evalIRProgBlocks at hRun; rw [hf2] at hRun; dsimp only at hRun; rw [← hBS] at hRun
          cases hS2 : evalIRProgBlocks.evalIRProgStmts P sys k b1.stmts.toList st2 env with
          | none => rw [hS2] at hRun; cases hRun
          | some res2 =>
            rcases res2 with ⟨st2a, env1⟩
            rw [hS2] at hRun; dsimp only at hRun
            rcases (evalIRProgStmts_agreeOutside P sys (deadFor b1) k b1.stmts.toList st1 st2 env hAg hSU).2 st2a env1 hS2 with
              ⟨st1a, hS1, hAgA⟩
            have hSatA := stepConstsStmts_evalIRProgStmts P sys k b1.stmts.toList (lookupConsts constMap bid) st1 st1a env env1 hSat hS1
            have finishJump : ∀ (t1 t2 : BlockId) (a1 a2 : Array VReg),
                checkJtEdge f.blocks.toList (stepConstsStmts (lookupConsts constMap bid) b1.stmts.toList) dParams t1 a1 t2 a2 = true →
                (∀ u ∈ a1.toList, u ∉ deadFor b1) →
                (t1, a1) ∈ b1.term.edges →
                (match findBlock? f'.blocks.toList t2 with
                 | none => IRProgOutcome.stuck
                 | some tb => if a2.size == tb.params.size then
                                evalIRProgBlocks P sys f' k t2 (LowerProofs.bindBlockParams tb.params a2 st2a) env1
                              else .stuck) = .halted rv mem' env' →
                evalIRTerm b1.term st1a = .jump t1 a1 →
                ∃ fuel1, evalIRProgBlocks P sys f fuel1 bid st1 env = .halted rv mem' env' := by
              intro t1 t2 a1 a2 hJE hA1 hE1 hR hT1
              rcases hEdgeBackward P b1 _ t1 t2 a1 a2 st1a st2a env1 k rv mem' env' hJE hAgA hSatA hA1 (hCE t1 a1 hE1)
                (fun b' bb1 bb2 s1 s2 e m hm => ih m (Nat.lt_succ_of_le hm) b' bb1 bb2 s1 s2 e rv mem' env') hR with ⟨fuel1, hF1⟩
              let fMax := max k fuel1
              refine ⟨fMax + 1, ?_⟩
              unfold evalIRProgBlocks; rw [hf1]; dsimp only
              rw [evalIRProgStmts_fuel_mono P sys b1.stmts.toList k fMax (Nat.le_max_left ..) st1 st1a env env1 hS1]
              dsimp only; rw [hT1]; dsimp only
              cases hFt1 : findBlock? f.blocks.toList t1 with
              | none => rw [hFt1] at hF1; cases hF1
              | some tb1 =>
                rw [hFt1] at hF1; dsimp only at hF1 ⊢
                split at hF1
                · rename_i hAr1; simp only [hAr1, ↓reduceIte]
                  exact (CompileProofs.evalIRProgBlocks_fuel_mono P sys fuel1 fMax (Nat.le_max_right ..)).1 f t1 _ env1 rv mem' env' hF1
                · cases hF1
            cases hTm1 : b1.term with
            | ret v1 =>
              rw [hTm1] at hJT hTU
              cases hTm2 : b2.term with
              | ret v2 =>
                rw [hTm2] at hJT hRun; unfold checkJtTerm at hJT; dsimp only at hJT
                have hvEq : v1 = v2 := beq_iff_eq.mp hJT; subst hvEq
                unfold evalIRTerm at hRun; dsimp only at hRun; cases hRun
                have hVal : st1a.vregs v1 = st2a.vregs v1 := hAgA.2.2.2 v1 (hTU v1 (by simp [Term.usedRegs]))
                refine ⟨k + 1, ?_⟩
                unfold evalIRProgBlocks; rw [hf1]; dsimp only; rw [hS1]; dsimp only; rw [hTm1]; unfold evalIRTerm; dsimp only
                rw [hVal, hAgA.1]
              | _ => rw [hTm2] at hJT; cases hJT
            | unreach =>
              rw [hTm1] at hJT
              cases hTm2 : b2.term with
              | unreach => rw [hTm2] at hRun; unfold evalIRTerm at hRun; cases hRun
              | _ => rw [hTm2] at hJT; cases hJT
            | jmp tgt1 a1 =>
              rw [hTm1] at hJT hTU hCE
              cases hTm2 : b2.term with
              | jmp tgt2 a2 =>
                rw [hTm2] at hJT hRun; unfold checkJtTerm at hJT; dsimp only at hJT
                exact finishJump tgt1 tgt2 a1 a2 hJT (fun u hu => hTU u (by simpa [Term.usedRegs] using hu))
                  (by rw [hTm1]; simp [Term.edges]) (by unfold evalIRTerm at hRun; exact hRun) (by rw [hTm1]; rfl)
              | brCmpImm op2 l2 imm2 tBlk2 ta2 eBlk2 ea2 =>
                rw [hTm2] at hJT hRun; unfold checkJtTerm at hJT; dsimp only at hJT
                cases ha1L : a1.toList with
                | nil => rw [ha1L] at hJT; cases hJT
                | cons arg rest1 =>
                  cases rest1 with
                  | cons _ _ => rw [ha1L] at hJT; cases hJT
                  | nil =>
                    rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds tgt1 with
                      ⟨hn1, _⟩ | ⟨tb1, tb2, hTMem, htf1, _⟩
                    · rw [ha1L, hn1] at hJT; cases hJT
                    · rw [ha1L, htf1] at hJT; dsimp only at hJT
                      cases hDisp : isDispatchBlock tb1 with
                      | none => rw [hDisp] at hJT; simp at hJT
                      | some dinfo =>
                        rcases dinfo with ⟨p, op, imm, tBlk, eBlk⟩
                        rw [hDisp] at hJT
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff_size_eq_zero] at hJT
                        rcases hJT with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hpD, hL2⟩, hOp2⟩, hImm2⟩, hT2⟩, hTa2⟩, hE2⟩, hEa2⟩⟩
                        rw [hL2, hOp2, hImm2, hT2, hE2] at hTm2 hRun
                        have hpInD : p ∈ dParams := List.contains_iff_mem.mp hpD
                        have ha1Eq : a1 = #[arg] := by have := congrArg List.toArray ha1L; simpa using this
                        have hTa2Eq : ta2 = #[] := Array.eq_empty_of_size_eq_zero hTa2
                        have hEa2Eq : ea2 = #[] := Array.eq_empty_of_size_eq_zero hEa2
                        subst ha1Eq; subst hTa2Eq; subst hEa2Eq
                        have hArgEq : st1a.vregs arg = st2a.vregs arg :=
                          hAgA.2.2.2 arg (hTU arg (by simp [Term.usedRegs]))
                        let chosen := if op.evalU64 (st1a.vregs arg) (signExt32 imm) then tBlk else eBlk
                        unfold evalIRTerm at hRun; dsimp only at hRun; rw [← hArgEq] at hRun
                        have hTermChosen : (if op.evalU64 (st1a.vregs arg) (signExt32 imm) = true then
                            IRTermResult.jump tBlk #[] else IRTermResult.jump eBlk #[]) = IRTermResult.jump chosen #[] := by
                          change _ = IRTermResult.jump (if op.evalU64 (st1a.vregs arg) (signExt32 imm) then tBlk else eBlk) #[]
                          cases op.evalU64 (st1a.vregs arg) (signExt32 imm) <;> rfl
                        rw [hTermChosen] at hRun; dsimp only at hRun
                        rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds chosen with
                          ⟨_, hnc2⟩ | ⟨cb1, cb2, hCMem, hcf1, hcf2⟩
                        · rw [hnc2] at hRun; cases hRun
                        · rw [hcf2] at hRun; dsimp only at hRun
                          split at hRun
                          · rename_i hCb2Ar
                            have hCb20 : cb2.params.size = 0 := (beq_iff_eq.mp hCb2Ar).symm
                            have hCbParEq : cb1.params = cb2.params := (hPairProps chosen cb1 cb2 hCMem hcf1).1
                            have hCb0 : cb1.params.size = 0 := by rw [hCbParEq]; exact hCb20
                            have hBindCb2 : LowerProofs.bindBlockParams cb2.params #[] st2a = st2a := by
                              unfold LowerProofs.bindBlockParams
                              have hNil : cb2.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb20)
                              rw [hNil]; rfl
                            rw [hBindCb2] at hRun
                            have hAgNext := hAgreeSetDParam b1 cb1 p (st1a.vregs arg) st1a st2a hAgA hpInD hCb0
                            rcases hCE tgt1 #[arg] (by simp [Term.edges]) with ⟨tb1', htf1', hCe1⟩
                            rw [htf1] at htf1'; cases htf1'
                            have hSatT1 := checkConstEdge_sound _ (lookupConsts constMap tgt1) tb1.params #[arg] st1a hSatA hCe1
                            have hBindT1 : LowerProofs.bindBlockParams tb1.params #[arg] st1a = st1a.setVReg p (st1a.vregs arg) := by
                              unfold isDispatchBlock at hDisp; split at hDisp
                              · cases hPL : tb1.params.toList with
                                | nil => rw [hPL] at hDisp; cases hDisp
                                | cons p0 ps =>
                                  cases ps with
                                  | cons _ _ => simp [hPL] at hDisp
                                  | nil =>
                                    cases hTm : tb1.term with
                                    | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                                      rw [hPL, hTm] at hDisp; dsimp only at hDisp
                                      split at hDisp
                                      · cases hDisp; unfold LowerProofs.bindBlockParams; rw [hPL]; rfl
                                      · cases hDisp
                                    | _ => rw [hPL, hTm] at hDisp; cases hDisp
                              · cases hDisp
                            rw [hBindT1] at hSatT1
                            have hT1Props := hPairProps tgt1 tb1 tb2 hTMem htf1
                            have hT1StmtsNil : tb1.stmts.toList = [] := by
                              unfold isDispatchBlock at hDisp; split at hDisp
                              · rename_i hi; simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hi
                                exact List.eq_nil_of_length_eq_zero (by simpa using hi.2)
                              · cases hDisp
                            have hChosenEdge : (chosen, #[]) ∈ tb1.term.edges := by
                              unfold isDispatchBlock at hDisp; split at hDisp
                              · cases hPL : tb1.params.toList with
                                | nil => rw [hPL] at hDisp; cases hDisp
                                | cons p0 ps =>
                                  cases ps with
                                  | cons _ _ => simp [hPL] at hDisp
                                  | nil =>
                                    cases hTm : tb1.term with
                                    | brCmpImm op0 l0 imm0 t0 ta0 e0 ea0 =>
                                      rw [hPL, hTm] at hDisp; dsimp only at hDisp
                                      split at hDisp
                                      · rename_i hc; cases hDisp
                                        simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hc
                                        have hta : ta0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.1.2
                                        have hea : ea0 = #[] := Array.eq_empty_of_size_eq_zero hc.1.1.2
                                        subst hta; subst hea
                                        change ((if op.evalU64 (st1a.vregs arg) (signExt32 imm) then tBlk else eBlk), #[]) ∈ _
                                        cases op.evalU64 (st1a.vregs arg) (signExt32 imm) <;> simp [Term.edges]
                                      · cases hDisp
                                    | _ => rw [hPL, hTm] at hDisp; cases hDisp
                              · cases hDisp
                            rcases hT1Props.2.2.2.2.1 chosen #[] hChosenEdge with ⟨cb1', hcf1', hCe2⟩
                            rw [hcf1] at hcf1'; cases hcf1'
                            rw [hT1StmtsNil] at hCe2
                            have hSatT2 := checkConstEdge_sound (lookupConsts constMap tgt1) (lookupConsts constMap chosen)
                              cb1.params #[] (st1a.setVReg p (st1a.vregs arg)) hSatT1 hCe2
                            have hBindCb1 : LowerProofs.bindBlockParams cb1.params #[] (st1a.setVReg p (st1a.vregs arg)) =
                                st1a.setVReg p (st1a.vregs arg) := by
                              unfold LowerProofs.bindBlockParams
                              have hNil : cb1.params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hCb0)
                              rw [hNil]; rfl
                            rw [hBindCb1] at hSatT2
                            rcases ih k (Nat.lt_succ_self k) chosen cb1 cb2 _ st2a env1 rv mem' env'
                              hcf1 hcf2 hAgNext hSatT2 hRun with ⟨fuel1, hF1⟩
                            have ⟨hTb1Sz, hDispEval⟩ := eval_dispatchBlock P sys f tgt1 tb1 p op imm tBlk eBlk arg st1a env1 htf1 hDisp
                            let fMax := max k (fuel1 + 1)
                            refine ⟨fMax + 1, ?_⟩
                            unfold evalIRProgBlocks; rw [hf1]; dsimp only
                            rw [evalIRProgStmts_fuel_mono P sys b1.stmts.toList k fMax (Nat.le_max_left ..) st1 st1a env env1 hS1]
                            dsimp only; rw [hTm1]; unfold evalIRTerm; dsimp only; rw [htf1]; dsimp only
                            rw [hTb1Sz]
                            have h11 : (#[arg].size == 1) = true := rfl
                            rw [h11]; simp only [↓reduceIte]
                            have hDispF1 : evalIRProgBlocks P sys f (fuel1 + 1) tgt1 (LowerProofs.bindBlockParams tb1.params #[arg] st1a) env1 =
                                .halted rv mem' env' := by
                              rw [hDispEval fuel1]; dsimp only; rw [hcf1]; dsimp only; rw [hCb0]; exact hF1
                            exact (CompileProofs.evalIRProgBlocks_fuel_mono P sys (fuel1 + 1) fMax (Nat.le_max_right ..)).1 f tgt1 _ env1 rv mem' env' hDispF1
                          · cases hRun
              | _ => rw [hTm2] at hJT; cases hJT
            | br c1 t1 ta1 e1 ea1 =>
              rw [hTm1] at hJT hTU hCE
              cases hTm2 : b2.term with
              | br c2 t2 ta2 e2 ea2 =>
                rw [hTm2] at hJT hRun; unfold checkJtTerm at hJT; dsimp only at hJT
                simp only [Bool.and_eq_true, beq_iff_eq] at hJT
                rcases hJT with ⟨⟨rfl, hJT1⟩, hJT2⟩
                have hcEq : st1a.vregs c1 = st2a.vregs c1 := hAgA.2.2.2 c1 (hTU c1 (by simp [Term.usedRegs]))
                unfold evalIRTerm at hRun; dsimp only at hRun; rw [← hcEq] at hRun
                cases hcond : (st1a.vregs c1 != 0) with
                | true =>
                  rw [hcond] at hRun; simp only [↓reduceIte] at hRun
                  exact finishJump t1 t2 ta1 ta2 hJT1
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm1]; unfold evalIRTerm; dsimp only; rw [hcond]; rfl)
                | false =>
                  rw [hcond] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  exact finishJump e1 e2 ea1 ea2 hJT2
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm1]; unfold evalIRTerm; dsimp only; rw [hcond]; rfl)
              | _ => rw [hTm2] at hJT; cases hJT
            | brCmp op1 l1 r1 t1 ta1 e1 ea1 =>
              rw [hTm1] at hJT hTU hCE
              cases hTm2 : b2.term with
              | brCmp op2 l2 r2 t2 ta2 e2 ea2 =>
                rw [hTm2] at hJT hRun; unfold checkJtTerm at hJT; dsimp only at hJT
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hJT
                rcases hJT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hJT1⟩, hJT2⟩
                have hlEq : st1a.vregs l1 = st2a.vregs l1 := hAgA.2.2.2 l1 (hTU l1 (by simp [Term.usedRegs]))
                have hrEq : st1a.vregs r1 = st2a.vregs r1 := hAgA.2.2.2 r1 (hTU r1 (by simp [Term.usedRegs]))
                unfold evalIRTerm at hRun; dsimp only at hRun; rw [← hlEq, ← hrEq] at hRun
                cases hcond : op1.evalU64 (st1a.vregs l1) (st1a.vregs r1) with
                | true =>
                  rw [hcond] at hRun; simp only [↓reduceIte] at hRun
                  exact finishJump t1 t2 ta1 ta2 hJT1
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm1]; unfold evalIRTerm; dsimp only; rw [hcond]; rfl)
                | false =>
                  rw [hcond] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  exact finishJump e1 e2 ea1 ea2 hJT2
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm1]; unfold evalIRTerm; dsimp only; rw [hcond]; rfl)
              | _ => rw [hTm2] at hJT; cases hJT
            | brCmpImm op1 l1 i1 t1 ta1 e1 ea1 =>
              rw [hTm1] at hJT hTU hCE
              cases hTm2 : b2.term with
              | brCmpImm op2 l2 i2 t2 ta2 e2 ea2 =>
                rw [hTm2] at hJT hRun; unfold checkJtTerm at hJT; dsimp only at hJT
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hJT
                rcases hJT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hJT1⟩, hJT2⟩
                have hlEq : st1a.vregs l1 = st2a.vregs l1 := hAgA.2.2.2 l1 (hTU l1 (by simp [Term.usedRegs]))
                unfold evalIRTerm at hRun; dsimp only at hRun; rw [← hlEq] at hRun
                cases hcond : op1.evalU64 (st1a.vregs l1) (signExt32 i1) with
                | true =>
                  rw [hcond] at hRun; simp only [↓reduceIte] at hRun
                  exact finishJump t1 t2 ta1 ta2 hJT1
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm1]; unfold evalIRTerm; dsimp only; rw [hcond]; rfl)
                | false =>
                  rw [hcond] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                  exact finishJump e1 e2 ea1 ea2 hJT2
                    (fun u hu => hTU u (by simp [Term.usedRegs, hu])) (by rw [hTm1]; simp [Term.edges]) hRun
                    (by rw [hTm1]; unfold evalIRTerm; dsimp only; rw [hcond]; rfl)
              | _ => rw [hTm2] at hJT; cases hJT
  have h0Exists : (findBlock? f.blocks.toList 0).isSome = true := by
    unfold checkBlocksCFG at hCfg1; simp only [Bool.and_eq_true] at hCfg1; exact hCfg1.1.2
  rcases findBlock_zip_corresp f.blocks.toList f'.blocks.toList hLen hIds 0 with
    ⟨hn1, _⟩ | ⟨b01, b02, _, hf01, hf02⟩
  · rw [hn1] at h0Exists; cases h0Exists
  · have hSat0 : ∀ st, StSatisfiesConsts (lookupConsts constMap 0) st := fun st p hp => by
      cases h0 : lookupConsts constMap 0 with
      | nil => rw [h0] at hp; cases hp
      | cons _ _ => rw [h0] at h0Cs; cases h0Cs
    intro P
    have hInitEq : ∀ args mem sp ro, initFuncIRState f args mem sp ro = initFuncIRState f' args mem sp ro := by
      intro args mem sp ro; unfold initFuncIRState; rw [hPar]
    constructor
    · intro fuel args mem sp ro env rv mem' env' h
      rw [← hInitEq]
      exact hSimFwd P fuel 0 b01 b02 _ _ env rv mem' env' hf01 hf02 ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (hSat0 _) h
    · intro fuel args mem sp ro env rv mem' env' h
      rw [hInitEq]
      exact hSimBwd P fuel 0 b01 b02 _ _ env rv mem' env' hf01 hf02 ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (hSat0 _) h

/-- Untrusted certificate producer for `checkJumpThreadStep`: computes the fixed-point
    per-block constant map (starting empty at block 0 and intersecting incoming edges) and
    the dispatch-block parameter list. -/
def computeJumpThreadCert (f : Func) :
    List (BlockId × List (VReg × UInt64)) × List VReg := Id.run do
  let mut useBlocks : Std.HashMap VReg (Std.HashSet BlockId) := {}
  for blk in f.blocks do
    for s in blk.stmts do
      for u in s.usedRegs do
        useBlocks := useBlocks.insert u ((useBlocks.getD u {}).insert blk.id)
    for u in blk.term.usedRegs do
      useBlocks := useBlocks.insert u ((useBlocks.getD u {}).insert blk.id)
  let usedOnlyIn (v : VReg) (bid : BlockId) : Bool :=
    match useBlocks.get? v with
    | none => true
    | some bs => bs.toList.all (· == bid)
  let mut dParams : Array VReg := #[]
  for blk in f.blocks do
    if let some (p, _, _, _, _) := isDispatchBlock blk then
      if usedOnlyIn p blk.id then
        dParams := dParams.push p
  -- Forward dataflow intersection for per-block constant facts
  let mut inMap : Std.HashMap BlockId (Option (List (VReg × UInt64))) := {}
  inMap := inMap.insert 0 (some [])
  let mut blkMap : Std.HashMap BlockId Block := {}
  for b in f.blocks do blkMap := blkMap.insert b.id b
  let intersectConsts (a b : List (VReg × UInt64)) : List (VReg × UInt64) :=
    a.filter fun (r, v) => b.any (fun (r2, v2) => r2 == r && v2 == v)
  let transferEdge (endCs : List (VReg × UInt64)) (tb : Block) (args : Array VReg) : List (VReg × UInt64) :=
    let kept := endCs.filter fun (r, _) => !tb.params.contains r
    let added := (tb.params.toList.zip args.toList).filterMap fun (p, a) =>
      match endCs.find? (fun x => x.1 == a) with
      | some (_, v) => some (p, v)
      | none => none
    added ++ kept
  for _ in [0:f.blocks.size + 4] do
    let mut changed := false
    for b in f.blocks do
      if let some inCs := inMap.getD b.id none then
        let endCs := stepConstsStmts inCs b.stmts.toList
        for (tgt, args) in b.term.edges do
          if let some tb := blkMap.get? tgt then
            if tb.params.size == args.size then
              let edgeCs := transferEdge endCs tb args
              match inMap.getD tgt none with
              | none =>
                inMap := inMap.insert tgt (some edgeCs)
                changed := true
              | some curCs =>
                let joined := intersectConsts curCs edgeCs
                if joined.length != curCs.length then
                  inMap := inMap.insert tgt (some joined)
                  changed := true
    if !changed then break
  -- Any unreachable block defaults to `[]`; re-converge so `checkJumpThreadStep`'s
  -- all-blocks inductive edge check holds on edges from unreachable blocks too.
  for b in f.blocks do
    if (inMap.getD b.id none).isNone then
      inMap := inMap.insert b.id (some [])
  for _ in [0:f.blocks.size + 4] do
    let mut changed := false
    for b in f.blocks do
      if let some inCs := inMap.getD b.id none then
        let endCs := stepConstsStmts inCs b.stmts.toList
        for (tgt, args) in b.term.edges do
          if let some tb := blkMap.get? tgt then
            if tb.params.size == args.size then
              let edgeCs := transferEdge endCs tb args
              match inMap.getD tgt none with
              | none =>
                inMap := inMap.insert tgt (some edgeCs)
                changed := true
              | some curCs =>
                let joined := intersectConsts curCs edgeCs
                if joined.length != curCs.length then
                  inMap := inMap.insert tgt (some joined)
                  changed := true
    if !changed then break
  let constMap : List (BlockId × List (VReg × UInt64)) :=
    f.blocks.toList.map fun b => (b.id, (inMap.getD b.id none).getD [])
  return (constMap, dParams.toList)

end LeanSVM.Compiler.OptimizeProofs

