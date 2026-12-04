/-
  LeanSVM.Compiler.Lower
  Native Lean 4 Monomorphic LCNF (`Lean.Compiler.LCNF.Code .pure`) → Zero-Allocation `SbfIR` Lowering.

  Key zero-overhead compilation features:
  1. Complete erasure of `Prop`, `Type`, `Unit`, and `LeanSVM.SvmState` ghost tokens (0 registers).
  2. Scalar Replacement of Aggregates (SROA) for flat structures (`Prod`, `ByteSlice`, custom structs).
  3. Unboxed representation of `SvmStep`, `Option`, `Except`, `Bool`, and flat enums (0 heap allocs).
  4. Automatic compile-time inlining of user helper functions & tail-call loop lowering (e.g. `skipAccounts`
     compiles into a tight zero-call, zero-stack sBPF loop!).
  5. Direct 1-to-1 lowering of `LeanSVM.rawLoad*`, `rawStore*`, `rawStackAlloc`, `sys*`, and all
     Lean `UInt8`/`UInt16`/`UInt32`/`UInt64`/`Bool`/`Nat` scalar operations.
-/
import Lean
import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.PhaseExt
import LeanSVM.Runtime
import LeanSVM.Compiler.IR
import Std.Data.HashMap

namespace LeanSVM.Compiler

open Lean
open Lean.Compiler.LCNF

/-- Exact multi-register layout of a zero-allocation unboxed LCNF type.
    Every type crossing a register boundary (join point, tail-recursive loop, or outlined helper)
    is assigned a `ValLayout` determining the exact number of `VReg`s (`ValLayout.width`) and how
    values are flattened/reconstructed without ever dropping fields. -/
inductive ValLayout where
  | erased
  | scalar
  | enumTag
  | struct (fields : Array ValLayout)
  | taggedSum (ctorLayouts : Array (Array ValLayout)) (maxPayloadRegs : Nat)
  deriving Repr, Inhabited, BEq

mutual
/-- Total number of runtime `VReg`s required to represent a value with layout `l`. -/
def ValLayout.width : ValLayout → Nat
  | .erased => 0
  | .scalar => 1
  | .enumTag => 1
  | .struct fields => ValLayout.widths fields.toList
  | .taggedSum _ maxPay => 1 + maxPay

/-- Sum of widths across a list of field layouts. -/
def ValLayout.widths : List ValLayout → Nat
  | [] => 0
  | x :: xs => x.width + ValLayout.widths xs
end

/-- Compile-time unboxed representation of any LCNF value (ZERO heap objects!). -/
inductive Val where
  | erased
  | reg (v : VReg)
  | natLit (n : Nat)
  | strLit (roOff : UInt32) (byteLen : UInt64)
  | structVal (fields : Array Val)
  | ctorVal (tag : Nat) (fields : Array Val)
  /-- Dynamically-tagged unboxed constructor (e.g., `SvmStep` / `Option` / `Except` across a branch merge).
      Lives purely in virtual registers: `tag` + unboxed `payloads` regs, with optional per-ctor
      `ValLayout` metadata for reconstructing nested non-scalar payloads! -/
  | dynCtor (tag : VReg) (payloads : Array VReg)
      (ctorLayouts? : Option (Array (Array ValLayout)) := none)
  /-- Compile-time static function reference (e.g. `BEq` instance or 0-arg helper reference)
      so zero-allocation static dispatch can invoke the exact referenced function without closures. -/
  | fnRef (fnName : Name)
  deriving Repr, Inhabited

/-- Continuation describing what to do with a function/block's return `Val`. -/
inductive RetTarget where
  /-- Top-level Solana entrypoint returning `UInt64` or `SvmStep Unit` (0 = ok, code = err). -/
  | entryExit
  /-- Inlined helper call returning into join block `contBlk` expecting a `Val` shape. -/
  | jumpTo (contBlk : BlockId) (resultSlot : IO.Ref (Option Val)) (paramRegs : IO.Ref (Array VReg))

/-- Join point descriptor for LCNF `Code.jp` / `Code.jmp` and tail-recursive self-loops. -/
structure JpInfo where
  blockId      : BlockId
  paramRegs    : Array VReg      -- flat VReg params of the target basic block
  paramLayouts : Array ValLayout -- exact multi-register layout of each LCNF parameter

/-- Mutable builder state for lowering one Solana entrypoint into a single optimized `Func`
    plus optional outlined internal sBPF helper functions (`call local_fn`). -/
structure LowerState where
  env             : Environment
  blocks          : Array Block := #[]
  curBlock        : BlockId := 0
  nextVReg        : Nat := 0
  rodata          : RodataPool := {}
  stackAllocBytes : Nat := 0
  /-- Reusable 8-byte stack slot for fallible outlined `SolanaM α` helper out-pointers. -/
  callRetSlotOff? : Option Int16 := none
  /-- Reusable stack arg-pack buffer `(baseOff, byteCap)` for `> 5`-arg outlined helpers. -/
  callArgsPack?   : Option (Int16 × Nat) := none
  /-- Stack of active inlined-function frames for tail-recursion loop detection. -/
  activeRecLoops  : List (Name × BlockId × Array VReg × Array ValLayout) := []
  /-- Outlined pure scalar helper functions (compiled once, called via 1-CU sBPF `call`). -/
  outlinedHelpers : Array Func := #[]
  outlinedNames   : Std.HashMap Name String := {}
  nextHelperId    : Nat := 0
  /-- Total call-site counts in the entrypoint's call graph (for smart inline-vs-outline heuristics!). -/
  callCounts      : Std.HashMap Name Nat := {}

abbrev LowerM := StateT LowerState (Except String)

def freshVReg : LowerM VReg := do
  let st ← get
  let v := st.nextVReg
  set { st with nextVReg := v + 1 }
  return v

def newBlock (params : Array VReg := #[]) : LowerM BlockId := do
  let st ← get
  let id := st.blocks.size
  set { st with blocks := st.blocks.push { id, params } }
  return id

def switchBlock (id : BlockId) : LowerM Unit :=
  modify fun st => { st with curBlock := id }

def emit (s : Stmt) : LowerM Unit :=
  modify fun st =>
    let bid := st.curBlock
    let blk := st.blocks[bid]!
    { st with blocks := st.blocks.set! bid { blk with stmts := blk.stmts.push s } }

def setTerm (t : Term) : LowerM Unit :=
  modify fun st =>
    let bid := st.curBlock
    let blk := st.blocks[bid]!
    { st with blocks := st.blocks.set! bid { blk with term := t } }

private def curBlockTerminated : LowerM Bool := do
  let st ← get
  return st.blocks[st.curBlock]!.term != .unreach

def emitConst (val : UInt64) : LowerM VReg := do
  let r ← freshVReg
  emit (.constImm r val)
  return r

private def internString (s : String) : LowerM (UInt32 × UInt64) := do
  let st ← get
  let (pool', off, len) := st.rodata.internString s
  set { st with rodata := pool' }
  return (off, len)

/-- Allocate `size` bytes (8-byte aligned) on the sBPF stack frame (`r10 - total`), 0 heap! -/
private def allocStack (size : Nat) : LowerM VReg := do
  let aligned := ((size + 7) / 8) * 8
  let st ← get
  let newTotal := st.stackAllocBytes + aligned
  if newTotal > 4096 then
    throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
  set { st with stackAllocBytes := newTotal }
  let r ← freshVReg
  emit (.stackAddr r (Int16.ofInt (-(newTotal : Int))))
  return r

/-- Reuse ONE single 8-byte stack slot per function for fallible scalar helper out-pointers. -/
private def getOrAllocCallRetSlot : LowerM (VReg × Int16) := do
  let st ← get
  match st.callRetSlotOff? with
  | some sOff =>
    let r ← freshVReg
    emit (.stackAddr r sOff)
    return (r, sOff)
  | none =>
    let newTotal := st.stackAllocBytes + 8
    if newTotal > 4096 then
      throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
    let sOff := Int16.ofInt (-(newTotal : Int))
    set { st with stackAllocBytes := newTotal, callRetSlotOff? := some sOff }
    let r ← freshVReg
    emit (.stackAddr r sOff)
    return (r, sOff)

/-- Reuse a stack arg-pack buffer of at least `needBytes` bytes for `> 5`-arg outlined helpers. -/
private def getOrAllocArgsPack (needBytes : Nat) : LowerM (VReg × Int16) := do
  let aligned := ((needBytes + 7) / 8) * 8
  let st ← get
  match st.callArgsPack? with
  | some (sOff, cap) =>
    if cap >= aligned then
      let r ← freshVReg
      emit (.stackAddr r sOff)
      return (r, sOff)
    else
      let newTotal := st.stackAllocBytes + aligned
      if newTotal > 4096 then
        throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
      let newOff := Int16.ofInt (-(newTotal : Int))
      set { st with stackAllocBytes := newTotal, callArgsPack? := some (newOff, aligned) }
      let r ← freshVReg
      emit (.stackAddr r newOff)
      return (r, newOff)
  | none =>
    let newTotal := st.stackAllocBytes + aligned
    if newTotal > 4096 then
      throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
    let newOff := Int16.ofInt (-(newTotal : Int))
    set { st with stackAllocBytes := newTotal, callArgsPack? := some (newOff, aligned) }
    let r ← freshVReg
    emit (.stackAddr r newOff)
    return (r, newOff)

mutual
/-- Check if a `Val` carries zero runtime data (all fields recursively erased). -/
def valIsAllErased : Val → Bool
  | .erased => true
  | .structVal fields => valListIsAllErased fields.toList
  | .ctorVal _ fields => valListIsAllErased fields.toList
  | _ => false

/-- Check if every `Val` in a list carries zero runtime data. -/
def valListIsAllErased : List Val → Bool
  | [] => true
  | v :: vs => valIsAllErased v && valListIsAllErased vs
end

/-- Materialize a `Nat` literal into a 64-bit register, rejecting values `≥ 2^64` instead of
    silently truncating them. -/
def emitCheckedNatLit (n : Nat) : LowerM VReg :=
  if n < 18446744073709551616 then emitConst n.toUInt64
  else throw s!"Nat literal {n} exceeds 64-bit register range (>= 2^64); use explicit UInt64.ofNat if modular truncation is intended"

mutual
/-- Materialize a strictly scalar `Val` as a single `VReg`.
    Soundness invariant: NEVER silently drops payload fields from a multi-slot constructor or struct! -/
def valToReg : Val → LowerM VReg
  | .reg r => return r
  | .natLit n => emitCheckedNatLit n
  | .erased => emitConst 0
  | .ctorVal tag fields =>
    if valListIsAllErased fields.toList then
      emitConst tag.toUInt64
    else if tag == 0 then
      -- Single-ctor scalar wrapper (e.g. `UInt64.mk`, `BitVec.ofFin`, `Fin.mk`, or `SvmStep.ok v st`
      -- with 1 non-erased scalar field and erased ghost fields).
      valToRegSingleLive fields.toList "expected scalar value for register, got multi-field constructor"
    else
      throw s!"cannot coerce non-scalar tagged constructor (tag={tag}) with payload into single register"
  | .structVal fields =>
    if valListIsAllErased fields.toList then
      emitConst 0
    else
      valToRegSingleLive fields.toList "expected scalar value for register, got multi-field struct"
  | .dynCtor tag payloads _ =>
    if payloads.isEmpty then return tag
    else throw s!"cannot coerce dynamic tagged sum with {payloads.size} payload register(s) into single register"
  | other => throw s!"expected scalar value for register, got: {repr other}"

/-- Extract and materialize the unique non-erased scalar field in a field list, failing if >1 live. -/
def valToRegSingleLive : List Val → String → LowerM VReg
  | [], _ => emitConst 0
  | v :: vs, msg =>
    if valIsAllErased v then valToRegSingleLive vs msg
    else if valListIsAllErased vs then valToReg v
    else throw msg
end

/-- Extract compile-time constant `Nat` if available (for `stackAlloc`, widths, etc.). -/
private def valToConstNat? : Val → Option Nat
  | .natLit n => some n
  | _ => none

/-- Look up a declaration's LCNF in `monoExt` (falling back to `baseExt`). -/
private def lookupDecl? (env : Environment) (name : Name) : Option (Decl .pure) :=
  match getDeclCore? env monoExt name with
  | some d => some d
  | none => getDeclCore? env baseExt name

/-- Determine constructor tag index from the Lean `Environment`. -/
private def getCtorIdx (env : Environment) (ctorName : Name) : Nat :=
  match env.find? ctorName with
  | some (.ctorInfo ci) => ci.cidx
  | _ =>
    match ctorName with
    | ``Bool.false => 0
    | ``Bool.true  => 1
    | ``LeanSVM.SvmStep.ok  => 0
    | ``LeanSVM.SvmStep.err => 1
    | ``Option.none => 0
    | ``Option.some => 1
    | ``Except.error => 0
    | ``Except.ok    => 1
    | _ => 0

/-- Check if `name` is an inductive constructor in `env`. -/
private def isCtor (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.ctorInfo _) => true
  | _ => false

/-- Check if an LCNF type is a zero-cost erased type (`Unit`, `PUnit`, `SvmState`, `lcErased`). -/
private def isErasedType (ty : Expr) : Bool :=
  match ty.consumeMData.getAppFn with
  | .const n _ =>
    n == ``Unit || n == ``PUnit || n == ``LeanSVM.SvmState || n == `lcErased || n == `lcAny
  | _ => false

private def peelForallTy (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => peelForallTy b
  | other => other

/-- Check whether `e` is a `Prop` type (erased at runtime, 0 registers). -/
private partial def isPropType (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => isPropType env b
  | other =>
    match other.getAppFn with
    | .const n _ =>
      match env.find? n with
      | some ci =>
        match peelForallTy ci.type with
        | .sort l => l.isZero
        | _ => false
      | none => false
    | _ => false

/-- Maximum flat virtual registers allowed for a single unboxed value across register boundaries. -/
private def maxLayoutRegs : Nat := 16

/-- Extract a concrete `Nat` literal from an LCNF type expression (`Nat.lit` or `OfNat.ofNat`). -/
private def exprNatLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- Compute the exact multi-register `ValLayout` of any monomorphic LCNF type `ty` in `env`.
    Returns `none` for unrepresentable types (recursive inductives, closures, heap types like
    `String`/`Array`, indexed families, dependent runtime fields, or widths `> maxLayoutRegs`)
    so register boundaries NEVER silently truncate multi-register values to 1 register! -/
partial def computeLayout? (env : Environment) (ty : Expr)
    (visited : Std.HashSet Name := {}) (fuel : Nat := 16) : Option ValLayout :=
  if fuel == 0 then none
  else
    let ty := ty.consumeMData
    if ty.isSort then some .erased
    else if ty.isForall then none
    else if isPropType env ty then some .erased
    else
      match ty.getAppFn with
      | .const n _ =>
        if n == ``Unit || n == ``PUnit || n == ``LeanSVM.SvmState || n == `lcErased then
          some .erased
        else if n == `lcAny then
          -- Polymorphic/unspecialized boxed object in Mono LCNF: cannot assume 1 scalar register!
          none
        else if n == ``UInt64 || n == ``UInt32 || n == ``UInt16 || n == ``UInt8 ||
                n == ``USize || n == ``Bool || n == ``Nat || n == ``Char then
          some .scalar
        else if n == ``Int64 || n == ``Int32 || n == ``Int16 || n == ``Int8 then
          -- Signed integer types are not lowered with signed arithmetic/comparison semantics;
          -- reject them instead of silently treating them as unsigned 64-bit scalars.
          none
        else if n == ``BitVec then
          -- Only allow concrete machine-width unsigned `BitVec` (8/16/32/64); reject `w > 64` or unsupported widths!
          match ty.getAppArgs[0]? with
          | some wExpr =>
            match exprNatLit? wExpr with
            | some w => if w == 8 || w == 16 || w == 32 || w == 64 then some .scalar else none
            | none => none
          | none => none
        else if n == ``Fin then
          -- Only allow `Fin bound` when `bound` is a concrete literal fitting in a 64-bit register (`≤ 2^64`).
          match ty.getAppArgs[0]? with
          | some bExpr =>
            match exprNatLit? bExpr with
            | some b => if b <= 18446744073709551616 then some .scalar else none
            | none => none
          | none => none
        else if n == ``String || n == ``Array || n == ``ByteArray ||
                n == ``Float || n == ``Float32 then
          none
        else if visited.contains n then
          none
        else
          let typeArgs := ty.getAppArgs
          match env.find? n with
          | some (.defnInfo di) =>
            -- Transparent type synonym / `abbrev` (e.g. `LeanSVM.Ptr := UInt64`, `AccountView := Ptr`).
            let unfolded := di.value.beta typeArgs
            computeLayout? env unfolded (visited.insert n) (fuel - 1)
          | some (.inductInfo ii) =>
            if ii.isRec || ii.numIndices > 0 then none
            else
              let visited' := visited.insert n
              let ctorLayouts? : Option (Array (Array ValLayout)) := Id.run do
                let mut allCtors : Array (Array ValLayout) := #[]
                for ctorName in ii.ctors do
                  let some (.ctorInfo ci) := env.find? ctorName | return none
                  if ci.numParams > typeArgs.size then return none
                  -- Instantiate `ci.numParams` leading forall binders with `typeArgs`.
                  let mut curTy := ci.type
                  for i in [0:ci.numParams] do
                    match curTy.consumeMData with
                    | .forallE _ _ body _ => curTy := body.instantiate1 typeArgs[i]!
                    | _ => return none
                  let mut fieldLayouts : Array ValLayout := #[]
                  for _ in [0:ci.numFields] do
                    match curTy.consumeMData with
                    | .forallE _ dom body _ =>
                      if isPropType env dom then
                        fieldLayouts := fieldLayouts.push .erased
                      else if dom.hasLooseBVars then
                        return none
                      else
                        match computeLayout? env dom visited' (fuel - 1) with
                        | some fl => fieldLayouts := fieldLayouts.push fl
                        | none => return none
                      curTy := body
                    | _ => return none
                  allCtors := allCtors.push fieldLayouts
                return some allCtors
              match ctorLayouts? with
              | none => none
              | some allCtors =>
                if allCtors.isEmpty then
                  some .erased
                else if allCtors.size == 1 then
                  let fls := allCtors[0]!
                  let w := fls.foldl (fun acc f => acc + f.width) 0
                  if w > maxLayoutRegs then none else some (.struct fls)
                else
                  let maxPay := allCtors.foldl (fun m fls =>
                    max m (fls.foldl (fun acc f => acc + f.width) 0)) 0
                  if maxPay == 0 then
                    some .enumTag
                  else if 1 + maxPay > maxLayoutRegs then
                    none
                  else
                    some (.taggedSum allCtors maxPay)
          | _ => none
      | _ => none

/-- Require a valid multi-register `ValLayout` at a register boundary, or fail loudly at compile time. -/
private def requireLayout (env : Environment) (ty : Expr) (what : String) : LowerM ValLayout :=
  match computeLayout? env ty with
  | some l => pure l
  | none =>
    throw s!"unsupported non-scalar/unrepresentable type `{ty}` at {what} (cannot safely map to fixed sBPF registers)"

mutual
/-- Reconstruct a `Val` from a flat `regs` array starting at `pos` according to `layout`.
    Total & verified: always consumes exactly `layout.width` registers. -/
def unpackValFromRegs (layout : ValLayout) (regs : Array VReg) (pos : Nat) :
    Except String (Val × Nat) :=
  match layout with
  | .erased => .ok (.erased, pos)
  | .scalar | .enumTag =>
    if h : pos < regs.size then
      .ok (.reg regs[pos], pos + 1)
    else
      .error s!"register unpack underflow at pos {pos} (have {regs.size} regs)"
  | .struct fieldLayouts => do
    let (fields, nextPos) ← unpackListFromRegs fieldLayouts.toList regs pos
    return (.structVal fields.toArray, nextPos)
  | .taggedSum ctorLayouts maxPay =>
    if pos + 1 + maxPay <= regs.size then
      let tagReg := regs[pos]!
      let payloads := regs.extract (pos + 1) (pos + 1 + maxPay)
      .ok (.dynCtor tagReg payloads (some ctorLayouts), pos + 1 + maxPay)
    else
      .error s!"register unpack underflow for taggedSum at pos {pos} (need {1 + maxPay}, have {regs.size})"

def unpackListFromRegs : List ValLayout → Array VReg → Nat → Except String (List Val × Nat)
  | [], _, pos => .ok ([], pos)
  | l :: ls, regs, pos => do
    let (v, p1) ← unpackValFromRegs l regs pos
    let (vs, p2) ← unpackListFromRegs ls regs p1
    return (v :: vs, p2)
end

/-- Pad `rs` with zero-initialized registers up to `n`, failing if `rs.size > n`. -/
def padRegsTo (rs : Array VReg) (n : Nat) : LowerM (Array VReg) :=
  if rs.size > n then
    throw s!"layout mismatch: payload width {rs.size} exceeds taggedSum maxPayloadRegs {n}"
  else
    let rec go : Nat → Array VReg → LowerM (Array VReg)
      | 0, out => return out
      | k + 1, out => do
        let z ← emitConst 0
        go k (out.push z)
    go (n - rs.size) rs

mutual
/-- Flatten a `Val` into exactly `layout.width` virtual registers according to `layout`.
    Soundness invariant: NEVER silently drops any non-erased field or payload! -/
def packValToLayout (v : Val) (layout : ValLayout) : LowerM (Array VReg) := do
  match layout with
  | .erased =>
    if valIsAllErased v then return #[]
    else throw s!"layout mismatch: expected erased value, got {repr v}"
  | .scalar =>
    return #[← valToReg v]
  | .enumTag =>
    match v with
    | .reg r => return #[r]
    | .natLit n => return #[← emitCheckedNatLit n]
    | .ctorVal tag fields =>
      if valListIsAllErased fields.toList then return #[← emitConst tag.toUInt64]
      else throw s!"layout mismatch: expected payload-free enum tag, got {repr v}"
    | .dynCtor tag payloads _ =>
      if payloads.isEmpty then return #[tag]
      else throw s!"layout mismatch: expected payload-free enum tag, got {repr v}"
    | other => throw s!"layout mismatch: expected enum tag, got {repr other}"
  | .struct fieldLayouts =>
    let packFields (fields : Array Val) : LowerM (Array VReg) := do
      if !valListIsAllErased (fields.extract fieldLayouts.size fields.size).toList then
        throw s!"layout mismatch: struct value has extra non-erased field(s)"
      packFieldsToLayouts fields 0 fieldLayouts.toList
    match v with
    | .structVal fields => packFields fields
    | .ctorVal 0 fields => packFields fields
    | .erased =>
      if layout.width == 0 then return #[]
      else throw s!"layout mismatch: expected struct of width {layout.width}, got .erased"
    | .reg r =>
      -- Mono LCNF occasionally erases 1-live-field newtype wrappers directly to a scalar register.
      if layout.width == 1 then return #[r]
      else throw s!"layout mismatch: expected struct of width {layout.width}, got scalar reg v{r}"
    | .natLit n =>
      if layout.width == 1 then return #[← emitCheckedNatLit n]
      else throw s!"layout mismatch: expected struct of width {layout.width}, got natLit {n}"
    | other => throw s!"layout mismatch: expected struct {repr fieldLayouts}, got {repr other}"
  | .taggedSum ctorLayouts maxPay =>
    match v with
    | .ctorVal tag fields =>
      if h : tag < ctorLayouts.size then
        let cLayouts := ctorLayouts[tag]
        if !valListIsAllErased (fields.extract cLayouts.size fields.size).toList then
          throw s!"layout mismatch: constructor tag {tag} has extra non-erased field(s)"
        let payRegs ← packFieldsToLayouts fields 0 cLayouts.toList
        let padded ← padRegsTo payRegs maxPay
        let tagReg ← emitConst tag.toUInt64
        return #[tagReg] ++ padded
      else
        throw s!"layout mismatch: constructor tag {tag} out of range ({ctorLayouts.size} ctors)"
    | .dynCtor tagReg payloads _ =>
      let padded ← padRegsTo payloads maxPay
      return #[tagReg] ++ padded
    | .reg tagReg =>
      if maxPay == 0 then return #[tagReg]
      else throw s!"layout mismatch: cannot widen scalar reg v{tagReg} into taggedSum (maxPay={maxPay})"
    | other => throw s!"layout mismatch: expected taggedSum (maxPay={maxPay}), got {repr other}"
termination_by sizeOf layout
decreasing_by
  all_goals simp_wf
  · cases fieldLayouts; simp; omega
  · have hElem : sizeOf ctorLayouts[tag] < sizeOf ctorLayouts := Array.sizeOf_getElem ctorLayouts tag h
    have hList : sizeOf ctorLayouts[tag].toList < sizeOf ctorLayouts[tag] := by
      cases ctorLayouts[tag]; simp
    omega

/-- Flatten a list of field layouts from `fields` starting at index `idx`. -/
def packFieldsToLayouts (fields : Array Val) (idx : Nat) : List ValLayout → LowerM (Array VReg)
  | [] => return #[]
  | fl :: fls => do
    let r1 ← packValToLayout (fields.getD idx .erased) fl
    let r2 ← packFieldsToLayouts fields (idx + 1) fls
    return r1 ++ r2
termination_by ls => sizeOf ls
end

/-- Map `Val` of a `SolanaM Unit` / `UInt64` entrypoint return to the `r0` exit code `VReg`. -/
private def lowerEntryReturn (v : Val) : LowerM Unit := do
  match v with
  | .reg r => setTerm (.ret r)
  | .natLit n =>
    let r ← emitCheckedNatLit n
    setTerm (.ret r)
  | .erased =>
    let r ← emitConst 0
    setTerm (.ret r)
  | .ctorVal 0 _ =>
    -- `SvmStep.ok () st` -> return 0 (success!)
    let r ← emitConst 0
    setTerm (.ret r)
  | .ctorVal 1 fields =>
    -- `SvmStep.err code st` -> return `code`!
    let codeVal := fields.getD 0 .erased
    let r ← valToReg codeVal
    setTerm (.ret r)
  | .structVal fields =>
    -- e.g. `SolanaM.runEntry` returning `(code, st)`
    let r ← valToReg (fields.getD 0 .erased)
    setTerm (.ret r)
  | .dynCtor tag payloads _ =>
    -- Dynamic `SvmStep Unit`: if tag == 0 -> return 0, else return payloads[0]
    let okBlk ← newBlock
    let errBlk ← newBlock
    setTerm (.brCmpImm .eq tag 0 okBlk #[] errBlk #[])
    switchBlock okBlk
    let zeroReg ← emitConst 0
    setTerm (.ret zeroReg)
    switchBlock errBlk
    if h : 0 < payloads.size then
      setTerm (.ret payloads[0])
    else
      throw "entrypoint dynamic SvmStep error missing error-code payload register"
  | other => throw s!"unsupported entrypoint return value: {repr other}"

/-- Lower an LCNF `Arg .pure` using the local variable map. -/
private def lowerArg (envMap : Std.HashMap FVarId Val) (a : Arg .pure) : Val :=
  match a with
  | .fvar fid => envMap.getD fid .erased
  | .erased | .type .. => .erased

/-- Lower a known binary scalar operation (`UInt64`, `UInt32`, `UInt16`, `UInt8`, `Nat`). -/
def lowerBinScalar (op : BinOp) (mask? : Option UInt64) (a b : Val) : LowerM Val := do
  let ra ← valToReg a
  let rb ← valToReg b
  let dst ← freshVReg
  emit (.binOp op dst ra rb)
  match mask? with
  | some mask =>
    let m ← emitConst mask
    let masked ← freshVReg
    emit (.binOp .and64 masked dst m)
    return .reg masked
  | none => return .reg dst

/-- Lower Lean's unbounded `Nat.add` with checked unsigned 64-bit overflow trapping:
    - Constant path: folds `x + y` at compile time when `< 2^64`, or emits immediate
      `Err.arithmeticOverflow` exit when `x + y ≥ 2^64`.
    - Dynamic path: computes `sum = ra + rb`; if `sum < ra` (iff `ra.toNat + rb.toNat ≥ 2^64`),
      exits with `Err.arithmeticOverflow` instead of silently wrapping modulo `2^64`!
    Guarantees every successful execution matches unbounded Lean `Nat.add` bit-for-bit. -/
def lowerNatAdd (a b : Val) : LowerM Val := do
  match a, b with
  | .natLit x, .natLit y =>
    if x + y < 18446744073709551616 then
      return .natLit (x + y)
    else
      let errReg ← emitConst Err.arithmeticOverflow
      setTerm (.ret errReg)
      let deadBlk ← newBlock #[]
      switchBlock deadBlk
      return .reg errReg
  | _, _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let sum ← freshVReg
    emit (.binOp .add64 sum ra rb)
    let ovfBlk ← newBlock #[]
    let okBlk ← newBlock #[]
    setTerm (.brCmp .ult sum ra ovfBlk #[] okBlk #[])
    switchBlock ovfBlk
    let errReg ← emitConst Err.arithmeticOverflow
    setTerm (.ret errReg)
    switchBlock okBlk
    return .reg sum

/-- Lower Lean's unbounded `Nat.mul` with checked unsigned 64-bit overflow trapping:
    - Constant path: folds `x * y` at compile time when `< 2^64`, or emits immediate
      `Err.arithmeticOverflow` exit when `x * y ≥ 2^64`.
    - Dynamic path: computes `prod = ra * rb`; if `ra == 0`, succeeds immediately (`0 * b = 0`);
      otherwise computes `quot = prod / ra` (safe because `ra ≠ 0`) and exits with
      `Err.arithmeticOverflow` iff `quot ≠ rb` (iff `ra.toNat * rb.toNat ≥ 2^64`)!
    Guarantees every successful execution matches unbounded Lean `Nat.mul` bit-for-bit. -/
def lowerNatMul (a b : Val) : LowerM Val := do
  match a, b with
  | .natLit x, .natLit y =>
    if x * y < 18446744073709551616 then
      return .natLit (x * y)
    else
      let errReg ← emitConst Err.arithmeticOverflow
      setTerm (.ret errReg)
      let deadBlk ← newBlock #[]
      switchBlock deadBlk
      return .reg errReg
  | _, _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let prod ← freshVReg
    emit (.binOp .mul64 prod ra rb)
    let nzBlk ← newBlock #[]
    let ovfBlk ← newBlock #[]
    let okBlk ← newBlock #[]
    setTerm (.brCmpImm .eq ra 0 okBlk #[] nzBlk #[])
    switchBlock nzBlk
    let quot ← freshVReg
    emit (.binOp .div64 quot prod ra)
    setTerm (.brCmp .eq quot rb okBlk #[] ovfBlk #[])
    switchBlock ovfBlk
    let errReg ← emitConst Err.arithmeticOverflow
    setTerm (.ret errReg)
    switchBlock okBlk
    return .reg prod

/-- Lower Lean's saturating `Nat.sub` (`if a < b then 0 else a - b`) so `(0 : Nat) - 1 = 0`
    matches Lean semantics instead of wrapping modulo `2^64`. -/
def lowerSaturatingSub (a b : Val) : LowerM Val := do
  match a, b with
  | .natLit x, .natLit y => return .natLit (x - y)
  | _, _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let jp ← freshVReg
    let underBlk ← newBlock
    let okBlk ← newBlock
    let joinBlk ← newBlock #[jp]
    setTerm (.brCmp .ult ra rb underBlk #[] okBlk #[])
    switchBlock underBlk
    let zeroReg ← emitConst 0
    setTerm (.jmp joinBlk #[zeroReg])
    switchBlock okBlk
    let diff ← freshVReg
    emit (.binOp .sub64 diff ra rb)
    setTerm (.jmp joinBlk #[diff])
    switchBlock joinBlk
    return .reg jp

/-- Lower total Lean `div`/`mod` (`x / 0 = 0`, `x % 0 = x`) so dynamic zero divisors never
    raise sBPF `DivisionByZero`. For `.div32`/`.mod32`, masks `b` (and `a` on the zero-mod path)
    to 32 bits so high bits cannot bypass the zero guard; `VRange` folds away the mask and guard
    whenever operands are statically known to be 32-bit / nonzero! -/
def lowerDivModScalar (op : BinOp) (a b : Val) : LowerM Val := do
  let isDiv := match op with | .div64 | .div32 => true | _ => false
  let mask32IfNeeded (r : VReg) : LowerM VReg := do
    if op.is32 then
      let m ← emitConst 0xFFFFFFFF
      let out ← freshVReg
      emit (.binOp .and64 out r m)
      return out
    else return r
  match b with
  | .natLit n =>
    let eff := if op.is32 then n % 4294967296 else n % 18446744073709551616
    if eff == 0 then
      if isDiv then return .reg (← emitConst 0)
      else return .reg (← mask32IfNeeded (← valToReg a))
    let ra ← valToReg a
    let rb ← emitConst eff.toUInt64
    let dst ← freshVReg
    emit (.binOp op dst ra rb)
    return .reg dst
  | _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let rbCheck ← mask32IfNeeded rb
    let jp ← freshVReg
    let nzBlk ← newBlock
    let zeroBlk ← newBlock
    let joinBlk ← newBlock #[jp]
    setTerm (.brCmpImm .ne rbCheck 0 nzBlk #[] zeroBlk #[])
    switchBlock nzBlk
    let dst ← freshVReg
    emit (.binOp op dst ra rbCheck)
    setTerm (.jmp joinBlk #[dst])
    switchBlock zeroBlk
    let z ← if isDiv then emitConst 0 else mask32IfNeeded ra
    setTerm (.jmp joinBlk #[z])
    switchBlock joinBlk
    return .reg jp

/-- Lower exact Lean `Nat.div` / `Nat.mod`: handles compile-time `b ≥ 2^64` directly
    (`a / b = 0`, `a % b = a` since `a < 2^64 ≤ b`) and delegates otherwise to `lowerDivModScalar`. -/
def lowerNatDivMod (op : BinOp) (a b : Val) : LowerM Val := do
  match b with
  | .natLit n =>
    if n >= 18446744073709551616 then
      let isDiv := match op with | .div64 | .div32 => true | _ => false
      if isDiv then return .reg (← emitConst 0)
      else return .reg (← valToReg a)
    else lowerDivModScalar op a (.natLit n)
  | _ => lowerDivModScalar op a b

/-- Lower a known scalar comparison (`UInt64/32/16/8`, `Nat`, `Bool`). -/
def lowerCmpScalar (op : CmpOp) (a b : Val) : LowerM Val := do
  let ra ← valToReg a
  let rb ← valToReg b
  let dst ← freshVReg
  emit (.cmp op dst ra rb)
  return .reg dst

/-- Strip Lean LCNF's `._redArg` arity-reduction suffix if present. -/
def stripRedArg (n : Name) : Name × Bool :=
  match n with
  | .str p "_redArg" => (p, true)
  | _ => (n, false)

/-- Expected count of non-`SvmState` runtime arguments for every LeanSVM hardware intrinsic. -/
def hardwareIntrinsicRuntimeArity? : Name → Option Nat
  | ``LeanSVM.rawLoadU8 | ``LeanSVM.rawLoadU16 | ``LeanSVM.rawLoadU32 | ``LeanSVM.rawLoadU64
  | ``LeanSVM.rawStackAlloc | ``LeanSVM.sysLog | ``LeanSVM.sysGetClock | ``LeanSVM.sysGetRent => some 1
  | ``LeanSVM.rawStoreU8 | ``LeanSVM.rawStoreU16 | ``LeanSVM.rawStoreU32 | ``LeanSVM.rawStoreU64
  | ``LeanSVM.sysSetReturnData => some 2
  | ``LeanSVM.sysLogComputeUnits => some 0
  | ``LeanSVM.sysMemcpy | ``LeanSVM.sysMemset | ``LeanSVM.sysSha256 => some 3
  | ``LeanSVM.sysMemcmp => some 4
  | ``LeanSVM.sysLog64 | ``LeanSVM.sysInvokeSignedC | ``LeanSVM.sysTryFindProgramAddress => some 5
  | _ => none

/-- Lower saturating unsigned narrowing (`UInt{32,16,8}.ofNatTruncate`):
    `if v > maxVal then maxVal else v` (clamping instead of modular wraparound!). -/
def lowerClampScalar (v : Val) (maxVal : UInt64) : LowerM Val := do
  match v with
  | .natLit n =>
    let clamped : UInt64 := if n >= maxVal.toNat then maxVal else n.toUInt64
    return .reg (← emitConst clamped)
  | _ =>
    let r ← valToReg v
    let maxR ← emitConst maxVal
    let clampBlk ← newBlock #[]
    let keepBlk ← newBlock #[]
    let res ← freshVReg
    let joinBlk ← newBlock #[res]
    setTerm (.brCmp .ugt r maxR clampBlk #[] keepBlk #[])
    switchBlock clampBlk
    setTerm (.jmp joinBlk #[maxR])
    switchBlock keepBlk
    setTerm (.jmp joinBlk #[r])
    switchBlock joinBlk
    return .reg res

/-- Explicit allowlist of Lean 4 builtin scalar `BEq` / `DecidableEq` instances whose `bne`
    semantics are guaranteed identical to raw 64-bit unsigned register inequality (`cmp .ne`).
    Any custom `BEq` instance MUST NOT be in this list so `bne` lowers through the actual
    `BEq.beq` implementation instead of ignoring custom equality! -/
def isBuiltinScalarBEq (nm : Name) : Bool :=
  let (base, _) := stripRedArg nm
  base == `UInt64.beq || base == `UInt32.beq || base == `UInt16.beq ||
  base == `UInt8.beq  || base == `USize.beq  || base == ``Nat.beq    ||
  base == ``Bool.beq  || base == `Char.beq   ||
  base == ``UInt64.decEq || base == ``UInt32.decEq || base == ``UInt16.decEq ||
  base == ``UInt8.decEq  || base == ``USize.decEq  || base == ``Nat.decEq    ||
  base == ``Bool.decEq   || base == `Char.decEq    ||
  base == ``instDecidableEqUInt64 || base == ``instDecidableEqUInt32 ||
  base == ``instDecidableEqUInt16 || base == ``instDecidableEqUInt8  ||
  base == ``instDecidableEqUSize  || base == ``instDecidableEqNat    ||
  base == ``instDecidableEqBool   || base == ``instDecidableEqChar   ||
  base == `instBEqUInt64 || base == `instBEqUInt32 || base == `instBEqUInt16 ||
  base == `instBEqUInt8  || base == `instBEqUSize  || base == `instBEqNat    ||
  base == `instBEqBool   || base == `instBEqChar

private def tryLowerPrimitiveBody (baseName : Name) (isRedArg : Bool) (vals nonErased : Array Val) : LowerM (Option Val) := do
  match baseName with
  -- === LeanSVM Hardware Memory Intrinsics ===
  | ``LeanSVM.rawLoadU8 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b1 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawLoadU16 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b2 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawLoadU32 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b4 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawLoadU64 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b8 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawStoreU8 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b1 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.rawStoreU16 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b2 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.rawStoreU32 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b4 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.rawStoreU64 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b8 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])

  -- === Stack Buffer Allocation (Zero Heap!) ===
  | ``LeanSVM.rawStackAlloc =>
    if !(← get).activeRecLoops.isEmpty then
      throw "LeanSVM.stackAlloc cannot be called inside a tail-recursive loop (a static r10-relative slot would alias across iterations, diverging from Runtime.rawStackAlloc; hoist stackAlloc outside the loop or outline the helper)"
    let sizeVal := vals.getD 0 .erased
    let sizeNat ← match valToConstNat? sizeVal with
      | some n => pure n
      | none =>
        match sizeVal with
        | .reg vr =>
          let st ← get
          -- Build constant + alias map across lowered blocks (including constant block params!)
          let mut constMap : Std.HashMap VReg UInt64 := {}
          for blk in st.blocks do
            for s in blk.stmts do
              match s with
              | .constImm d c => constMap := constMap.insert d c
              | _ => pure ()
          for _ in [0:4] do
            for blk in st.blocks do
              for s in blk.stmts do
                match s with
                | .mov d src =>
                  if let some c := constMap.get? src then
                    constMap := constMap.insert d c
                | _ => pure ()
              if !blk.params.isEmpty then
                -- Check incoming edges to `blk`
                let mut edges : Array (Array VReg) := #[]
                for pb in st.blocks do
                  match pb.term with
                  | .jmp t a => if t == blk.id then edges := edges.push a
                  | .br _ t ta e ea | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea =>
                    if t == blk.id then edges := edges.push ta
                    if e == blk.id then edges := edges.push ea
                  | _ => pure ()
                if !edges.isEmpty then
                  for k in [0:blk.params.size] do
                    let mut common? : Option UInt64 := none
                    let mut ok := true
                    for e in edges do
                      if k < e.size then
                        match constMap.get? e[k]! with
                        | some cv =>
                          match common? with
                          | none => common? := some cv
                          | some prev => if prev != cv then ok := false
                        | none => ok := false
                      else ok := false
                    if ok then
                      if let some cv := common? then
                        constMap := constMap.insert blk.params[k]! cv
          match constMap.get? vr with
          | some c => pure c.toNat
          | none =>
            let mut info := ""
            for blk in st.blocks do
              if blk.params.contains vr then
                info := info ++ s!" paramOf(bb{blk.id},params={blk.params})"
              for s in blk.stmts do
                if s.defReg? == some vr then
                  info := info ++ s!" stmt({reprStr s})"
            throw s!"LeanSVM.stackAlloc requires a compile-time constant byte size (got reg {vr}{info} in blocks={st.blocks.size})"
        | other => throw s!"LeanSVM.stackAlloc requires a compile-time constant byte size (got {repr other})"
    let ptrReg ← allocStack sizeNat
    return some (.ctorVal 0 #[.reg ptrReg, .erased])

  -- === Solana Syscall Intrinsics ===
  | ``LeanSVM.sysLog =>
    match vals.getD 0 .erased with
    | .strLit off len =>
      let rPtr ← freshVReg; emit (.constRodata rPtr off)
      let rLen ← emitConst len
      emit (.syscall none "sol_log_" #[rPtr, rLen])
      return some (.ctorVal 0 #[.erased, .erased])
    | _ => throw "LeanSVM.log requires a compile-time String literal (zero heap allocation)"
  | ``LeanSVM.sysLog64 =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let r4 ← valToReg (vals.getD 4 .erased)
    emit (.syscall none "sol_log_64_" #[r0, r1, r2, r3, r4])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysLogComputeUnits =>
    emit (.syscall none "sol_log_compute_units_" #[])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysMemcpy =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    emit (.syscall none "sol_memcpy_" #[r0, r1, r2])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysMemset =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    emit (.syscall none "sol_memset_" #[r0, r1, r2])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysMemcmp =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    emit (.syscall none "sol_memcmp_" #[r0, r1, r2, r3])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysSha256 =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_sha256" #[r0, r1, r2])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysGetClock =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_get_clock_sysvar" #[r0])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysGetRent =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_get_rent_sysvar" #[r0])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysSetReturnData =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    emit (.syscall none "sol_set_return_data" #[r0, r1])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysInvokeSignedC =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let r4 ← valToReg (vals.getD 4 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_invoke_signed_c" #[r0, r1, r2, r3, r4])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysTryFindProgramAddress =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let r4 ← valToReg (vals.getD 4 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_try_find_program_address" #[r0, r1, r2, r3, r4])
    return some (.ctorVal 0 #[.reg res, .erased])

  -- === UInt64 Arithmetic & Bitwise ===
  | ``UInt64.add => some <$> lowerBinScalar .add64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.sub => some <$> lowerBinScalar .sub64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.mul => some <$> lowerBinScalar .mul64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.div => some <$> lowerDivModScalar .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.mod => some <$> lowerDivModScalar .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.land => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.lor  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.xor  => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.shiftLeft  => some <$> lowerBinScalar .lsh64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.shiftRight => some <$> lowerBinScalar .rsh64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.decEq | `UInt64.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.decLt | `UInt64.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.decLe | `UInt64.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === UInt32 Arithmetic & Bitwise ===
  | ``UInt32.add => some <$> lowerBinScalar .add32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.sub => some <$> lowerBinScalar .sub32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.mul => some <$> lowerBinScalar .mul32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.div => some <$> lowerDivModScalar .div32 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.mod => some <$> lowerDivModScalar .mod32 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.land => some <$> lowerBinScalar .and32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.lor  => some <$> lowerBinScalar .or32  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.xor  => some <$> lowerBinScalar .xor32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.shiftLeft  => some <$> lowerBinScalar .lsh32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.shiftRight => some <$> lowerBinScalar .rsh32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.decEq | `UInt32.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.decLt | `UInt32.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.decLe | `UInt32.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === UInt16 Arithmetic & Bitwise ===
  | ``UInt16.add => some <$> lowerBinScalar .add64 (some 0xFFFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.sub => some <$> lowerBinScalar .sub64 (some 0xFFFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.mul => some <$> lowerBinScalar .mul64 (some 0xFFFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.div => some <$> lowerDivModScalar .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.mod => some <$> lowerDivModScalar .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.land => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.lor  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.xor  => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.decEq | `UInt16.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.decLt | `UInt16.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.decLe | `UInt16.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === UInt8 Arithmetic & Bitwise ===
  | ``UInt8.add => some <$> lowerBinScalar .add64 (some 0xFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.sub => some <$> lowerBinScalar .sub64 (some 0xFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.mul => some <$> lowerBinScalar .mul64 (some 0xFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.div => some <$> lowerDivModScalar .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.mod => some <$> lowerDivModScalar .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.land => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.lor  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.xor  => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.decEq | `UInt8.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.decLt | `UInt8.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.decLe | `UInt8.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === Exact Lean `Nat` ops (overflow-checked `add`/`mul`, saturating `sub`, total `div`/`mod`) ===
  | ``Nat.add => some <$> lowerNatAdd (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.sub => some <$> lowerSaturatingSub (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.mul => some <$> lowerNatMul (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.div => some <$> lowerNatDivMod .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.mod => some <$> lowerNatDivMod .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.beq | ``Nat.decEq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.ble | ``Nat.decLe => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.blt | ``Nat.decLt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === Integer Width Conversions (Zero-cost widening; mask for modular `ofNat`; clamp for `ofNatTruncate`!) ===
  | ``UInt8.toUInt16 | ``UInt8.toUInt32 | ``UInt8.toUInt64 | ``UInt8.toNat
  | ``UInt16.toUInt32 | ``UInt16.toUInt64 | ``UInt16.toNat
  | ``UInt32.toUInt64 | ``UInt32.toNat
  | ``UInt64.toNat | ``UInt64.toUSize | ``USize.toUInt64 =>
    return some (vals.getD 0 .erased)
  | ``UInt64.ofNat =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt64))
    | v => return some v
  | ``UInt64.ofNatTruncate | ``UInt64.ofNatClamp =>
    match vals.getD 0 .erased with
    | .natLit n =>
      let clamped : UInt64 := if n >= 18446744073709551615 then 0xFFFFFFFFFFFFFFFF else n.toUInt64
      return some (.reg (← emitConst clamped))
    | v => return some (.reg (← valToReg v))
  | ``UInt32.ofNat | ``UInt64.toUInt32 =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt32.toUInt64))
    | v =>
      let r ← valToReg v
      let m ← emitConst 0xFFFFFFFF
      let dst ← freshVReg; emit (.binOp .and64 dst r m)
      return some (.reg dst)
  | ``UInt32.ofNatTruncate | ``UInt32.ofNatClamp =>
    some <$> lowerClampScalar (vals.getD 0 .erased) 0xFFFFFFFF
  | ``UInt16.ofNat | ``UInt64.toUInt16 | ``UInt32.toUInt16 =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt16.toUInt64))
    | v =>
      let r ← valToReg v
      let m ← emitConst 0xFFFF
      let dst ← freshVReg; emit (.binOp .and64 dst r m)
      return some (.reg dst)
  | ``UInt16.ofNatTruncate | ``UInt16.ofNatClamp =>
    some <$> lowerClampScalar (vals.getD 0 .erased) 0xFFFF
  | ``UInt8.ofNat | ``UInt64.toUInt8 | ``UInt32.toUInt8 | ``UInt16.toUInt8 =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt8.toUInt64))
    | v =>
      let r ← valToReg v
      let m ← emitConst 0xFF
      let dst ← freshVReg; emit (.binOp .and64 dst r m)
      return some (.reg dst)
  | ``UInt8.ofNatTruncate | ``UInt8.ofNatClamp =>
    some <$> lowerClampScalar (vals.getD 0 .erased) 0xFF

  -- === Boolean & Decidable Operations ===
  | ``Bool.true  => return some (.reg (← emitConst 1))
  | ``Bool.false => return some (.reg (← emitConst 0))
  | ``Bool.not =>
    let r ← valToReg (vals.getD 0 .erased)
    let dst ← freshVReg
    emit (.binImm .xor64 dst r 1)
    return some (.reg dst)
  | ``Bool.and => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Bool.or  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Bool.xor => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Bool.decEq | ``Bool.beq | ``instDecidableEqBool =>
    some <$> lowerCmpScalar .eq (nonErased.getD 0 .erased) (nonErased.getD 1 .erased)
  | ``Decidable.decide | ``instDecidableNot =>
    -- In mono LCNF, `Decidable` is represented as `Bool` (0 or 1)!
    if baseName == ``instDecidableNot then
      let r ← valToReg (nonErased.getD 0 .erased)
      let dst ← freshVReg
      emit (.binImm .xor64 dst r 1)
      return some (.reg dst)
    else
      return some (nonErased.getD 0 .erased)

  -- === Polymorphic BEq / bne helpers (incl. `bne._redArg`) ===
  | ``instBEqOfDecidableEq =>
    -- Propagate builtin scalar `DecidableEq` instances as `.fnRef` so `bne` can safely recognize them.
    let decArg := if isRedArg then vals.getD 0 .erased else vals.getD 1 .erased
    match decArg with
    | .fnRef nm => if isBuiltinScalarBEq nm then return some (.fnRef nm) else return none
    | _ => return none
  | ``bne =>
    -- ONLY lower `bne` directly to raw register `cmp .ne` when the `BEq` instance argument
    -- is provably a builtin scalar `BEq` instance! Custom `BEq` instances return `none` so
    -- `lowerCode` inlines `bne` and invokes the actual custom `BEq.beq` implementation.
    let instVal := if isRedArg then vals.getD 0 .erased else vals.getD 1 .erased
    let isBuiltin := match instVal with
      | .fnRef nm => isBuiltinScalarBEq nm
      | .structVal #[.fnRef nm] => isBuiltinScalarBEq nm
      | _ => false
    if !isBuiltin then return none
    let n := nonErased.size
    if n >= 2 then
      let lhs := nonErased[n - 2]!
      let rhs := nonErased[n - 1]!
      match lhs, rhs with
      | .reg _, .reg _ | .reg _, .natLit _ | .natLit _, .reg _ | .natLit _, .natLit _ =>
        some <$> lowerCmpScalar .ne lhs rhs
      | _, _ => return none
    else return none

  -- === Zero-cost Unit / PUnit / SvmState constructors ===
  | ``Unit.unit | ``PUnit.unit => return some .erased
  | ``LeanSVM.SvmState.mk => return some .erased

  | _ => return none

/-- Lower a `LetValue.const` call if it is a recognized Lean primitive or LeanSVM hardware intrinsic.
    Handles Lean LCNF `._redArg` arity-reduced variants safely (only lowering when all runtime
    arguments remain intact, and failing loudly instead of falling through to closure errors if
    LCNF dropped a runtime parameter from a hardware intrinsic).
    Returns `some val` if handled, or `none` if it should be inlined as a user/library declaration. -/
def tryLowerPrimitive (declName : Name) (vals : Array Val) : LowerM (Option Val) := do
  -- Filter out leading erased/type args where Lean polymorphic functions pass type args
  let nonErased := vals.filter (fun v => match v with | .erased => false | _ => true)
  let (baseName, isRedArg) := stripRedArg declName

  if isRedArg then
    if let some expectedArity := hardwareIntrinsicRuntimeArity? baseName then
      if nonErased.size < expectedArity then
        throw s!"hardware intrinsic '{baseName}' was arity-reduced to '{declName}' by Lean LCNF with dropped runtime parameter(s) (expected {expectedArity}, got {nonErased.size}); ensure its pure Lean model uses all runtime parameters"

  tryLowerPrimitiveBody baseName isRedArg vals nonErased

private def isScalarType (ty : Expr) : Bool :=
  match (peelForallTy ty).consumeMData.getAppFn with
  | .const n _ =>
    n == ``UInt64 || n == ``UInt32 || n == ``UInt16 || n == ``UInt8 || n == ``Bool || n == ``Nat
  | _ => false

private def isSvmStepUnitType (ty : Expr) : Bool :=
  let ret := peelForallTy ty
  match ret.getAppFn, ret.getAppArgs with
  | .const n _, #[arg] =>
    n == ``LeanSVM.SvmStep && (isErasedType arg)
  | _, _ => false

private def isSvmStepScalarOrUnitType (ty : Expr) : Bool :=
  let ret := peelForallTy ty
  match ret.getAppFn, ret.getAppArgs with
  | .const n _, #[arg] =>
    n == ``LeanSVM.SvmStep && (isErasedType arg || isScalarType arg)
  | _, _ => false

private def isSvmStepScalarType (ty : Expr) : Bool :=
  let ret := peelForallTy ty
  match ret.getAppFn, ret.getAppArgs with
  | .const n _, #[arg] =>
    n == ``LeanSVM.SvmStep && isScalarType arg
  | _, _ => false

private def isSvmStepType (ty : Expr) : Bool :=
  match (peelForallTy ty).getAppFn with
  | .const n _ => n == ``LeanSVM.SvmStep
  | _ => false

/-- Conservatively check whether `c` can transitively produce `SvmStep.err`.
    Fail-safe by default: returns `true` on `SvmStep.err`, `SolanaM.fail`, `SolanaM.require`,
    `sysInvokeSignedC`, unknown/external `SvmStep` functions, dynamic closure calls, or fuel
    exhaustion. Recurses into all called LCNF declarations so wrappers like
    `checkDexVaultAndMint` (which only call `checkTokenProg` / `requireKeyEq`) are ALWAYS
    classified as fallible! -/
private partial def codeMayFail (env : Environment) (c : Code .pure)
    (visited : Std.HashSet Name := {}) (fuel : Nat := 32) : Bool :=
  if fuel == 0 then true
  else match c with
  | .let d k =>
    let declMayFail : Bool :=
      match d.value with
      | .const n _ _ _ =>
        let (baseName, _) := stripRedArg n
        if baseName == ``LeanSVM.SvmStep.err || baseName == ``LeanSVM.SolanaM.fail ||
           baseName == ``LeanSVM.SolanaM.require || baseName == ``LeanSVM.sysInvokeSignedC ||
           baseName == ``LeanSVM.sysTryFindProgramAddress ||
           baseName == ``Nat.add || baseName == ``Nat.mul then
          true
        else if baseName == ``LeanSVM.SvmStep.ok || isCtor env baseName then
          false
        else if (hardwareIntrinsicRuntimeArity? baseName).isSome then
          false
        else if visited.contains n then
          false
        else
          match lookupDecl? env n with
          | some subDecl =>
            match subDecl.value with
            | .code subBody => codeMayFail env subBody (visited.insert n) (fuel - 1)
            | .extern _ => isSvmStepType subDecl.type
          | none =>
            match env.find? n with
            | some ci => isSvmStepType ci.type
            | none => true
      | .fvar _ args => !args.isEmpty
      | _ => false
    declMayFail || codeMayFail env k visited fuel
  | .jp d k => codeMayFail env d.value visited fuel || codeMayFail env k visited fuel
  | .fun d k _ => codeMayFail env d.value visited fuel || codeMayFail env k visited fuel
  | .cases cs => cs.alts.any fun a =>
    match a with
    | .alt _ _ body _ | .default body | .ctorAlt _ body _ => codeMayFail env body visited fuel
  | _ => false

private def shouldInlineSmallHelper (callCounts : Std.HashMap Name Nat) (n : Name) : Bool :=
  -- Small hot SDK helpers (`nextCursor`, `pubkeyEq`, `pubkeyCopy`) inline when used <= 4 times
  -- for maximum CU speed on tight programs, and outline when used > 4 times for tiny `.so` size!
  let isSmallHot :=
    n == `LeanSVM.AccountView.nextCursor ||
    n == `LeanSVM.pubkeyEq ||
    n == `LeanSVM.pubkeyCopy
  isSmallHot && callCounts.getD n 0 <= 4

private partial def countCodeCalls (env : Environment) (c : Code .pure)
    (counts : Std.HashMap Name Nat) (visited : Std.HashSet Name) (depth : Nat) :
    Std.HashMap Name Nat × Std.HashSet Name :=
  if depth == 0 then (counts, visited)
  else match c with
  | .let d k =>
    let (counts1, vis1) :=
      match d.value with
      | .const n _ _ _ =>
        let counts' := counts.insert n (counts.getD n 0 + 1)
        if !visited.contains n then
          let vis' := visited.insert n
          match lookupDecl? env n with
          | some decl =>
            match decl.value with
            | .code body => countCodeCalls env body counts' vis' (depth - 1)
            | .extern _ => (counts', vis')
          | none => (counts', vis')
        else (counts', visited)
      | _ => (counts, visited)
    countCodeCalls env k counts1 vis1 depth
  | .jp d k =>
    let (c1, v1) := countCodeCalls env d.value counts visited depth
    countCodeCalls env k c1 v1 depth
  | .fun d k _ =>
    let (c1, v1) := countCodeCalls env d.value counts visited depth
    countCodeCalls env k c1 v1 depth
  | .cases cs =>
    cs.alts.foldl (init := (counts, visited)) fun (accC, accV) a =>
      match a with
      | .alt _ _ body _ | .default body | .ctorAlt _ body _ =>
        countCodeCalls env body accC accV depth
  | _ => (counts, visited)

private partial def codeSize (c : Code .pure) : Nat :=
  match c with
  | .let _ k => 1 + codeSize k
  | .jp d k => 1 + codeSize d.value + codeSize k
  | .fun d k _ => 1 + codeSize d.value + codeSize k
  | .cases cs =>
    cs.alts.foldl (init := 1) fun acc a =>
      acc + match a with
        | .alt _ _ body _ | .default body | .ctorAlt _ body _ => codeSize body
  | _ => 1

private partial def containsSyscall (c : Code .pure) : Bool :=
  match c with
  | .let d k =>
    let hit := match d.value with
      | .const n _ _ _ =>
        let (baseName, _) := stripRedArg n
        baseName == ``LeanSVM.sysGetClock || baseName == ``LeanSVM.sysSha256 || baseName == ``LeanSVM.sysInvokeSignedC || baseName == ``LeanSVM.sysTryFindProgramAddress
      | _ => false
    hit || containsSyscall k
  | .jp d k => containsSyscall d.value || containsSyscall k
  | .fun d k _ => containsSyscall d.value || containsSyscall k
  | .cases cs => cs.alts.any fun a =>
    match a with
    | .alt _ _ body _ | .default body | .ctorAlt _ body _ => containsSyscall body
  | _ => false

/-- Smart compiler-driven outlining decision:
    Automatically outlines shared helpers (`calls >= 2 && (size >= 18 || containsSyscall)`)
    and large handlers (`size >= 48`) into 1-CU sBPF `call` frames WITHOUT `@[noinline]`! -/
private def shouldAutoOutline (env : Environment) (callCounts : Std.HashMap Name Nat) (d : Decl .pure) : Bool :=
  let n := d.name
  let ns := n.toString
  if shouldInlineSmallHelper callCounts n then false
  else if ns.startsWith "UInt" || ns.startsWith "Bool." || ns.startsWith "Nat." ||
          ns.startsWith "Decidable." || ns.startsWith "LeanSVM.raw" || ns.startsWith "LeanSVM.sys" ||
          ns.startsWith "LeanSVM.load" || ns.startsWith "LeanSVM.store" ||
          ns.startsWith "LeanSVM.checked" || ns.startsWith "LeanSVM.SolanaM." ||
          ns.startsWith "LeanSVM.stackAlloc" || ns.startsWith "LeanSVM.Input.parse" ||
          (ns.startsWith "LeanSVM.AccountView." && n != `LeanSVM.AccountView.nextCursor) then
    false
  else if Lean.Compiler.hasNoInlineAttribute env n ||
          Lean.Compiler.hasNoInlineAttribute env (stripRedArg n).1 ||
          ns.endsWith "div128Loop" || ns.endsWith "isqrt64" then
    true
  else
    match d.value with
    | .code body =>
      let sz := codeSize body
      let cnt := callCounts.getD n 0
      (cnt >= 5 && sz >= 12) || (cnt >= 2 && (sz >= 16 || containsSyscall body)) || sz >= 44
    | .extern _ => false

/-- Compute multi-register `ValLayout` for every parameter of `d` and the total flat `VReg` count.
    Returns `none` if any parameter has an unrepresentable type. -/
private def computeParamLayouts? (env : Environment) (d : Decl .pure) : Option (Array ValLayout × Nat) := Id.run do
  let mut layouts : Array ValLayout := #[]
  let mut totalRegs : Nat := 0
  for p in d.params do
    match computeLayout? env p.type with
    | some l =>
      layouts := layouts.push l
      totalRegs := totalRegs + l.width
    | none => return none
  return some (layouts, totalRegs)

private def isInfallibleSvmHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) =>
    if cnt > 12 then false
    else
      match d.value with
      | .code body => isSvmStepScalarType d.type && !codeMayFail env body
      | _ => false

private def isFallibleSvmHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) =>
    if cnt > 12 then false
    else
      match d.value with
      | .code body => isSvmStepScalarType d.type && codeMayFail env body
      | _ => false

private def isScalarHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) =>
    if cnt >= 1 && cnt <= 12 && isScalarType d.type then
      match d.value with
      | .code body => !codeMayFail env body
      | _ => false
    else false

private def isSvmUnitHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) => cnt <= 12 && isSvmStepUnitType d.type

private def liftUnpack {α : Type} (res : Except String α) : LowerM α :=
  match res with
  | .ok a => pure a
  | .error e => throw e

/-- Lower LCNF `Code .pure` into `SbfIR` blocks.
    `onReturn` handles `.return fvar` (either exiting the entrypoint or jumping to an inlined caller's continuation). -/
partial def lowerCode
    (code : Code .pure)
    (envMap : Std.HashMap FVarId Val)
    (jpMap : Std.HashMap FVarId JpInfo)
    (onReturn : Val → LowerM Unit)
    (fuel : Nat := 128)
    (isDirectEntryRet : Bool := false) : LowerM Unit := do
  if fuel == 0 then
    throw "inlining/lowering fuel exhausted (possible unbounded non-tail recursion)"
  let env := (← get).env

  match code with
  | .return fid =>
    let v := envMap.getD fid .erased
    onReturn v

  | .unreach _ =>
    setTerm .unreach

  | .let decl k =>
    let val ← match decl.value with
      | .erased => pure .erased
      | .lit litVal =>
        match litVal with
        | .nat n     => pure (.natLit n)
        | .uint8 v   => pure (.reg (← emitConst v.toUInt64))
        | .uint16 v  => pure (.reg (← emitConst v.toUInt64))
        | .uint32 v  => pure (.reg (← emitConst v.toUInt64))
        | .uint64 v  => pure (.reg (← emitConst v))
        | .usize v   => pure (.reg (← emitConst v))
        | .str s     =>
          let (off, len) ← internString s
          pure (.strLit off len)
      | .proj _ idx structFid _ =>
        match envMap.getD structFid .erased with
        | .structVal fields =>
          if h : idx < fields.size then pure fields[idx]
          else if isErasedType decl.type then pure .erased
          else throw s!"cannot project out-of-range field {idx} from structVal (size={fields.size})"
        | .ctorVal _ fields =>
          if h : idx < fields.size then pure fields[idx]
          else if isErasedType decl.type then pure .erased
          else throw s!"cannot project out-of-range field {idx} from ctorVal (size={fields.size})"
        | .dynCtor _ payloads ctorLayouts? =>
          if isErasedType decl.type then pure .erased
          else if let some cls := ctorLayouts? then
            if h1 : cls.size == 1 then
              let fls := cls[0]!
              if h2 : idx < fls.size then
                let (vals, _) ← liftUnpack (unpackListFromRegs fls.toList payloads 0)
                pure (vals.toArray[idx]!)
              else
                throw s!"cannot project out-of-range field {idx} from dynCtor layout (size={fls.size})"
            else if h : idx < payloads.size then
              -- Fallback for raw `.proj` on multi-ctor `dynCtor` (only sound for scalar field!)
              match computeLayout? env decl.type with
              | some .scalar | some .enumTag => pure (.reg payloads[idx])
              | some .erased => pure .erased
              | _ => throw s!"cannot project non-scalar field {idx} (type `{decl.type}`) directly from dynCtor"
            else
              throw s!"cannot project field {idx} from dynCtor (only {payloads.size} payload regs)"
          else if h : idx < payloads.size then
            match computeLayout? env decl.type with
            | some .scalar | some .enumTag => pure (.reg payloads[idx])
            | some .erased => pure .erased
            | _ => throw s!"cannot project non-scalar field {idx} (type `{decl.type}`) directly from untyped dynCtor"
          else
            throw s!"cannot project field {idx} from dynCtor (only {payloads.size} payload regs)"
        | .erased =>
          if isErasedType decl.type then pure .erased
          else throw s!"cannot project non-erased field {idx} (type `{decl.type}`) from erased value"
        | .reg r =>
          if isErasedType decl.type then pure .erased
          else if idx == 0 then
            match computeLayout? env decl.type with
            | some l =>
              if l.width <= 1 then pure (.reg r)
              else throw s!"cannot project multi-register field 0 (type `{decl.type}`, width={l.width}) from scalar reg v{r}"
            | none => throw s!"cannot project unrepresentable field 0 (type `{decl.type}`) from scalar reg v{r}"
          else throw s!"cannot project field {idx} from scalar register v{r}"
        | other => throw s!"cannot project field {idx} from {repr other}"
      | .fvar fid args =>
        if args.isEmpty then
          pure (envMap.getD fid .erased)
        else
          match envMap.getD fid .erased with
          | .fnRef fnName | .structVal #[.fnRef fnName] =>
            -- Static zero-allocation dispatch for known function references (e.g. custom `BEq` in `bne`)!
            lowerCode (.let { decl with value := .const fnName [] args } k) envMap jpMap onReturn (fuel - 1) isDirectEntryRet
            return ()
          | _ =>
            throw s!"dynamic closure call to fvar {fid.name} is not supported in zero-allocation sBPF"
      | .const declName _ args _ =>
        let argVals := args.map (lowerArg envMap)
        -- 0. Recognize 0-arg references to builtin scalar `BEq`/`DecidableEq` primitives as `.fnRef`
        if args.isEmpty && isBuiltinScalarBEq declName then
          pure (.fnRef declName)
        else
        -- 1. Check recognized primitives & hardware intrinsics first
        match ← tryLowerPrimitive declName argVals with
        | some v => pure v
        | none =>
          -- 2. Check if it is an inductive constructor (zero-heap SROA / unboxed ctorVal!)
          if isCtor env declName then
            let tag := getCtorIdx env declName
            -- Count how many constructors this inductive has
            let numCtors :=
              match env.find? declName with
              | some (.ctorInfo ci) =>
                match env.find? ci.induct with
                | some (.inductInfo ii) => ii.ctors.length
                | _ => 2
              | _ => 2
            -- Strip erased type-parameter prefix args of constructor (`ci.numParams`)
            let numParams :=
              match env.find? declName with
              | some (.ctorInfo ci) => ci.numParams
              | _ => 0
            let fields := argVals.extract numParams argVals.size
            if numCtors == 1 then
              pure (.structVal fields)
            else
              pure (.ctorVal tag fields)
          else
            -- 3. Check for tail-recursive self-call inside a recursive loop!
            let recLoop? := (← get).activeRecLoops.find? (fun e => e.1 == declName)
            match recLoop?, k with
            | some (_, loopBlk, _, paramLayouts), .return retFid =>
              if retFid == decl.fvarId then
                -- TAIL CALL! Jump straight back to `loopBlk` with multi-register flattened args (0 call, 0 stack!)
                let mut jmpArgs : Array VReg := #[]
                for idx in [0:paramLayouts.size] do
                  let v := argVals.getD idx .erased
                  jmpArgs := jmpArgs ++ (← packValToLayout v paramLayouts[idx]!)
                setTerm (.jmp loopBlk jmpArgs)
                return ()
              else
                throw s!"non-tail recursive call to {declName} is not supported in zero-stack sBPF"
            | some _, _ =>
              throw s!"non-tail recursive call to {declName} (continuation is not return)"
            | none, _ =>
              -- 4. Outline pure scalar or `SolanaM Unit` `@[noinline]` helpers as real sBPF internal functions (`call`)
              match lookupDecl? env declName with
              | some calleeDecl =>
                match calleeDecl.value with
                | .code calleeBody =>
                  -- 0-arg reference to a parameterized helper (e.g. `let _x := customBeq` inside a `BEq` instance):
                  -- bind as a static `.fnRef` instead of silently padding missing args with `.erased`!
                  if args.isEmpty && calleeDecl.params.size > 0 then
                    pure (.fnRef declName)
                  else
                  let cc := (← get).callCounts
                  let autoOut := shouldAutoOutline env cc calleeDecl
                  let isSvmUnit := isSvmUnitHelper env calleeDecl
                  let isInfallibleSvm := isInfallibleSvmHelper env calleeDecl
                  let isFallibleSvm := isFallibleSvmHelper env calleeDecl
                  let isScalar := isScalarHelper env calleeDecl
                  if autoOut && (isScalar || isSvmUnit || isInfallibleSvm || isFallibleSvm) then
                    let some (paramLayouts, numValArgs) := computeParamLayouts? env calleeDecl
                      | throw s!"outlined helper '{declName}' has unrepresentable parameter type"
                    let totalPassSlots := numValArgs + (if isFallibleSvm then 1 else 0)
                    let usesPack := totalPassSlots > 5
                    let packBytes := (totalPassSlots - 4) * 8
                    let retPackOff : Int16 := Int16.ofInt ((numValArgs - 4) * 8)
                    let fnLabel ← match (← get).outlinedNames.get? declName with
                      | some lbl => pure lbl
                      | none =>
                        let curSt ← get
                        let idx := curSt.nextHelperId
                        let lbl := s!"fn_{idx}_"
                        set { curSt with
                          nextHelperId := idx + 1
                          outlinedNames := curSt.outlinedNames.insert declName lbl
                        }
                        let savedBlocks := (← get).blocks
                        let savedCurBlk := (← get).curBlock
                        let savedNextVReg := (← get).nextVReg
                        let savedStack := (← get).stackAllocBytes
                        let savedRetSlot := (← get).callRetSlotOff?
                        let savedArgsPack := (← get).callArgsPack?
                        let savedLoops := (← get).activeRecLoops
                        modify fun st => { st with
                          blocks := #[], curBlock := 0, nextVReg := 0,
                          stackAllocBytes := 0, callRetSlotOff? := none,
                          callArgsPack? := none, activeRecLoops := []
                        }
                        let hEntryBlk ← newBlock #[]
                        switchBlock hEntryBlk
                        let mut hParams : Array VReg := #[]
                        let mut hValRegs : Array VReg := #[]
                        let mut packPtrReg? : Option VReg := none
                        if usesPack then
                          -- First 4 flat register slots arrive in `r1..r4`; `r5` is stack arg-pack pointer!
                          let directCnt := min numValArgs 4
                          for _ in [0:directCnt] do
                            let pr ← freshVReg
                            hParams := hParams.push pr
                            hValRegs := hValRegs.push pr
                          let packReg ← freshVReg
                          hParams := hParams.push packReg
                          packPtrReg? := some packReg
                          for slotIdx in [0:(numValArgs - directCnt)] do
                            let vr ← freshVReg
                            emit (.load .b8 vr packReg (Int16.ofInt (slotIdx * 8)))
                            hValRegs := hValRegs.push vr
                        else
                          for _ in [0:numValArgs] do
                            let pr ← freshVReg
                            hParams := hParams.push pr
                            hValRegs := hValRegs.push pr
                        -- Unpack flat `hValRegs` back into multi-register `Val`s for every parameter!
                        let mut hEnv : Std.HashMap FVarId Val := {}
                        let mut hPos : Nat := 0
                        for idx in [0:calleeDecl.params.size] do
                          let (pv, nextPos) ← liftUnpack (unpackValFromRegs paramLayouts[idx]! hValRegs hPos)
                          hEnv := hEnv.insert calleeDecl.params[idx]!.fvarId pv
                          hPos := nextPos
                        -- For fallible `SolanaM α` helpers, determine `(outPtrReg, outOff)`!
                        let outPtrInfo? : Option (VReg × Int16) ← if isFallibleSvm then
                            match packPtrReg? with
                            | some pr => pure (some (pr, retPackOff))
                            | none =>
                              let op ← freshVReg
                              hParams := hParams.push op
                              pure (some (op, 0))
                          else pure none
                        let helperRet : Val → LowerM Unit :=
                          if isSvmUnit then lowerEntryReturn
                          else if isInfallibleSvm then fun rv => do
                            let r ← extractLoopVal rv
                            setTerm (.ret r)
                          else if let some (outPtrReg, outOff) := outPtrInfo? then fun rv => do
                            match rv with
                            | .ctorVal 0 fields =>
                              let vr ← valToReg (fields.getD 0 .erased)
                              emit (.store .b8 outPtrReg outOff vr)
                              let z ← emitConst 0
                              setTerm (.ret z)
                            | .ctorVal 1 fields =>
                              let er ← valToReg (fields.getD 0 .erased)
                              setTerm (.ret er)
                            | .dynCtor tag payloads _ =>
                              if h : 0 < payloads.size then
                                let okB ← newBlock
                                let errB ← newBlock
                                setTerm (.brCmpImm .eq tag 0 okB #[] errB #[])
                                switchBlock okB
                                emit (.store .b8 outPtrReg outOff payloads[0])
                                let z ← emitConst 0
                                setTerm (.ret z)
                                switchBlock errB
                                setTerm (.ret payloads[0])
                              else
                                throw s!"fallible outlined helper '{declName}' dynamic SvmStep missing payload register"
                            | other =>
                              let vr ← valToReg other
                              emit (.store .b8 outPtrReg outOff vr)
                              let z ← emitConst 0
                              setTerm (.ret z)
                          else fun rv => do let r ← valToReg rv; setTerm (.ret r)
                        if containsConst calleeBody declName then
                          let mut loopParams : Array VReg := #[]
                          for _ in [0:numValArgs] do
                            loopParams := loopParams.push (← freshVReg)
                          let mut loopEnv : Std.HashMap FVarId Val := {}
                          let mut lPos : Nat := 0
                          for idx in [0:calleeDecl.params.size] do
                            let (pv, nextPos) ← liftUnpack (unpackValFromRegs paramLayouts[idx]! loopParams lPos)
                            loopEnv := loopEnv.insert calleeDecl.params[idx]!.fvarId pv
                            lPos := nextPos
                          let lBlk ← newBlock loopParams
                          setTerm (.jmp lBlk hValRegs)
                          switchBlock lBlk
                          modify fun st => { st with activeRecLoops := [(declName, lBlk, loopParams, paramLayouts)] }
                          lowerCode calleeBody loopEnv {} helperRet (fuel - 1) isSvmUnit
                        else
                          lowerCode calleeBody hEnv {} helperRet (fuel - 1) isSvmUnit
                        let hSt ← get
                        let helperFunc : Func := {
                          name := declName.toString
                          labelPrefix := lbl
                          isEntry := false
                          params := hParams
                          blocks := hSt.blocks
                          stackAllocBytes := hSt.stackAllocBytes
                          nextVReg := hSt.nextVReg
                        }
                        modify fun st => { st with
                          blocks := savedBlocks
                          curBlock := savedCurBlk
                          nextVReg := savedNextVReg
                          stackAllocBytes := savedStack
                          callRetSlotOff? := savedRetSlot
                          callArgsPack? := savedArgsPack
                          activeRecLoops := savedLoops
                          outlinedHelpers := st.outlinedHelpers.push helperFunc
                        }
                        pure lbl
                    let mut callArgs : Array VReg := #[]
                    for idx in [0:calleeDecl.params.size] do
                      callArgs := callArgs ++ (← packValToLayout (argVals.getD idx .erased) paramLayouts[idx]!)
                    let (passArgs, outSlotOff?) : Array VReg × Option Int16 ←
                      if usesPack then
                        let (packPtrReg, packBaseOff) ← getOrAllocArgsPack packBytes
                        for idx in [4:callArgs.size] do
                          let sOff := Int16.ofInt (packBaseOff.toInt + ((idx - 4) * 8 : Int))
                          emit (.storeStack .b8 sOff callArgs[idx]!)
                        let regArgs := #[callArgs[0]!, callArgs[1]!, callArgs[2]!, callArgs[3]!, packPtrReg]
                        let rOff? := if isFallibleSvm then some (Int16.ofInt (packBaseOff.toInt + retPackOff.toInt)) else none
                        pure (regArgs, rOff?)
                      else if isFallibleSvm then
                        let (outPtrReg, outOff) ← getOrAllocCallRetSlot
                        pure (callArgs.push outPtrReg, some outOff)
                      else
                        pure (callArgs, none)
                    if isSvmUnit && !codeMayFail env calleeBody then
                      -- Transitively-verified infallible `SolanaM Unit` helper: 1-instruction `call`, ZERO error check!
                      emit (.call none fnLabel passArgs)
                      pure (.ctorVal 0 #[.erased, .erased])
                    else if isFallibleSvm then
                      -- Fallible `SolanaM α` helper: check `r0 == 0`, load result from stack out-slot!
                      let outSlotOff := outSlotOff?.getD 0
                      let resReg ← freshVReg
                      emit (.call (some resReg) fnLabel passArgs)
                      let okBlk ← newBlock #[]
                      let errBlk ← newBlock #[]
                      setTerm (.brCmpImm .eq resReg 0 okBlk #[] errBlk #[])
                      switchBlock errBlk
                      let envErr := envMap.insert decl.fvarId (.ctorVal 1 #[.reg resReg, .erased])
                      lowerCode k envErr jpMap onReturn fuel isDirectEntryRet
                      switchBlock okBlk
                      let valReg ← freshVReg
                      emit (.loadStack .b8 valReg outSlotOff)
                      let envOk := envMap.insert decl.fvarId (.ctorVal 0 #[.reg valReg, .erased])
                      lowerCode k envOk jpMap onReturn fuel isDirectEntryRet
                      return ()
                    else
                    let resReg ← freshVReg
                    emit (.call (some resReg) fnLabel passArgs)
                    if isSvmUnit then
                      let isTailRet := match k with | .return retFid => retFid == decl.fvarId | _ => false
                      if isTailRet && isDirectEntryRet then
                        setTerm (.ret resReg)
                        return ()
                      else
                        let okBlk ← newBlock #[]
                        let errBlk ← newBlock #[]
                        setTerm (.brCmpImm .eq resReg 0 okBlk #[] errBlk #[])
                        switchBlock errBlk
                        let envErr := envMap.insert decl.fvarId (.ctorVal 1 #[.reg resReg, .erased])
                        lowerCode k envErr jpMap onReturn fuel isDirectEntryRet
                        switchBlock okBlk
                        let envOk := envMap.insert decl.fvarId (.ctorVal 0 #[.erased, .erased])
                        lowerCode k envOk jpMap onReturn fuel isDirectEntryRet
                        return ()
                    else if isInfallibleSvm then
                      pure (.ctorVal 0 #[.reg resReg, .erased])
                    else
                      pure (.reg resReg)
                  else
                  -- Check if `calleeDecl` is self-recursive (e.g. `LeanSVM.Input.skipAccounts`)
                  let isSelfRec := containsConst calleeBody declName
                  if isSelfRec then
                    -- Lower recursive helper as a tight in-place loop with full multi-register layouts!
                    let mut pRegs : Array VReg := #[]
                    let mut pLayouts : Array ValLayout := #[]
                    let mut initArgs : Array VReg := #[]
                    let mut calleeEnv : Std.HashMap FVarId Val := {}
                    for idx in [0:calleeDecl.params.size] do
                      let p := calleeDecl.params[idx]!
                      let av := argVals.getD idx .erased
                      let layout ←
                        if isErasedType p.type || p.type.isSort then pure ValLayout.erased
                        else requireLayout env p.type s!"recursive loop '{declName}' parameter '{p.binderName}'"
                      pLayouts := pLayouts.push layout
                      let packed ← packValToLayout av layout
                      initArgs := initArgs ++ packed
                      let mut paramVRegs : Array VReg := #[]
                      for _ in [0:layout.width] do
                        let pr ← freshVReg
                        pRegs := pRegs.push pr
                        paramVRegs := paramVRegs.push pr
                      let (pv, _) ← liftUnpack (unpackValFromRegs layout paramVRegs 0)
                      calleeEnv := calleeEnv.insert p.fvarId pv
                    let loopBlk ← newBlock pRegs
                    setTerm (.jmp loopBlk initArgs)
                    switchBlock loopBlk
                    -- Push active loop onto stack & lower body; if continuation `k` is trivial `return decl.fvarId`,
                    -- forward directly to `onReturn`! Otherwise join using exact `retLayout`!
                    modify fun st => { st with activeRecLoops := (declName, loopBlk, pRegs, pLayouts) :: st.activeRecLoops }
                    let isDirectTailRet := match k with | .return retFid => retFid == decl.fvarId | _ => false
                    if isDirectTailRet then
                      lowerCode calleeBody calleeEnv {} onReturn (fuel - 1) isDirectEntryRet
                      modify fun st => { st with activeRecLoops := st.activeRecLoops.tail! }
                      return ()
                    else
                      -- Loop produces a value consumed by continuation `k` (e.g. `let after ← skipAccounts ...; ...`)
                      let retTy := peelForallTy calleeDecl.type
                      let retLayout ← requireLayout env retTy s!"recursive loop '{declName}' return value"
                      let mut afterRegs : Array VReg := #[]
                      for _ in [0:retLayout.width] do
                        afterRegs := afterRegs.push (← freshVReg)
                      let afterBlk ← newBlock afterRegs
                      lowerCode calleeBody calleeEnv {} (fun rv => do
                        let packed ← packValToLayout rv retLayout
                        setTerm (.jmp afterBlk packed)) (fuel - 1) false
                      modify fun st => { st with activeRecLoops := st.activeRecLoops.tail! }
                      switchBlock afterBlk
                      let (retVal, _) ← liftUnpack (unpackValFromRegs retLayout afterRegs 0)
                      let envMap' := envMap.insert decl.fvarId retVal
                      lowerCode k envMap' jpMap onReturn (fuel - 1) isDirectEntryRet
                      return ()
                  else
                    -- Non-recursive helper: inline with join-point continuation (prevents O(2^N) code blowup!)
                    let mut calleeEnv : Std.HashMap FVarId Val := {}
                    for idx in [0:calleeDecl.params.size] do
                      let p := calleeDecl.params[idx]!
                      calleeEnv := calleeEnv.insert p.fvarId (argVals.getD idx .erased)
                    let isTailRet := match k with | .return retFid => retFid == decl.fvarId | _ => false
                    if isTailRet then
                      lowerCode calleeBody calleeEnv {} onReturn (fuel - 1) isDirectEntryRet
                      return ()
                    else
                      let retTy := peelForallTy calleeDecl.type
                      let joinLayout? : Option ValLayout :=
                        if isSvmStepScalarOrUnitType calleeDecl.type then
                          computeLayout? env retTy
                        else if codeSize calleeBody > 4 then
                          match computeLayout? env retTy with
                          | some l =>
                            -- Join scalars, enums, taggedSums (`Option`/`Except`/`SvmStep`), and small structs
                            if l.width <= 8 then
                              match l with
                              | .struct _ => if isScalarType retTy then some l else none
                              | _ => some l
                            else none
                          | none => none
                        else none
                      match joinLayout? with
                      | some retLayout =>
                        -- Join all return paths of `calleeBody` into a single `afterBlk(afterRegs)`
                        -- so continuation `k` is lowered EXACTLY ONCE (O(N) instead of O(2^N))!
                        let mut afterRegs : Array VReg := #[]
                        for _ in [0:retLayout.width] do
                          afterRegs := afterRegs.push (← freshVReg)
                        let afterBlk ← newBlock afterRegs
                        lowerCode calleeBody calleeEnv {} (fun rv => do
                          let packed ← packValToLayout rv retLayout
                          setTerm (.jmp afterBlk packed)) (fuel - 1) false
                        switchBlock afterBlk
                        let (retVal, _) ← liftUnpack (unpackValFromRegs retLayout afterRegs 0)
                        let envMap' := envMap.insert decl.fvarId retVal
                        lowerCode k envMap' jpMap onReturn fuel isDirectEntryRet
                        return ()
                      | none =>
                        -- Compound struct-returning helper (e.g. `Input.parse*`): CPS inline so SROA eliminates struct!
                        lowerCode calleeBody calleeEnv {} (fun rv => do
                          let envMap' := envMap.insert decl.fvarId rv
                          lowerCode k envMap' jpMap onReturn fuel isDirectEntryRet) (fuel - 1) false
                        return ()
                | .extern _ =>
                  throw s!"unsupported external Lean declaration in sBPF program: {declName}"
              | none =>
                throw s!"declaration not found in LCNF environment: {declName}"
    let envMap' := envMap.insert decl.fvarId val
    lowerCode k envMap' jpMap onReturn fuel isDirectEntryRet

  | .fun _ _ _ =>
    throw "local closures (`Code.fun`) are not supported in zero-allocation sBPF; mark helpers `@[inline]` or top-level"

  | .jp jpDecl k =>
    -- Lower join point `jpDecl` as a first-class SSA basic block with multi-register block parameters!
    let mut pRegs : Array VReg := #[]
    let mut pLayouts : Array ValLayout := #[]
    let mut jpEnv := envMap
    for p in jpDecl.params do
      let layout ←
        if isErasedType p.type || p.type.isSort then pure ValLayout.erased
        else requireLayout env p.type s!"join point '{jpDecl.binderName}' parameter '{p.binderName}'"
      pLayouts := pLayouts.push layout
      let mut paramVRegs : Array VReg := #[]
      for _ in [0:layout.width] do
        let pr ← freshVReg
        pRegs := pRegs.push pr
        paramVRegs := paramVRegs.push pr
      let (pv, _) ← liftUnpack (unpackValFromRegs layout paramVRegs 0)
      jpEnv := jpEnv.insert p.fvarId pv
    let jpBlk ← newBlock pRegs
    let jpMap' := jpMap.insert jpDecl.fvarId { blockId := jpBlk, paramRegs := pRegs, paramLayouts := pLayouts }
    -- Lower `k` first so all incoming `jmp jpBlk args` edges exist before lowering `jpDecl.value`!
    lowerCode k envMap jpMap' onReturn (fuel - 1) isDirectEntryRet
    let savedBlk := (← get).curBlock
    switchBlock jpBlk
    lowerCode jpDecl.value jpEnv jpMap onReturn (fuel - 1) isDirectEntryRet
    switchBlock savedBlk

  | .jmp fid args =>
    match jpMap.get? fid with
    | some jp =>
      let mut jmpRegs : Array VReg := #[]
      for idx in [0:jp.paramLayouts.size] do
        let av := lowerArg envMap (args.getD idx .erased)
        jmpRegs := jmpRegs ++ (← packValToLayout av jp.paramLayouts[idx]!)
      setTerm (.jmp jp.blockId jmpRegs)
    | none => throw s!"undefined join point fvar: {fid.name}"

  | .cases cs =>
    let discrVal := envMap.getD cs.discr .erased
    -- Helper to lower a chosen `Alt .pure` binding its constructor fields strictly (never silently zeroing!)
    let lowerAlt (alt : Alt .pure) (fields : Array Val) : LowerM Unit := do
      match alt with
      | .alt ctorName params body _ =>
        let mut e := envMap
        for idx in [0:params.size] do
          if h : idx < fields.size then
            e := e.insert params[idx]!.fvarId fields[idx]
          else if isErasedType params[idx]!.type then
            e := e.insert params[idx]!.fvarId .erased
          else
            throw s!"cannot unpack non-erased field '{params[idx]!.binderName}' (idx {idx}) of constructor '{ctorName}' (only {fields.size} field(s) available)"
        lowerCode body e jpMap onReturn (fuel - 1) isDirectEntryRet
      | .default body =>
        lowerCode body envMap jpMap onReturn (fuel - 1) isDirectEntryRet
      | .ctorAlt _ body _ =>
        lowerCode body envMap jpMap onReturn (fuel - 1) isDirectEntryRet

    match discrVal with
    -- Case 1: Compile-time known constructor (ZERO instructions emitted! Folded completely!)
    | .ctorVal knownTag fields =>
      let matched? := cs.alts.find? fun alt =>
        match alt with
        | .alt ctorName _ _ _ => getCtorIdx env ctorName == knownTag
        | .default _ => false
        | .ctorAlt info _ _ => info.cidx == knownTag
      match matched? with
      | some alt => lowerAlt alt fields
      | none =>
        match cs.alts.find? (fun a => match a with | .default _ => true | _ => false) with
        | some dflt => lowerAlt dflt #[]
        | none => setTerm .unreach

    -- Case 2: Compile-time known 1-constructor struct (ZERO instructions!)
    | .structVal fields =>
      if cs.alts.size > 0 then lowerAlt cs.alts[0]! fields
      else setTerm .unreach

    -- Case 3: Dynamic tagged constructor (e.g. `SvmStep`, `Option`, `Except` across a join/loop/call!)
    | .dynCtor tagReg payloads ctorLayouts? =>
      lowerSwitch tagReg payloads ctorLayouts? cs.alts envMap jpMap onReturn (fuel - 1) isDirectEntryRet

    -- Case 4: Dynamic scalar (`Bool`, `UInt8/64`, payload-free enum tag)
    | .reg tagReg =>
      lowerSwitch tagReg #[] none cs.alts envMap jpMap onReturn (fuel - 1) isDirectEntryRet

    | .natLit n =>
      let r ← emitCheckedNatLit n
      lowerSwitch r #[] none cs.alts envMap jpMap onReturn (fuel - 1) isDirectEntryRet

    | .erased =>
      if cs.alts.size > 0 then lowerAlt cs.alts[0]! #[]
      else setTerm .unreach

    | other => throw s!"cannot branch on value: {repr other}"

where
  containsConst (c : Code .pure) (target : Name) : Bool :=
    match c with
    | .let d k =>
      let hit := match d.value with | .const n _ _ _ => n == target | _ => false
      hit || containsConst k target
    | .jp d k => containsConst d.value target || containsConst k target
    | .fun d k _ => containsConst d.value target || containsConst k target
    | .cases cs => cs.alts.any fun a =>
      match a with
      | .alt _ _ body _ | .default body | .ctorAlt _ body _ => containsConst body target
    | _ => false

  extractLoopVal (v : Val) : LowerM VReg :=
    match v with
    | .ctorVal _ fields => valToReg (fields.getD 0 .erased)
    | .dynCtor _ ps _ =>
      if h : 0 < ps.size then return ps[0]
      else throw "infallible SvmStep helper dynamic return missing payload register"
    | other => valToReg other

  lowerSwitch (tagReg : VReg) (payloadRegs : Array VReg)
      (ctorLayouts? : Option (Array (Array ValLayout))) (alts : Array (Alt .pure))
      (envMap : Std.HashMap FVarId Val) (jpMap : Std.HashMap FVarId JpInfo)
      (onReturn : Val → LowerM Unit) (fuel : Nat) (isDirectEntryRet : Bool) : LowerM Unit := do
    let env := (← get).env
    -- Separate explicit constructor alternatives from optional default
    let mut explicit : Array (Nat × Alt .pure) := #[]
    let mut default? : Option (Alt .pure) := none
    for a in alts do
      match a with
      | .alt ctorName _ _ _ => explicit := explicit.push (getCtorIdx env ctorName, a)
      | .ctorAlt info _ _   => explicit := explicit.push (info.cidx, a)
      | .default _          => default? := some a

    let lowerOne (alt : Alt .pure) : LowerM Unit := do
      match alt with
      | .alt ctorName params body _ =>
        let cidx := getCtorIdx env ctorName
        let mut m := envMap
        match ctorLayouts? with
        | some cls =>
          if hC : cidx < cls.size then
            let fls := cls[cidx]
            let mut pos := 0
            for idx in [0:params.size] do
              if hF : idx < fls.size then
                let (fv, nextPos) ← liftUnpack (unpackValFromRegs fls[idx] payloadRegs pos)
                m := m.insert params[idx]!.fvarId fv
                pos := nextPos
              else if isErasedType params[idx]!.type then
                m := m.insert params[idx]!.fvarId .erased
              else
                throw s!"constructor '{ctorName}' expects non-erased field '{params[idx]!.binderName}' (idx {idx}) missing from layout"
          else
            throw s!"constructor '{ctorName}' (tag={cidx}) out of range for taggedSum layout ({cls.size} ctors)"
        | none =>
          for idx in [0:params.size] do
            if hP : idx < payloadRegs.size then
              match computeLayout? env params[idx]!.type with
              | some .erased => m := m.insert params[idx]!.fvarId .erased
              | some .scalar | some .enumTag => m := m.insert params[idx]!.fvarId (.reg payloadRegs[idx])
              | _ =>
                throw s!"cannot unpack non-scalar field '{params[idx]!.binderName}' (type `{params[idx]!.type}`) of '{ctorName}' without layout metadata"
            else if isErasedType params[idx]!.type then
              m := m.insert params[idx]!.fvarId .erased
            else
              throw s!"cannot unpack non-erased field '{params[idx]!.binderName}' (idx {idx}, type `{params[idx]!.type}`) of '{ctorName}' from scalar/payload-free value"
        lowerCode body m jpMap onReturn fuel isDirectEntryRet
      | .default body | .ctorAlt _ body _ =>
        lowerCode body envMap jpMap onReturn fuel isDirectEntryRet

    if explicit.isEmpty then
      match default? with
      | some d => lowerOne d
      | none => setTerm .unreach
    else if explicit.size == 1 && default?.isNone then
      lowerOne explicit[0]!.2
    else if explicit.size == 2 && default?.isNone then
      -- Fast 2-way branch (e.g., `Bool` or `SvmStep`) with scoped stack high-water-mark reuse!
      let (tag0, alt0) := explicit[0]!
      let (_, alt1) := explicit[1]!
      let savedStack := (← get).stackAllocBytes
      let savedRetSlot := (← get).callRetSlotOff?
      let savedArgsPack := (← get).callArgsPack?
      let blk0 ← newBlock
      let blk1 ← newBlock
      setTerm (.brCmpImm .eq tagReg (Int32.ofInt tag0) blk0 #[] blk1 #[])
      switchBlock blk0
      lowerOne alt0
      let stack0 := (← get).stackAllocBytes
      modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack }
      switchBlock blk1
      lowerOne alt1
      let stack1 := (← get).stackAllocBytes
      modify fun st => { st with stackAllocBytes := max stack0 stack1, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack }
    else
      -- Multi-way switch chain with scoped stack reuse across mutually exclusive arms!
      let savedStack := (← get).stackAllocBytes
      let savedRetSlot := (← get).callRetSlotOff?
      let savedArgsPack := (← get).callArgsPack?
      let mut maxStack := savedStack
      let mut curIdx := 0
      while curIdx < explicit.size do
        let (tagI, altI) := explicit[curIdx]!
        let isLast := curIdx + 1 == explicit.size && default?.isNone
        if isLast then
          modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack }
          lowerOne altI
          maxStack := max maxStack (← get).stackAllocBytes
        else
          let hitBlk ← newBlock
          let nextBlk ← newBlock
          setTerm (.brCmpImm .eq tagReg (Int32.ofInt tagI) hitBlk #[] nextBlk #[])
          switchBlock hitBlk
          modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack }
          lowerOne altI
          maxStack := max maxStack (← get).stackAllocBytes
          switchBlock nextBlk
        curIdx := curIdx + 1
      if let some d := default? then
        modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack }
        lowerOne d
        maxStack := max maxStack (← get).stackAllocBytes
      modify fun st => { st with stackAllocBytes := maxStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack }

/-- Lower a top-level Lean 4 Solana entrypoint declaration (`input : Ptr → SolanaM Unit` or `Ptr → UInt64`)
    from its monomorphic LCNF into an unoptimized `SbfIR.Program`. -/
def lowerEntrypoint (env : Environment) (entryName : Name) : Except String Program := do
  let some decl := lookupDecl? env entryName
    | throw s!"entrypoint declaration '{entryName}' not found in LCNF environment (ensure module is built and imported)"
  let body ← match decl.value with
    | .code c => pure c
    | .extern _ => throw s!"entrypoint '{entryName}' is extern and has no Lean body"

  let action : LowerM Func := do
    let entryBlk ← newBlock #[]
    switchBlock entryBlk
    -- Bind entrypoint parameters: param 0 is `input : Ptr` (in sBPF `r1`), param 1 (if `SolanaM`) is erased `SvmState`!
    let mut envMap : Std.HashMap FVarId Val := {}
    let mut irParams : Array VReg := #[]
    for idx in [0:decl.params.size] do
      let p := decl.params[idx]!
      if idx == 0 && !isErasedType p.type then
        if computeLayout? env p.type != some .scalar then
          throw s!"Solana entrypoint '{entryName}' parameter '{p.binderName}' must be a scalar `Ptr` (got `{p.type}`)"
        let r ← freshVReg
        irParams := irParams.push r
        envMap := envMap.insert p.fvarId (.reg r)
      else if isErasedType p.type then
        envMap := envMap.insert p.fvarId .erased
      else
        throw s!"Solana entrypoint '{entryName}' has unexpected extra parameter '{p.binderName}' (expected `(input : Ptr) : SolanaM Unit` or `(input : Ptr) : UInt64`)"
    lowerCode body envMap {} lowerEntryReturn 100000 true
    let st ← get
    return {
      name := entryName.toString
      params := irParams
      blocks := st.blocks
      stackAllocBytes := st.stackAllocBytes
      nextVReg := st.nextVReg
    }

  let (counts, _) := countCodeCalls env body {} {} 16
  let initState : LowerState := { env, callCounts := counts }
  match action.run initState with
  | .ok (fn, finalSt) =>
    return { entry := fn, helpers := finalSt.outlinedHelpers, rodata := finalSt.rodata.bytes }
  | .error e => .error e

end LeanSVM.Compiler
