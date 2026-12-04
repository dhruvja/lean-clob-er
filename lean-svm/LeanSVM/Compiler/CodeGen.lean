/-
  LeanSVM.Compiler.CodeGen
  Direct SbfIR → Solana sBPF machine instruction generator.
  Handles:
  - Zero-overhead register-to-register execution when `spillCount == 0`
  - Immediate stores (`stdw`/`stw`/`sth`/`stb`) and direct `r10` stack accesses
  - Commutative 2-address operand swapping (turns 3-insn `mov+op+mov` into 1-insn `op`!)
  - Multi-parameter internal sBPF functions (`call local_fn`, `r1..r5 -> r0`)
  - Clobber-free spill reload/store via `(r0, r5)` when spills occur
  - Cycle-safe parallel edge moves for SSA block parameters
  - Fallthrough branch layout + final sBPF peephole pass
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.RegAlloc
import LeanSVM.SBPF.ISA
import LeanSVM.SBPF.Peephole

namespace LeanSVM.Compiler

open LeanSVM.SBPF

private def blkLabel (f : Func) (id : BlockId) : String :=
  if id == 0 then
    if f.isEntry then "entrypoint" else f.labelPrefix
  else
    s!"{f.labelPrefix}bb{id}"

def getLoc (alloc : AllocResult) (v : VReg) : Loc :=
  alloc.locs.getD v (.reg Reg.r0)

/-- Emit a 64-bit constant into `dst` using the shortest sBPF encoding (`mov64`, `mov32`, or `lddw`). -/
def emitConst64 (dst : Reg) (val : UInt64) (out : Array Insn) : Array Insn :=
  match fitsInt32 val with
  | some i32 => out.push (.alu64Imm .mov dst i32)
  | none =>
    match fitsUInt32 val with
    | some i32 => out.push (.alu32Imm .mov dst i32)
    | none => out.push (.lddw dst val)

/-- Load `v` into a physical register (no instruction if already in a register). -/
def loadVReg (alloc : AllocResult) (v : VReg) (scratch : Reg) (out : Array Insn) :
    Reg × Array Insn :=
  match getLoc alloc v with
  | .reg r => (r, out)
  | .stack off => (scratch, out.push (.ldx .b8 scratch Reg.r10 off))
  | .imm val => (scratch, emitConst64 scratch val out)

/-- Store result register `src` into `v`'s allocated location. -/
def storeVReg (alloc : AllocResult) (v : VReg) (src : Reg) (out : Array Insn) : Array Insn :=
  match getLoc alloc v with
  | .reg r => if r == src then out else out.push (.alu64Reg .mov r src)
  | .stack off => out.push (.stx .b8 Reg.r10 src off)
  | .imm _ => out

/-- Emit one single `Loc := Loc` move instruction sequence using `memTmp` for stack-to-stack
    and wide immediate-to-stack copies. -/
def emitSingleLocMove (dst src : Loc) (memTmp : Reg) (out : Array Insn) : Array Insn :=
  match dst, src with
  | .reg dr, .reg sr     => out.push (.alu64Reg .mov dr sr)
  | .reg dr, .stack soff => out.push (.ldx .b8 dr Reg.r10 soff)
  | .reg dr, .imm val    => emitConst64 dr val out
  | .stack doff, .reg sr => out.push (.stx .b8 Reg.r10 sr doff)
  | .stack doff, .stack soff =>
    out.push (.ldx .b8 memTmp Reg.r10 soff) |>.push (.stx .b8 Reg.r10 memTmp doff)
  | .stack doff, .imm val =>
    match fitsInt32 val with
    | some i32 => out.push (.stImm .b8 Reg.r10 doff i32)
    | none => emitConst64 memTmp val out |>.push (.stx .b8 Reg.r10 memTmp doff)
  | .imm _, _ => out

/-- Structurally recursive core of cycle-safe parallel location moves (total and kernel-transparent). -/
def emitParallelLocMovesLoop : Nat → Array (Loc × Loc) → Reg → Reg → Array Insn → Array Insn
  | 0, _, _, _, acc => acc
  | fuel + 1, pending, cycleTmp, memTmp, acc =>
    if pending.isEmpty then acc
    else
      match pending.findIdx? (fun m => !pending.any (fun p => p.2 == m.1)) with
      | some idx =>
        let (dst, src) := pending[idx]!
        let pending' := pending.eraseIdx! idx
        let acc' := emitSingleLocMove dst src memTmp acc
        emitParallelLocMovesLoop fuel pending' cycleTmp memTmp acc'
      | none =>
        let (dst, src) := pending[0]!
        let pending0 := pending.eraseIdx! 0
        let acc1 := match dst with
          | .reg dr => acc.push (.alu64Reg .mov cycleTmp dr)
          | .stack doff => acc.push (.ldx .b8 cycleTmp Reg.r10 doff)
          | .imm _ => acc
        let pending' := pending0.map (fun p => if p.2 == dst then (p.1, .reg cycleTmp) else p)
        let acc2 := emitSingleLocMove dst src memTmp acc1
        emitParallelLocMovesLoop fuel pending' cycleTmp memTmp acc2

/-- Emit cycle-safe parallel register/stack moves: `dsts[i] := srcs[i]`.
    `cycleTmp` (`r0`) breaks pure cycles; `memTmp` (`r5`, reserved whenever spills occur)
    handles stack-to-stack copies so `cycleTmp` is NEVER clobbered! -/
def emitParallelLocMoves (moves : Array (Loc × Loc)) (cycleTmp : Reg) (memTmp : Reg := Reg.r5)
    (out : Array Insn) : Array Insn :=
  let pending := moves.filter (fun p => p.1 != p.2)
  emitParallelLocMovesLoop (pending.size * 4 + 16) pending cycleTmp memTmp out

/-- Check whether an edge's block-parameter moves are all 0-instruction no-ops. -/
private def isNoopEdge (alloc : AllocResult) (blkMap : Std.HashMap BlockId Block)
    (target : BlockId) (args : Array VReg) : Bool :=
  match blkMap.get? target with
  | none => true
  | some tgtBlk => Id.run do
    let n := min tgtBlk.params.size args.size
    for i in [0:n] do
      if getLoc alloc tgtBlk.params[i]! != getLoc alloc args[i]! then
        return false
    return true

/-- Emit block-parameter edge moves from `args` into `targetBlock.params`. -/
private def emitEdgeMoves (alloc : AllocResult) (blkMap : Std.HashMap BlockId Block)
    (target : BlockId) (args : Array VReg) (out : Array Insn) : Array Insn :=
  match blkMap.get? target with
  | none => out
  | some tgtBlk =>
    let n := min tgtBlk.params.size args.size
    if n == 0 then out
    else Id.run do
      let mut moves : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        moves := moves.push (getLoc alloc tgtBlk.params[i]!, getLoc alloc args[i]!)
      return emitParallelLocMoves moves Reg.r0 Reg.r5 out

/-- Emit sBPF instructions for a single IR statement. -/
def emitStmt (f : Func) (alloc : AllocResult) (stmt : Stmt) (cmpCounter : Nat) (out : Array Insn) :
    Array Insn × Nat :=
  match stmt with
  | .constImm dst val =>
    match getLoc alloc dst with
    | .reg dr => (emitConst64 dr val out, cmpCounter)
    | .stack off =>
      match fitsInt32 val with
      | some i32 => (out.push (.stImm .b8 Reg.r10 off i32), cmpCounter)
      | none =>
        let o1 := emitConst64 Reg.r0 val out
        (o1.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .constRodata dst roOff =>
    match getLoc alloc dst with
    | .reg dr => (out.push (.lddwRodata dr roOff), cmpCounter)
    | .stack off =>
      (out.push (.lddwRodata Reg.r0 roOff) |>.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .mov dst src =>
    match getLoc alloc dst with
    | .reg dr =>
      let (sr, o1) := loadVReg alloc src dr out
      (if dr == sr then o1 else o1.push (.alu64Reg .mov dr sr), cmpCounter)
    | _ =>
      let (sr, o1) := loadVReg alloc src Reg.r0 out
      (storeVReg alloc dst sr o1, cmpCounter)
  | .neg64 dst src =>
    match getLoc alloc dst with
    | .reg dr =>
      let (sr, o1) := loadVReg alloc src dr out
      let o2 := if dr == sr then o1 else o1.push (.alu64Reg .mov dr sr)
      (o2.push (.neg64 dr), cmpCounter)
    | .stack off =>
      let (sr, o1) := loadVReg alloc src Reg.r0 out
      let o2 := if sr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 sr)
      (o2.push (.neg64 Reg.r0) |>.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .binImm op dst lhs imm =>
    -- Normalize ALL `.sub64`/`.sub32` immediates to `ADD_IMM` (never emitting `SUB64_IMM`/`SUB32_IMM`)
    -- so emitted bytecode is version-invariant across both sBPF v2 (`imm - dst`) and v3 (`dst - imm`):
    -- - `sub64 d, -2^31` -> `add64 d, 2^30; add64 d, 2^30` (0 extra regs, exact in `UInt64`!)
    -- - `sub32 d, imm`   -> `add32 d, Int32.ofInt (-imm.toInt)` (works for ALL `Int32`, incl. `-2^31`!)
    let (effOp, effImm) :=
      if op == .sub64 && imm.toInt != -2147483648 then
        (.add64, Int32.ofInt (-imm.toInt))
      else if op == .sub32 then
        (.add32, Int32.ofInt (-imm.toInt))
      else
        (op, op.maskShiftImm imm)
    let emitAlu (d : Reg) (acc : Array Insn) : Array Insn :=
      if op == .sub64 && imm.toInt == -2147483648 then
        (acc.push (.alu64Imm .add d 1073741824)).push (.alu64Imm .add d 1073741824)
      else if effOp.is32 then
        let acc1 := acc.push (.alu32Imm effOp.toAluOp d effImm)
        if effOp.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
      else acc.push (.alu64Imm effOp.toAluOp d effImm)
    match getLoc alloc dst with
    | .reg dr =>
      let (lr, o1) := loadVReg alloc lhs dr out
      let o2 := if dr == lr then o1 else o1.push (.alu64Reg .mov dr lr)
      (emitAlu dr o2, cmpCounter)
    | .stack off =>
      let (lr, o1) := loadVReg alloc lhs Reg.r0 out
      let o2 := if lr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 lr)
      (emitAlu Reg.r0 o2 |>.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .binOp op dst lhs rhs =>
    let lhsScratch : Reg :=
      match getLoc alloc dst with
      | .reg dr => if getLoc alloc rhs != .reg dr then dr else Reg.r0
      | _ => Reg.r0
    let (lr, o1) := loadVReg alloc lhs lhsScratch out
    let (rr, o2) := loadVReg alloc rhs Reg.r5 o1
    let emitAlu (d s : Reg) (acc : Array Insn) : Array Insn :=
      if op.is32 then
        let acc1 := acc.push (.alu32Reg op.toAluOp d s)
        if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
      else acc.push (.alu64Reg op.toAluOp d s)
    match getLoc alloc dst with
    | .reg dr =>
      if dr == lr then
        (emitAlu dr rr o2, cmpCounter)
      else if dr == rr then
        -- Commutative 2-address swap: `dst = lhs + dst` -> single `add64 dst, lhs`!
        if op.isCommutative then
          (emitAlu dr lr o2, cmpCounter)
        else
          let o3 := o2.push (.alu64Reg .mov Reg.r0 lr)
          let o4 := emitAlu Reg.r0 rr o3
          (o4.push (.alu64Reg .mov dr Reg.r0), cmpCounter)
      else
        let o3 := o2.push (.alu64Reg .mov dr lr)
        (emitAlu dr rr o3, cmpCounter)
    | .stack off =>
      let o3 := if lr == Reg.r0 then o2 else o2.push (.alu64Reg .mov Reg.r0 lr)
      let o4 := emitAlu Reg.r0 rr o3
      (o4.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .cmp op dst lhs rhs =>
    let (lr, o1) := loadVReg alloc lhs Reg.r0 out
    let (rr, o2) := loadVReg alloc rhs Reg.r5 o1
    let doneLbl := s!"{f.labelPrefix}_cmp_{cmpCounter}"
    let targetReg :=
      match getLoc alloc dst with
      | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
      | .stack _ | .imm _ => Reg.r0
    let o3 :=
      if targetReg != lr && targetReg != rr then
        o2
          |>.push (.alu64Imm .mov targetReg 1)
          |>.push (.jccReg op.toJmpCond lr rr doneLbl)
          |>.push (.alu64Imm .mov targetReg 0)
          |>.push (.label doneLbl)
      else
        -- `targetReg` aliases `lr` or `rr` (e.g. spilled `lhs` & `dst` both use `r0`):
        -- evaluate branch BEFORE writing `targetReg` so neither operand is clobbered!
        let trueLbl := s!"{f.labelPrefix}_cmpt_{cmpCounter}"
        o2
          |>.push (.jccReg op.toJmpCond lr rr trueLbl)
          |>.push (.alu64Imm .mov targetReg 0)
          |>.push (.ja doneLbl)
          |>.push (.label trueLbl)
          |>.push (.alu64Imm .mov targetReg 1)
          |>.push (.label doneLbl)
    (storeVReg alloc dst targetReg o3, cmpCounter + 1)
  | .load sz dst base off =>
    match getLoc alloc dst with
    | .reg dr =>
      let (br, o1) := loadVReg alloc base dr out
      (o1.push (.ldx sz dr br off), cmpCounter)
    | .stack soff =>
      let (br, o1) := loadVReg alloc base Reg.r0 out
      (o1.push (.ldx sz Reg.r0 br off) |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .store sz base off val =>
    let (br, o1) := loadVReg alloc base Reg.r0 out
    let (vr, o2) := loadVReg alloc val Reg.r5 o1
    (o2.push (.stx sz br vr off), cmpCounter)
  | .storeImm sz base off imm =>
    let (br, o1) := loadVReg alloc base Reg.r0 out
    (o1.push (.stImm sz br off imm), cmpCounter)
  | .loadStack sz dst off =>
    match getLoc alloc dst with
    | .reg dr => (out.push (.ldx sz dr Reg.r10 off), cmpCounter)
    | .stack soff =>
      (out.push (.ldx sz Reg.r0 Reg.r10 off) |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .storeStack sz off val =>
    let (vr, o1) := loadVReg alloc val Reg.r0 out
    (o1.push (.stx sz Reg.r10 vr off), cmpCounter)
  | .storeStackImm sz off imm =>
    (out.push (.stImm sz Reg.r10 off imm), cmpCounter)
  | .stackAddr dst stackOff =>
    match getLoc alloc dst with
    | .reg dr =>
      (out.push (.alu64Reg .mov dr Reg.r10) |>.push (.alu64Imm .add dr (Int32.ofInt stackOff.toInt)), cmpCounter)
    | .stack soff =>
      (out.push (.alu64Reg .mov Reg.r0 Reg.r10)
        |>.push (.alu64Imm .add Reg.r0 (Int32.ofInt stackOff.toInt))
        |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .syscall dst? sym args =>
    let argRegs := #[Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]
    let n := min args.size 5
    let moves : Array (Loc × Loc) := Id.run do
      let mut ms : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        ms := ms.push (.reg argRegs[i]!, getLoc alloc args[i]!)
      return ms
    let o1 := emitParallelLocMoves moves Reg.r0 Reg.r5 out
    let o2 := o1.push (.callSyscall sym)
    let o3 :=
      match dst? with
      | some d => storeVReg alloc d Reg.r0 o2
      | none => o2
    (o3, cmpCounter)
  | .call dst? fnLabel args =>
    let argRegs := #[Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]
    let n := min args.size 5
    let moves : Array (Loc × Loc) := Id.run do
      let mut ms : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        ms := ms.push (.reg argRegs[i]!, getLoc alloc args[i]!)
      return ms
    let o1 := emitParallelLocMoves moves Reg.r0 Reg.r5 out
    let o2 := o1.push (.callLocal fnLabel)
    let o3 :=
      match dst? with
      | some d => storeVReg alloc d Reg.r0 o2
      | none => o2
    (o3, cmpCounter)

/-- Generate sBPF machine instructions for a single SSA `Func` given a pre-computed `AllocResult`. -/
def generateFuncCodeWithAlloc (f : Func) (alloc : AllocResult) : Array Insn := Id.run do
  let blocks := alloc.orderedBlocks
  let mut blkMap : Std.HashMap BlockId Block := {}
  for b in blocks do blkMap := blkMap.insert b.id b

  let mut out : Array Insn := #[]
  let mut auxCounter : Nat := 0

  for bi in [0:blocks.size] do
    let blk := blocks[bi]!
    let nextBlkId? : Option BlockId :=
      if bi + 1 < blocks.size then some blocks[bi + 1]!.id else none

    out := out.push (.label (blkLabel f blk.id))

    -- Entry block: move incoming `r1..r5` into allocated parameter locations in parallel!
    if blk.id == 0 && !f.params.isEmpty then
      let argRegs := #[Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]
      let n := min f.params.size 5
      let mut pMoves : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        pMoves := pMoves.push (getLoc alloc f.params[i]!, .reg argRegs[i]!)
      out := emitParallelLocMoves pMoves Reg.r0 Reg.r5 out

    for stmt in blk.stmts do
      let (o', c') := emitStmt f alloc stmt auxCounter out
      out := o'
      auxCounter := c'

    match blk.term with
    | .ret v =>
      let (vr, o1) := loadVReg alloc v Reg.r0 out
      let o2 := if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)
      out := o2.push .exit
    | .unreach =>
      out := out.push (.alu64Imm .mov Reg.r0 1) |>.push .exit
    | .jmp tgt args =>
      out := emitEdgeMoves alloc blkMap tgt args out
      if nextBlkId? != some tgt then
        out := out.push (.ja (blkLabel f tgt))
    | .br cond tBlk tArgs eBlk eArgs =>
      let (cr, o1) := loadVReg alloc cond Reg.r0 out
      let tNoop := isNoopEdge alloc blkMap tBlk tArgs
      let eNoop := isNoopEdge alloc blkMap eBlk eArgs
      if tNoop && eNoop then
        if nextBlkId? == some tBlk then
          out := o1.push (.jccImm .eq cr 0 (blkLabel f eBlk))
        else if nextBlkId? == some eBlk then
          out := o1.push (.jccImm .ne cr 0 (blkLabel f tBlk))
        else
          out := o1.push (.jccImm .ne cr 0 (blkLabel f tBlk)) |>.push (.ja (blkLabel f eBlk))
      else
        let elseEdge := s!"{f.labelPrefix}_e{auxCounter}"
        auxCounter := auxCounter + 1
        out := o1.push (.jccImm .eq cr 0 elseEdge)
        out := emitEdgeMoves alloc blkMap tBlk tArgs out
        out := out.push (.ja (blkLabel f tBlk))
        out := out.push (.label elseEdge)
        out := emitEdgeMoves alloc blkMap eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blkLabel f eBlk))
    | .brCmp op l r tBlk tArgs eBlk eArgs =>
      let (lr, o1) := loadVReg alloc l Reg.r0 out
      let (rr, o2) := loadVReg alloc r Reg.r5 o1
      let tNoop := isNoopEdge alloc blkMap tBlk tArgs
      let eNoop := isNoopEdge alloc blkMap eBlk eArgs
      if tNoop && eNoop then
        if nextBlkId? == some tBlk then
          out := o2.push (.jccReg op.invert.toJmpCond lr rr (blkLabel f eBlk))
        else if nextBlkId? == some eBlk then
          out := o2.push (.jccReg op.toJmpCond lr rr (blkLabel f tBlk))
        else
          out := o2.push (.jccReg op.toJmpCond lr rr (blkLabel f tBlk)) |>.push (.ja (blkLabel f eBlk))
      else if tNoop && nextBlkId? != some tBlk then
        out := o2.push (.jccReg op.toJmpCond lr rr (blkLabel f tBlk))
        out := emitEdgeMoves alloc blkMap eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blkLabel f eBlk))
      else if eNoop && nextBlkId? != some eBlk then
        out := o2.push (.jccReg op.invert.toJmpCond lr rr (blkLabel f eBlk))
        out := emitEdgeMoves alloc blkMap tBlk tArgs out
        if nextBlkId? != some tBlk then
          out := out.push (.ja (blkLabel f tBlk))
      else
        let elseEdge := s!"{f.labelPrefix}_e{auxCounter}"
        auxCounter := auxCounter + 1
        out := o2.push (.jccReg op.invert.toJmpCond lr rr elseEdge)
        out := emitEdgeMoves alloc blkMap tBlk tArgs out
        out := out.push (.ja (blkLabel f tBlk))
        out := out.push (.label elseEdge)
        out := emitEdgeMoves alloc blkMap eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blkLabel f eBlk))
    | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
      let (lr, o1) := loadVReg alloc l Reg.r0 out
      let tNoop := isNoopEdge alloc blkMap tBlk tArgs
      let eNoop := isNoopEdge alloc blkMap eBlk eArgs
      if tNoop && eNoop then
        if nextBlkId? == some tBlk then
          out := o1.push (.jccImm op.invert.toJmpCond lr imm (blkLabel f eBlk))
        else if nextBlkId? == some eBlk then
          out := o1.push (.jccImm op.toJmpCond lr imm (blkLabel f tBlk))
        else
          out := o1.push (.jccImm op.toJmpCond lr imm (blkLabel f tBlk)) |>.push (.ja (blkLabel f eBlk))
      else if tNoop && nextBlkId? != some tBlk then
        out := o1.push (.jccImm op.toJmpCond lr imm (blkLabel f tBlk))
        out := emitEdgeMoves alloc blkMap eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blkLabel f eBlk))
      else if eNoop && nextBlkId? != some eBlk then
        out := o1.push (.jccImm op.invert.toJmpCond lr imm (blkLabel f eBlk))
        out := emitEdgeMoves alloc blkMap tBlk tArgs out
        if nextBlkId? != some tBlk then
          out := out.push (.ja (blkLabel f tBlk))
      else
        let elseEdge := s!"{f.labelPrefix}_e{auxCounter}"
        auxCounter := auxCounter + 1
        out := o1.push (.jccImm op.invert.toJmpCond lr imm elseEdge)
        out := emitEdgeMoves alloc blkMap tBlk tArgs out
        out := out.push (.ja (blkLabel f tBlk))
        out := out.push (.label elseEdge)
        out := emitEdgeMoves alloc blkMap eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blkLabel f eBlk))

  return out

/-- Generate optimized sBPF machine instructions for a single SSA `Func`. -/
def generateFuncCode (f : Func) : Array Insn × AllocResult :=
  let alloc := allocateRegisters f
  (generateFuncCodeWithAlloc f alloc, alloc)

/-- Backwards-compatible single-function wrapper. -/
def generateCode (f : Func) : Array Insn × AllocResult :=
  let (insns, alloc) := generateFuncCode f
  (peepholeOptimize insns, alloc)

/-- Generate and peephole-optimize a complete multi-function `Program` (`entry` + outlined helpers). -/
def generateProgramCode (prog : Program) : Array Insn × AllocResult × Nat := Id.run do
  let (entryInsns, entryAlloc) := generateFuncCode prog.entry
  let mut allInsns := entryInsns
  let mut maxStack := entryAlloc.totalStackBytes
  let mut totalSpills := entryAlloc.spillCount
  for h in prog.helpers do
    let (hInsns, hAlloc) := generateFuncCode h
    allInsns := allInsns ++ hInsns
    maxStack := max maxStack hAlloc.totalStackBytes
    totalSpills := totalSpills + hAlloc.spillCount
  let optimized := peepholeOptimize allInsns
  return (optimized, { entryAlloc with totalStackBytes := maxStack, spillCount := totalSpills }, prog.helpers.size)

end LeanSVM.Compiler
