/-
  EquivAsymmetricSvm.RuntimeAndElfEquiv
  Proves machine-checked equivalence between `aeyakovenko/lean-svm` and `asymmetric-research/lean-svm`
  across:
  1. ELF64 sBPF v3 header layout (`LeanSVM.SBPF.pushEhdr` ↔ `Svm.Elf.Ehdr.read` + `Svm.SbpfVersion.v3`),
  2. Static verifier acceptance (`Svm.verifyInstr` — Firedancer `fd_vm_validate` / Agave `RequisiteVerifier`)
     for EVERY valid sBPF v3 instruction variant emitted by `LeanSVM.SBPF`,
  3. Bit-exact memory load/store equivalence (`LeanSVM.memReadU32`, `LeanSVM.memReadU64`,
     `LeanSVM.memWriteU8` ↔ `Svm.Memory.load` / `Svm.Memory.store`).
-/
import LeanSVM.SBPF.ELF
import LeanSVM.Runtime
import Svm.Spec.Loader.Elf
import Svm.Spec.Sbpf.Verify
import EquivAsymmetricSvm.CompilerSemEquiv

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF

/-! ### 1. ELF64 sBPF v3 Header Equivalence (`pushEhdr` ↔ `Svm.Elf.Ehdr.read`) -/

/-- **Theorem 1 (`pushEhdr_v3_concrete_matches_asymmetric_ehdr`)**:
    For `lean-svm`'s sBPF v3 header (`eMachine = 247`, `eEntry = 0x100000000`, `ePhoff = 64`,
    `eFlags = 3`, with or without `.rodata` PHDR), `asymmetric-research/lean-svm`'s
    `Svm.Elf.Ehdr.read` parses the **exact SIMD-0189 sBPF v3 ELF64 header** with
    `Svm.SbpfVersion.ofNat? e.flags = some .v3`. -/
theorem pushEhdr_v3_concrete_matches_asymmetric_ehdr (hasRodata : Bool) :
    let ePhnum : UInt16 := if hasRodata then 2 else 1
    let hdr := pushEhdr ByteArray.empty 247 0x100000000 64 0 3 ePhnum 0 0
    let e := Svm.Elf.Ehdr.read hdr 0
    hdr.size = Svm.Elf.ehdrSz ∧
    e.magic = 0x464c457f ∧
    e.elfClass = 2 ∧
    e.dataEncoding = 1 ∧
    e.identVersion = 1 ∧
    e.osabi = 0 ∧
    e.identPad = 0 ∧
    e.type = 3 ∧
    e.machine = 247 ∧
    e.version = 1 ∧
    e.entry = Svm.Elf.mmBytecode ∧
    e.phoff = Svm.Elf.ehdrSz ∧
    e.flags = 3 ∧
    Svm.SbpfVersion.ofNat? e.flags = some .v3 ∧
    e.ehsize = Svm.Elf.ehdrSz ∧
    e.phentsize = Svm.Elf.phdrSz ∧
    e.phnum = ePhnum.toNat := by
  cases hasRodata <;> decide +kernel

/-- **Theorem 1b (`pushEhdr_v3_symbolic_header_exact`)**:
    Composes `LeanSVM.Compiler.Proofs.pushEhdr_sbpf_v3_header_exact` directly with
    `Svm.Elf.ehdrSz = 64` and `Svm.SbpfVersion.ofNat? 3 = some .v3` for arbitrary
    `eShoff`, `ePhnum`, `eShnum`, `eShstrndx`. -/
theorem pushEhdr_v3_symbolic_header_exact (eShoff : UInt64) (ePhnum eShnum eShstrndx : UInt16) :
    let h := pushEhdr ByteArray.empty 247 0x100000000 64 eShoff 3 ePhnum eShnum eShstrndx
    h.size = Svm.Elf.ehdrSz ∧
    Svm.SbpfVersion.ofNat? 3 = some .v3 ∧
    h.data.toList[0]! = 0x7f ∧ h.data.toList[1]! = 0x45 ∧ h.data.toList[2]! = 0x4c ∧ h.data.toList[3]! = 0x46 ∧
    h.data.toList[4]! = 2 ∧ h.data.toList[5]! = 1 ∧ h.data.toList[6]! = 1 ∧
    h.data.toList[16]! = 3 ∧ h.data.toList[17]! = 0 ∧
    h.data.toList[18]! = 247 ∧ h.data.toList[19]! = 0 ∧
    h.data.toList[48]! = 3 ∧ h.data.toList[49]! = 0 ∧ h.data.toList[50]! = 0 ∧ h.data.toList[51]! = 0 := by
  have hBase := LeanSVM.Compiler.Proofs.pushEhdr_sbpf_v3_header_exact eShoff ePhnum eShnum eShstrndx
  exact ⟨hBase.1, rfl, hBase.2⟩

/-! ### 2. Static Verifier Acceptance (`Svm.verifyInstr` for sBPF v3) -/

private theorem ofWord_src0_off0 (opc dst : UInt8) (imm : UInt32) (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩, off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 0 imm hd (by decide)

private theorem ofWord_src0 (opc dst : UInt8) (off : Int16) (imm : UInt32) (hd : dst.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst 0 off imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨0, by decide⟩, off := off.toUInt16, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst 0 off imm hd (by decide)

private theorem ofWord_off0 (opc dst src : UInt8) (imm : UInt32)
    (hd : dst.toNat < 16) (hs : src.toNat < 16) :
    Svm.RawInstr.ofWord (encodeRawWord opc dst src 0 imm) =
      { opc := opc, dst := ⟨dst.toNat, hd⟩, src := ⟨src.toNat, hs⟩, off := 0, imm := imm } :=
  ofWord_encodeRawWord_exact opc dst src 0 imm hd hs

/-- **Theorem 2 (`verifyInstr_v3_accepts_alu64Reg`)**:
    Every `alu64Reg` instruction emitted by `lean-svm` with `dst < 10` and `src ≤ 10`
    passes `asymmetric-research/lean-svm`'s `Svm.verifyInstr` (`v3`). -/
theorem verifyInstr_v3_accepts_alu64Reg (p : Svm.Program) (i : Nat)
    (op : AluOp) (d s : Reg)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10) (hs : s.idx.toNat ≤ 10) :
    Svm.verifyInstr p i (encodeRawWord (alu64RegOpc op) d.idx s.idx 0 0) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hs16 : s.idx.toNat < 16 := by omega
  have hRaw := ofWord_off0 (alu64RegOpc op) d.idx s.idx 0 hd16 hs16
  have hDec := decode_v3_alu64Reg op ⟨d.idx.toNat, hd16⟩ ⟨s.idx.toNat, hs16⟩
  unfold Svm.verifyInstr; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬(s.idx.toNat > 10) := by omega
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, h2, h3]

/-- **Theorem 3 (`verifyInstr_v3_accepts_alu64Imm`)**:
    Every `alu64Imm` instruction emitted by `lean-svm` with `dst < 10`, non-zero divisor on
    `div`/`mod`, and shift amount `< 64` on `lsh`/`rsh`/`arsh` passes `Svm.verifyInstr` (`v3`). -/
theorem verifyInstr_v3_accepts_alu64Imm (p : Svm.Program) (i : Nat)
    (op : AluOp) (d : Reg) (imm : Int32)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10)
    (hDiv : (op = .div ∨ op = .mod) → imm.toUInt32 ≠ 0)
    (hSh : (op = .lsh ∨ op = .rsh ∨ op = .arsh) → imm.toUInt32.toNat < 64) :
    Svm.verifyInstr p i (encodeRawWord (alu64ImmOpc op) d.idx 0 0 imm.toUInt32) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hRaw := ofWord_src0_off0 (alu64ImmOpc op) d.idx imm.toUInt32 hd16
  have hDec := decode_v3_alu64Imm op ⟨d.idx.toNat, hd16⟩ imm
  unfold Svm.verifyInstr; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  cases op with
  | div =>
    have hNz := hDiv (Or.inl rfl)
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hNz, h2, h3]
  | mod =>
    have hNz := hDiv (Or.inr rfl)
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hNz, h2, h3]
  | lsh =>
    have hS : ¬(imm.toUInt32.toNat ≥ 64) := by have := hSh (Or.inl rfl); omega
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hS, h2, h3]
  | rsh =>
    have hS : ¬(imm.toUInt32.toNat ≥ 64) := by have := hSh (Or.inr (Or.inl rfl)); omega
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hS, h2, h3]
  | arsh =>
    have hS : ¬(imm.toUInt32.toNat ≥ 64) := by have := hSh (Or.inr (Or.inr rfl)); omega
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hS, h2, h3]
  | add | sub | mul | or | and | xor | mov =>
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, h2, h3]

/-- **Theorem 4 (`verifyInstr_v3_accepts_alu32Reg`)**:
    Every `alu32Reg` instruction emitted by `lean-svm` with `dst < 10`, `src ≤ 10`
    passes `Svm.verifyInstr` (`v3`). -/
theorem verifyInstr_v3_accepts_alu32Reg (p : Svm.Program) (i : Nat)
    (op : AluOp) (d s : Reg)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10) (hs : s.idx.toNat ≤ 10) :
    Svm.verifyInstr p i (encodeRawWord (alu32RegOpc op) d.idx s.idx 0 0) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hs16 : s.idx.toNat < 16 := by omega
  have hRaw := ofWord_off0 (alu32RegOpc op) d.idx s.idx 0 hd16 hs16
  have hDec := decode_v3_alu32Reg op ⟨d.idx.toNat, hd16⟩ ⟨s.idx.toNat, hs16⟩
  unfold Svm.verifyInstr; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬(s.idx.toNat > 10) := by omega
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, h2, h3]

/-- **Theorem 5 (`verifyInstr_v3_accepts_alu32Imm`)**:
    Every `alu32Imm` instruction emitted by `lean-svm` with `dst < 10`, non-zero divisor on
    `div`/`mod`, and shift `< 32` on `lsh`/`rsh`/`arsh` passes `Svm.verifyInstr` (`v3`). -/
theorem verifyInstr_v3_accepts_alu32Imm (p : Svm.Program) (i : Nat)
    (op : AluOp) (d : Reg) (imm : Int32)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10)
    (hDiv : (op = .div ∨ op = .mod) → imm.toUInt32 ≠ 0)
    (hSh : (op = .lsh ∨ op = .rsh ∨ op = .arsh) → imm.toUInt32.toNat < 32) :
    Svm.verifyInstr p i (encodeRawWord (alu32ImmOpc op) d.idx 0 0 imm.toUInt32) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hRaw := ofWord_src0_off0 (alu32ImmOpc op) d.idx imm.toUInt32 hd16
  have hDec := decode_v3_alu32Imm op ⟨d.idx.toNat, hd16⟩ imm
  unfold Svm.verifyInstr; dsimp only
  rw [hVer, hRaw, hDec]; dsimp only
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  cases op with
  | div =>
    have hNz := hDiv (Or.inl rfl)
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hNz, h2, h3]
  | mod =>
    have hNz := hDiv (Or.inr rfl)
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hNz, h2, h3]
  | lsh =>
    have hS : ¬(imm.toUInt32.toNat ≥ 32) := by have := hSh (Or.inl rfl); omega
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hS, h2, h3]
  | rsh =>
    have hS : ¬(imm.toUInt32.toNat ≥ 32) := by have := hSh (Or.inr (Or.inl rfl)); omega
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hS, h2, h3]
  | arsh =>
    have hS : ¬(imm.toUInt32.toNat ≥ 32) := by have := hSh (Or.inr (Or.inr rfl)); omega
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, hS, h2, h3]
  | add | sub | mul | or | and | xor | mov =>
    simp [toSvmAluOp, Bind.bind, Except.bind, Pure.pure, Except.pure, h2, h3]

/-- **Theorem 6 (`verifyInstr_v3_accepts_neg64_lddw_mem_ctrl`)**:
    `neg64`, 2-slot `lddw`, `ldx`, `stx` (including `r10` stack frame writes!),
    `stImm` (including `r10` stack frame writes!), `ja`, `jccReg`, `jccImm`,
    `callLocal`, `callSyscall`, and `exit` ALL pass `Svm.verifyInstr` (`v3`). -/
theorem verifyInstr_v3_accepts_neg64 (p : Svm.Program) (i : Nat) (d : Reg)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10) :
    Svm.verifyInstr p i (encodeRawWord neg64Opc d.idx 0 0 0) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hRaw := ofWord_src0_off0 neg64Opc d.idx 0 hd16
  have hDec := decode_v3_neg64 ⟨d.idx.toNat, hd16⟩
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h2, h3]

theorem verifyInstr_v3_accepts_lddw (p : Svm.Program) (i : Nat) (d : Reg) (imm : UInt64)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10)
    (hBound : i + 1 < p.text.size) (hTail : p.opcodeAt (i + 1) = 0) :
    Svm.verifyInstr p i (encodeRawWord 0x18 d.idx 0 0 imm.toUInt32) = .ok 1 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hRaw := ofWord_src0_off0 0x18 d.idx imm.toUInt32 hd16
  have hDec := (decode_v3_lddw ⟨d.idx.toNat, hd16⟩ imm).1
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have hNb : ¬(i + 1 ≥ p.text.size) := by omega
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, hNb, hTail, h2, h3]

theorem verifyInstr_v3_accepts_ldx (p : Svm.Program) (i : Nat)
    (sz : MemSize) (d s : Reg) (off : Int16)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10) (hs : s.idx.toNat ≤ 10) :
    Svm.verifyInstr p i (encodeRawWord (ldxOpc sz) d.idx s.idx off 0) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hs16 : s.idx.toNat < 16 := by omega
  have hRaw := ofWord_encodeRawWord_exact (ldxOpc sz) d.idx s.idx off 0 hd16 hs16
  have hDec := decode_v3_ldx sz ⟨d.idx.toNat, hd16⟩ ⟨s.idx.toNat, hs16⟩ off
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬(s.idx.toNat > 10) := by omega
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, h2, h3]

theorem verifyInstr_v3_accepts_stx (p : Svm.Program) (i : Nat)
    (sz : MemSize) (d s : Reg) (off : Int16)
    (hVer : p.version = .v3) (hd : d.idx.toNat ≤ 10) (hs : s.idx.toNat ≤ 10) :
    Svm.verifyInstr p i (encodeRawWord (stxOpc sz) d.idx s.idx off 0) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hs16 : s.idx.toNat < 16 := by omega
  have hRaw := ofWord_encodeRawWord_exact (stxOpc sz) d.idx s.idx off 0 hd16 hs16
  have hDec := decode_v3_stx sz ⟨d.idx.toNat, hd16⟩ ⟨s.idx.toNat, hs16⟩ off
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬(s.idx.toNat > 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  have hOpcNe : (stxOpc sz).toNat ≠ 0x07 := by cases sz <;> decide
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, h3, hOpcNe]

theorem verifyInstr_v3_accepts_stImm (p : Svm.Program) (i : Nat)
    (sz : MemSize) (d : Reg) (off : Int16) (imm : Int32)
    (hVer : p.version = .v3) (hd : d.idx.toNat ≤ 10) :
    Svm.verifyInstr p i (encodeRawWord (stImmOpc sz) d.idx 0 off imm.toUInt32) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hRaw := ofWord_src0 (stImmOpc sz) d.idx off imm.toUInt32 hd16
  have hDec := decode_v3_stImm sz ⟨d.idx.toNat, hd16⟩ off imm
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h3 : ¬(d.idx.toNat > 10) := by omega
  have hOpcNe : (stImmOpc sz).toNat ≠ 0x07 := by cases sz <;> decide
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h3, hOpcNe]

theorem verifyInstr_v3_accepts_ja (p : Svm.Program) (i : Nat) (off : Int16)
    (hVer : p.version = .v3)
    (hBounds : 0 ≤ (i : Int) + off.toInt + 1 ∧
               (i : Int) + off.toInt + 1 < (p.text.size : Int))
    (hNotTail : p.opcodeAt ((i : Int) + off.toInt + 1).toNat ≠ 0) :
    Svm.verifyInstr p i (encodeRawWord 0x05 0 0 off 0) = .ok 0 := by
  have hRaw : Svm.RawInstr.ofWord (encodeRawWord 0x05 0 0 off 0) =
      { opc := 0x05, dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩, off := off.toUInt16, imm := 0 } :=
    ofWord_encodeRawWord_exact 0x05 0 0 off 0 (by decide) (by decide)
  have hDec := decode_v3_ja off
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬((i : Int) + off.toInt + 1 < 0 ∨ (p.text.size : Int) ≤ (i : Int) + off.toInt + 1) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, hNotTail]

theorem verifyInstr_v3_accepts_jccReg (p : Svm.Program) (i : Nat)
    (cond : JmpCond) (d s : Reg) (off : Int16)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10) (hs : s.idx.toNat ≤ 10)
    (hBounds : 0 ≤ (i : Int) + off.toInt + 1 ∧
               (i : Int) + off.toInt + 1 < (p.text.size : Int))
    (hNotTail : p.opcodeAt ((i : Int) + off.toInt + 1).toNat ≠ 0) :
    Svm.verifyInstr p i (encodeRawWord (jmpRegOpc cond) d.idx s.idx off 0) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hs16 : s.idx.toNat < 16 := by omega
  have hRaw := ofWord_encodeRawWord_exact (jmpRegOpc cond) d.idx s.idx off 0 hd16 hs16
  have hDec := decode_v3_jccReg cond ⟨d.idx.toNat, hd16⟩ ⟨s.idx.toNat, hs16⟩ off
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬((i : Int) + off.toInt + 1 < 0 ∨ (p.text.size : Int) ≤ (i : Int) + off.toInt + 1) := by omega
  have hSrc : ¬(s.idx.toNat > 10) := by omega
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, hNotTail, hSrc, h2, h3]

theorem verifyInstr_v3_accepts_jccImm (p : Svm.Program) (i : Nat)
    (cond : JmpCond) (d : Reg) (imm : Int32) (off : Int16)
    (hVer : p.version = .v3) (hd : d.idx.toNat < 10)
    (hBounds : 0 ≤ (i : Int) + off.toInt + 1 ∧
               (i : Int) + off.toInt + 1 < (p.text.size : Int))
    (hNotTail : p.opcodeAt ((i : Int) + off.toInt + 1).toNat ≠ 0) :
    Svm.verifyInstr p i (encodeRawWord (jmpImmOpc cond) d.idx 0 off imm.toUInt32) = .ok 0 := by
  have hd16 : d.idx.toNat < 16 := by omega
  have hRaw := ofWord_src0 (jmpImmOpc cond) d.idx off imm.toUInt32 hd16
  have hDec := decode_v3_jccImm cond ⟨d.idx.toNat, hd16⟩ imm off
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  have h1 : ¬((i : Int) + off.toInt + 1 < 0 ∨ (p.text.size : Int) ≤ (i : Int) + off.toInt + 1) := by omega
  have h2 : ¬(d.idx.toNat = 10) := by omega
  have h3 : ¬(d.idx.toNat > 10) := by omega
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, h1, hNotTail, h2, h3]

theorem verifyInstr_v3_accepts_callLocal (p : Svm.Program) (i : Nat) (delta : Int32)
    (hVer : p.version = .v3) :
    Svm.verifyInstr p i (encodeRawWord 0x85 0 1 0 delta.toUInt32) = .ok 0 := by
  have hRaw : Svm.RawInstr.ofWord (encodeRawWord 0x85 0 1 0 delta.toUInt32) =
      { opc := 0x85, dst := ⟨0, by decide⟩, src := ⟨1, by decide⟩, off := 0, imm := delta.toUInt32 } :=
    ofWord_encodeRawWord_exact 0x85 0 1 0 delta.toUInt32 (by decide) (by decide)
  have hDec := decode_v3_callLocal delta
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  rfl

theorem verifyInstr_v3_accepts_callSyscall (p : Svm.Program) (i : Nat) (symName : String)
    (hVer : p.version = .v3) :
    Svm.verifyInstr p i (encodeRawWord 0x85 0 0 0 (hashSyscallName symName)) = .ok 0 := by
  have hRaw : Svm.RawInstr.ofWord (encodeRawWord 0x85 0 0 0 (hashSyscallName symName)) =
      { opc := 0x85, dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩, off := 0, imm := hashSyscallName symName } :=
    ofWord_encodeRawWord_exact 0x85 0 0 0 (hashSyscallName symName) (by decide) (by decide)
  have hDec := decode_v3_callSyscall symName
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  rfl

theorem verifyInstr_v3_accepts_exit (p : Svm.Program) (i : Nat)
    (hVer : p.version = .v3) :
    Svm.verifyInstr p i (encodeRawWord 0x95 0 0 0 0) = .ok 0 := by
  have hRaw : Svm.RawInstr.ofWord (encodeRawWord 0x95 0 0 0 0) =
      { opc := 0x95, dst := ⟨0, by decide⟩, src := ⟨0, by decide⟩, off := 0, imm := 0 } :=
    ofWord_encodeRawWord_exact 0x95 0 0 0 0 (by decide) (by decide)
  have hDec := decode_v3_exit
  unfold Svm.verifyInstr; dsimp only; rw [hVer, hRaw, hDec]; dsimp only
  rfl

/-! ### 3. Bit-Exact Memory Load & Store Equivalence (`LeanSVM.Runtime` ↔ `Svm.Memory`) -/

private theorem nat_lor_shift_add_re (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  have hsh : b <<< k = b * 2 ^ k := Nat.shiftLeft_eq b k
  rw [hsh]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hik : i < k
  · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hik)]
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    have hdiv1 : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      have hre : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by
        rw [hpow]; ac_rfl
      rw [hre, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
    have hdiv2 : (b * 2 ^ k) / 2 ^ i = b * 2 ^ (k - i) := by
      have hre : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by
        rw [hpow]; ac_rfl
      rw [hre, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
    have hmod1 : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    have hmod2 : (b * 2 ^ (k - i)) % 2 = 0 := by
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, hdiv1, hdiv2, hmod1, hmod2]
    simp
  · have hge : k ≤ i := Nat.le_of_not_lt hik
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    have hmul : (b * 2 ^ k).testBit i = b.testBit (i - k) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [hge]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [ha0, hmul, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem u8_combine4_eq_loadLE_u32 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) =
      (UInt64.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0))))).toUInt32 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hSh32 : ∀ (b : UInt8) (k : UInt32), k.toNat ≤ 24 → (b.toUInt32 <<< k).toNat = b.toNat <<< k.toNat := by
    intro b k hk
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (show k.toNat < 32 by omega), Nat.shiftLeft_eq]
    have hlt : b.toNat * 2 ^ k.toNat < 2 ^ 32 := by
      have hb := b.toNat_lt
      have hp : 2 ^ k.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hk
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))) (by
        have : 256 * 2 ^ 24 = 2 ^ 32 := by decide
        omega)
    rw [Nat.mod_eq_of_lt hlt, ← Nat.shiftLeft_eq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or, UInt8.toNat_toUInt32, UInt64.toNat_toUInt32]
  rw [hSh32 b1 8 (by decide), hSh32 b2 16 (by decide), hSh32 b3 24 (by decide)]
  change (((b0.toNat ||| (b1.toNat <<< 8)) ||| (b2.toNat <<< 16)) ||| (b3.toNat <<< 24)) =
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0)))) % 2 ^ 64 % 2 ^ 32
  rw [nat_lor_shift_add_re _ _ 8 (by omega)]
  rw [nat_lor_shift_add_re _ _ 16 (by omega)]
  rw [nat_lor_shift_add_re _ _ 24 (by omega)]
  omega

private theorem u8_combine8_eq_loadLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
     ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32)) =
    UInt64.ofNat
      (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 *
      (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0)))))))) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  have hlo := congrArg UInt32.toNat (u8_combine4_eq_loadLE_u32 b0 b1 b2 b3)
  have hhi := congrArg UInt32.toNat (u8_combine4_eq_loadLE_u32 b4 b5 b6 b7)
  simp only [UInt64.toNat_toUInt32] at hlo hhi
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  rw [hlo, hhi]
  have hloLt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0))) < 2 ^ 32 := by omega
  have hhiLt : b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0))) < 2 ^ 32 := by omega
  change ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0)))) % 2 ^ 64 % 2 ^ 32) |||
    (((b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0)))) % 2 ^ 64 % 2 ^ 32) <<< 32 % 2 ^ 64) =
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 *
      (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0)))))))) % 2 ^ 64
  have hloEq : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0)))) % 2 ^ 64 % 2 ^ 32 =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0))) := by omega
  have hhiEq : (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0)))) % 2 ^ 64 % 2 ^ 32 =
      b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0))) := by omega
  rw [hloEq, hhiEq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), ← Nat.shiftLeft_eq,
      nat_lor_shift_add_re _ _ 32 hloLt]
  omega

/-- **Theorem 7 (`leanSvm_memReadU32_eq_svm_load`)**:
    `LeanSVM.memReadU32` agrees bit-for-bit with `(Svm.Memory.load m l 4).toUInt32` on any
    mapped region whose bytes match `mem` at `[addr, addr + 4)`. -/
theorem leanSvm_memReadU32_eq_svm_load (mem : UInt64 → UInt8) (m : Svm.Memory) (l : Svm.Loc)
    (addr : UInt64)
    (h0 : mem addr = (m.bytes l.region).get! l.off)
    (h1 : mem (addr + 1) = (m.bytes l.region).get! (l.off + 1))
    (h2 : mem (addr + 2) = (m.bytes l.region).get! (l.off + 2))
    (h3 : mem (addr + 3) = (m.bytes l.region).get! (l.off + 3)) :
    LeanSVM.memReadU32 mem addr = (m.load l 4).toUInt32 := by
  unfold LeanSVM.memReadU32 Svm.Memory.load Svm.loadLE64 Svm.loadLE Svm.loadLE Svm.loadLE Svm.loadLE Svm.loadLE
  rw [h0, h1, h2, h3]
  have hOff2 : l.off + 1 + 1 = l.off + 2 := by omega
  have hOff3 : l.off + 1 + 1 + 1 = l.off + 3 := by omega
  rw [hOff2, hOff3]
  exact u8_combine4_eq_loadLE_u32 _ _ _ _

/-- **Theorem 8 (`leanSvm_memReadU64_eq_svm_load`)**:
    `LeanSVM.memReadU64` agrees bit-for-bit with `Svm.Memory.load m l 8` on any mapped region
    whose bytes match `mem` at `[addr, addr + 8)`. -/
theorem leanSvm_memReadU64_eq_svm_load (mem : UInt64 → UInt8) (m : Svm.Memory) (l : Svm.Loc)
    (addr : UInt64)
    (hBytes : ∀ k < 8, mem (addr + UInt64.ofNat k) = (m.bytes l.region).get! (l.off + k)) :
    LeanSVM.memReadU64 mem addr = m.load l 8 := by
  have h0 : mem addr = (m.bytes l.region).get! l.off := by
    have := hBytes 0 (by omega); simpa using this
  have h1 : mem (addr + 1) = (m.bytes l.region).get! (l.off + 1) := hBytes 1 (by omega)
  have h2 : mem (addr + 2) = (m.bytes l.region).get! (l.off + 2) := hBytes 2 (by omega)
  have h3 : mem (addr + 3) = (m.bytes l.region).get! (l.off + 3) := hBytes 3 (by omega)
  have h4 : mem (addr + 4) = (m.bytes l.region).get! (l.off + 4) := hBytes 4 (by omega)
  have h5 : mem (addr + 4 + 1) = (m.bytes l.region).get! (l.off + 5) := by
    have hA : addr + 4 + 1 = addr + 5 := by rw [UInt64.add_assoc]; rfl
    rw [hA]; exact hBytes 5 (by omega)
  have h6 : mem (addr + 4 + 2) = (m.bytes l.region).get! (l.off + 6) := by
    have hA : addr + 4 + 2 = addr + 6 := by rw [UInt64.add_assoc]; rfl
    rw [hA]; exact hBytes 6 (by omega)
  have h7 : mem (addr + 4 + 3) = (m.bytes l.region).get! (l.off + 7) := by
    have hA : addr + 4 + 3 = addr + 7 := by rw [UInt64.add_assoc]; rfl
    rw [hA]; exact hBytes 7 (by omega)
  unfold LeanSVM.memReadU64 LeanSVM.memReadU32 Svm.Memory.load Svm.loadLE64
  simp only [Svm.loadLE, Nat.add_assoc]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact u8_combine8_eq_loadLE64 _ _ _ _ _ _ _ _

/-- **Theorem 9 (`leanSvm_memWriteU8_eq_svm_store1`)**:
    Writing 1 byte via `LeanSVM.memWriteU8` produces the **EXACT SAME byte** as
    `Svm.Memory.store m l 1 v.toUInt64` at every in-bounds offset `j` of a writable region! -/
theorem leanSvm_memWriteU8_eq_svm_store1 (mem : UInt64 → UInt8) (m : Svm.Memory)
    (r : Svm.RegionId) (off : Nat) (base : UInt64) (v : UInt8)
    (hWr : r = .stack ∨ r = .heap)
    (hInB : off < (m.bytes r).size)
    (hAgree : ∀ j < (m.bytes r).size, mem (base + UInt64.ofNat j) = (m.bytes r).get! j)
    (hNoWrap : ∀ j < (m.bytes r).size, base + UInt64.ofNat j = base + UInt64.ofNat off → j = off) :
    ∀ j < ((m.store ⟨r, off⟩ 1 v.toUInt64).bytes r).size,
      LeanSVM.memWriteU8 mem (base + UInt64.ofNat off) v (base + UInt64.ofNat j) =
        ((m.store ⟨r, off⟩ 1 v.toUInt64).bytes r).get! j := by
  have hBytesSet : ∀ b : ByteArray, (m.setBytes r b).bytes r = b := by
    intro b; rcases hWr with rfl | rfl <;> rfl
  intro j hj
  simp only [Svm.Memory.store, hBytesSet, Svm.storeLE64, Svm.storeLE] at hj ⊢
  have hSz : j < (m.bytes r).size := by simpa [ByteArray.size_set!] using hj
  have hByteEq : UInt8.ofNat (v.toUInt64.toNat % 256) = v := by
    have hv := v.toNat_lt
    simp only [UInt8.toNat_toUInt64, Nat.mod_eq_of_lt hv]
    exact UInt8.ofNat_toNat
  rw [hByteEq]
  by_cases hEq : j = off
  · subst hEq
    simp only [LeanSVM.memWriteU8, beq_self_eq_true, ↓reduceIte]
    show v = ((m.bytes r).data.set! j v)[j]!
    rw [getElem!_pos _ j (by rw [Array.size_set!]; exact hInB)]
    simp [Array.set!]
  · have hAddrNe : base + UInt64.ofNat j ≠ base + UInt64.ofNat off := fun h => hEq (hNoWrap j hSz h)
    have hBeqF : (base + UInt64.ofNat j == base + UInt64.ofNat off) = false := beq_false_of_ne hAddrNe
    simp only [LeanSVM.memWriteU8, hBeqF, Bool.false_eq_true, ↓reduceIte]
    rw [hAgree j hSz]
    show (m.bytes r).data[j]! = ((m.bytes r).data.set! off v)[j]!
    rw [getElem!_pos _ j hSz, getElem!_pos _ j (by rw [Array.size_set!]; exact hSz)]
    have hInB' : off < (m.bytes r).data.size := hInB
    simp only [Array.set!, Array.setIfInBounds, hInB', ↓reduceDIte]
    rw [Array.getElem_set_ne (h := Ne.symm hEq)]

end EquivAsymmetricSvm
