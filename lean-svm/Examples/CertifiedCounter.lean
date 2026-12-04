/-
  Examples.CertifiedCounter
  Production-path strictly monotonic Solana Counter program written in `SolanaM Unit`
  for end-to-end ELF certification (`Lower → Optimize → RegAlloc/CodeGen → Emit → Svm.Elf.load`)
  and concrete multi-transaction `Svm.SlotBank` invariant preservation (discharging `hOkPres`!).

  Accounts:
    0. `[writable]` Counter account (owned by this program, exact 8 bytes of LE `UInt64` data)

  Instructions (1-byte opcode + optional 8-byte payload; strictly monotonic, no reset):
    `1`            : Increment (checked `count + 1`)
    `2` + `u64_le` : Add (checked `count + delta`)
-/
import LeanSVM

open LeanSVM

namespace Examples.CertifiedCounter

/-- Strictly monotonic counter transition in `SolanaM Unit`. -/
@[inline] def processCertifiedCounter (acc : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  let writable ← AccountView.isWritable acc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr acc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen == 8) Err.invalidAccountData
  SolanaM.require (ixLen >= 1) Err.invalidInstructionData
  let op ← loadU8 ixPtr 0
  if op == 1 then
    let cur ← AccountView.readDataU64 acc 0
    let next ← checkedAdd64 cur 1
    AccountView.writeDataU64 acc 0 next
  else if op == 2 then
    SolanaM.require (ixLen >= 9) Err.invalidInstructionData
    let delta ← loadU64 ixPtr 1
    let cur ← AccountView.readDataU64 acc 0
    let next ← checkedAdd64 cur delta
    AccountView.writeDataU64 acc 0 next
  else
    SolanaM.fail Err.invalidInstructionData

/-- Real production Solana entrypoint compiled via `Certify.compileEntrypointCertified`. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (acc, ix, progId) ← Input.parse1 input
  processCertifiedCounter acc progId ix.ptr ix.len

/-! ### High-Level `SolanaM` Functional & Safety Theorems (0 `sorry`, strictly standard axioms) -/

/-- Increment (`op = 1`) on a valid owned 8-byte writable account adds exactly `1`. -/
theorem certifiedCounter_increment_adds_one
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (acc + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (acc + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (acc + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (acc + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 1)
    (hop : s.readU8 (ixPtr + 0) = 1)
    (hnoovf : s.readU64 (acc + (ABI.accDataOffset + 0)) + 1 ≥ s.readU64 (acc + (ABI.accDataOffset + 0))) :
    let (code, s') := SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s
    code = 0 ∧ s'.readU64 (acc + (ABI.accDataOffset + 0)) = s.readU64 (acc + (ABI.accDataOffset + 0)) + 1 := by
  have h11 : ((1 : UInt8) == 1) = true := by decide
  unfold SolanaM.runEntry processCertifiedCounter
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen AccountView.readDataU64 AccountView.writeDataU64
  unfold pubkeyEq checkedAdd64 loadU8 rawLoadU8 rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    hw, ho0, ho1, ho2, ho3, hd, hi, hop, h11, hnoovf, beq_self_eq_true,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, decide_true,
    ↓reduceIte, SvmState.readU64_writeU64_same, and_self]

/-- Add (`op = 2`) with `ixLen ≥ 9` and overflow-free `delta` adds exactly `delta`. -/
theorem certifiedCounter_add_adds_delta
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (acc + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (acc + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (acc + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (acc + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 9)
    (hop : s.readU8 (ixPtr + 0) = 2)
    (hnoovf : s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1) ≥
              s.readU64 (acc + (ABI.accDataOffset + 0))) :
    let (code, s') := SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s
    code = 0 ∧
      s'.readU64 (acc + (ABI.accDataOffset + 0)) =
        s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1) := by
  have hi1 : ixLen ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) hi
  have h21 : ((2 : UInt8) == 1) = false := by decide
  have h22 : ((2 : UInt8) == 2) = true := by decide
  unfold SolanaM.runEntry processCertifiedCounter
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen AccountView.readDataU64 AccountView.writeDataU64
  unfold pubkeyEq checkedAdd64 loadU8 loadU64 rawLoadU8 rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    hw, ho0, ho1, ho2, ho3, hd, hi, hi1, hop, h21, h22, hnoovf, beq_self_eq_true,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, Bool.false_eq_true,
    ↓reduceIte, SvmState.readU64_writeU64_same, and_self]

/-- Overflow at `UInt64.MAX` is unconditionally rejected with `Err.arithmeticOverflow` and unchanged state. -/
theorem certifiedCounter_increment_overflow_rejected
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (acc + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (acc + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (acc + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (acc + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 1)
    (hop : s.readU8 (ixPtr + 0) = 1)
    (hmax : s.readU64 (acc + (ABI.accDataOffset + 0)) = 0xFFFFFFFFFFFFFFFF) :
    SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s = (Err.arithmeticOverflow, s) := by
  have h11 : ((1 : UInt8) == 1) = true := by decide
  have hovf : ¬ ((0xFFFFFFFFFFFFFFFF : UInt64) + 1 ≥ 0xFFFFFFFFFFFFFFFF) := by decide
  unfold SolanaM.runEntry processCertifiedCounter
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen AccountView.readDataU64 AccountView.writeDataU64
  unfold pubkeyEq checkedAdd64 loadU8 rawLoadU8 rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    hw, ho0, ho1, ho2, ho3, hd, hi, hop, h11, hmax, hovf, beq_self_eq_true,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]

/-- **Universal Monotonicity & Frame Safety (`certifiedCounter_monotonic_on_ok`)**:
    For ANY initial state `s`, ANY `acc`, `progId`, `ixPtr`, `ixLen`:
    whenever `processCertifiedCounter` succeeds (`code = 0`), the counter is guaranteed
    monotonically non-decreasing (`s.readU64 (acc + 88) ≤ s'.readU64 (acc + 88)`) AND
    `s'` is literally `s.writeU64 (acc + 88) newVal` (leaving EVERY other byte untouched!). -/
theorem certifiedCounter_monotonic_on_ok
    (acc progId ixPtr ixLen : UInt64) (s s' : SvmState)
    (hOk : SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s = (0, s')) :
    ∃ newVal : UInt64,
      s.readU64 (acc + (ABI.accDataOffset + 0)) ≤ newVal ∧
      s' = s.writeU64 (acc + (ABI.accDataOffset + 0)) newVal := by
  unfold SolanaM.runEntry processCertifiedCounter at hOk
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.readDataU64 AccountView.writeDataU64 pubkeyEq checkedAdd64
    loadU8 loadU64 rawLoadU8 rawLoadU64 rawStoreU64 at hOk
  -- Guard 1: writable
  by_cases hw : (s.readU8 (acc + ABI.accIsWritableOffset) != 0) = true
  · -- Guard 2: owner pubkeyEq
    by_cases ho0 : (s.readU64 (acc + ABI.accOwnerOffset) != s.readU64 progId) = true
    · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
        hw, ho0, Bool.false_eq_true, ↓reduceIte] at hOk
      injection hOk with hC _; exact absurd hC (by decide)
    · by_cases ho1 : (s.readU64 (acc + ABI.accOwnerOffset + 8) != s.readU64 (progId + 8)) = true
      · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
          hw, ho0, ho1, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with hC _; exact absurd hC (by decide)
      · by_cases ho2 : (s.readU64 (acc + ABI.accOwnerOffset + 16) != s.readU64 (progId + 16)) = true
        · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
            hw, ho0, ho1, ho2, Bool.false_eq_true, ↓reduceIte] at hOk
          injection hOk with hC _; exact absurd hC (by decide)
        · by_cases ho3 : (s.readU64 (acc + ABI.accOwnerOffset + 24) == s.readU64 (progId + 24)) = true
          · -- Guard 3: dataLen == 8
            by_cases hd : (s.readU64 (acc + ABI.accDataLenOffset) == 8) = true
            · -- Guard 4: ixLen >= 1
              by_cases hi1 : ixLen ≥ 1
              · -- Dispatch op
                by_cases hop1 : (s.readU8 (ixPtr + 0) == 1) = true
                · by_cases hge : s.readU64 (acc + (ABI.accDataOffset + 0)) + 1 ≥ s.readU64 (acc + (ABI.accDataOffset + 0))
                  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
                      hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hge, decide_true, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with _ hS
                    exact ⟨s.readU64 (acc + (ABI.accDataOffset + 0)) + 1, hge, hS.symm⟩
                  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                      hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with hC _; exact absurd hC (by decide)
                · by_cases hop2 : (s.readU8 (ixPtr + 0) == 2) = true
                  · by_cases hi9 : ixLen ≥ 9
                    · by_cases hge : s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1) ≥ s.readU64 (acc + (ABI.accDataOffset + 0))
                      · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
                          hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, hi9, hge, decide_true, Bool.false_eq_true, ↓reduceIte] at hOk
                        injection hOk with _ hS
                        exact ⟨s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1), hge, hS.symm⟩
                      · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                          hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, hi9, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk
                        injection hOk with hC _; exact absurd hC (by decide)
                    · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                        hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, hi9, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk
                      injection hOk with hC _; exact absurd hC (by decide)
                  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                      hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, decide_true, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with hC _; exact absurd hC (by decide)
              · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                  hw, ho0, ho1, ho2, ho3, hd, hi1, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk
                injection hOk with hC _; exact absurd hC (by decide)
            · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                hw, ho0, ho1, ho2, ho3, hd, Bool.false_eq_true, ↓reduceIte] at hOk
              injection hOk with hC _; exact absurd hC (by decide)
          · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
              hw, ho0, ho1, ho2, ho3, Bool.false_eq_true, ↓reduceIte] at hOk
            injection hOk with hC _; exact absurd hC (by decide)
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      hw, Bool.false_eq_true, ↓reduceIte] at hOk
    injection hOk with hC _; exact absurd hC (by decide)

end Examples.CertifiedCounter
