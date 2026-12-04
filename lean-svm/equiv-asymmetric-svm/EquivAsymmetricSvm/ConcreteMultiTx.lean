/-
  EquivAsymmetricSvm.ConcreteMultiTx
  CONCRETE MULTI-TRANSACTION `Svm.SlotBank` PRESERVATION — DISCHARGING `hOkPres`!

  Unlike `BountyEndToEndTransfer.lean` (which parameterizes successful-tx preservation by an
  opaque `hOkPres` hypothesis), this module proves **CONCRETE** single-tx and multi-tx
  `Svm.SlotBank` invariant preservation for our REAL compiled production `SolanaM` program
  `Examples.CertifiedCounter.entrypoint` (1,160-byte sBPF v3 ELF, `prodTextWords`) directly
  inside `asymmetric-research/lean-svm`'s full transaction/block runtime (`Svm.executeTxn`,
  `Svm.SlotBank.commit`, `Svm.executeBlockTxns`):

  1. `flatMemView` / `mkMachStateFromSvm` / `machRefinesSvm_of_wf`: constructs a `MachState`
     witnessing `MachRefinesSvm` directly from ANY `WellFormedSvmMem` `Svm.Machine`.
  2. `serialize_flat_regions_and_fields`: proves directly from `Svm.serializeParameters` that
     under flat ABI (`cfg.vasAdjust = false`), `sr.regions = #[Svm.FlatInput.descriptor sr.buffer.size]`
     AND every record offset `AlignedInput.recordOffsets instr sr.preLens slot = some start`
     satisfies `start = 8 ∨ 10336 ≤ start` and holds the exact serialized `RecordFields` of
     the pre-execution account in `sr.buffer`!
  3. `prod_run_preserves_flat_input_shape`: proves directly from `prodTextWords` containing
     ZERO `call`/`syscall` (`0x85`) instructions that `Svm.run` on `prodTextWords` preserves
     `mem.input = FlatInput.regions b'` with `b'.size = b.size` for ANY `Svm.SyscallHandler`!
  4. `concrete_single_tx_preserves_counter_bank_inv` (**ZERO `hOkPres`!**):
     Discharges ALL four transaction classes concretely:
     - Failed transaction (`o.error ≠ none`): `Svm.SlotBank.failed_txn_preserves_program`
     - Unreferenced account (`counterKey ∉ a.keys`): `Svm.SlotBank.commitAccounts_account`
     - Foreign transaction (`program ∉ a.keys`): `Svm.SlotBank.commit_foreign`
     - Live BPF execution (`program ∈ a.keys`): `Svm.BpfRun.committed_slots` →
       `prod_elf_universal_exit_monotonicity` → `Svm.FlatInput.bufferAfter_of_size` →
       `Svm.AlignedOutput.RecordResult.read`!
  5. `concrete_multi_tx_slotbank_counter_monotonicity` (**ZERO `hOkPres`!**):
     Composes via `Svm.EveryTxn.preserves` across ANY finite block of transactions
     `Svm.executeBlockTxns b0 txs = .ok (bN, os)`!

  Pure kernel Lean: 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Svm.Proof.BankRecord
import Svm.Proof.BankHistory
import Svm.Proof.Foreign
import Svm.Proof.Rollback
import Svm.Proof.FlatInput
import Svm.Proof.FlatWriteback
import Svm.Proof.AlignedInput
import Svm.Proof.Lib.Post
import EquivAsymmetricSvm.ProductionEndToEnd

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.ProgramRefinement
open EquivAsymmetricSvm.ProductionArtifact

/-! ### 1. Constructing `MachState` & `MachRefinesSvm` From ANY `WellFormedSvmMem` `Svm.Machine` -/

/-- Canonical flat-address view of an `Svm.Memory` with `vasAdjust = false`, `stackGaps = false`,
    and at most 1 flat input region at `vaddrOffset = 0`. -/
def flatMemView (cfg : Svm.MemCfg) (m : Svm.Memory) (a : UInt64) : UInt8 :=
  let hi := (a >>> 32).toNat
  let lo := (a &&& 0xffffffff).toNat
  if hi = (if cfg.lowerRodata then 0 else 1) then m.rodata.get! lo
  else if hi = 2 then m.stack.get! lo
  else if hi = 3 then m.heap.get! lo
  else if hi = 4 then (m.bytes (.input 0)).get! lo
  else 0

/-- Canonical `MachState` corresponding to a `Svm.Machine` with `rodataBase = 0`. -/
def mkMachStateFromSvm (cfg : Svm.MemCfg) (m : Svm.Machine) : MachState where
  regs := fun r => if h : r.idx.toNat < 16 then m.getReg ⟨r.idx.toNat, h⟩ else 0
  mem := flatMemView cfg m.mem
  rodataBase := 0

private theorem u64_add_split_hi_lo (vaddr : UInt64) (k : Nat)
    (hLoFit : (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32) :
    ((vaddr + UInt64.ofNat k) >>> 32).toNat = (vaddr >>> 32).toNat ∧
    ((vaddr + UInt64.ofNat k) &&& 0xffffffff).toNat = (vaddr &&& 0xffffffff).toNat + k := by
  have hMask : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  have hLoEq : (vaddr &&& 0xffffffff).toNat = vaddr.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  have hHiEq : (vaddr >>> 32).toNat = vaddr.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]
  have hKlt : k < 2 ^ 64 := by omega
  have hVlt : vaddr.toNat < 2 ^ 64 := vaddr.toNat_lt
  have hDecomp : vaddr.toNat = 2 ^ 32 * (vaddr.toNat / 2 ^ 32) + vaddr.toNat % 2 ^ 32 :=
    (Nat.div_add_mod vaddr.toNat (2 ^ 32)).symm
  have hDivLt : vaddr.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hSumLt : vaddr.toNat + k < 2 ^ 64 := by
    have : vaddr.toNat % 2 ^ 32 + k < 2 ^ 32 := by omega
    omega
  have hAddNat : (vaddr + UInt64.ofNat k).toNat = vaddr.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hKlt, Nat.mod_eq_of_lt hSumLt]
  constructor
  · rw [UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow, hAddNat, hHiEq]
    omega
  · rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod (n := 32), hAddNat, hLoEq]
    omega

private theorem nat_lor_eq_add_mul_pow (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  by_cases hj : j < k
  · have hLow : (b * 2 ^ k).testBit j = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬(k ≤ j) by omega]
    rw [hLow, Bool.or_false]
    have hKSub : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; omega
    have hPos : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have hEven : 2 ∣ 2 ^ (k - j) := by
      obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [hm, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rcases hEven with ⟨q, hq⟩
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hDiv : (a + b * 2 ^ k) / 2 ^ j = a / 2 ^ j + b * (2 * q) := by
      rw [hKSub, hq, show b * (2 ^ j * (2 * q)) = (b * (2 * q)) * 2 ^ j by
        rw [Nat.mul_comm (2 ^ j), ← Nat.mul_assoc]]
      exact Nat.add_mul_div_right a (b * (2 * q)) hPos
    rw [hDiv]
    have hMod : (a / 2 ^ j + b * (2 * q)) % 2 = (a / 2 ^ j) % 2 := by
      have hMul2 : b * (2 * q) = (b * q) * 2 := by
        rw [Nat.mul_comm 2 q, ← Nat.mul_assoc]
      rw [hMul2]; exact Nat.add_mul_mod_self_right _ _ 2
    simp [hMod]
  · have hGe : k ≤ j := by omega
    have hALow : a.testBit j = false := by
      have hAlt : a < 2 ^ j := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hGe)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hAlt]
    rw [hALow, Bool.false_or]
    have hJSub : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hPosK : 0 < 2 ^ k := Nat.pow_pos (by decide)
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hDiv1 : (b * 2 ^ k) / 2 ^ j = b / 2 ^ (j - k) := by
      rw [hJSub, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel b hPosK]
    have hDiv2 : (a + b * 2 ^ k) / 2 ^ j = b / 2 ^ (j - k) := by
      rw [hJSub, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right a b hPosK,
          Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hDiv1, hDiv2]

private theorem loadBytes_eq_loadLE64_of_bytes (mem : UInt64 → UInt8) (b : ByteArray)
    (vaddr : UInt64) (off : Nat) (sz : MemSize)
    (hByte : ∀ k, k < (toSvmMemSz sz).bytes → mem (vaddr + UInt64.ofNat k) = b.get! (off + k)) :
    loadBytes mem vaddr sz = Svm.loadLE64 b off (toSvmMemSz sz).bytes := by
  have h0 : vaddr + UInt64.ofNat 0 = vaddr := by simp
  have hsh : ∀ (x : UInt8) (k : Nat), k ≤ 56 → (x.toUInt64 <<< UInt64.ofNat k).toNat = x.toNat * 2 ^ k := by
    intro x k hk
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 64),
        Nat.shiftLeft_eq]
    have hP : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
    have hX : x.toNat < 256 := x.toNat_lt
    have hMul : x.toNat * 2 ^ k < 256 * 2 ^ 56 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hX (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left 256 hP)
    exact Nat.mod_eq_of_lt (by omega)
  cases sz with
  | b1 =>
    have hb0 := hByte 0 (by decide); rw [h0] at hb0
    unfold loadBytes toSvmMemSz Svm.MemSz.bytes Svm.loadLE64
    dsimp only; rw [hb0]
    simp only [Svm.loadLE, Nat.add_zero]
    apply UInt64.toNat_inj.mp
    have hLt := (b.get! off).toNat_lt
    simp only [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mul_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : (b.get! off).toNat < 2 ^ 64)]
  | b2 =>
    have hb0 := hByte 0 (by decide); rw [h0] at hb0
    have hb1 : mem (vaddr + 1) = b.get! (off + 1) := hByte 1 (by decide)
    unfold loadBytes toSvmMemSz Svm.MemSz.bytes Svm.loadLE64
    dsimp only; rw [hb0, hb1]
    simp only [Svm.loadLE, Nat.add_zero]
    apply UInt64.toNat_inj.mp
    have h0l := (b.get! off).toNat_lt; have h1l := (b.get! (off + 1)).toNat_lt
    simp only [UInt64.toNat_or, UInt8.toNat_toUInt64,
      show (8 : UInt64) = UInt64.ofNat 8 from rfl, hsh _ 8 (by decide)]
    rw [nat_lor_eq_add_mul_pow _ _ 8 (by omega)]
    simp only [UInt64.toNat_ofNat', Nat.mul_zero, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | b4 =>
    have hb0 := hByte 0 (by decide); rw [h0] at hb0
    have hb1 : mem (vaddr + 1) = b.get! (off + 1) := hByte 1 (by decide)
    have hb2 : mem (vaddr + 2) = b.get! (off + 2) := hByte 2 (by decide)
    have hb3 : mem (vaddr + 3) = b.get! (off + 3) := hByte 3 (by decide)
    unfold loadBytes toSvmMemSz Svm.MemSz.bytes Svm.loadLE64
    dsimp only; rw [hb0, hb1, hb2, hb3]
    simp only [Svm.loadLE, Nat.add_zero]
    apply UInt64.toNat_inj.mp
    have h0l := (b.get! off).toNat_lt; have h1l := (b.get! (off + 1)).toNat_lt
    have h2l := (b.get! (off + 2)).toNat_lt; have h3l := (b.get! (off + 3)).toNat_lt
    simp only [UInt64.toNat_or, UInt8.toNat_toUInt64,
      show (8 : UInt64) = UInt64.ofNat 8 from rfl,
      show (16 : UInt64) = UInt64.ofNat 16 from rfl,
      show (24 : UInt64) = UInt64.ofNat 24 from rfl,
      hsh _ 8 (by decide), hsh _ 16 (by decide), hsh _ 24 (by decide)]
    rw [nat_lor_eq_add_mul_pow _ _ 8 (by omega),
        nat_lor_eq_add_mul_pow _ _ 16 (by omega),
        nat_lor_eq_add_mul_pow _ _ 24 (by omega)]
    simp only [UInt64.toNat_ofNat', Nat.mul_zero, Nat.add_zero,
      show off + 1 + 1 = off + 2 from by omega, show off + 2 + 1 = off + 3 from by omega]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | b8 =>
    have hb0 := hByte 0 (by decide); rw [h0] at hb0
    have hb1 : mem (vaddr + 1) = b.get! (off + 1) := hByte 1 (by decide)
    have hb2 : mem (vaddr + 2) = b.get! (off + 2) := hByte 2 (by decide)
    have hb3 : mem (vaddr + 3) = b.get! (off + 3) := hByte 3 (by decide)
    have hb4 : mem (vaddr + 4) = b.get! (off + 4) := hByte 4 (by decide)
    have hb5 : mem (vaddr + 5) = b.get! (off + 5) := hByte 5 (by decide)
    have hb6 : mem (vaddr + 6) = b.get! (off + 6) := hByte 6 (by decide)
    have hb7 : mem (vaddr + 7) = b.get! (off + 7) := hByte 7 (by decide)
    unfold loadBytes toSvmMemSz Svm.MemSz.bytes Svm.loadLE64
    dsimp only; rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    simp only [Svm.loadLE, Nat.add_zero]
    apply UInt64.toNat_inj.mp
    have h0l := (b.get! off).toNat_lt; have h1l := (b.get! (off + 1)).toNat_lt
    have h2l := (b.get! (off + 2)).toNat_lt; have h3l := (b.get! (off + 3)).toNat_lt
    have h4l := (b.get! (off + 4)).toNat_lt; have h5l := (b.get! (off + 5)).toNat_lt
    have h6l := (b.get! (off + 6)).toNat_lt; have h7l := (b.get! (off + 7)).toNat_lt
    simp only [UInt64.toNat_or, UInt8.toNat_toUInt64,
      show (8 : UInt64) = UInt64.ofNat 8 from rfl,
      show (16 : UInt64) = UInt64.ofNat 16 from rfl,
      show (24 : UInt64) = UInt64.ofNat 24 from rfl,
      show (32 : UInt64) = UInt64.ofNat 32 from rfl,
      show (40 : UInt64) = UInt64.ofNat 40 from rfl,
      show (48 : UInt64) = UInt64.ofNat 48 from rfl,
      show (56 : UInt64) = UInt64.ofNat 56 from rfl,
      hsh _ 8 (by decide), hsh _ 16 (by decide), hsh _ 24 (by decide),
      hsh _ 32 (by decide), hsh _ 40 (by decide), hsh _ 48 (by decide), hsh _ 56 (by decide)]
    rw [nat_lor_eq_add_mul_pow _ _ 8 (by omega),
        nat_lor_eq_add_mul_pow _ _ 16 (by omega),
        nat_lor_eq_add_mul_pow _ _ 24 (by omega),
        nat_lor_eq_add_mul_pow _ _ 32 (by omega),
        nat_lor_eq_add_mul_pow _ _ 40 (by omega),
        nat_lor_eq_add_mul_pow _ _ 48 (by omega),
        nat_lor_eq_add_mul_pow _ _ 56 (by omega)]
    simp only [UInt64.toNat_ofNat', Nat.mul_zero, Nat.add_zero,
      show off + 1 + 1 = off + 2 from by omega, show off + 2 + 1 = off + 3 from by omega,
      show off + 3 + 1 = off + 4 from by omega, show off + 4 + 1 = off + 5 from by omega,
      show off + 5 + 1 = off + 6 from by omega, show off + 6 + 1 = off + 7 from by omega]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **Constructive `MachRefinesSvm` Witness (`machRefinesSvm_of_wf`)**:
    ANY `WellFormedSvmMem` sBPF v3 `Svm.Machine` is refined by `mkMachStateFromSvm p.memCfg m`! -/
theorem machRefinesSvm_of_wf (p : Svm.Program) (m : Svm.Machine)
    (hVer : p.version = .v3) (hWf : WellFormedSvmMem p.memCfg m.mem) :
    MachRefinesSvm p (mkMachStateFromSvm p.memCfg m) m := by
  refine ⟨hVer, fun r hr => by simp [mkMachStateFromSvm, hr], ?_⟩
  intro sz vaddr l hTr
  unfold Svm.Memory.translate at hTr
  dsimp only at hTr
  rw [hWf.no_gaps] at hTr
  have hSzPos : 0 < (toSvmMemSz sz).bytes := by cases sz <;> decide
  have hUnmapped : ∀ off : Nat,
      (if (toSvmMemSz sz).bytes ≤ 0 - min off 0 then some ({ region := Svm.RegionId.unmapped, off } : Svm.Loc) else none) = none := by
    intro off
    split
    · omega
    · rfl
  cases hReg : (vaddr >>> 32).toNat with
  | zero =>
    rw [hReg] at hTr
    cases hLR : p.memCfg.lowerRodata with
    | false => rw [hLR, hUnmapped] at hTr; cases hTr
    | true =>
      rw [hLR] at hTr; simp only [Bool.false_eq_true, ↓reduceIte] at hTr
      split at hTr
      · rename_i hLe
        cases hTr
        have hFit : (vaddr &&& 0xffffffff).toNat + (toSvmMemSz sz).bytes ≤ m.mem.rodata.size := by omega
        have hLoFit : ∀ k, k < (toSvmMemSz sz).bytes → (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32 := by
          intro k hk; have := hWf.rodata_le; omega
        unfold Svm.Memory.load Svm.Memory.bytes
        apply loadBytes_eq_loadLE64_of_bytes
        intro k hk
        have ⟨hHi', hLo'⟩ := u64_add_split_hi_lo vaddr k (hLoFit k hk)
        simp [mkMachStateFromSvm, flatMemView, hHi', hLo', hReg, hLR]
      · cases hTr
  | succ r1 =>
    cases r1 with
    | zero =>
      rw [hReg] at hTr
      cases hLR : p.memCfg.lowerRodata with
      | true => rw [hLR, hUnmapped] at hTr; cases hTr
      | false =>
        rw [hLR] at hTr; simp only [Bool.false_eq_true, ↓reduceIte] at hTr
        split at hTr
        · rename_i hLe
          cases hTr
          have hFit : (vaddr &&& 0xffffffff).toNat + (toSvmMemSz sz).bytes ≤ m.mem.rodata.size := by omega
          have hLoFit : ∀ k, k < (toSvmMemSz sz).bytes → (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32 := by
            intro k hk; have := hWf.rodata_le; omega
          unfold Svm.Memory.load Svm.Memory.bytes
          apply loadBytes_eq_loadLE64_of_bytes
          intro k hk
          have ⟨hHi', hLo'⟩ := u64_add_split_hi_lo vaddr k (hLoFit k hk)
          simp [mkMachStateFromSvm, flatMemView, hHi', hLo', hReg, hLR]
        · cases hTr
    | succ r2 =>
      cases r2 with
      | zero =>
        rw [hReg] at hTr; simp only [Bool.false_eq_true, ↓reduceIte] at hTr
        split at hTr
        · rename_i hLe
          cases hTr
          have hFit : (vaddr &&& 0xffffffff).toNat + (toSvmMemSz sz).bytes ≤ m.mem.stack.size := by omega
          have hLoFit : ∀ k, k < (toSvmMemSz sz).bytes → (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32 := by
            intro k hk; have := hWf.stack_le; omega
          unfold Svm.Memory.load Svm.Memory.bytes
          apply loadBytes_eq_loadLE64_of_bytes
          intro k hk
          have ⟨hHi', hLo'⟩ := u64_add_split_hi_lo vaddr k (hLoFit k hk)
          have hNeRo : ¬ (2 = if p.memCfg.lowerRodata then 0 else 1) := by cases p.memCfg.lowerRodata <;> decide
          simp [mkMachStateFromSvm, flatMemView, hHi', hLo', hReg, hNeRo]
        · cases hTr
      | succ r3 =>
        cases r3 with
        | zero =>
          simp only [hReg] at hTr
          split at hTr
          · rename_i hLe
            cases hTr
            have hFit : (vaddr &&& 0xffffffff).toNat + (toSvmMemSz sz).bytes ≤ m.mem.heap.size := by omega
            have hLoFit : ∀ k, k < (toSvmMemSz sz).bytes → (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32 := by
              intro k hk; have := hWf.heap_le; omega
            unfold Svm.Memory.load Svm.Memory.bytes
            apply loadBytes_eq_loadLE64_of_bytes
            intro k hk
            have ⟨hHi', hLo'⟩ := u64_add_split_hi_lo vaddr k (hLoFit k hk)
            have hNeRo : ¬ (3 = if p.memCfg.lowerRodata then 0 else 1) := by cases p.memCfg.lowerRodata <;> decide
            simp [mkMachStateFromSvm, flatMemView, hHi', hLo', hReg, hNeRo]
          · cases hTr
        | succ r4 =>
          cases r4 with
          | zero =>
            rw [hReg] at hTr
            rcases hWf.input_wf with hIn0 | ⟨hIn1, hInProp⟩
            · have hNone : m.mem.input[m.mem.inputIdx (vaddr &&& 0xffffffff).toNat]? = none := by
                rw [Array.getElem?_eq_none (by omega)]
              rw [hNone] at hTr; cases hTr
            · cases hGet : m.mem.input[m.mem.inputIdx (vaddr &&& 0xffffffff).toNat]? with
              | none => rw [hGet] at hTr; cases hTr
              | some r =>
                rw [hGet] at hTr; dsimp only at hTr
                have hIdx0 : m.mem.inputIdx (vaddr &&& 0xffffffff).toNat = 0 := by
                  have hLt := (Array.getElem?_eq_some_iff.mp hGet).1; omega
                rw [hIdx0] at hGet hTr
                have ⟨hV0, hDataLe, hResLe⟩ := hInProp r hGet
                simp only [hV0, Nat.sub_zero, Bool.false_eq_true, Bool.false_and] at hTr
                split at hTr
                · cases hTr
                · rename_i hNotGt
                  cases hTr
                  have hFit : (vaddr &&& 0xffffffff).toNat + (toSvmMemSz sz).bytes ≤ r.data.size := by omega
                  have hLoFit : ∀ k, k < (toSvmMemSz sz).bytes → (vaddr &&& 0xffffffff).toNat + k < 2 ^ 32 := by
                    intro k hk; omega
                  unfold Svm.Memory.load
                  apply loadBytes_eq_loadLE64_of_bytes
                  intro k hk
                  have ⟨hHi', hLo'⟩ := u64_add_split_hi_lo vaddr k (hLoFit k hk)
                  have hNeRo : ¬ (4 = if p.memCfg.lowerRodata then 0 else 1) := by cases p.memCfg.lowerRodata <;> decide
                  simp [mkMachStateFromSvm, flatMemView, hHi', hLo', hReg, hNeRo, Svm.Memory.bytes, hGet]
          | succ _ =>
            rw [hReg, hUnmapped] at hTr; cases hTr

/-- Any input-region address `0x400000000 + k` (`k < 2^32`) is strictly outside `anyStackFrame rootSp`
    when `rootSp = Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize` (`0x200001000`, sBPF v3!). -/
theorem input_addr_not_in_anyStackFrame_v3 (k : Nat) (hk : k < 2 ^ 32) :
    ¬ anyStackFrame (Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize)
        (Svm.inputRegionStart + UInt64.ofNat k) := by
  intro ⟨d, hd, off, j, hLo, hHi, hj, hEq⟩
  have hS : (Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize).toNat = 0x200001000 := by decide
  have hI : Svm.inputRegionStart.toNat = 0x400000000 := by decide
  have hD : d < 64 := hd
  have hSign : (signExt16 off).toBitVec.toInt = off.toInt := by
    unfold signExt16
    exact BitVec.toInt_signExtend_of_le (by decide)
  have hOffNat : (signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
    have hI64 := BitVec.toInt_eq_toNat_cond (signExt16 off).toBitVec
    rw [hI64] at hSign
    change (if 2 * (signExt16 off).toNat < 2 ^ 64 then ((signExt16 off).toNat : Int)
            else ((signExt16 off).toNat : Int) - 2 ^ 64) = off.toInt at hSign
    have hLt := (signExt16 off).toNat_lt
    omega
  have hSpD : (Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize + UInt64.ofNat (d * 4096)).toNat =
      0x200001000 + d * 4096 := by
    rw [UInt64.toNat_add, hS, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : d * 4096 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x200001000 + d * 4096 < 2 ^ 64)]
  have hSpOff : (Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize + UInt64.ofNat (d * 4096) + signExt16 off).toNat =
      0x200001000 + d * 4096 - (-off.toInt).toNat := by
    rw [UInt64.toNat_add, hSpD, hOffNat]
    have hNeg : (-off.toInt).toNat ≤ 4096 := by omega
    have hSum : 0x200001000 + d * 4096 + (2 ^ 64 - (-off.toInt).toNat) =
        2 ^ 64 + (0x200001000 + d * 4096 - (-off.toInt).toNat) := by omega
    rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hRhs : (Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize + UInt64.ofNat (d * 4096) +
               signExt16 off + UInt64.ofNat j).toNat =
      0x200001000 + d * 4096 - (-off.toInt).toNat + j := by
    rw [UInt64.toNat_add, hSpOff, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
  have hLhs : (Svm.inputRegionStart + UInt64.ofNat k).toNat = 0x400000000 + k := by
    rw [UInt64.toNat_add, hI, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000000 + k < 2 ^ 64)]
  have hNat := congrArg UInt64.toNat hEq
  rw [hLhs, hRhs] at hNat
  omega

/-- Byte readout of an input buffer through `MachRefinesSvm` + `FlatInput.regions`. -/
theorem flat_input_byte_eq_of_ref {p : Svm.Program} {mst : MachState} {m : Svm.Machine}
    {out : ByteArray} (hRef : MachRefinesSvm p mst m) (hFlat : m.mem.input = Svm.FlatInput.regions out)
    (k : Nat) (hk : k < out.size) (hk32 : k < 2 ^ 32) :
    out.get! k = mst.mem (Svm.inputRegionStart + UInt64.ofNat k) := by
  have hTr : m.mem.translate p.memCfg (Svm.inputRegionStart + UInt64.ofNat k) 1 false =
      some ⟨.input 0, k⟩ :=
    Svm.FlatInput.translate hFlat p.memCfg k 1 false hk32 (by omega)
  have hLd := hRef.loads_eq .b1 (Svm.inputRegionStart + UInt64.ofNat k) ⟨.input 0, k⟩ hTr
  unfold loadBytes toSvmMemSz Svm.MemSz.bytes Svm.Memory.load at hLd
  rw [Svm.FlatInput.bytes_eq hFlat] at hLd
  apply UInt8.toNat_inj.mp
  have hEqNat := congrArg UInt64.toNat hLd
  simp only [UInt8.toNat_toUInt64, Svm.loadLE64, Svm.loadLE, Nat.mul_zero, Nat.add_zero,
    UInt64.toNat_ofNat'] at hEqNat
  have hLt : (out.get! k).toNat < 256 := (out.get! k).toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)] at hEqNat
  omega

/-! ### 2. `prodTextWords` Contains ZERO `call`/`syscall` (`0x85`) Words → Flat Input Shape Is Preserved -/

private theorem prodTextWords_no_call_decoded :
    prodTextWords.all (fun w => match Svm.decode .v3 (Svm.RawInstr.ofWord w) with
      | some (.call _ _) => false
      | _ => true) = true := by decide +kernel

private theorem prodTextWords_not_call {pc : Nat} {w : UInt64} {src : Svm.Reg} {imm : Svm.U32}
    (hW : prodTextWords[pc]? = some w) :
    Svm.decode .v3 (Svm.RawInstr.ofWord w) ≠ some (.call src imm) := by
  have hAll := Array.all_eq_true.mp prodTextWords_no_call_decoded
  rcases Array.getElem?_eq_some_iff.mp hW with ⟨hi, rfl⟩
  have hT := hAll pc hi
  intro hEq
  rw [hEq] at hT; cases hT

private theorem svm_exec_preserves_flat_input_shape
    (p : Svm.Program) (m m' : Svm.Machine) (insn : Svm.Instr)
    (hNoVas : p.memCfg.vasAdjust = false)
    (hExec : Svm.exec p m insn = .next m') :
    ∀ b : ByteArray, m.mem.input = Svm.FlatInput.regions b →
      ∃ b' : ByteArray, m'.mem.input = Svm.FlatInput.regions b' ∧ b'.size = b.size := by
  intro b hIn
  cases insn with
  | store sz dst off src =>
    unfold Svm.exec at hExec; dsimp only at hExec
    have hGrow : m.mem.growForWrite p.memCfg (m.getReg dst + Svm.sx16 off) sz.bytes = m.mem := by
      simp [Svm.Memory.growForWrite, hNoVas]
    rw [hGrow] at hExec
    cases hTr : m.mem.translate p.memCfg (m.getReg dst + Svm.sx16 off) sz.bytes true with
    | none => rw [hTr] at hExec; cases hExec
    | some l =>
      rw [hTr] at hExec; cases hExec
      dsimp only [Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setMem]
      cases hl : l.region with
      | rodata => exact ⟨b, by simp [Svm.Memory.store, Svm.Memory.setBytes, hl, hIn], rfl⟩
      | stack  => exact ⟨b, by simp [Svm.Memory.store, Svm.Memory.setBytes, hl, hIn], rfl⟩
      | heap   => exact ⟨b, by simp [Svm.Memory.store, Svm.Memory.setBytes, hl, hIn], rfl⟩
      | unmapped => exact ⟨b, by simp [Svm.Memory.store, Svm.Memory.setBytes, hl, hIn], rfl⟩
      | input idx =>
        cases idx with
        | zero =>
          refine ⟨Svm.storeLE b l.off (src.sx m).toNat sz.bytes, ?_, Svm.storeLE_size _ _ _ _⟩
          have hSt := Svm.FlatInput.store hIn l.off sz.bytes (src.sx m)
          have hLocEq : l = ⟨.input 0, l.off⟩ := by cases l; simp only [Svm.Loc.mk.injEq, and_true]; exact hl
          rw [hLocEq]; exact hSt
        | succ k =>
          refine ⟨b, ?_, rfl⟩
          simp [Svm.Memory.store, Svm.Memory.setBytes, hl, hIn, Svm.FlatInput.regions]
  | alu w op d src =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec
    exact ⟨b, hIn, rfl⟩
  | neg w d => unfold Svm.exec at hExec; cases hExec; exact ⟨b, hIn, rfl⟩
  | pqr w op d src =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec
    exact ⟨b, hIn, rfl⟩
  | hor64 d imm => unfold Svm.exec at hExec; cases hExec; exact ⟨b, hIn, rfl⟩
  | lddw d immLo =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec
    exact ⟨b, hIn, rfl⟩
  | endian big d bits =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec
    exact ⟨b, hIn, rfl⟩
  | load sz dst src off =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec
    exact ⟨b, hIn, rfl⟩
  | ja off => unfold Svm.exec at hExec; cases hExec; exact ⟨b, hIn, rfl⟩
  | jmp w c d src off =>
    unfold Svm.exec at hExec; dsimp only at hExec
    cases hExec
    refine ⟨b, ?_, rfl⟩
    cases w <;> dsimp only <;> split <;> exact hIn
  | call src imm =>
    unfold Svm.exec at hExec; dsimp only at hExec
    have hPush : ∀ m1, Svm.pushFrame p m = .ok m1 → m1.mem = m.mem := by
      intro m1 hp; unfold Svm.pushFrame at hp; split at hp <;> cases hp; rfl
    split at hExec
    · split at hExec
      · split at hExec <;> cases hExec
      · split at hExec
        · split at hExec
          · cases hExec
          · cases hP : Svm.pushFrame p m with
            | error _ => rw [hP] at hExec; cases hExec
            | ok m1 => rw [hP] at hExec; cases hExec; exact ⟨b, by rw [Svm.Machine.setPc, hPush m1 hP]; exact hIn, rfl⟩
        · cases hExec
    · split at hExec
      · cases hExec
      · split at hExec
        · cases hP : Svm.pushFrame p m with
          | error _ => rw [hP] at hExec; cases hExec
          | ok m1 => rw [hP] at hExec; cases hExec; exact ⟨b, by rw [Svm.Machine.setPc, hPush m1 hP]; exact hIn, rfl⟩
        · split at hExec
          · cases hExec
          · cases hP : Svm.pushFrame p m with
            | error _ => rw [hP] at hExec; cases hExec
            | ok m1 => rw [hP] at hExec; cases hExec; exact ⟨b, by rw [Svm.Machine.setPc, hPush m1 hP]; exact hIn, rfl⟩
  | callx dst src imm =>
    unfold Svm.exec at hExec; dsimp only at hExec
    have hPush : ∀ m1, Svm.pushFrame p m = .ok m1 → m1.mem = m.mem := by
      intro m1 hp; unfold Svm.pushFrame at hp; split at hp <;> cases hp; rfl
    cases hP : Svm.pushFrame p m with
    | error _ => rw [hP] at hExec; cases hExec
    | ok m1 =>
      rw [hP] at hExec; dsimp only at hExec
      generalize hVa : (if p.version.callxUsesSrcReg = true then m.getReg src
        else if p.version.callxUsesDstReg = true then m1.getReg dst
        else m1.getReg ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩) = vaddr at hExec
      split at hExec
      · cases hExec
      · cases hExec; exact ⟨b, by rw [Svm.Machine.setPc, hPush m1 hP]; exact hIn, rfl⟩
  | exit =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec
    exact ⟨b, hIn, rfl⟩

private theorem svm_exec_exit_mem (p : Svm.Program) (m m' : Svm.Machine) (insn : Svm.Instr)
    (hExec : Svm.exec p m insn = .exit m') : m'.mem = m.mem := by
  cases insn with
  | exit =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec <;> cases hExec; rfl
  | alu _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | neg _ _ => unfold Svm.exec at hExec; cases hExec
  | pqr _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | hor64 _ _ => unfold Svm.exec at hExec; cases hExec
  | lddw _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | endian _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | load _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | store _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | ja _ => unfold Svm.exec at hExec; cases hExec
  | jmp _ _ _ _ _ => unfold Svm.exec at hExec; cases hExec
  | call _ _ =>
    unfold Svm.exec at hExec; dsimp only at hExec
    split at hExec
    · split at hExec
      · split at hExec <;> cases hExec
      · split at hExec
        · split at hExec
          · cases hExec
          · cases hP : Svm.pushFrame p m <;> rw [hP] at hExec <;> cases hExec
        · cases hExec
    · split at hExec
      · cases hExec
      · split at hExec
        · cases hP : Svm.pushFrame p m <;> rw [hP] at hExec <;> cases hExec
        · split at hExec
          · cases hExec
          · cases hP : Svm.pushFrame p m <;> rw [hP] at hExec <;> cases hExec
  | callx d src imm =>
    unfold Svm.exec at hExec; dsimp only at hExec
    cases hP : Svm.pushFrame p m with
    | error _ => rw [hP] at hExec; cases hExec
    | ok m1 =>
      rw [hP] at hExec; dsimp only at hExec
      generalize hVa : (if p.version.callxUsesSrcReg = true then m.getReg src
        else if p.version.callxUsesDstReg = true then m1.getReg d
        else m1.getReg ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩) = vaddr at hExec
      split at hExec <;> cases hExec

private theorem svm_exec_syscall_only_call (p : Svm.Program) (m m' : Svm.Machine) (insn : Svm.Instr)
    (id : Svm.U32) (hExec : Svm.exec p m insn = .syscall id m') :
    ∃ src imm, insn = .call src imm := by
  cases insn with
  | call src imm => exact ⟨src, imm, rfl⟩
  | alu _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | neg _ _ => unfold Svm.exec at hExec; cases hExec
  | pqr _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | hor64 _ _ => unfold Svm.exec at hExec; cases hExec
  | lddw _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | endian _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | load _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | store _ _ _ _ => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec
  | ja _ => unfold Svm.exec at hExec; cases hExec
  | jmp _ _ _ _ _ => unfold Svm.exec at hExec; cases hExec
  | callx d src imm =>
    unfold Svm.exec at hExec; dsimp only at hExec
    cases hP : Svm.pushFrame p m with
    | error _ => rw [hP] at hExec; cases hExec
    | ok m1 =>
      rw [hP] at hExec; dsimp only at hExec
      generalize hVa : (if p.version.callxUsesSrcReg = true then m.getReg src
        else if p.version.callxUsesDstReg = true then m1.getReg d
        else m1.getReg ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩) = vaddr at hExec
      split at hExec <;> cases hExec
  | exit => unfold Svm.exec at hExec; dsimp only at hExec; split at hExec <;> cases hExec

private theorem svm_step_preserves_flat_input_shape
    (p : Svm.Program) (s s' : Svm.VmState)
    (hNoVas : p.memCfg.vasAdjust = false)
    (hStep : Svm.step p s = .next s') :
    ∀ b : ByteArray, s.mem.input = Svm.FlatInput.regions b →
      ∃ b' : ByteArray, s'.mem.input = Svm.FlatInput.regions b' ∧ b'.size = b.size := by
  intro b hIn
  unfold Svm.step at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · rename_i insn _
        cases hEx : Svm.exec p s.toMachine insn with
        | next m' =>
          rw [hEx] at hStep; cases hStep
          exact svm_exec_preserves_flat_input_shape p s.toMachine m' insn hNoVas hEx b hIn
        | exit _ => rw [hEx] at hStep; cases hStep
        | syscall _ _ => rw [hEx] at hStep; cases hStep
        | fault _ => rw [hEx] at hStep; cases hStep

private theorem svm_step_exit_preserves_mem
    (p : Svm.Program) (s s' : Svm.VmState)
    (hStep : Svm.step p s = .exit s') :
    s'.mem = s.mem := by
  unfold Svm.step at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · rename_i insn _
        cases hEx : Svm.exec p s.toMachine insn with
        | exit m' =>
          rw [hEx] at hStep; cases hStep
          exact svm_exec_exit_mem p s.toMachine m' insn hEx
        | next _ => rw [hEx] at hStep; cases hStep
        | syscall _ _ => rw [hEx] at hStep; cases hStep
        | fault _ => rw [hEx] at hStep; cases hStep

/-- Because `prodTextWords` contains ZERO `call`/`syscall` (`0x85`) words, `Svm.run` NEVER
    invokes any syscall handler and ALWAYS preserves `m.input = FlatInput.regions b'` with
    `b'.size = b.size`! -/
theorem prod_run_preserves_flat_input_shape {σ : Type}
    (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (hVer : p.version = .v3) (hTxt : p.text = prodTextWords)
    (hNoVas : p.memCfg.vasAdjust = false)
    (s0 sFinal : Svm.VmState) (env envFinal : σ) (b0 : ByteArray)
    (hIn0 : s0.mem.input = Svm.FlatInput.regions b0)
    (hRun : Svm.run p h s0 env = .exit sFinal envFinal) :
    ∃ bFinal : ByteArray,
      sFinal.mem.input = Svm.FlatInput.regions bFinal ∧ bFinal.size = b0.size := by
  unfold Svm.run at hRun
  suffices ∀ fuel (s : Svm.VmState) (e : σ) (b : ByteArray),
      s.mem.input = Svm.FlatInput.regions b →
      Svm.runFuel p h fuel s e = .exit sFinal envFinal →
      ∃ bFinal : ByteArray, sFinal.mem.input = Svm.FlatInput.regions bFinal ∧ bFinal.size = b.size by
    exact this (s0.cu + 1) s0 env b0 hIn0 hRun
  intro fuel
  induction fuel with
  | zero => intro s e b _ hR; simp [Svm.runFuel] at hR
  | succ f ih =>
    intro s e b hIn hR
    unfold Svm.runFuel at hR
    cases hSt : Svm.step p s with
    | next s1 =>
      rw [hSt] at hR
      rcases svm_step_preserves_flat_input_shape p s s1 hNoVas hSt b hIn with ⟨b1, hIn1, hSz1⟩
      rcases ih s1 e b1 hIn1 hR with ⟨bF, hInF, hSzF⟩
      exact ⟨bF, hInF, hSzF.trans hSz1⟩
    | exit s1 =>
      have hMem := svm_step_exit_preserves_mem p s s1 hSt
      rw [hSt] at hR; cases hR
      exact ⟨b, by rw [hMem]; exact hIn, rfl⟩
    | syscall id s1 =>
      exfalso
      unfold Svm.step at hSt
      cases hCu : s.cu with
      | zero => rw [hCu] at hSt; cases hSt
      | succ cu' =>
        rw [hCu] at hSt; dsimp only at hSt
        cases hW : p.text[s.pc]? with
        | none => rw [hW] at hSt; cases hSt
        | some w =>
          rw [hW] at hSt; dsimp only at hSt
          rw [hTxt] at hW
          cases hDec : Svm.decode p.version (Svm.RawInstr.ofWord w) with
          | none => rw [hDec] at hSt; cases hSt
          | some insn =>
            rw [hDec] at hSt; dsimp only at hSt
            cases hEx : Svm.exec p s.toMachine insn with
            | syscall _ m' =>
              rcases svm_exec_syscall_only_call p s.toMachine m' insn _ hEx with ⟨src, imm, rfl⟩
              rw [hVer] at hDec
              exact prodTextWords_not_call hW hDec
            | next _ => rw [hEx] at hSt; cases hSt
            | exit _ => rw [hEx] at hSt; cases hSt
            | fault _ => rw [hEx] at hSt; cases hSt
    | fault _ _ => rw [hSt] at hR; cases hR

/-! ### 3. General Flat Serialization & `RecordCursor` Offsets -/

/-- Every record offset assigned by `Svm.AlignedInput.recordOffsets` is EITHER `8` (the first
    account slot) OR `≥ 10336` (strictly past `[96, 104)`!). -/
theorem recordOffsets_eq_eight_or_ge_10336 (instr : Svm.InstrInfo) (pre : Array Nat)
    (slot start : Nat) (hOff : Svm.AlignedInput.recordOffsets instr pre slot = some start) :
    start = 8 ∨ 10336 ≤ start := by
  suffices ∀ n,
      (let c := Svm.AlignedInput.RecordCursor.before instr pre n
       (c.next = 8 ∨ 10336 ≤ c.next) ∧
       (c.seen.size > 0 → 10336 ≤ c.next) ∧
       (∀ j s, c.offset j = some s → s = 8 ∨ 10336 ≤ s)) by
    exact (this instr.accounts.size).2.2 slot start hOff
  intro n
  induction n with
  | zero =>
    refine ⟨Or.inl rfl, fun h0 => by simp [Svm.AlignedInput.RecordCursor.before] at h0,
            fun j s h => by cases h⟩
  | succ k ih =>
    rw [Svm.AlignedInput.RecordCursor.before_succ]
    dsimp only [Svm.AlignedInput.RecordCursor.advance]
    rcases ih with ⟨hNext, hSeenGe, hOffK⟩
    by_cases hSeen : (Svm.AlignedInput.RecordCursor.before instr pre k).seen.contains
        instr.accounts[k]!.indexInTxn = true
    · simp only [hSeen, ↓reduceIte]
      have hPos : (Svm.AlignedInput.RecordCursor.before instr pre k).seen.size > 0 := by
        by_cases hz : (Svm.AlignedInput.RecordCursor.before instr pre k).seen.size = 0
        · have hEmp : (Svm.AlignedInput.RecordCursor.before instr pre k).seen = #[] :=
            Array.eq_empty_of_size_eq_zero hz
          rw [hEmp] at hSeen; simp at hSeen
        · omega
      have hGe := hSeenGe hPos
      exact ⟨Or.inr (by omega), fun _ => by omega, hOffK⟩
    · simp only [hSeen, Bool.false_eq_true, ↓reduceIte]
      have hNR : 10336 ≤ Svm.AlignedInput.nextRecord (Svm.AlignedInput.RecordCursor.before instr pre k).next pre[k]! := by
        rw [Svm.AlignedInput.nextRecord_eq]; omega
      refine ⟨Or.inr hNR, fun _ => hNR, ?_⟩
      intro j s hJ
      split at hJ
      · cases hJ; exact hNext
      · exact hOffK j s hJ

private theorem post_forIn_range'_idx {ε β : Type} (I : Nat → β → Prop) :
    ∀ (k s : Nat) (init : β) (f : Nat → β → Except ε (ForInStep β)),
      (∀ i b, s ≤ i → i < s + k → I i b →
        Svm.Post (fun r => match r with | .yield b' => I (i + 1) b' | .done b' => I (s + k) b') (f i b)) →
      I s init →
      Svm.Post (I (s + k)) (forIn (List.range' s k) init f) := by
  intro k
  induction k with
  | zero =>
    intro s init f _ h0
    simp only [List.range'_zero, Nat.add_zero]
    exact Svm.Post.pure h0
  | succ k ih =>
    intro s init f hf h0
    rw [List.range'_succ, List.forIn_cons]
    refine Svm.Post.bind _ (hf s init (Nat.le_refl _) (by omega) h0) ?_
    intro r hr
    cases r with
    | done b => exact Svm.Post.pure hr
    | yield b =>
      have hEq : s + 1 + k = s + (k + 1) := by omega
      rw [← hEq]
      exact ih (s + 1) b f (fun i b' h1 h2 hI => by
        have hStep := hf i b' (by omega) (by omega) hI
        exact ⟨fun a ha => by
          have := hStep.out a ha
          cases a with
          | yield b'' => exact this
          | done b'' => rw [hEq]; exact this⟩) hr

private theorem post_forIn_range_idx {ε β : Type} (I : Nat → β → Prop) (n : Nat) (init : β)
    (f : Nat → β → Except ε (ForInStep β))
    (hf : ∀ i b, i < n → I i b →
      Svm.Post (fun r => match r with | .yield b' => I (i + 1) b' | .done b' => I n b') (f i b))
    (h0 : I 0 init) :
    Svm.Post (I n) (forIn [0:n] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa using post_forIn_range'_idx I n 0 init f (fun i b _ hi hI => by
    simpa using hf i b (by omega) hI) h0

private theorem list_findIdx?_take_some {α : Type} (p : α → Bool) (xs : List α) (i k : Nat)
    (h : (xs.take i).findIdx? p = some k) :
    ∃ (hk : k < min i xs.length), p xs[k] = true := by
  have h1 := List.findIdx?_eq_some_iff_findIdx_eq.mp h
  have hLen : (xs.take i).length = min i xs.length := List.length_take
  have hk : k < min i xs.length := by rw [← hLen]; exact h1.1
  have hLtF : (xs.take i).findIdx p < (xs.take i).length := by rw [h1.2]; exact h1.1
  have hElem : p (xs.take i)[k] = true := by
    have := List.findIdx_getElem (w := hLtF)
    simpa [h1.2] using this
  rw [List.getElem_take] at hElem
  exact ⟨hk, hElem⟩

private theorem list_findIdx?_take_none {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (h : (xs.take i).findIdx? p = none) :
    ∀ j (hj : j < min i xs.length), p xs[j] = false := by
  intro j hj
  have hLen : (xs.take i).length = min i xs.length := List.length_take
  have hj' : j < (xs.take i).length := by omega
  have hAll := List.findIdx?_eq_none_iff.mp h
  have hF := hAll (xs.take i)[j] (List.getElem_mem hj')
  rw [List.getElem_take] at hF
  exact hF

private theorem bytes_zeros_size (n : Nat) : (Svm.Bytes.zeros n).size = n := by
  change (Array.replicate n (0 : UInt8)).size = n
  exact Array.size_replicate

private theorem u64le_size (n : Nat) : (Svm.Serialize.u64le n).size = 8 := by
  simp [Svm.Serialize.u64le, Svm.Bytes.u64le, Svm.Bytes.le, bytes_zeros_size]

private theorem array_set!_self_getElem! {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ i (by rw [Array.size_setIfInBounds]; exact hi),
      Array.getElem_setIfInBounds_self]

/-- Under flat ABI (`cfg.vasAdjust = false`), `Svm.serializeParameters cfg t instr false = .ok sr`
    (with wire indices `< 256`, which ALWAYS holds for `tx.instrInfo`!) ALWAYS produces the single
    flat descriptor `#[Svm.FlatInput.descriptor sr.buffer.size]` AND populates every non-duplicate
    slot's `RecordFields` at its exact `recordOffsets` position! -/
theorem serialize_flat_regions_and_fields (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx)
    (instr : Svm.InstrInfo) (sr : Svm.Serialized)
    (hFlat : cfg.vasAdjust = false)
    (hIdx256 : ∀ ia ∈ instr.accounts, ia.indexInTxn < 256)
    (hSer : Svm.serializeParameters cfg t instr false = .ok sr) :
    sr.regions = #[Svm.FlatInput.descriptor sr.buffer.size] ∧
    (∀ slot start, Svm.AlignedInput.recordOffsets instr sr.preLens slot = some start →
      ∃ acc key, t.accounts[slot]? = some acc ∧ t.keys[slot]? = some key ∧
        Svm.AlignedInput.RecordFields sr.buffer start key acc) := by
  unfold Svm.serializeParameters Svm.Serialize.run at hSer
  dsimp only at hSer
  split at hSer
  · cases hSer
  split at hSer
  · rename_i progKey hProgKey
    have hRecAppend : ∀ (b tail : ByteArray) (start : Nat) (k : Svm.Pubkey) (a : Svm.Account),
        Svm.AlignedInput.RecordFields b start k a →
        Svm.AlignedInput.RecordFields (b ++ tail) start k a := fun b tail start k a h =>
      ⟨h.keyBytes.append tail, h.data.append tail,
       h.lengthWord.append tail, h.ownerBytes.append tail, h.lamportWord.append tail⟩
    have hWriteAccFlat : ∀ (st : Svm.Serialize.St) (i : Nat) (data : ByteArray) (canCh : Bool),
        let st' := (Svm.Serialize.writeAccount cfg st i data false canCh).1
        st'.regions = st.regions ∧ st'.regionStart = st.regionStart ∧
        st'.buf = st.buf ++ data ++ Svm.Serialize.zeros (Svm.maxPermittedDataIncrease +
          (Svm.Serialize.alignUp data.size Svm.bpfAlignOfU128 - data.size)) := by
      intro st i data canCh
      unfold Svm.Serialize.writeAccount
      simp only [hFlat, Bool.false_eq_true, ↓reduceIte, Svm.Serialize.St.push, ByteArray.append_assoc]
      exact ⟨rfl, rfl, rfl⟩
    let LoopInv (i : Nat) (b : Svm.Serialize.St × Array Svm.AccMeta × Array Nat) : Prop :=
      let (s, _, preLens) := b
      let c := Svm.AlignedInput.RecordCursor.before instr preLens i
      s.regions = #[] ∧ s.regionStart = 0 ∧ s.buf.size = c.next ∧
      preLens.size = instr.accounts.size ∧
      (∀ slot, c.seen.contains slot = true ↔ ∃ j < i, instr.accounts[j]!.indexInTxn = slot) ∧
      (∀ slot start, c.offset slot = some start →
         ∃ acc key, t.accounts[slot]? = some acc ∧ t.keys[slot]? = some key ∧
           Svm.AlignedInput.RecordFields s.buf start key acc)
    have hPostAll : Svm.Post (fun sr' =>
        sr'.regions = #[Svm.FlatInput.descriptor sr'.buffer.size] ∧
        (∀ slot start, Svm.AlignedInput.recordOffsets instr sr'.preLens slot = some start →
          ∃ acc key, t.accounts[slot]? = some acc ∧ t.keys[slot]? = some key ∧
            Svm.AlignedInput.RecordFields sr'.buffer start key acc))
        (Svm.Serialize.writeParameters cfg t instr false progKey) := by
      unfold Svm.Serialize.writeParameters
      dsimp only
      refine Svm.Post.bind (LoopInv instr.accounts.size) ?_ ?_
      · apply post_forIn_range_idx LoopInv instr.accounts.size
        · intro i b hi hInv
          rcases b with ⟨s, metas, preLens⟩
          rcases hInv with ⟨hReg, hRStart, hBufSz, hPreSz, hSeenIff, hRecs⟩
          dsimp only
          have hIaEq : instr.accounts.getD i default = instr.accounts[i]! := by
            simp [Array.getD, hi, getElem!_pos]
          have hIdxByteEq : ∀ (j : Nat) (hj : j < instr.accounts.size),
              (Svm.Serialize.indexByte instr.accounts[j] == Svm.Serialize.indexByte (instr.accounts.getD i default)) = true ↔
              instr.accounts[j]!.indexInTxn = instr.accounts[i]!.indexInTxn := by
            intro j hj
            have hJlt : instr.accounts[j].indexInTxn < 256 := hIdx256 _ (Array.getElem_mem hj)
            have hIlt : instr.accounts[i].indexInTxn < 256 := hIdx256 _ (Array.getElem_mem hi)
            rw [hIaEq, getElem!_pos instr.accounts j hj, getElem!_pos instr.accounts i hi]
            simp only [beq_iff_eq, Svm.Serialize.indexByte, Fin.ext_iff, Fin.val_ofNat,
              Nat.mod_eq_of_lt hJlt, Nat.mod_eq_of_lt hIlt]
          have hDupIff : ∀ first, Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = some first →
              (Svm.AlignedInput.RecordCursor.before instr preLens i).seen.contains instr.accounts[i]!.indexInTxn = true := by
            intro first hD
            unfold Svm.Serialize.duplicateOf at hD
            rcases list_findIdx?_take_some _ _ _ _ hD with ⟨hFlt, hProp⟩
            have hFltI : first < i := by omega
            have hFltSz : first < instr.accounts.size := by omega
            have hElem : instr.accounts.toList[first]'(by simpa using hFltSz) = instr.accounts[first]'hFltSz := rfl
            rw [hElem] at hProp
            exact (hSeenIff _).mpr ⟨first, hFltI, (hIdxByteEq first hFltSz).mp hProp⟩
          have hNoDupIff : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none →
              (Svm.AlignedInput.RecordCursor.before instr preLens i).seen.contains instr.accounts[i]!.indexInTxn = false := by
            intro hN
            by_cases hc : (Svm.AlignedInput.RecordCursor.before instr preLens i).seen.contains instr.accounts[i]!.indexInTxn = true
            · exfalso
              rcases (hSeenIff _).mp hc with ⟨j, hj, hIdxEq⟩
              unfold Svm.Serialize.duplicateOf at hN
              have hJsz : j < instr.accounts.size := by omega
              have hF := list_findIdx?_take_none _ _ _ hN j (by simp; omega)
              have hElem : instr.accounts.toList[j]'(by simpa using hJsz) = instr.accounts[j]'hJsz := rfl
              rw [hElem] at hF
              have hT := (hIdxByteEq j hJsz).mpr hIdxEq
              rw [hT] at hF; cases hF
            · exact Bool.eq_false_iff.mpr hc
          cases hDup : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
          | some first =>
            apply Svm.Post.pure
            have hCSeen := hDupIff first hDup
            refine ⟨hReg, hRStart, ?_, hPreSz, ?_, ?_⟩
            · rw [Svm.AlignedInput.RecordCursor.before_succ]
              simp only [Svm.AlignedInput.RecordCursor.advance, hCSeen, ↓reduceIte,
                Svm.Serialize.St.push, ByteArray.size_append, hBufSz]
              have h1 : (ByteArray.mk #[UInt8.ofNat first]).size = 1 := rfl
              have h7 : (Svm.Serialize.zeros (Svm.AlignedRecord.duplicateSize - 1)).size = 7 := by decide
              omega
            · intro slot
              rw [Svm.AlignedInput.RecordCursor.before_succ]
              simp only [Svm.AlignedInput.RecordCursor.advance, hCSeen, ↓reduceIte, hSeenIff]
              constructor
              · rintro ⟨j, hj, eq⟩; exact ⟨j, by omega, eq⟩
              · rintro ⟨j, hj, eq⟩
                by_cases hje : j = i
                · subst hje; rw [← eq]; exact (hSeenIff _).mp hCSeen
                · exact ⟨j, by omega, eq⟩
            · intro slot start hOff
              rw [Svm.AlignedInput.RecordCursor.before_succ] at hOff
              simp only [Svm.AlignedInput.RecordCursor.advance, hCSeen, ↓reduceIte] at hOff
              rcases hRecs slot start hOff with ⟨acc, key, hA, hK, hRF⟩
              exact ⟨acc, key, hA, hK, hRecAppend _ _ _ _ _ hRF⟩
          | none =>
            cases hAcc : t.accounts[(instr.accounts.getD i default).indexInTxn]? with
            | none => exact Svm.Post.throw _
            | some acc =>
              cases hKey : t.keys[(instr.accounts.getD i default).indexInTxn]? with
              | none => exact Svm.Post.throw _
              | some key =>
                apply Svm.Post.pure
                have hNotSeen := hNoDupIff hDup
                have hPreBefore : Svm.AlignedInput.RecordCursor.before instr (preLens.set! i acc.data.size) i =
                    Svm.AlignedInput.RecordCursor.before instr preLens i :=
                  Svm.AlignedInput.RecordCursor.before_set instr preLens (Nat.le_refl i) acc.data.size
                have hPreAt : (preLens.set! i acc.data.size)[i]! = acc.data.size :=
                  array_set!_self_getElem! preLens i acc.data.size (by omega)
                let hdr := Svm.AlignedRecord.header
                  (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable
                  acc.executable key acc.owner acc.lamports acc.data.size
                let pad := Svm.Serialize.zeros (Svm.maxPermittedDataIncrease +
                  (Svm.Serialize.alignUp acc.data.size Svm.bpfAlignOfU128 - acc.data.size))
                let rent := Svm.Serialize.u64le (2 ^ 64 - 1)
                have hWA := hWriteAccFlat (s.push hdr) i acc.data (t.canDataBeChanged instr i).isOk
                have hFlagSz : ∀ fl : Bool, (Svm.Serialize.flag fl).size = 1 := fun fl => by cases fl <;> rfl
                have h255Sz : ({ data := #[255] } : ByteArray).size = 1 := rfl
                have hHdrSz : hdr.size = 88 := by
                  simp [hdr, Svm.AlignedRecord.header, u64le_size, bytes_zeros_size,
                        hFlagSz, h255Sz, key.size_eq, acc.owner.size_eq]
                have hBufEq : ((Svm.Serialize.writeAccount cfg (s.push hdr) i acc.data false
                    (t.canDataBeChanged instr i).isOk).1.push rent).buf =
                    s.buf ++ hdr ++ acc.data ++ pad ++ rent := by
                  change (Svm.Serialize.writeAccount cfg (s.push hdr) i acc.data false
                    (t.canDataBeChanged instr i).isOk).1.buf ++ rent = _
                  rw [hWA.2.2]
                  simp only [pad, Svm.Serialize.St.push, ByteArray.append_assoc]
                refine ⟨by change (Svm.Serialize.writeAccount cfg (s.push hdr) i acc.data false
                             (t.canDataBeChanged instr i).isOk).1.regions = #[]
                           rw [hWA.1]; exact hReg,
                        by change (Svm.Serialize.writeAccount cfg (s.push hdr) i acc.data false
                             (t.canDataBeChanged instr i).isOk).1.regionStart = 0
                           rw [hWA.2.1]; exact hRStart, ?_,
                        by rw [Array.size_set!]; exact hPreSz, ?_, ?_⟩
                · rw [Svm.AlignedInput.RecordCursor.before_succ, hPreBefore, hPreAt]
                  simp only [Svm.AlignedInput.RecordCursor.advance, hNotSeen, Bool.false_eq_true, ↓reduceIte]
                  change ((Svm.Serialize.writeAccount cfg (s.push hdr) i acc.data false
                    (t.canDataBeChanged instr i).isOk).1.push rent).buf.size = _
                  rw [hBufEq]
                  simp only [ByteArray.size_append, hBufSz, hHdrSz]
                  have hPadSz : pad.size = Svm.maxPermittedDataIncrease +
                      (Svm.Serialize.alignUp acc.data.size Svm.bpfAlignOfU128 - acc.data.size) := by
                    exact bytes_zeros_size _
                  have hRentSz : rent.size = 8 := u64le_size _
                  have hAlignGe : acc.data.size ≤ Svm.Serialize.alignUp acc.data.size 8 := by
                    unfold Svm.Serialize.alignUp; omega
                  rw [hPadSz, hRentSz, Svm.AlignedInput.nextRecord_eq]
                  unfold Svm.maxPermittedDataIncrease Svm.bpfAlignOfU128 at *
                  omega
                · intro slot
                  rw [Svm.AlignedInput.RecordCursor.before_succ, hPreBefore]
                  simp only [Svm.AlignedInput.RecordCursor.advance, hNotSeen, Bool.false_eq_true,
                    ↓reduceIte, Array.contains_push, Bool.or_eq_true, beq_iff_eq, hSeenIff]
                  constructor
                  · rintro (⟨j, hj, eq⟩ | rfl)
                    · exact ⟨j, by omega, eq⟩
                    · exact ⟨i, by omega, rfl⟩
                  · rintro ⟨j, hj, eq⟩
                    by_cases hje : j = i
                    · subst hje; exact Or.inr eq.symm
                    · exact Or.inl ⟨j, by omega, eq⟩
                · intro slot start hOff
                  rw [Svm.AlignedInput.RecordCursor.before_succ, hPreBefore] at hOff
                  simp only [Svm.AlignedInput.RecordCursor.advance, hNotSeen, Bool.false_eq_true,
                    ↓reduceIte] at hOff
                  change ∃ acc' key', t.accounts[slot]? = some acc' ∧ t.keys[slot]? = some key' ∧
                    Svm.AlignedInput.RecordFields ((Svm.Serialize.writeAccount cfg (s.push hdr) i acc.data false
                      (t.canDataBeChanged instr i).isOk).1.push rent).buf start key' acc'
                  rw [hBufEq]
                  by_cases hSlotEq : slot = instr.accounts[i]!.indexInTxn
                  · subst hSlotEq
                    simp only [↓reduceIte, Option.some.injEq] at hOff
                    subst hOff
                    rw [hIaEq] at hAcc hKey
                    refine ⟨acc, key, hAcc, hKey, ?_⟩
                    have hRF0 : Svm.AlignedInput.RecordFields (s.buf ++ hdr ++ acc.data) s.buf.size key acc := by
                      let flg : ByteArray := ByteArray.mk #[255,
                        if (instr.accounts.getD i default).isSigner then 1 else 0,
                        if (instr.accounts.getD i default).isWritable then 1 else 0,
                        if acc.executable then 1 else 0, 0, 0, 0, 0]
                      have hHdrDecomp : hdr =
                          flg ++ key.bytes ++ acc.owner.bytes ++
                          Svm.Serialize.u64le acc.lamports ++ Svm.Serialize.u64le acc.data.size := by
                        rfl
                      have hP8 : flg.size = 8 := rfl
                      have hLamSz : (Svm.Serialize.u64le acc.lamports).size = 8 := u64le_size _
                      refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      · rw [hHdrDecomp]
                        simpa [ByteArray.append_assoc, ByteArray.size_append, hP8, Nat.add_assoc] using
                          (Svm.BytesAt.right (s.buf ++ flg) key.bytes).append
                            (acc.owner.bytes ++ Svm.Serialize.u64le acc.lamports ++ Svm.Serialize.u64le acc.data.size ++ acc.data)
                      · simpa [ByteArray.size_append, hHdrSz] using
                          Svm.BytesAt.right (s.buf ++ hdr) acc.data
                      · rw [hHdrDecomp]
                        simpa [ByteArray.append_assoc, ByteArray.size_append, hP8, key.size_eq, acc.owner.size_eq, hLamSz, Nat.add_assoc] using
                          (Svm.BytesAt.right (s.buf ++ flg ++ key.bytes ++ acc.owner.bytes ++ Svm.Serialize.u64le acc.lamports)
                            (Svm.Serialize.u64le acc.data.size)).append acc.data
                      · rw [hHdrDecomp]
                        simpa [ByteArray.append_assoc, ByteArray.size_append, hP8, key.size_eq, Nat.add_assoc] using
                          (Svm.BytesAt.right (s.buf ++ flg ++ key.bytes) acc.owner.bytes).append
                            (Svm.Serialize.u64le acc.lamports ++ Svm.Serialize.u64le acc.data.size ++ acc.data)
                      · rw [hHdrDecomp]
                        simpa [ByteArray.append_assoc, ByteArray.size_append, hP8, key.size_eq, acc.owner.size_eq, Nat.add_assoc] using
                          (Svm.BytesAt.right (s.buf ++ flg ++ key.bytes ++ acc.owner.bytes)
                            (Svm.Serialize.u64le acc.lamports)).append
                            (Svm.Serialize.u64le acc.data.size ++ acc.data)
                    rw [← hBufSz]
                    exact hRecAppend _ _ _ _ _ (hRecAppend _ _ _ _ _ hRF0)
                  · simp only [hSlotEq, ↓reduceIte] at hOff
                    rcases hRecs slot start hOff with ⟨acc0, key0, hA0, hK0, hRF0⟩
                    exact ⟨acc0, key0, hA0, hK0,
                      hRecAppend _ _ _ _ _ (hRecAppend _ _ _ _ _ (hRecAppend _ _ _ _ _ (hRecAppend _ _ _ _ _ hRF0)))⟩
        · refine ⟨rfl, rfl, ?_, by simp,
                  fun slot => by simp [Svm.AlignedInput.RecordCursor.before],
                  fun slot start h => by cases h⟩
          simp [Svm.AlignedInput.RecordCursor.before, Svm.Serialize.St.push, u64le_size]
      · rintro ⟨s, metas, preLens⟩ ⟨hReg, hRStart, _, _, _, hRecs⟩
        dsimp only
        let sTr := ((s.push (Svm.Serialize.u64le instr.data.size)).push instr.data).push progKey.bytes
        have hRecsTr : ∀ slot start, Svm.AlignedInput.recordOffsets instr preLens slot = some start →
            ∃ acc key, t.accounts[slot]? = some acc ∧ t.keys[slot]? = some key ∧
              Svm.AlignedInput.RecordFields sTr.buf start key acc := by
          intro slot start hOff
          rcases hRecs slot start hOff with ⟨acc, key, hA, hK, hRF⟩
          exact ⟨acc, key, hA, hK, hRecAppend _ _ _ _ _ (hRecAppend _ _ _ _ _ (hRecAppend _ _ _ _ _ hRF))⟩
        by_cases hDAP : cfg.directAccountPointers = true
        · simp only [hDAP, Bool.not_false, Bool.true_and, ↓reduceIte]
          let sPad := sTr.push (Svm.Serialize.zeros (Svm.Serialize.alignUp sTr.vaddr Svm.bpfAlignOfU128 - sTr.vaddr))
          refine Svm.Post.bind (fun s' =>
              s'.regions = #[] ∧ s'.regionStart = 0 ∧
              ∀ slot start, Svm.AlignedInput.recordOffsets instr preLens slot = some start →
                ∃ acc key, t.accounts[slot]? = some acc ∧ t.keys[slot]? = some key ∧
                  Svm.AlignedInput.RecordFields s'.buf start key acc) ?_ ?_
          · apply Svm.Post.forIn_range
            · intro i s' ⟨hR, hRS, hRec⟩
              apply Svm.Post.pure
              exact ⟨hR, hRS, fun slot start hOff =>
                let ⟨acc, key, hA, hK, hRF⟩ := hRec slot start hOff
                ⟨acc, key, hA, hK, hRecAppend _ _ _ _ _ hRF⟩⟩
            · exact ⟨hReg, hRStart, fun slot start hOff =>
                let ⟨acc, key, hA, hK, hRF⟩ := hRecsTr slot start hOff
                ⟨acc, key, hA, hK, hRecAppend _ _ _ _ _ hRF⟩⟩
          · intro sEnd ⟨hRE, hRSE, hRecE⟩
            apply Svm.Post.pure
            refine ⟨?_, hRecE⟩
            simp [Svm.Serialize.St.pushRegion, Svm.Serialize.St.regionsEnd, Svm.FlatInput.descriptor, hRE, hRSE]
        · simp only [hDAP, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          apply Svm.Post.pure
          refine ⟨?_, hRecsTr⟩
          simp [Svm.Serialize.St.push, Svm.Serialize.St.pushRegion, Svm.Serialize.St.regionsEnd, Svm.FlatInput.descriptor, hReg, hRStart]
    exact hPostAll.out sr hSer
  · cases hSer

/-! ### 4. Concrete Multi-Transaction `SlotBank` Preservation (DISCHARGING `hOkPres`!) -/

/-- **Concrete Bank-Level Counter Invariant (`CounterBankInv`)**:
    The deployed counter account `counterKey` in `Svm.SlotBank` `b` is:
    - funded (`lamports ≠ 0`),
    - owned by `program`,
    - non-executable (`executable = false`),
    - exactly 8 bytes wide (`data.size = 8`), and
    - holds a little-endian `u64` counter value `≥ minCount`. -/
def CounterBankInv (program counterKey : Svm.Pubkey) (minCount : Nat) (b : Svm.SlotBank) : Prop :=
  let acc := b.get counterKey
  acc.lamports ≠ 0 ∧
  acc.owner = program ∧
  acc.executable = false ∧
  acc.data.size = 8 ∧
  minCount ≤ Svm.loadLE acc.data 0 8

/-- **Transparent Deployment & Transaction Precondition (`DeployedCounterTxn`)** — **ZERO `hOkPres`!**
    States ONLY transparent runtime/deployment facts (NO assumed invariant preservation!):
    1. `counterKey` is never the fee payer or durable nonce account of a successful transaction.
    2. Whenever a successful transaction touches `program`, it executes a single flat-ABI
       instruction targeting `program`, whose deployed ELF matches our certified 1,160-byte
       `Examples.CertifiedCounter` binary (`rp.program.version = .v3`, `rp.program.entryPc = 0`,
       `rp.program.text = prodTextWords`, `rp.loaded.rodataSz = 0`), with standard runtime bounds
       (`heapSize ≤ heapMax`, `lamports < 2^64`, `sr.buffer.size ≤ 2^32`). -/
def DeployedCounterTxn (program counterKey : Svm.Pubkey)
    (b : Svm.SlotBank) (tx : Svm.Txn) (o : Svm.TxnOutcome) : Prop :=
  o.error = none →
  ∀ a : Svm.Admitted, Svm.admitTxn b.toBank tx = .ok a →
    a.keys[0]? ≠ some counterKey ∧
    (∀ n, a.nonce = some n → a.keys[n.index]? ≠ some counterKey) ∧
    (program ∈ a.keys →
      b.features.active .virtual_address_space_adjustments = false ∧
      ∃ (ix : Svm.CompiledInstr) (rp : Svm.ReadyProgram),
        tx.instrs = #[ix] ∧
        let t := a.instructionContext tx o.feePayerLamports
        let env := a.executionEnv b.toBank t.accounts
        let instr := tx.instrInfo a.writable ix
        t.programKey? instr = some program ∧
        env.bpfTarget? (t.topLevelContext instr 0) instr = some (rp, false) ∧
        rp.program.version = .v3 ∧
        rp.program.entryPc = 0 ∧
        rp.program.text = prodTextWords ∧
        rp.program.memCfg.vasAdjust = false ∧
        rp.program.memCfg.stackGaps = false ∧
        rp.loaded.rodataSz = 0 ∧
        env.heapSize ≤ Svm.heapMax ∧
        (b.get counterKey).lamports < 2 ^ 64 ∧
        (∀ idx ∈ ix.accounts, idx < 256) ∧
        (∀ sr, Svm.serializeParameters (.ofFeatures env.features) (t.bpfTopLevel instr 0) instr false = .ok sr →
          sr.buffer.size ≤ 2 ^ 32))

private theorem byteArray_extract_eq_of_bytes_eq (b1 b2 : ByteArray) (lo hi : Nat)
    (hHi1 : hi ≤ b1.size) (hHi2 : hi ≤ b2.size)
    (hBytes : ∀ k, lo ≤ k → k < hi → b1.get! k = b2.get! k) :
    b1.extract lo hi = b2.extract lo hi := by
  apply ByteArray.ext
  apply Array.ext
  · change (b1.extract lo hi).size = (b2.extract lo hi).size
    rw [ByteArray.size_extract, ByteArray.size_extract, Nat.min_eq_left hHi1, Nat.min_eq_left hHi2]
  · intro j h1 h2
    have h1s : j < (b1.extract lo hi).size := h1
    rw [ByteArray.size_extract, Nat.min_eq_left hHi1] at h1s
    have hLt : lo + j < hi := by omega
    have hEq := hBytes (lo + j) (by omega) hLt
    have hGet : ∀ (ba : ByteArray) (k : Nat) (hk : k < ba.size), ba[k]'hk = ba.get! k := by
      intro ba k hk
      change ba.data[k]'hk = ba.data[k]!
      simp [hk]
    have h1' : (b1.extract lo hi).data[j]'h1 = b1.get! (lo + j) := by
      change (b1.extract lo hi)[j]'h1 = b1.get! (lo + j)
      rw [ByteArray.getElem_extract, hGet b1 (lo + j) (by omega)]
    have h2' : (b2.extract lo hi).data[j]'h2 = b2.get! (lo + j) := by
      change (b2.extract lo hi)[j]'h2 = b2.get! (lo + j)
      rw [ByteArray.getElem_extract, hGet b2 (lo + j) (by omega)]
    rw [h1', h2', hEq]

private theorem loadLE_eq_of_bytes_eq (b1 b2 : ByteArray) :
    ∀ (n off : Nat), (∀ k, k < n → b1.get! (off + k) = b2.get! (off + k)) →
      Svm.loadLE b1 off n = Svm.loadLE b2 off n
  | 0, _, _ => rfl
  | n + 1, off, hBytes => by
    unfold Svm.loadLE
    have h0 := hBytes 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, loadLE_eq_of_bytes_eq b1 b2 n (off + 1) (fun k hk => by
      rw [show off + 1 + k = off + (k + 1) by omega]
      exact hBytes (k + 1) (by omega))]

private theorem u64At_eq_of_bytes_eq (b1 b2 : ByteArray) (off : Nat)
    (hBytes : ∀ k, k < 8 → b1.get! (off + k) = b2.get! (off + k)) :
    Svm.Deserialize.u64At b1 off = Svm.Deserialize.u64At b2 off :=
  loadLE_eq_of_bytes_eq b1 b2 8 off hBytes

private theorem slotBank_get_of_account_eq {b1 b2 : Svm.SlotBank} {k : Svm.Pubkey}
    (h : b1.account k = b2.account k) : b1.get k = b2.get k := by
  simp [Svm.SlotBank.get, h]

private theorem instrInfo_accounts_lt_256 (tx : Svm.Txn) (w : Array Bool) (ix : Svm.CompiledInstr)
    (hIx : ∀ idx ∈ ix.accounts, idx < 256) :
    ∀ ia ∈ (tx.instrInfo w ix).accounts, ia.indexInTxn < 256 := by
  intro ia hMem
  unfold Svm.Txn.instrInfo at hMem
  simp only [Array.mem_map] at hMem
  rcases hMem with ⟨idx, hIn, rfl⟩
  exact hIx idx hIn

/-- **HEADLINE SINGLE-TRANSACTION THEOREM (`concrete_single_tx_preserves_counter_bank_inv`) — ZERO `hOkPres`!**
    Every transaction committed on `Svm.SlotBank` (failed, unrelated, foreign, OR executing our
    shipped 1,160-byte `Examples.CertifiedCounter` ELF!) preserves `CounterBankInv` concretely! -/
theorem concrete_single_tx_preserves_counter_bank_inv
    (program counterKey : Svm.Pubkey) (minCount : Nat)
    (hNonSys : program ≠ Svm.Pubkey.systemProgram)
    (hNotSysvar : counterKey ≠ Svm.Pubkey.sysvarInstructions)
    (b next : Svm.SlotBank) (tx : Svm.Txn) (o : Svm.TxnOutcome)
    (he : Svm.executeTxn b.toBank tx = .ok o)
    (hDep : DeployedCounterTxn program counterKey b tx o)
    (hInv : CounterBankInv program counterKey minCount b)
    (hc : b.commit tx o = .ok next) :
    CounterBankInv program counterKey minCount next := by
  cases hErr : o.error with
  | some err =>
    have hFail : o.error.isNone = false := by simp [hErr]
    have hPA := Svm.SlotBank.commit_ok_programAccounts hc program
    rw [Svm.SlotBank.failed_txn_preserves_program b tx program he hNonSys hFail] at hPA
    have hKeyEq := congrFun hPA counterKey
    have hSomeB : b.account counterKey = some (b.get counterKey) := by
      have hLam : (b.get counterKey).lamports ≠ 0 := hInv.1
      unfold Svm.SlotBank.get at hLam ⊢
      cases hA : b.account counterKey with
      | none =>
        rw [hA] at hLam
        exact absurd rfl hLam
      | some acc => rfl
    have hPAB : b.programAccounts program counterKey = some (b.get counterKey) := by
      simp [Svm.SlotBank.programAccounts, hSomeB, hInv.2.1]
    rw [hPAB] at hKeyEq
    have ⟨hAN, _⟩ := Svm.SlotBank.programAccounts_some.mp hKeyEq
    have hGetN : next.get counterKey = b.get counterKey := by
      simp [Svm.SlotBank.get, hAN]
    simpa [CounterBankInv, hGetN] using hInv
  | none =>
    obtain ⟨a, hAdmit, hSucc⟩ := Svm.executeTxn_success he hErr
    have ⟨hNotPayer, hNotNonce, hWhenProg⟩ := hDep hErr a hAdmit
    by_cases hKeyIn : counterKey ∈ a.keys
    · rcases Array.mem_iff_getElem.mp hKeyIn with ⟨i, hi, hKeyAt⟩
      have hKeyGet : a.keys[i]? = some counterKey := Array.getElem?_eq_some_iff.mpr ⟨hi, hKeyAt⟩
      have hINe0 : i ≠ 0 := fun hz => by subst hz; exact hNotPayer hKeyGet
      have hINotNonce : ∀ n, a.nonce = some n → n.index ≠ i := fun n hn heq => by
        subst heq; exact hNotNonce n hn hKeyGet
      by_cases hProgIn : program ∈ a.keys
      · rcases hWhenProg hProgIn with
          ⟨hFlat, ix, rp, hSingle, hProgKey, hTarget, hVer, hEp, hTxt, hNoVas, hNoGaps, hRoSz, hHeapLe, hLamU64, hIx256, hBufLe⟩
        let t := a.instructionContext tx o.feePayerLamports
        let env := a.executionEnv b.toBank t.accounts
        let instr := tx.instrInfo a.writable ix
        rcases Svm.BpfRun.committed_slots he hErr hAdmit hSingle hFlat hProgKey hTarget with
          ⟨sr, last, ctx, ret, rb⟩
        have hFlatCfg : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false := by
          simpa [env, Svm.SerializeCfg.ofFeatures, Svm.Admitted.executionEnv, Svm.SlotBank.toBank] using hFlat
        have ⟨hRegions, hSerFields⟩ :=
          serialize_flat_regions_and_fields (.ofFeatures env.features) (t.bpfTopLevel instr 0) instr sr
            hFlatCfg (instrInfo_accounts_lt_256 tx a.writable ix hIx256) ret.serialized
        have hBuf32 : sr.buffer.size ≤ 2 ^ 32 := hBufLe sr ret.serialized
        let s0 := Svm.BpfRun.start env (t.bpfTopLevel instr 0) instr rp sr a.budget.unitLimit
        have hIn0 : s0.toMachine.mem.input = Svm.FlatInput.regions sr.buffer :=
          Svm.FlatInput.inputRegions hRegions (t.bpfTopLevel instr 0) instr
        have hWf0 : WellFormedSvmMem rp.program.memCfg s0.toMachine.mem := by
          refine ⟨hNoVas, hNoGaps, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
          · change (rp.loaded.image.extract 0 rp.loaded.rodataSz).size ≤ 2 ^ 32
            rw [hRoSz]; simp
          · change (ByteArray.mk (Array.replicate Svm.stackMax 0)).size ≤ 2 ^ 32
            change (Array.replicate Svm.stackMax (0 : UInt8)).size ≤ 2 ^ 32
            rw [Array.size_replicate]; decide
          · change (ByteArray.mk (Array.replicate env.heapSize 0)).size ≤ 2 ^ 32
            change (Array.replicate env.heapSize (0 : UInt8)).size ≤ 2 ^ 32
            rw [Array.size_replicate]
            have : env.heapSize ≤ Svm.heapMax := hHeapLe
            unfold Svm.heapMax at this; omega
          · rw [hIn0]; rfl
          · intro r hr
            rw [hIn0] at hr; simp [Svm.FlatInput.regions, Svm.FlatInput.region] at hr
            subst hr; exact ⟨rfl, Nat.le_refl _, hBuf32⟩
        let mst0 := mkMachStateFromSvm rp.program.memCfg s0.toMachine
        have hRef0 : MachRefinesSvm rp.program mst0 s0.toMachine :=
          machRefinesSvm_of_wf rp.program s0.toMachine hVer hWf0
        have hPc0 : s0.toMachine.pc = rp.program.entryPc := rfl
        have hFr0 : s0.toMachine.frames = [] := rfl
        have hR1Eq : mst0.regs Reg.r1 = Svm.inputRegionStart := by
          have h1lt : Reg.r1.idx.toNat < 16 := by decide
          simp only [mst0, mkMachStateFromSvm, h1lt, ↓reduceDIte]
          simp [s0, Svm.BpfRun.start, Svm.Program.initState, Svm.Machine.getReg, Reg.r1]
        have hR10Eq : mst0.regs Reg.r10 = Svm.stackRegionStart + UInt64.ofNat Svm.stackFrameSize := by
          have h10lt : Reg.r10.idx.toNat < 16 := by decide
          simp only [mst0, mkMachStateFromSvm, h10lt, ↓reduceDIte, s0, Svm.BpfRun.start,
            Svm.Program.initState, Svm.Machine.getReg, hVer, Svm.SbpfVersion.manualStackFrameBump]
          rfl
        rcases prod_elf_universal_exit_monotonicity rp.program
            (Svm.syscallHandler env.features rp.program.memCfg (Svm.executeInstrN (Svm.maxInstructionStackDepth - 1) env))
            hVer hEp hTxt mst0 s0.toMachine s0.cu
            (Svm.BpfRun.context env (t.bpfTopLevel instr 0) instr sr false)
            last ctx hPc0 hFr0 rfl hRef0 hWf0 ret.ran with
          ⟨hCtxEq, mst', hRef', hWf', hPost⟩
        have hR0Zero : last.toMachine.getReg ⟨0, by decide⟩ = 0 := ret.zero
        rcases hPost with ⟨hNe0, _⟩ | ⟨_, newVal, hLeNew, hMemAgree⟩
        · exact absurd hR0Zero hNe0
        rcases prod_run_preserves_flat_input_shape rp.program
            (Svm.syscallHandler env.features rp.program.memCfg (Svm.executeInstrN (Svm.maxInstructionStackDepth - 1) env))
            hVer hTxt hNoVas s0 last
            (Svm.BpfRun.context env (t.bpfTopLevel instr 0) instr sr false) ctx
            sr.buffer hIn0 ret.ran with
          ⟨out, hInFinal, hOutSz⟩
        have hBufAfter : sr.bufferAfter last.mem.input = out := by
          have hB := Svm.FlatInput.bytes_eq hInFinal
          rw [Svm.FlatInput.bufferAfter_of_size hRegions (hB.symm ▸ hOutSz), hB]
        have hByteOut : ∀ k, k < sr.buffer.size → ¬ (96 ≤ k ∧ k < 104) →
            out.get! k = sr.buffer.get! k := by
          intro k hk hOutside
          have hk32 : k < 2 ^ 32 := by omega
          have hOutK := flat_input_byte_eq_of_ref hRef' hInFinal k (by omega) hk32
          have hNotStack := input_addr_not_in_anyStackFrame_v3 k hk32
          have hAgreeK := hMemAgree (Svm.inputRegionStart + UInt64.ofNat k) (by rw [hR10Eq]; exact hNotStack)
          rw [hR1Eq] at hAgreeK
          have hStoreNotAt : storeBytes mst0.mem (Svm.inputRegionStart + 96) .b8 newVal
              (Svm.inputRegionStart + UInt64.ofNat k) = mst0.mem (Svm.inputRegionStart + UInt64.ofNat k) := by
            apply storeBytes_eq_outside
            intro j hj hEqA
            have hJb : j < 8 := hj
            have hNatEq := congrArg UInt64.toNat hEqA
            have hI : Svm.inputRegionStart.toNat = 0x400000000 := by decide
            have hL : (Svm.inputRegionStart + UInt64.ofNat k).toNat = 0x400000000 + k := by
              rw [UInt64.toNat_add, hI, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hR : (Svm.inputRegionStart + 96 + UInt64.ofNat j).toNat = 0x400000000 + 96 + j := by
              rw [UInt64.toNat_add, UInt64.toNat_add, hI]
              have h96 : (96 : UInt64).toNat = 96 := by decide
              rw [h96, Nat.mod_eq_of_lt (by omega : 0x400000000 + 96 < 2 ^ 64), UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 0x400000000 + 96 + j < 2 ^ 64)]
            rw [hL, hR] at hNatEq
            omega
          have hInK := flat_input_byte_eq_of_ref hRef0 hIn0 k hk hk32
          rw [hOutK, ← hAgreeK, hStoreNotAt, ← hInK]
        have hMon96 : 104 ≤ sr.buffer.size → Svm.loadLE sr.buffer 96 8 ≤ Svm.loadLE out 96 8 := by
          intro h104
          have hLoadOld : loadBytes mst0.mem (Svm.inputRegionStart + 96) .b8 = Svm.loadLE64 sr.buffer 96 8 := by
            have hTr0 : s0.toMachine.mem.translate rp.program.memCfg (Svm.inputRegionStart + 96) 8 false =
                some ⟨.input 0, 96⟩ :=
              Svm.FlatInput.translate hIn0 rp.program.memCfg 96 8 false (by decide) h104
            have hLd := hRef0.loads_eq .b8 (Svm.inputRegionStart + 96) ⟨.input 0, 96⟩ hTr0
            simpa [Svm.Memory.load, toSvmMemSz, Svm.MemSz.bytes, Svm.FlatInput.bytes_eq hIn0] using hLd
          have hLoadNew : Svm.loadLE64 out 96 8 = newVal := by
            have hTr1 : last.toMachine.mem.translate rp.program.memCfg (Svm.inputRegionStart + 96) 8 false =
                some ⟨.input 0, 96⟩ :=
              Svm.FlatInput.translate hInFinal rp.program.memCfg 96 8 false (by decide) (by omega)
            have hLd := hRef'.loads_eq .b8 (Svm.inputRegionStart + 96) ⟨.input 0, 96⟩ hTr1
            have hLdOut : loadBytes mst'.mem (Svm.inputRegionStart + 96) .b8 = Svm.loadLE64 out 96 8 := by
              simpa [Svm.Memory.load, toSvmMemSz, Svm.MemSz.bytes, Svm.FlatInput.bytes_eq hInFinal] using hLd
            rw [← hLdOut]
            have hEqSt : loadBytes mst'.mem (Svm.inputRegionStart + 96) .b8 =
                loadBytes (storeBytes mst0.mem (Svm.inputRegionStart + 96) .b8 newVal) (Svm.inputRegionStart + 96) .b8 := by
              apply loadBytes_eq_of_mem_agree
              intro j hj
              have hJb : j < 8 := hj
              have hA : Svm.inputRegionStart + 96 + UInt64.ofNat j = Svm.inputRegionStart + UInt64.ofNat (96 + j) := by
                apply UInt64.toNat_inj.mp
                have hI : Svm.inputRegionStart.toNat = 0x400000000 := by decide
                have h96 : (96 : UInt64).toNat = 96 := by decide
                simp only [UInt64.toNat_add, hI, h96, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 96 + j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 0x400000000 + 96 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 0x400000000 + 96 + j < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 0x400000000 + (96 + j) < 2 ^ 64)]
                omega
              rw [hA]
              have hMA := hMemAgree (Svm.inputRegionStart + UInt64.ofNat (96 + j))
                (by rw [hR10Eq]; exact input_addr_not_in_anyStackFrame_v3 (96 + j) (by omega))
              rw [hR1Eq] at hMA
              exact hMA.symm
            rw [hEqSt, loadBytes_storeBytes_b8_same]
          rw [hR1Eq, hLoadOld] at hLeNew
          have hLeNat := UInt64.le_iff_toNat_le.mp hLeNew
          rw [← hLoadNew] at hLeNat
          simp only [Svm.loadLE64, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (Svm.loadLE_lt sr.buffer 96 8),
            Nat.mod_eq_of_lt (Svm.loadLE_lt out 96 8)] at hLeNat
          exact hLeNat
        have hPostBank : next.account counterKey = (b.commitAccounts tx.numSignatures o).account counterKey :=
          congrFun (Svm.SlotBank.commit_ok_accounts hc) counterKey
        by_cases hWr : a.writable[i]? = some true
        · have hRb := rb.writable i counterKey hKeyGet hWr
          have hPullEq : (Svm.pullAccounts sr.regions instr ctx.txn last.mem).accounts =
              (t.bpfTopLevel instr 0).accounts := by
            rw [Svm.AlignedOutput.pull_flat hRegions, hCtxEq]; rfl
          have hTopAccI : (t.bpfTopLevel instr 0).accounts[i]? = some (b.get counterKey) := by
            have hWS := Svm.Admitted.writable_start hAdmit o.feePayerLamports instr 0 hKeyGet hWr
            simpa [t, hINe0, Svm.SlotBank.get] using hWS
          cases hOffI : Svm.AlignedInput.recordOffsets instr sr.preLens i with
          | none =>
            rw [hOffI, hPullEq, hTopAccI] at hRb
            simp only [Option.map_some, Option.getD_some] at hRb
            rw [← hPostBank] at hRb
            have hStored : (b.get counterKey).stored? = some (b.get counterKey) := by
              simp [Svm.Account.stored?, hInv.1]
            rw [hStored] at hRb
            have hGetN : next.get counterKey = b.get counterKey := by simp [Svm.SlotBank.get, hRb]
            simpa [CounterBankInv, hGetN] using hInv
          | some start =>
            rw [hOffI, hPullEq, hTopAccI, hBufAfter] at hRb
            rcases hRb with ⟨old, now, hOldEq, hRecRes, hAccNow⟩
            cases hOldEq
            rw [← hPostBank] at hAccNow
            rcases hSerFields i start hOffI with ⟨accSer, keySer, hSerA, _, hRF⟩
            rw [hTopAccI] at hSerA; cases hSerA
            have hStartCases := recordOffsets_eq_eight_or_ge_10336 instr sr.preLens i start hOffI
            have hHdrByte : ∀ k, start + 40 ≤ k → k < start + 88 → out.get! k = sr.buffer.get! k := by
              intro k hk1 hk2
              apply hByteOut k
              · have := hRF.lengthWord.fits
                have hLenSz : (Svm.Serialize.u64le (b.get counterKey).data.size).size = 8 := u64le_size _
                omega
              · rcases hStartCases with rfl | hGe <;> omega
            have hOwnEq : now.owner = program := by
              have hOwnFits : start + 72 ≤ sr.buffer.size := by
                have := hRF.ownerBytes.fits; have := (b.get counterKey).owner.size_eq; omega
              have hExtEq : out.extract (start + 40) (start + 72) = sr.buffer.extract (start + 40) (start + 72) :=
                byteArray_extract_eq_of_bytes_eq out sr.buffer (start + 40) (start + 72)
                  (by rw [hOutSz]; exact hOwnFits) hOwnFits
                  (fun k h1 h2 => hHdrByte k h1 (by omega))
              have hResO := hRecRes.owner
              have hSerExt : sr.buffer.extract (start + 40) (start + 72) = (b.get counterKey).owner.bytes := by
                have := hRF.ownerBytes.extract
                rw [(b.get counterKey).owner.size_eq] at this
                simpa [Nat.add_assoc] using this
              rw [hExtEq, hSerExt] at hResO
              have hOfB : Svm.Pubkey.ofBytes? (b.get counterKey).owner.bytes = some (b.get counterKey).owner := by
                simp [Svm.Pubkey.ofBytes?, Svm.Pubkey.size_eq]
              rw [hOfB] at hResO
              exact (Option.some.inj hResO).symm.trans hInv.2.1
            have hLamEq : now.lamports = (b.get counterKey).lamports := by
              rw [hRecRes.lamports, u64At_eq_of_bytes_eq out sr.buffer (start + 72)
                (fun k hk => hHdrByte (start + 72 + k) (by omega) (by omega))]
              exact Svm.AlignedInput.read_word hRF.lamportWord hLamU64
            have hSzEq : now.data.size = 8 := by
              rw [hRecRes.length, u64At_eq_of_bytes_eq out sr.buffer (start + 80)
                (fun k hk => hHdrByte (start + 80 + k) (by omega) (by omega))]
              unfold Svm.Deserialize.u64At
              have hLenEq := Svm.AlignedInput.read_word hRF.lengthWord (by rw [hInv.2.2.2.1]; decide)
              rw [hLenEq]; exact hInv.2.2.2.1
            have hExecEq : now.executable = false := hRecRes.executable.trans hInv.2.2.1
            have hCountLe : minCount ≤ Svm.loadLE now.data 0 8 := by
              rw [hRecRes.read (by rw [hSzEq]; decide)]
              have hOldRead : Svm.loadLE (b.get counterKey).data 0 8 = Svm.loadLE sr.buffer (start + 88) 8 :=
                (hRF.data.loadLE_eq 0 8 (by rw [hInv.2.2.2.1]; decide)).symm
              rcases hStartCases with rfl | hGe
              · have h104 : 104 ≤ sr.buffer.size := by
                  have := hRF.data.fits; rw [hInv.2.2.2.1] at this; omega
                exact Nat.le_trans hInv.2.2.2.2 (by rw [hOldRead]; exact hMon96 h104)
              · have hDataEq : Svm.loadLE out (start + 88 + 0) 8 = Svm.loadLE sr.buffer (start + 88) 8 :=
                  loadLE_eq_of_bytes_eq out sr.buffer 8 (start + 88) (fun k hk =>
                    hByteOut (start + 88 + k)
                      (by have := hRF.data.fits; rw [hInv.2.2.2.1] at this; omega)
                      (by omega))
                rw [hDataEq, ← hOldRead]
                exact hInv.2.2.2.2
            have hLamNe : now.lamports ≠ 0 := by rw [hLamEq]; exact hInv.1
            have hStoredNow : now.stored? = some now := by simp [Svm.Account.stored?, hLamNe]
            rw [hStoredNow] at hAccNow
            have hGetN : next.get counterKey = now := by simp [Svm.SlotBank.get, hAccNow]
            exact ⟨by rw [hGetN]; exact hLamNe, by rw [hGetN]; exact hOwnEq,
                   by rw [hGetN]; exact hExecEq, by rw [hGetN]; exact hSzEq,
                   by rw [hGetN]; exact hCountLe⟩
        · have hRo := rb.readonly i counterKey hKeyGet hWr
          rw [← hPostBank] at hRo
          have hGetN : next.get counterKey = b.get counterKey := slotBank_get_of_account_eq hRo
          simpa [CounterBankInv, hGetN] using hInv
      · have hOwnOut : (b.get counterKey).owner ∉ a.keys := by rw [hInv.2.1]; exact hProgIn
        rcases Svm.SlotBank.commit_foreign b tx a he hAdmit i counterKey hKeyGet hINe0 hINotNonce
            hNotSysvar hInv.1 hOwnOut hc with ⟨hData, hOwn, hLamGe, hExec⟩
        exact ⟨fun hz => hInv.1 (Nat.le_zero.mp (hz ▸ hLamGe)),
               hOwn.trans hInv.2.1, hExec.trans hInv.2.2.1,
               by rw [hData]; exact hInv.2.2.2.1,
               by rw [hData]; exact hInv.2.2.2.2⟩
    · have hKeyNotO : counterKey ∉ o.keys := by rw [hSucc.keys]; exact hKeyIn
      have hAccEq : next.account counterKey = b.account counterKey :=
        (congrFun (Svm.SlotBank.commit_ok_accounts hc) counterKey).trans
          (Svm.SlotBank.commitAccounts_account b tx.numSignatures o counterKey hKeyNotO)
      have hGetN : next.get counterKey = b.get counterKey := slotBank_get_of_account_eq hAccEq
      simpa [CounterBankInv, hGetN] using hInv

/-- **HEADLINE MULTI-TRANSACTION `Svm.SlotBank` THEOREM (`concrete_multi_tx_slotbank_counter_monotonicity`)**:
    **COMPLETELY DISCHARGES `hOkPres`!**
    Across **ANY** finite list of transactions `txs : List Svm.Txn` executed via
    `Svm.executeBlockTxns b0 txs = .ok (bN, os)` where every transaction satisfies the
    transparent deployment predicate `DeployedCounterTxn program counterKey` (with **ZERO**
    opaque `hOkPres` assumption!), `CounterBankInv program counterKey minCount bN` holds! -/
theorem concrete_multi_tx_slotbank_counter_monotonicity
    (program counterKey : Svm.Pubkey) (minCount : Nat)
    (hNonSys : program ≠ Svm.Pubkey.systemProgram)
    (hNotSysvar : counterKey ≠ Svm.Pubkey.sysvarInstructions)
    (b0 bN : Svm.SlotBank) (txs : List Svm.Txn) (os : List Svm.TxnOutcome)
    (hCovered : Svm.EveryTxn (DeployedCounterTxn program counterKey) b0 txs)
    (hInit : CounterBankInv program counterKey minCount b0)
    (hRun : Svm.executeBlockTxns b0 txs = .ok (bN, os)) :
    CounterBankInv program counterKey minCount bN :=
  Svm.EveryTxn.preserves hCovered hInit
    (fun bank tx o next he hDep hInv hc =>
      concrete_single_tx_preserves_counter_bank_inv program counterKey minCount
        hNonSys hNotSysvar bank next tx o he hDep hInv hc)
    hRun

end EquivAsymmetricSvm
