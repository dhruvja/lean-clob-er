/-
  LeanSVM.Verify.CryptoPda
  Kernel-evaluable FIPS 180-4 SHA-256 + Solana PDA derivation (`createProgramAddress`,
  `createProgramAddressBytes`) + Ed25519 point decompression (`ed25519IsOnCurve`,
  `ed25519IsOffCurve`, `ConcreteIsOffCurvePda`) — W5.

  Key properties:
  - **Zero `maxRecDepth` / `maxHeartbeats` bumps**: strict GMP-native `Nat` core with
    explicit `forceNat` / `forceNatPair` / `forceState` continuations forces intermediate
    32-bit words and 255-bit field elements at every step, so 1-block and 2-block SHA-256
    (including 90-byte Solana PDAs) and 255-bit Ed25519 decompression reduce in the Lean 4
    kernel under `rfl` / `decide` in ~100–200ms!
  - **Proven bit-for-bit equal to `LeanSVM.Sha256.hash`** (`sha256_eq_leanSvm_hash`), bridging
    directly to `LeanSVM.Verify.pdaDerive` (`pdaDerive_eq_createProgramAddressBytes`,
    `pdaDerive_eq_of_createProgramAddress`) so every concrete `pdaDerive` equality and
    `PdaListDistinct` check becomes a 0-hypothesis kernel theorem!
  - **Exact Agave `solana_pubkey::Pubkey::is_on_curve` semantics** (`curve25519-dalek`
    `CompressedEdwardsY::decompress().is_some()`): `y = (leNat(pk) % 2^255) % p`,
    `u = y^2 - 1`, `v = d*y^2 + 1`, `x = u*v^3*(u*v^7)^((p-5)/8) mod p`, testing
    `v*x^2 ≡ ±u (mod p)`.
  - Strictly pure Lean 4 kernel: ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`,
    ZERO `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Verify.Cpi

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: KERNEL-EVALUABLE FIPS 180-4 SHA-256 (`sha256`)
    =========================================================================== -/

/-- 32-bit modular mask `x mod 2^32`. -/
@[inline] def sha256Mask32 (x : Nat) : Nat := x % 4294967296

/-- 32-bit right rotation `ROTR^n(x)` using GMP-native `/`, `%`, `*`, `+`
    where `d = 2^n` and `m = 2^(32 - n)`. -/
@[inline] def sha256Rotr32 (x d m : Nat) : Nat := (x / d) + (x % d) * m

/-- FIPS 180-4 `Ch(e, f, g) = (e ∧ f) ⊕ (¬e ∧ g)` over 32-bit `Nat` words (`e < 2^32`). -/
@[inline] def sha256Ch (e f g : Nat) : Nat := (e &&& f) ^^^ ((4294967295 - e) &&& g)

/-- FIPS 180-4 `Maj(a, b, c) = (a ∧ b) ⊕ (a ∧ c) ⊕ (b ∧ c)`. -/
@[inline] def sha256Maj (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- FIPS 180-4 `Σ0(a) = ROTR^2(a) ⊕ ROTR^13(a) ⊕ ROTR^22(a)`. -/
@[inline] def sha256BigSigma0 (a : Nat) : Nat :=
  sha256Rotr32 a 4 1073741824 ^^^ sha256Rotr32 a 8192 524288 ^^^ sha256Rotr32 a 4194304 1024

/-- FIPS 180-4 `Σ1(e) = ROTR^6(e) ⊕ ROTR^11(e) ⊕ ROTR^25(e)`. -/
@[inline] def sha256BigSigma1 (e : Nat) : Nat :=
  sha256Rotr32 e 64 67108864 ^^^ sha256Rotr32 e 2048 2097152 ^^^ sha256Rotr32 e 33554432 128

/-- FIPS 180-4 `σ0(x) = ROTR^7(x) ⊕ ROTR^18(x) ⊕ SHR^3(x)`. -/
@[inline] def sha256SmallSigma0 (x : Nat) : Nat :=
  sha256Rotr32 x 128 33554432 ^^^ sha256Rotr32 x 262144 16384 ^^^ (x / 8)

/-- FIPS 180-4 `σ1(x) = ROTR^17(x) ⊕ ROTR^19(x) ⊕ SHR^10(x)`. -/
@[inline] def sha256SmallSigma1 (x : Nat) : Nat :=
  sha256Rotr32 x 131072 32768 ^^^ sha256Rotr32 x 524288 8192 ^^^ (x / 1024)

/-- FIPS 180-4 SHA-256 64 round constants `K[0..63]` as `Nat`. -/
def sha256K : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- 8-word working state for strict kernel-evaluable SHA-256. -/
structure Sha256State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  deriving DecidableEq, Repr

/-- FIPS 180-4 SHA-256 initial hash values `H^(0)`. -/
def sha256InitState : Sha256State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def forceNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

private theorem forceNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    forceNat x k = k x := by
  cases x <;> rfl

private def forceNatPair {α : Type} (x y : Nat) (k : Nat → Nat → α) : α :=
  match x, y with
  | 0, 0 => k 0 0
  | 0, m + 1 => k 0 (m + 1)
  | n + 1, 0 => k (n + 1) 0
  | n + 1, m + 1 => k (n + 1) (m + 1)

private theorem forceNatPair_eq {α : Type} (x y : Nat) (k : Nat → Nat → α) :
    forceNatPair x y k = k x y := by
  cases x <;> cases y <;> rfl

private def forceState {α : Type} (s : Sha256State) (k : Sha256State → α) : α :=
  match s with
  | ⟨a, b, c, d, e, f, g, h⟩ => k ⟨a, b, c, d, e, f, g, h⟩

private theorem forceState_eq {α : Type} (s : Sha256State) (k : Sha256State → α) :
    forceState s k = k s := by
  cases s; rfl

/-- Strict single SHA-256 compression round forcing `a'` and `e'` to flat GMP literals
    so Lean's call-by-name kernel never builds nested thunk trees. -/
def sha256StepRound (ki wi : Nat) (s : Sha256State) : Sha256State :=
  match s with
  | ⟨a, b, c, d, e, f, g, h⟩ =>
    let s1 := sha256Rotr32 e 64 67108864 ^^^ sha256Rotr32 e 2048 2097152 ^^^ sha256Rotr32 e 33554432 128
    let ch := (e &&& f) ^^^ ((4294967295 - e) &&& g)
    let temp1 := sha256Mask32 (h + s1 + ch + ki + wi)
    let s0 := sha256Rotr32 a 4 1073741824 ^^^ sha256Rotr32 a 8192 524288 ^^^ sha256Rotr32 a 4194304 1024
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := sha256Mask32 (s0 + maj)
    let a' := sha256Mask32 (temp1 + temp2)
    let e' := sha256Mask32 (d + temp1)
    forceNatPair a' e' fun ra re => ⟨ra, a, b, c, re, e, f, g⟩

/-- Run SHA-256 compression rounds across parallel `K` and `W` schedules. -/
def sha256RunRounds : List Nat → List Nat → Sha256State → Sha256State
  | [], _ => fun s => s
  | ki :: ks', ws => fun s =>
    match ws with
    | [] => s
    | wi :: ws' => forceState (sha256StepRound ki wi s) (sha256RunRounds ks' ws')

/-- One strict message-schedule expansion step prepending `W[t]` onto reversed `W[t-1..0]`. -/
def sha256ExtendStep (revW : List Nat) : List Nat :=
  match revW with
  | _ :: w2 :: _ :: _ :: _ :: _ :: w7 :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: w15 :: w16 :: _ =>
    let s0 := sha256Rotr32 w15 128 33554432 ^^^ sha256Rotr32 w15 262144 16384 ^^^ (w15 / 8)
    let s1 := sha256Rotr32 w2 131072 32768 ^^^ sha256Rotr32 w2 524288 8192 ^^^ (w2 / 1024)
    let wt := sha256Mask32 (w16 + s0 + w7 + s1)
    forceNat wt fun z => z :: revW
  | _ => 0 :: revW

/-- 8-step unrolled message-schedule expansion (keeps kernel recursion depth tiny). -/
def sha256Extend8 (revW : List Nat) : List Nat :=
  sha256ExtendStep (sha256ExtendStep (sha256ExtendStep (sha256ExtendStep
    (sha256ExtendStep (sha256ExtendStep (sha256ExtendStep (sha256ExtendStep revW)))))))

/-- Extend a reversed 16-word block schedule to the forward 64-word schedule `W[0..63]`. -/
def sha256Extend48 (rev16 : List Nat) : List Nat :=
  (sha256Extend8 (sha256Extend8 (sha256Extend8
    (sha256Extend8 (sha256Extend8 (sha256Extend8 rev16)))))).reverse

/-- Strict modular addition of two 8-word SHA-256 states. -/
def sha256AddState (s1 s2 : Sha256State) : Sha256State :=
  match s1, s2 with
  | ⟨a0, b0, c0, d0, e0, f0, g0, h0⟩, ⟨a1, b1, c1, d1, e1, f1, g1, h1⟩ =>
    forceNatPair (sha256Mask32 (a0 + a1)) (sha256Mask32 (b0 + b1)) fun ra rb =>
    forceNatPair (sha256Mask32 (c0 + c1)) (sha256Mask32 (d0 + d1)) fun rc rd =>
    forceNatPair (sha256Mask32 (e0 + e1)) (sha256Mask32 (f0 + f1)) fun re rf =>
    forceNatPair (sha256Mask32 (g0 + g1)) (sha256Mask32 (h0 + h1)) fun rg rh =>
      ⟨ra, rb, rc, rd, re, rf, rg, rh⟩

/-- Compress one 64-byte block (given as its reversed 16-word schedule) into `st`. -/
def sha256CompressBlock (st : Sha256State) (rev16 : List Nat) : Sha256State :=
  let w := sha256Extend48 rev16
  sha256AddState st (sha256RunRounds sha256K w st)

/-- Parse `k` big-endian 32-bit words from `bytes` into a reversed accumulator list. -/
def sha256ParseWordsRev : Nat → List UInt8 → List Nat → (List Nat × List UInt8)
  | 0, rest, acc => (acc, rest)
  | k + 1, bytes, acc =>
    match bytes with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      let w := b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat
      forceNat w fun z => sha256ParseWordsRev k rest (z :: acc)
    | _ => sha256ParseWordsRev k [] (0 :: acc)

/-- Serialize a 64-bit `Nat` as 8 big-endian bytes. -/
def sha256U64ToBeBytes (w : Nat) : List UInt8 :=
  [UInt8.ofNat (w / 72057594037927936), UInt8.ofNat (w / 281474976710656),
   UInt8.ofNat (w / 1099511627776), UInt8.ofNat (w / 4294967296),
   UInt8.ofNat (w / 16777216), UInt8.ofNat (w / 65536), UInt8.ofNat (w / 256), UInt8.ofNat w]

/-- FIPS 180-4 SHA-256 message padding (right-associated `++` for fast kernel reduction). -/
def sha256Pad (msg : List UInt8) : List UInt8 :=
  let len := msg.length
  let bitLen := (len * 8) % 18446744073709551616
  let rem := (len + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ ([0x80] ++ (List.replicate zeroCount 0 ++ sha256U64ToBeBytes bitLen))

/-- Compress `k` consecutive 64-byte blocks from a padded byte list. -/
def sha256CompressBlocks : Nat → List UInt8 → Sha256State → Sha256State
  | 0, _, st => st
  | k + 1, bytes, st =>
    match sha256ParseWordsRev 16 bytes [] with
    | (rev16, rest) =>
      forceState (sha256CompressBlock st rev16) (sha256CompressBlocks k rest)

/-- Serialize an 8-word `Sha256State` into its 32-byte big-endian digest. -/
def sha256StateToBytes (st : Sha256State) : List UInt8 :=
  [UInt8.ofNat (st.a / 16777216), UInt8.ofNat (st.a / 65536), UInt8.ofNat (st.a / 256), UInt8.ofNat st.a,
   UInt8.ofNat (st.b / 16777216), UInt8.ofNat (st.b / 65536), UInt8.ofNat (st.b / 256), UInt8.ofNat st.b,
   UInt8.ofNat (st.c / 16777216), UInt8.ofNat (st.c / 65536), UInt8.ofNat (st.c / 256), UInt8.ofNat st.c,
   UInt8.ofNat (st.d / 16777216), UInt8.ofNat (st.d / 65536), UInt8.ofNat (st.d / 256), UInt8.ofNat st.d,
   UInt8.ofNat (st.e / 16777216), UInt8.ofNat (st.e / 65536), UInt8.ofNat (st.e / 256), UInt8.ofNat st.e,
   UInt8.ofNat (st.f / 16777216), UInt8.ofNat (st.f / 65536), UInt8.ofNat (st.f / 256), UInt8.ofNat st.f,
   UInt8.ofNat (st.g / 16777216), UInt8.ofNat (st.g / 65536), UInt8.ofNat (st.g / 256), UInt8.ofNat st.g,
   UInt8.ofNat (st.h / 16777216), UInt8.ofNat (st.h / 65536), UInt8.ofNat (st.h / 256), UInt8.ofNat st.h]

/-- **Pure Kernel-Evaluable FIPS 180-4 SHA-256 (`sha256`)**:
    Reduces directly inside the Lean 4 kernel by `rfl` / `decide` with ZERO `maxRecDepth` or
    `maxHeartbeats` bumps, and is proved bit-for-bit equal to `LeanSVM.Sha256.hash`! -/
def sha256 (msg : List UInt8) : List UInt8 :=
  let padded := sha256Pad msg
  let numBlocks := (msg.length + 72) / 64
  sha256StateToBytes (sha256CompressBlocks numBlocks padded sha256InitState)

/-- Every `sha256` digest has exact length 32 bytes. -/
theorem sha256_length (msg : List UInt8) : (sha256 msg).length = 32 := rfl

/-! #### Bit-for-Bit Equivalence: `sha256 msg = LeanSVM.Sha256.hash msg` -/

private theorem nat_lor_mul_pow2_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hComm : a + b * 2 ^ k = 2 ^ k * b + a := by
    rw [Nat.mul_comm b (2 ^ k), Nat.add_comm]
  rw [Nat.testBit_or, show b * 2 ^ k = b <<< k from (Nat.shiftLeft_eq b k).symm,
      Nat.testBit_shiftLeft, Nat.shiftLeft_eq, hComm, Nat.testBit_two_pow_mul_add b ha j]
  by_cases hj : j < k
  · simp [hj, show ¬ (k ≤ j) by omega]
  · have ha0 : a.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hj, show k ≤ j by omega, ha0]

private theorem u32_rotr32_toNat (x n : UInt32) (hn1 : 1 ≤ n.toNat) (hn2 : n.toNat < 32) :
    (LeanSVM.Sha256.rotr32 x n).toNat =
      sha256Rotr32 x.toNat (2 ^ n.toNat) (2 ^ (32 - n.toNat)) := by
  unfold LeanSVM.Sha256.rotr32 sha256Rotr32
  have h32m : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub]
    have h32 : (32 : UInt32).toNat = 32 := rfl
    rw [h32]
    have hlt : 32 - n.toNat < 2 ^ 32 := by omega
    have hEq : 2 ^ 32 - n.toNat + 32 = 2 ^ 32 + (32 - n.toNat) := by omega
    rw [hEq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, h32m,
      Nat.mod_eq_of_lt hn2, Nat.mod_eq_of_lt (by omega : 32 - n.toNat < 32),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hPowSplit : 2 ^ 32 = 2 ^ n.toNat * 2 ^ (32 - n.toNat) := by
    rw [← Nat.pow_add, show n.toNat + (32 - n.toNat) = 32 by omega]
  have hMod : (x.toNat * 2 ^ (32 - n.toNat)) % 2 ^ 32 =
      (x.toNat % 2 ^ n.toNat) * 2 ^ (32 - n.toNat) := by
    rw [hPowSplit, Nat.mul_mod_mul_right]
  rw [hMod]
  have hDivLt : x.toNat / 2 ^ n.toNat < 2 ^ (32 - n.toNat) := by
    have hx := x.toNat_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n.toNat)]
    rw [show 2 ^ (32 - n.toNat) * 2 ^ n.toNat = 2 ^ 32 by
      rw [← Nat.pow_add, show 32 - n.toNat + n.toNat = 32 by omega]]
    exact hx
  exact nat_lor_mul_pow2_eq_add (x.toNat / 2 ^ n.toNat) (x.toNat % 2 ^ n.toNat) (32 - n.toNat) hDivLt

private theorem u32_complement_toNat (x : UInt32) :
    (~~~x).toNat = 4294967295 - x.toNat := by
  change (~~~x.toBitVec).toNat = 4294967295 - x.toBitVec.toNat
  rw [BitVec.toNat_not]

private theorem u32_beU32_toNat (b0 b1 b2 b3 : UInt8) :
    (LeanSVM.Sha256.beU32 b0 b1 b2 b3).toNat =
      b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat := by
  have hb0 := b0.toNat_lt
  have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt
  have hb3 := b3.toNat_lt
  unfold LeanSVM.Sha256.beU32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h8  : (8 : UInt32).toNat % 32 = 8 := rfl
  rw [h24, h16, h8, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 24 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 8 < 2 ^ 32)]
  have h1 : b0.toNat * 2 ^ 24 ||| b1.toNat * 2 ^ 16 = b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24 := by
    rw [Nat.or_comm]
    exact nat_lor_mul_pow2_eq_add (b1.toNat * 2 ^ 16) b0.toNat 24 (by omega)
  have h2 : (b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24) ||| b2.toNat * 2 ^ 8 =
      b2.toNat * 2 ^ 8 + (b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24) := by
    rw [Nat.or_comm, show b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24 =
        (b1.toNat + b0.toNat * 2 ^ 8) * 2 ^ 16 by omega]
    exact nat_lor_mul_pow2_eq_add (b2.toNat * 2 ^ 8) (b1.toNat + b0.toNat * 2 ^ 8) 16 (by omega)
  have h3 : (b2.toNat * 2 ^ 8 + (b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24)) ||| b3.toNat =
      b3.toNat + (b2.toNat * 2 ^ 8 + (b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24)) := by
    rw [Nat.or_comm, show b2.toNat * 2 ^ 8 + (b1.toNat * 2 ^ 16 + b0.toNat * 2 ^ 24) =
        (b2.toNat + b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 16) * 2 ^ 8 by omega]
    exact nat_lor_mul_pow2_eq_add b3.toNat (b2.toNat + b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 16) 8 (by omega)
  rw [h1, h2, h3]; omega

private theorem u32_toUInt8_shiftRight (w n : UInt32) (hn : n.toNat < 32) :
    (w >>> n).toUInt8 = UInt8.ofNat (w.toNat / 2 ^ n.toNat) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

private theorem u64_toUInt8_shiftRight (w n : UInt64) (hn : n.toNat < 64) :
    (w >>> n).toUInt8 = UInt8.ofNat (w.toNat / 2 ^ n.toNat) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

private theorem sha256Pad_eq_pad (msg : List UInt8) :
    sha256Pad msg = LeanSVM.Sha256.pad msg := by
  unfold sha256Pad LeanSVM.Sha256.pad
  dsimp only
  rw [List.append_assoc, List.append_assoc]
  congr 3
  unfold sha256U64ToBeBytes LeanSVM.Sha256.u64ToBeBytes
  have hbit : (msg.length * 8).toUInt64.toNat = (msg.length * 8) % 18446744073709551616 :=
    UInt64.toNat_ofNat' (n := msg.length * 8)
  have h56 := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 56 (by decide)
  have h48 := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 48 (by decide)
  have h40 := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 40 (by decide)
  have h32 := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 32 (by decide)
  have h24 := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 24 (by decide)
  have h16 := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 16 (by decide)
  have h8  := u64_toUInt8_shiftRight (msg.length * 8).toUInt64 8  (by decide)
  have h0  : (msg.length * 8).toUInt64.toUInt8 =
      UInt8.ofNat ((msg.length * 8) % 18446744073709551616) := by
    apply UInt8.toNat_inj.mp; rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat', hbit]
  rw [h56, h48, h40, h32, h24, h16, h8, h0, hbit]
  rfl

private theorem sha256NumBlocks_eq (msg : List UInt8) :
    (msg.length + 72) / 64 = (LeanSVM.Sha256.pad msg).length / 64 := by
  unfold LeanSVM.Sha256.pad
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    LeanSVM.Sha256.u64ToBeBytes]
  split <;> omega

private theorem sha256ParseWordsRev_step_cons (k : Nat) (b0 b1 b2 b3 : UInt8)
    (rest : List UInt8) (acc : List Nat) :
    sha256ParseWordsRev (k + 1) (b0 :: b1 :: b2 :: b3 :: rest) acc =
      sha256ParseWordsRev k rest ((LeanSVM.Sha256.beU32 b0 b1 b2 b3).toNat :: acc) := by
  have h0 : sha256ParseWordsRev (k + 1) (b0 :: b1 :: b2 :: b3 :: rest) acc =
      sha256ParseWordsRev k rest
        ((b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) :: acc) :=
    forceNat_eq (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)
      (fun z => sha256ParseWordsRev k rest (z :: acc))
  rw [h0, u32_beU32_toNat]

private theorem sha256ParseWordsRev_eq :
    ∀ (k : Nat) (bytes : List UInt8) (acc : List UInt32),
      let r1 := sha256ParseWordsRev k bytes (acc.map UInt32.toNat)
      let r2 := LeanSVM.Sha256.parse16WordsRev k bytes acc
      r1.1 = r2.1.map UInt32.toNat ∧ r1.2 = r2.2
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc => by
    dsimp only
    rw [sha256ParseWordsRev_step_cons]
    exact sha256ParseWordsRev_eq k rest (LeanSVM.Sha256.beU32 b0 b1 b2 b3 :: acc)
  | k + 1, [], acc => sha256ParseWordsRev_eq k [] (0 :: acc)
  | k + 1, [_], acc => sha256ParseWordsRev_eq k [] (0 :: acc)
  | k + 1, [_, _], acc => sha256ParseWordsRev_eq k [] (0 :: acc)
  | k + 1, [_, _, _], acc => sha256ParseWordsRev_eq k [] (0 :: acc)

private theorem parse16WordsRev_length :
    ∀ (k : Nat) (bytes : List UInt8) (acc : List UInt32),
      (LeanSVM.Sha256.parse16WordsRev k bytes acc).1.length = acc.length + k
  | 0, _, _ => rfl
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc => by
    simp only [LeanSVM.Sha256.parse16WordsRev]
    rw [parse16WordsRev_length k rest (LeanSVM.Sha256.beU32 b0 b1 b2 b3 :: acc)]
    simp; omega
  | k + 1, [], acc => by
    simp only [LeanSVM.Sha256.parse16WordsRev]
    rw [parse16WordsRev_length k [] (0 :: acc)]; simp; omega
  | k + 1, [_], acc => by
    simp only [LeanSVM.Sha256.parse16WordsRev]
    rw [parse16WordsRev_length k [] (0 :: acc)]; simp; omega
  | k + 1, [_, _], acc => by
    simp only [LeanSVM.Sha256.parse16WordsRev]
    rw [parse16WordsRev_length k [] (0 :: acc)]; simp; omega
  | k + 1, [_, _, _], acc => by
    simp only [LeanSVM.Sha256.parse16WordsRev]
    rw [parse16WordsRev_length k [] (0 :: acc)]; simp; omega

private theorem list_ge16_decomp :
    ∀ (xs : List UInt32), 16 ≤ xs.length →
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 rest,
        xs = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 ::
             x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: rest
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 ::
    x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: rest, _ =>
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, rest, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], h => by simp at h

private theorem sha256ExtendStep_eq (revW : List UInt32) (hlen : 16 ≤ revW.length) :
    sha256ExtendStep (revW.map UInt32.toNat) =
      let w2  := LeanSVM.Sha256.nthU32 revW 1
      let w7  := LeanSVM.Sha256.nthU32 revW 6
      let w15 := LeanSVM.Sha256.nthU32 revW 14
      let w16 := LeanSVM.Sha256.nthU32 revW 15
      let s0  := LeanSVM.Sha256.rotr32 w15 7 ^^^ LeanSVM.Sha256.rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1  := LeanSVM.Sha256.rotr32 w2 17 ^^^ LeanSVM.Sha256.rotr32 w2 19 ^^^ (w2 >>> 10)
      let wt  := w16 + s0 + w7 + s1
      (wt :: revW).map UInt32.toNat := by
  rcases list_ge16_decomp revW hlen with
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, rest, rfl⟩
  have hs0 : (LeanSVM.Sha256.rotr32 x14 7 ^^^ LeanSVM.Sha256.rotr32 x14 18 ^^^ (x14 >>> 3)).toNat =
      sha256Rotr32 x14.toNat 128 33554432 ^^^ sha256Rotr32 x14.toNat 262144 16384 ^^^ (x14.toNat / 8) := by
    rw [UInt32.toNat_xor, UInt32.toNat_xor,
        u32_rotr32_toNat x14 7 (by decide) (by decide),
        u32_rotr32_toNat x14 18 (by decide) (by decide),
        UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 from rfl,
        Nat.shiftRight_eq_div_pow]
    rfl
  have hs1 : (LeanSVM.Sha256.rotr32 x1 17 ^^^ LeanSVM.Sha256.rotr32 x1 19 ^^^ (x1 >>> 10)).toNat =
      sha256Rotr32 x1.toNat 131072 32768 ^^^ sha256Rotr32 x1.toNat 524288 8192 ^^^ (x1.toNat / 1024) := by
    rw [UInt32.toNat_xor, UInt32.toNat_xor,
        u32_rotr32_toNat x1 17 (by decide) (by decide),
        u32_rotr32_toNat x1 19 (by decide) (by decide),
        UInt32.toNat_shiftRight, show (10 : UInt32).toNat % 32 = 10 from rfl,
        Nat.shiftRight_eq_div_pow]
    rfl
  have hwt : (x15 + (LeanSVM.Sha256.rotr32 x14 7 ^^^ LeanSVM.Sha256.rotr32 x14 18 ^^^ (x14 >>> 3)) +
      x6 + (LeanSVM.Sha256.rotr32 x1 17 ^^^ LeanSVM.Sha256.rotr32 x1 19 ^^^ (x1 >>> 10))).toNat =
      sha256Mask32 (x15.toNat + (sha256Rotr32 x14.toNat 128 33554432 ^^^ sha256Rotr32 x14.toNat 262144 16384 ^^^ (x14.toNat / 8)) +
        x6.toNat + (sha256Rotr32 x1.toNat 131072 32768 ^^^ sha256Rotr32 x1.toNat 524288 8192 ^^^ (x1.toNat / 1024))) := by
    unfold sha256Mask32
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, hs0, hs1]
    generalize sha256Rotr32 x14.toNat 128 33554432 ^^^ sha256Rotr32 x14.toNat 262144 16384 ^^^ (x14.toNat / 8) = a
    generalize sha256Rotr32 x1.toNat 131072 32768 ^^^ sha256Rotr32 x1.toNat 524288 8192 ^^^ (x1.toNat / 1024) = b
    change (((x15.toNat + a) % 4294967296 + x6.toNat) % 4294967296 + b) % 4294967296 = _
    omega
  let revN := (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 ::
    x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: rest).map UInt32.toNat
  have hStep : sha256ExtendStep revN =
      forceNat (sha256Mask32 (x15.toNat +
        (sha256Rotr32 x14.toNat 128 33554432 ^^^ sha256Rotr32 x14.toNat 262144 16384 ^^^ (x14.toNat / 8)) +
        x6.toNat +
        (sha256Rotr32 x1.toNat 131072 32768 ^^^ sha256Rotr32 x1.toNat 524288 8192 ^^^ (x1.toNat / 1024))))
        (fun z => z :: revN) := rfl
  change sha256ExtendStep revN = _
  rw [hStep, forceNat_eq, ← hwt]
  rfl

private def iterExtend : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => iterExtend k (sha256ExtendStep xs)

private theorem iterExtend_eq (k : Nat) (revW : List UInt32) (hlen : 16 ≤ revW.length) :
    iterExtend k (revW.map UInt32.toNat) =
      (LeanSVM.Sha256.extend48 k revW).reverse.map UInt32.toNat := by
  induction k generalizing revW with
  | zero => simp [iterExtend, LeanSVM.Sha256.extend48, List.reverse_reverse]
  | succ k ih =>
    have h1 : iterExtend (k + 1) (revW.map UInt32.toNat) =
        iterExtend k (sha256ExtendStep (revW.map UInt32.toNat)) := rfl
    rw [h1, sha256ExtendStep_eq revW hlen]
    exact ih _ (by simp; omega)

private theorem sha256Extend48_eq (rev16 : List UInt32) (hlen : 16 ≤ rev16.length) :
    sha256Extend48 (rev16.map UInt32.toNat) =
      (LeanSVM.Sha256.extend48 48 rev16).map UInt32.toNat := by
  have hIter : sha256Extend8 (sha256Extend8 (sha256Extend8
      (sha256Extend8 (sha256Extend8 (sha256Extend8 (rev16.map UInt32.toNat)))))) =
      iterExtend 48 (rev16.map UInt32.toNat) := rfl
  unfold sha256Extend48
  rw [hIter, iterExtend_eq 48 rev16 hlen, ← List.map_reverse, List.reverse_reverse]

private def stateToNat (st : LeanSVM.Sha256.State) : Sha256State :=
  ⟨st.h0.toNat, st.h1.toNat, st.h2.toNat, st.h3.toNat,
   st.h4.toNat, st.h5.toNat, st.h6.toNat, st.h7.toNat⟩

private theorem sha256StepRound_eq (ki wi a b c d e f g h : UInt32) :
    sha256StepRound ki.toNat wi.toNat
      ⟨a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, h.toNat⟩ =
    let s1 := LeanSVM.Sha256.rotr32 e 6 ^^^ LeanSVM.Sha256.rotr32 e 11 ^^^ LeanSVM.Sha256.rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + s1 + ch + ki + wi
    let s0 := LeanSVM.Sha256.rotr32 a 2 ^^^ LeanSVM.Sha256.rotr32 a 13 ^^^ LeanSVM.Sha256.rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    ⟨(temp1 + temp2).toNat, a.toNat, b.toNat, c.toNat, (d + temp1).toNat, e.toNat, f.toNat, g.toNat⟩ := by
  have hs1 : (LeanSVM.Sha256.rotr32 e 6 ^^^ LeanSVM.Sha256.rotr32 e 11 ^^^ LeanSVM.Sha256.rotr32 e 25).toNat =
      sha256Rotr32 e.toNat 64 67108864 ^^^ sha256Rotr32 e.toNat 2048 2097152 ^^^ sha256Rotr32 e.toNat 33554432 128 := by
    rw [UInt32.toNat_xor, UInt32.toNat_xor,
        u32_rotr32_toNat e 6 (by decide) (by decide),
        u32_rotr32_toNat e 11 (by decide) (by decide),
        u32_rotr32_toNat e 25 (by decide) (by decide)]
    rfl
  have hch : ((e &&& f) ^^^ ((~~~e) &&& g)).toNat =
      (e.toNat &&& f.toNat) ^^^ ((4294967295 - e.toNat) &&& g.toNat) := by
    rw [UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_and, u32_complement_toNat]
  have hs0 : (LeanSVM.Sha256.rotr32 a 2 ^^^ LeanSVM.Sha256.rotr32 a 13 ^^^ LeanSVM.Sha256.rotr32 a 22).toNat =
      sha256Rotr32 a.toNat 4 1073741824 ^^^ sha256Rotr32 a.toNat 8192 524288 ^^^ sha256Rotr32 a.toNat 4194304 1024 := by
    rw [UInt32.toNat_xor, UInt32.toNat_xor,
        u32_rotr32_toNat a 2 (by decide) (by decide),
        u32_rotr32_toNat a 13 (by decide) (by decide),
        u32_rotr32_toNat a 22 (by decide) (by decide)]
    rfl
  have hmaj : ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)).toNat =
      (a.toNat &&& b.toNat) ^^^ (a.toNat &&& c.toNat) ^^^ (b.toNat &&& c.toNat) := by
    rw [UInt32.toNat_xor, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_and]
  have ht1 : (h + (LeanSVM.Sha256.rotr32 e 6 ^^^ LeanSVM.Sha256.rotr32 e 11 ^^^ LeanSVM.Sha256.rotr32 e 25) +
      ((e &&& f) ^^^ ((~~~e) &&& g)) + ki + wi).toNat =
      sha256Mask32 (h.toNat + (sha256Rotr32 e.toNat 64 67108864 ^^^ sha256Rotr32 e.toNat 2048 2097152 ^^^ sha256Rotr32 e.toNat 33554432 128) +
        ((e.toNat &&& f.toNat) ^^^ ((4294967295 - e.toNat) &&& g.toNat)) + ki.toNat + wi.toNat) := by
    unfold sha256Mask32
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, hs1, hch]
    generalize sha256Rotr32 e.toNat 64 67108864 ^^^ sha256Rotr32 e.toNat 2048 2097152 ^^^ sha256Rotr32 e.toNat 33554432 128 = v1
    generalize (e.toNat &&& f.toNat) ^^^ ((4294967295 - e.toNat) &&& g.toNat) = v2
    change (((((h.toNat + v1) % 4294967296 + v2) % 4294967296 + ki.toNat) % 4294967296) + wi.toNat) % 4294967296 = _
    omega
  have ht2 : ((LeanSVM.Sha256.rotr32 a 2 ^^^ LeanSVM.Sha256.rotr32 a 13 ^^^ LeanSVM.Sha256.rotr32 a 22) +
      ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))).toNat =
      sha256Mask32 ((sha256Rotr32 a.toNat 4 1073741824 ^^^ sha256Rotr32 a.toNat 8192 524288 ^^^ sha256Rotr32 a.toNat 4194304 1024) +
        ((a.toNat &&& b.toNat) ^^^ (a.toNat &&& c.toNat) ^^^ (b.toNat &&& c.toNat))) := by
    unfold sha256Mask32
    rw [UInt32.toNat_add, hs0, hmaj]
  have ha' : ((h + (LeanSVM.Sha256.rotr32 e 6 ^^^ LeanSVM.Sha256.rotr32 e 11 ^^^ LeanSVM.Sha256.rotr32 e 25) +
      ((e &&& f) ^^^ ((~~~e) &&& g)) + ki + wi) +
      ((LeanSVM.Sha256.rotr32 a 2 ^^^ LeanSVM.Sha256.rotr32 a 13 ^^^ LeanSVM.Sha256.rotr32 a 22) +
      ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)))).toNat =
      sha256Mask32 (sha256Mask32 (h.toNat + (sha256Rotr32 e.toNat 64 67108864 ^^^ sha256Rotr32 e.toNat 2048 2097152 ^^^ sha256Rotr32 e.toNat 33554432 128) +
        ((e.toNat &&& f.toNat) ^^^ ((4294967295 - e.toNat) &&& g.toNat)) + ki.toNat + wi.toNat) +
        sha256Mask32 ((sha256Rotr32 a.toNat 4 1073741824 ^^^ sha256Rotr32 a.toNat 8192 524288 ^^^ sha256Rotr32 a.toNat 4194304 1024) +
        ((a.toNat &&& b.toNat) ^^^ (a.toNat &&& c.toNat) ^^^ (b.toNat &&& c.toNat)))) := by
    rw [UInt32.toNat_add, ht1, ht2]; rfl
  have he' : (d + (h + (LeanSVM.Sha256.rotr32 e 6 ^^^ LeanSVM.Sha256.rotr32 e 11 ^^^ LeanSVM.Sha256.rotr32 e 25) +
      ((e &&& f) ^^^ ((~~~e) &&& g)) + ki + wi)).toNat =
      sha256Mask32 (d.toNat + sha256Mask32 (h.toNat + (sha256Rotr32 e.toNat 64 67108864 ^^^ sha256Rotr32 e.toNat 2048 2097152 ^^^ sha256Rotr32 e.toNat 33554432 128) +
        ((e.toNat &&& f.toNat) ^^^ ((4294967295 - e.toNat) &&& g.toNat)) + ki.toNat + wi.toNat)) := by
    rw [UInt32.toNat_add, ht1]; rfl
  unfold sha256StepRound
  dsimp only
  rw [forceNatPair_eq, ← ha', ← he']

private theorem sha256AddState_eq (st : LeanSVM.Sha256.State) (a b c d e f g h : UInt32) :
    sha256AddState (stateToNat st)
      ⟨a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, h.toNat⟩ =
    stateToNat { h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d,
                 h4 := st.h4 + e, h5 := st.h5 + f, h6 := st.h6 + g, h7 := st.h7 + h } := by
  unfold sha256AddState stateToNat sha256Mask32
  simp only [forceNatPair_eq, UInt32.toNat_add]

private theorem sha256RunRounds_cons (s : Sha256State) (ki : Nat) (ks : List Nat)
    (wi : Nat) (ws : List Nat) :
    sha256RunRounds (ki :: ks) (wi :: ws) s =
      sha256RunRounds ks ws (sha256StepRound ki wi s) :=
  forceState_eq (sha256StepRound ki wi s) (sha256RunRounds ks ws)

private theorem sha256RunRounds_eq (base : LeanSVM.Sha256.State) :
    ∀ (ks ws : List UInt32) (a b c d e f g h : UInt32),
      sha256AddState (stateToNat base)
        (sha256RunRounds (ks.map UInt32.toNat) (ws.map UInt32.toNat)
          ⟨a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, h.toNat⟩) =
      stateToNat (LeanSVM.Sha256.runRounds base ks ws a b c d e f g h)
  | ki :: ks, wi :: ws, a, b, c, d, e, f, g, h => by
    rw [List.map_cons, List.map_cons, sha256RunRounds_cons, sha256StepRound_eq]
    exact sha256RunRounds_eq base ks ws _ a b c _ e f g
  | [], _, a, b, c, d, e, f, g, h =>
    sha256AddState_eq base a b c d e f g h
  | _ :: _, [], a, b, c, d, e, f, g, h =>
    sha256AddState_eq base a b c d e f g h

private theorem sha256K_eq : sha256K = LeanSVM.Sha256.K.map UInt32.toNat := rfl

private theorem sha256CompressBlock_eq (st : LeanSVM.Sha256.State) (rev16 : List UInt32)
    (hlen : 16 ≤ rev16.length) :
    sha256CompressBlock (stateToNat st) (rev16.map UInt32.toNat) =
      stateToNat (LeanSVM.Sha256.compressBlock st rev16) := by
  unfold sha256CompressBlock LeanSVM.Sha256.compressBlock
  rw [sha256Extend48_eq rev16 hlen, sha256K_eq]
  exact sha256RunRounds_eq st LeanSVM.Sha256.K (LeanSVM.Sha256.extend48 48 rev16)
    st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7

private theorem sha256CompressBlocks_succ (k : Nat) (bytes : List UInt8) (st : Sha256State) :
    sha256CompressBlocks (k + 1) bytes st =
      sha256CompressBlocks k (sha256ParseWordsRev 16 bytes []).2
        (sha256CompressBlock st (sha256ParseWordsRev 16 bytes []).1) := by
  have h0 : sha256CompressBlocks (k + 1) bytes st =
      match sha256ParseWordsRev 16 bytes [] with
      | (rev16, rest) => forceState (sha256CompressBlock st rev16) (sha256CompressBlocks k rest) := rfl
  rw [h0]
  cases sha256ParseWordsRev 16 bytes [] with
  | mk rev16 rest => exact forceState_eq (sha256CompressBlock st rev16) (sha256CompressBlocks k rest)

private theorem sha256CompressBlocks_eq :
    ∀ (k : Nat) (bytes : List UInt8) (st : LeanSVM.Sha256.State),
      sha256CompressBlocks k bytes (stateToNat st) =
        stateToNat (LeanSVM.Sha256.compressBlocks k bytes st)
  | 0, _, _ => rfl
  | k + 1, bytes, st => by
    rw [sha256CompressBlocks_succ]
    have hRhs : LeanSVM.Sha256.compressBlocks (k + 1) bytes st =
        LeanSVM.Sha256.compressBlocks k (LeanSVM.Sha256.parse16WordsRev 16 bytes []).2
          (LeanSVM.Sha256.compressBlock st (LeanSVM.Sha256.parse16WordsRev 16 bytes []).1) := rfl
    rw [hRhs]
    have hp := sha256ParseWordsRev_eq 16 bytes []
    have hlen : (LeanSVM.Sha256.parse16WordsRev 16 bytes []).1.length = 16 := by
      simpa using parse16WordsRev_length 16 bytes []
    rcases hp with ⟨hp1, hp2⟩
    simp only [List.map_nil] at hp1 hp2
    rw [hp1, hp2, sha256CompressBlock_eq st _ (by omega)]
    exact sha256CompressBlocks_eq k _ _

private theorem sha256StateToBytes_eq (st : LeanSVM.Sha256.State) :
    sha256StateToBytes (stateToNat st) = LeanSVM.Sha256.stateToBytes st := by
  have hWord : ∀ w : UInt32,
      [UInt8.ofNat (w.toNat / 16777216), UInt8.ofNat (w.toNat / 65536),
       UInt8.ofNat (w.toNat / 256), UInt8.ofNat w.toNat] =
      LeanSVM.Sha256.u32ToBeBytes w := fun w => by
    unfold LeanSVM.Sha256.u32ToBeBytes
    have h24 := u32_toUInt8_shiftRight w 24 (by decide)
    have h16 := u32_toUInt8_shiftRight w 16 (by decide)
    have h8  := u32_toUInt8_shiftRight w 8  (by decide)
    have h0  : w.toUInt8 = UInt8.ofNat w.toNat := by
      apply UInt8.toNat_inj.mp; rw [UInt32.toNat_toUInt8, UInt8.toNat_ofNat']
    rw [h24, h16, h8, h0]
    rfl
  unfold sha256StateToBytes stateToNat LeanSVM.Sha256.stateToBytes
  rw [← hWord st.h0, ← hWord st.h1, ← hWord st.h2, ← hWord st.h3,
      ← hWord st.h4, ← hWord st.h5, ← hWord st.h6, ← hWord st.h7]
  rfl

/-- **THEOREM (`sha256_eq_leanSvm_hash`)**:
    Our fast kernel-evaluable `sha256` is bit-for-bit identical to `LeanSVM.Sha256.hash`
    for EVERY input byte list `msg`! -/
theorem sha256_eq_leanSvm_hash (msg : List UInt8) :
    sha256 msg = LeanSVM.Sha256.hash msg := by
  unfold sha256 LeanSVM.Sha256.hash
  dsimp only
  rw [sha256Pad_eq_pad, sha256NumBlocks_eq]
  have hInit : sha256InitState = stateToNat LeanSVM.Sha256.initState := rfl
  rw [hInit, sha256CompressBlocks_eq, sha256StateToBytes_eq]

/-! #### Kernel-Checked NIST FIPS 180-4 Test Vectors (ZERO `maxRecDepth` / `maxHeartbeats` bumps!) -/

/-- NIST FIPS 180-4 test vector: `SHA-256("")`. -/
theorem sha256_nist_empty :
    sha256 [] =
      [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
       0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
       0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
       0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55] := by
  rfl

/-- NIST FIPS 180-4 test vector: `SHA-256("abc")` (`[0x61, 0x62, 0x63]`). -/
theorem sha256_nist_abc :
    sha256 [0x61, 0x62, 0x63] =
      [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
       0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
       0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  rfl

/-- NIST FIPS 180-4 test vector via ASCII string characters: `SHA-256("abc")`. -/
theorem sha256_nist_abc_ascii :
    sha256 ("abc".toList.map fun c => UInt8.ofNat c.toNat) =
      [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
       0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
       0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  decide

/-- NIST FIPS 180-4 two-block test vector:
    `SHA-256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")`. -/
theorem sha256_nist_56byte_multiblock :
    sha256 [0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65,
            0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67,
            0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69,
            0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b,
            0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d,
            0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f,
            0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71] =
      [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
       0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
       0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
       0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1] := by
  rfl

/-! ===========================================================================
    SECTION 2: SOLANA PDA DERIVATION & `pdaDerive` KERNEL BRIDGE
    =========================================================================== -/

/-- Exact Solana `hashv(&[seeds..., progId, b"ProgramDerivedAddress"])` producing 32 raw bytes. -/
def createProgramAddressBytes (seeds : List UInt8) (progId : Pubkey) : List UInt8 :=
  sha256 (seeds ++ pubkeyToBytes progId ++ pdaMarkerBytes)

/-- Every `createProgramAddressBytes` digest has exact length 32 bytes. -/
theorem createProgramAddressBytes_length (seeds : List UInt8) (progId : Pubkey) :
    (createProgramAddressBytes seeds progId).length = 32 :=
  sha256_length _

/-- Parse 8 little-endian bytes from the head of a byte list into a `UInt64`. -/
def bytesToU64Le : List UInt8 → UInt64
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
  | _ => 0

/-- Decode a 32-byte list into a `Pubkey` (4 little-endian `UInt64` words). -/
def bytesToPubkey (bs : List UInt8) : Pubkey :=
  ⟨bytesToU64Le bs,
   bytesToU64Le (bs.drop 8),
   bytesToU64Le (bs.drop 16),
   bytesToU64Le (bs.drop 24)⟩

/-- Derive a Solana PDA `Pubkey` from concatenated `seeds` and `progId`
    (`SHA256(seeds || progId || "ProgramDerivedAddress")`). -/
def createProgramAddress (seeds : List UInt8) (progId : Pubkey) : Pubkey :=
  bytesToPubkey (createProgramAddressBytes seeds progId)

private theorem bytesToU64Le_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) :
    (bytesToU64Le (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  unfold bytesToU64Le
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have hs8  : (8  : UInt64).toNat % 64 = 8  := rfl
  have hs16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have hs24 : (24 : UInt64).toNat % 64 = 24 := rfl
  have hs32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have hs40 : (40 : UInt64).toNat % 64 = 40 := rfl
  have hs48 : (48 : UInt64).toNat % 64 = 48 := rfl
  have hs56 : (56 : UInt64).toNat % 64 = 56 := rfl
  rw [hs8, hs16, hs24, hs32, hs40, hs48, hs56,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b3.toNat * 2 ^ 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b4.toNat * 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b5.toNat * 2 ^ 40 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b6.toNat * 2 ^ 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b7.toNat * 2 ^ 56 < 2 ^ 64)]
  rw [nat_lor_mul_pow2_eq_add b0.toNat b1.toNat 8 (by omega),
      nat_lor_mul_pow2_eq_add _ b2.toNat 16 (by omega),
      nat_lor_mul_pow2_eq_add _ b3.toNat 24 (by omega),
      nat_lor_mul_pow2_eq_add _ b4.toNat 32 (by omega),
      nat_lor_mul_pow2_eq_add _ b5.toNat 40 (by omega),
      nat_lor_mul_pow2_eq_add _ b6.toNat 48 (by omega),
      nat_lor_mul_pow2_eq_add _ b7.toNat 56 (by omega)]

private theorem u64ToLeBytes_bytesToU64Le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) :
    u64ToLeBytes (bytesToU64Le (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hv := bytesToU64Le_toNat b0 b1 b2 b3 b4 b5 b6 b7 rest
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  let v := bytesToU64Le (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)
  have hvNat : v.toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := hv
  have h0 : v.toUInt8 = b0 := UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, hvNat]; omega)
  have h1 : (v >>> 8).toUInt8 = b1 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 8 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 256) % 256 = b1.toNat; omega)
  have h2 : (v >>> 16).toUInt8 = b2 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 16 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 65536) % 256 = b2.toNat; omega)
  have h3 : (v >>> 24).toUInt8 = b3 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 24 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 16777216) % 256 = b3.toNat; omega)
  have h4 : (v >>> 32).toUInt8 = b4 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 32 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 4294967296) % 256 = b4.toNat; omega)
  have h5 : (v >>> 40).toUInt8 = b5 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 40 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 1099511627776) % 256 = b5.toNat; omega)
  have h6 : (v >>> 48).toUInt8 = b6 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 48 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 281474976710656) % 256 = b6.toNat; omega)
  have h7 : (v >>> 56).toUInt8 = b7 := UInt8.toNat_inj.mp (by
    rw [u64_toUInt8_shiftRight v 56 (by decide), UInt8.toNat_ofNat', hvNat]
    change (_ / 72057594037927936) % 256 = b7.toNat; omega)
  unfold u64ToLeBytes
  change [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
          (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8] = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem list_ge8_decomp :
    ∀ (xs : List UInt8), 8 ≤ xs.length →
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest,
        xs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h

private theorem u64ToLeBytes_bytesToU64Le_take8 (xs : List UInt8) (hlen : 8 ≤ xs.length) :
    u64ToLeBytes (bytesToU64Le xs) = xs.take 8 := by
  rcases list_ge8_decomp xs hlen with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
  exact u64ToLeBytes_bytesToU64Le b0 b1 b2 b3 b4 b5 b6 b7 rest

/-- Round-trip: `pubkeyToBytes (bytesToPubkey bs) = bs` for every 32-byte list `bs`. -/
theorem pubkeyToBytes_bytesToPubkey (bs : List UInt8) (hLen : bs.length = 32) :
    pubkeyToBytes (bytesToPubkey bs) = bs := by
  unfold pubkeyToBytes bytesToPubkey
  dsimp only
  rw [u64ToLeBytes_bytesToU64Le_take8 bs (by omega),
      u64ToLeBytes_bytesToU64Le_take8 (bs.drop 8) (by simp [hLen]),
      u64ToLeBytes_bytesToU64Le_take8 (bs.drop 16) (by simp [hLen]),
      u64ToLeBytes_bytesToU64Le_take8 (bs.drop 24) (by simp [hLen])]
  have h3 : (bs.drop 24).take 8 = bs.drop 24 :=
    List.take_of_length_le (by simp [hLen])
  have h2 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by
    rw [show bs.drop 24 = (bs.drop 16).drop 8 by rw [List.drop_drop]]
    exact List.take_append_drop 8 (bs.drop 16)
  have h1 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
    rw [show bs.drop 16 = (bs.drop 8).drop 8 by rw [List.drop_drop]]
    exact List.take_append_drop 8 (bs.drop 8)
  rw [h3, List.append_assoc, List.append_assoc, h2, h1, List.take_append_drop]

/-- Round-trip: `bytesToPubkey (pubkeyToBytes pk) = pk` for every `Pubkey`. -/
theorem bytesToPubkey_pubkeyToBytes (pk : Pubkey) :
    bytesToPubkey (pubkeyToBytes pk) = pk := by
  apply pubkeyToBytes_injective
  exact pubkeyToBytes_bytesToPubkey (pubkeyToBytes pk) rfl

/-- **BRIDGE THEOREM (`pdaDerive_eq_createProgramAddressBytes`)**:
    `LeanSVM.Verify.pdaDerive seeds (pubkeyToBytes progId)` is provably equal to
    our fast kernel-evaluable `createProgramAddressBytes seeds progId`! -/
theorem pdaDerive_eq_createProgramAddressBytes (seeds : List UInt8) (progId : Pubkey) :
    pdaDerive seeds (pubkeyToBytes progId) = createProgramAddressBytes seeds progId :=
  (sha256_eq_leanSvm_hash (seeds ++ pubkeyToBytes progId ++ pdaMarkerBytes)).symm

/-- **ONE-LINE PDA DERIVATION THEOREM (`pdaDerive_eq_of_createProgramAddress`)**:
    Discharge ANY concrete `pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes expected`
    obligation in ONE LINE with `pdaDerive_eq_of_createProgramAddress _ _ _ (by decide)` —
    ZERO cryptographic hypotheses, ZERO `maxRecDepth` / `maxHeartbeats` bumps! -/
theorem pdaDerive_eq_of_createProgramAddress (seeds : List UInt8) (progId expected : Pubkey)
    (h : createProgramAddress seeds progId = expected) :
    pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes expected := by
  rw [pdaDerive_eq_createProgramAddressBytes, ← h]
  exact (pubkeyToBytes_bytesToPubkey _ (createProgramAddressBytes_length seeds progId)).symm

/-- Byte-level variant of `pdaDerive_eq_of_createProgramAddress`. -/
theorem pdaDerive_eq_of_createProgramAddressBytes (seeds : List UInt8) (progId expected : Pubkey)
    (h : createProgramAddressBytes seeds progId = pubkeyToBytes expected) :
    pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes expected :=
  (pdaDerive_eq_createProgramAddressBytes seeds progId).trans h

private theorem pubkey_beq_false_of_ne {a b : Pubkey} (h : (a == b) = false) : a ≠ b := by
  intro heq
  subst heq
  rcases a with ⟨w0, w1, w2, w3⟩
  simp [BEq.beq, instBEqPubkey.beq] at h

private theorem listAllDistinct_map_pubkeyToBytes (xs : List Pubkey)
    (h : listAllDistinct xs = true) :
    listAllDistinct (xs.map pubkeyToBytes) = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold listAllDistinct at h ⊢
    simp only [List.map_cons, Bool.and_eq_true, List.all_eq_true, List.all_map] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro b hb
    have hne := h.1 b hb
    simp only [Bool.not_eq_true', Function.comp_apply] at hne ⊢
    rw [beq_eq_false_iff_ne]
    intro hEq
    exact pubkey_beq_false_of_ne hne (pubkeyToBytes_injective hEq)

/-- **ONE-LINE FINITE PDA DISTINCTNESS (`pdaListDistinct_of_fast`)**:
    Proves `PdaListDistinct` for ANY finite deployment list of `(seeds, progId)` pairs
    purely by evaluating `createProgramAddress` in the kernel (`by decide`)! -/
theorem pdaListDistinct_of_fast (entries : List (List UInt8 × Pubkey))
    (h : listAllDistinct (entries.map fun e => createProgramAddress e.1 e.2) = true) :
    PdaListDistinct (entries.map fun e => (e.1, pubkeyToBytes e.2)) := by
  unfold PdaListDistinct pdaListDistinct
  have hMap :
      (entries.map fun e => (e.1, pubkeyToBytes e.2)).map (fun e => pdaDerive e.1 e.2) =
      (entries.map fun e => createProgramAddress e.1 e.2).map pubkeyToBytes := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e _
    exact pdaDerive_eq_of_createProgramAddress e.1 e.2 (createProgramAddress e.1 e.2) rfl
  rw [hMap]
  exact listAllDistinct_map_pubkeyToBytes _ h

/-! ===========================================================================
    SECTION 3: KERNEL-EVALUABLE ED25519 POINT DECOMPRESSION
    (`ed25519IsOnCurve`, `ed25519IsOffCurve`, `ConcreteIsOffCurvePda`)
    =========================================================================== -/

/-- Curve25519 / Ed25519 field prime `p = 2^255 - 19`. -/
def ed25519P : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819949

/-- Twisted Edwards constant `d = -121665 * 121666^(-1) mod p` for `-x^2 + y^2 = 1 + d*x^2*y^2`. -/
def ed25519D : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Square-root exponent `(p - 5) / 8 = 2^252 - 3`. -/
def ed25519Exp : Nat :=
  7237005577332262213973186563042994240829374041602535252466099000494570602493

/-- Constant `2^255` used to clear the top sign bit of a 32-byte compressed Edwards point. -/
def ed25519Mask255 : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819968

theorem ed25519P_eq : ed25519P = 2 ^ 255 - 19 := by decide
theorem ed25519D_spec : (ed25519D * 121666 + 121665) % ed25519P = 0 := by decide
theorem ed25519Exp_eq : ed25519Exp = (ed25519P - 5) / 8 := by decide
theorem ed25519Mask255_eq : ed25519Mask255 = 2 ^ 255 := by decide

/-- Strict binary square-and-multiply `base^exp mod m` with structural fuel
    (256 steps suffices for every 255-bit exponent; forces intermediates at every bit). -/
def ed25519ModPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match exp with
    | 0 => acc
    | _ =>
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      let base' := (base * base) % m
      let exp' := exp / 2
      match acc', base' with
      | 0, 0 => ed25519ModPowGo m fuel 0 exp' 0
      | 0, b + 1 => ed25519ModPowGo m fuel (b + 1) exp' 0
      | a + 1, 0 => ed25519ModPowGo m fuel 0 exp' (a + 1)
      | a + 1, b + 1 => ed25519ModPowGo m fuel (b + 1) exp' (a + 1)

/-- Modular exponentiation `base^exp mod m` for exponents `exp < 2^256`. -/
def ed25519ModPow (base exp m : Nat) : Nat :=
  ed25519ModPowGo m 256 (base % m) exp 1

/-- Interpret a 32-byte `Pubkey` directly as its little-endian 256-bit natural number. -/
def pubkeyToNat (pk : Pubkey) : Nat :=
  pk.w0.toNat +
  pk.w1.toNat * 18446744073709551616 +
  pk.w2.toNat * 340282366920938463463374607431768211456 +
  pk.w3.toNat * 6277101735386680763835789423207666416102355444464034512896

/-- Interpret any little-endian byte list as a natural number. -/
def leBytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * leBytesToNat rest

private theorem leBytesToNat_u64ToLeBytes (v : UInt64) :
    leBytesToNat (u64ToLeBytes v) = v.toNat := by
  have h0 : v.toUInt8.toNat = v.toNat % 256 := UInt64.toNat_toUInt8 v
  have h1 : (v >>> 8).toUInt8.toNat = (v.toNat / 2 ^ 8) % 256 := by
    rw [u64_toUInt8_shiftRight v 8 (by decide), UInt8.toNat_ofNat']; rfl
  have h2 : (v >>> 16).toUInt8.toNat = (v.toNat / 2 ^ 16) % 256 := by
    rw [u64_toUInt8_shiftRight v 16 (by decide), UInt8.toNat_ofNat']; rfl
  have h3 : (v >>> 24).toUInt8.toNat = (v.toNat / 2 ^ 24) % 256 := by
    rw [u64_toUInt8_shiftRight v 24 (by decide), UInt8.toNat_ofNat']; rfl
  have h4 : (v >>> 32).toUInt8.toNat = (v.toNat / 2 ^ 32) % 256 := by
    rw [u64_toUInt8_shiftRight v 32 (by decide), UInt8.toNat_ofNat']; rfl
  have h5 : (v >>> 40).toUInt8.toNat = (v.toNat / 2 ^ 40) % 256 := by
    rw [u64_toUInt8_shiftRight v 40 (by decide), UInt8.toNat_ofNat']; rfl
  have h6 : (v >>> 48).toUInt8.toNat = (v.toNat / 2 ^ 48) % 256 := by
    rw [u64_toUInt8_shiftRight v 48 (by decide), UInt8.toNat_ofNat']; rfl
  have h7 : (v >>> 56).toUInt8.toNat = (v.toNat / 2 ^ 56) % 256 := by
    rw [u64_toUInt8_shiftRight v 56 (by decide), UInt8.toNat_ofNat']; rfl
  unfold u64ToLeBytes leBytesToNat
  change v.toUInt8.toNat + 256 * ((v >>> 8).toUInt8.toNat +
    256 * ((v >>> 16).toUInt8.toNat + 256 * ((v >>> 24).toUInt8.toNat +
    256 * ((v >>> 32).toUInt8.toNat + 256 * ((v >>> 40).toUInt8.toNat +
    256 * ((v >>> 48).toUInt8.toNat + 256 * ((v >>> 56).toUInt8.toNat + 256 * 0))))))) = v.toNat
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hv := v.toNat_lt
  omega

private theorem leBytesToNat_append (xs ys : List UInt8) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + 256 ^ xs.length * leBytesToNat ys := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons b rest ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, Nat.pow_succ, ih]
    rw [Nat.mul_add, Nat.mul_comm (256 ^ rest.length) 256, Nat.mul_assoc]
    omega

/-- `pubkeyToNat pk` equals the little-endian integer decoded from `pubkeyToBytes pk`. -/
theorem pubkeyToNat_eq_leBytesToNat (pk : Pubkey) :
    pubkeyToNat pk = leBytesToNat (pubkeyToBytes pk) := by
  unfold pubkeyToNat pubkeyToBytes
  rw [leBytesToNat_append, leBytesToNat_append, leBytesToNat_append,
      leBytesToNat_u64ToLeBytes, leBytesToNat_u64ToLeBytes,
      leBytesToNat_u64ToLeBytes, leBytesToNat_u64ToLeBytes]
  have hLen8 : ∀ w : UInt64, (u64ToLeBytes w).length = 8 := fun _ => rfl
  simp only [List.length_append, hLen8]
  omega

/-- **Exact Agave / `curve25519-dalek` Ed25519 Point Decompression (`ed25519IsOnCurve`)**:
    Matches `solana_pubkey::Pubkey::is_on_curve` (`CompressedEdwardsY::decompress().is_some()`):
    1. Mask off the top sign bit (bit 255) and reduce `y = (leNat(pk) % 2^255) % p`
       (matching `curve25519_dalek::field::FieldElement::from_bytes`, which reduces mod `p`).
    2. Compute `u = (y^2 - 1) mod p` and `v = (d * y^2 + 1) mod p` (always nonzero since `-1/d`
       is a non-square in `GF(p)`).
    3. Compute candidate root `x = u * v^3 * (u * v^7)^((p - 5) / 8) mod p` via `ed25519ModPow`.
    4. Return `true` iff `v * x^2 ≡ u (mod p)` OR `v * x^2 ≡ -u (mod p)` (since `p ≡ 5 (mod 8)`,
       `u / v` is a square in `GF(p)` iff `v * x^2 ≡ ±u (mod p)`).
    *(Note: `curve25519-dalek`'s `CompressedEdwardsY::decompress` does not reject `y_raw ≥ p`
    or `x = 0, sign = 1`; `solana_pubkey::Pubkey::is_on_curve` delegates directly to `decompress().is_some()`.)* -/
def ed25519IsOnCurve (pk : Pubkey) : Bool :=
  let yRaw := pubkeyToNat pk % ed25519Mask255
  let y := yRaw % ed25519P
  let y2 := (y * y) % ed25519P
  let u := (y2 + ed25519P - 1) % ed25519P
  let v := (ed25519D * y2 + 1) % ed25519P
  let v2 := (v * v) % ed25519P
  let v3 := (v2 * v) % ed25519P
  let v4 := (v2 * v2) % ed25519P
  let uv3 := (u * v3) % ed25519P
  let uv7 := (uv3 * v4) % ed25519P
  let pow := ed25519ModPow uv7 ed25519Exp ed25519P
  let x := (uv3 * pow) % ed25519P
  let vx2 := (v * ((x * x) % ed25519P)) % ed25519P
  (vx2 == u) || (vx2 == (ed25519P - u) % ed25519P)

/-- Boolean off-curve PDA predicate (`!ed25519IsOnCurve pk`). -/
def ed25519IsOffCurve (pk : Pubkey) : Bool := !ed25519IsOnCurve pk

/-- **Concrete `IsOffCurvePda` Instantiation (`ConcreteIsOffCurvePda`)**:
    Instantiates `LeanSVM.Verify.IsOffCurvePda` with the exact kernel-evaluable Ed25519
    off-curve decompression predicate! -/
def ConcreteIsOffCurvePda : IsOffCurvePda := fun pk => ed25519IsOffCurve pk = true

theorem concreteIsOffCurvePda_iff (pk : Pubkey) :
    ConcreteIsOffCurvePda pk ↔ ed25519IsOnCurve pk = false := by
  unfold ConcreteIsOffCurvePda ed25519IsOffCurve
  cases ed25519IsOnCurve pk <;> simp

theorem concreteIsOffCurvePda_of_true {pk : Pubkey} (h : ed25519IsOffCurve pk = true) :
    ConcreteIsOffCurvePda pk := h

theorem not_concreteIsOffCurvePda_of_onCurve {pk : Pubkey} (h : ed25519IsOnCurve pk = true) :
    ¬ ConcreteIsOffCurvePda pk := by
  rw [concreteIsOffCurvePda_iff, h]; decide

theorem concreteOffCurve_ne_onCurve {pda user : Pubkey}
    (hOff : ed25519IsOffCurve pda = true) (hOn : ed25519IsOnCurve user = true) :
    pda ≠ user :=
  offCurve_ne_onCurve (isOffCurve := ConcreteIsOffCurvePda) hOff
    (not_concreteIsOffCurvePda_of_onCurve hOn)

/-- **Combined PDA Derivation + Off-Curve Certification (`createProgramAddress_isValidPda`)**:
    Discharges BOTH `pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes expected` AND
    `ConcreteIsOffCurvePda expected` in ONE LINE via `(by decide)`! -/
theorem createProgramAddress_isValidPda (seeds : List UInt8) (progId expected : Pubkey)
    (hDer : createProgramAddress seeds progId = expected)
    (hOff : ed25519IsOffCurve expected = true) :
    pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes expected ∧
    ConcreteIsOffCurvePda expected :=
  ⟨pdaDerive_eq_of_createProgramAddress seeds progId expected hDer, hOff⟩

/-! #### Kernel-Checked Standard Ed25519 Test Vectors (ZERO axioms!) -/

/-- Ed25519 neutral / identity point `(0, 1)` (byte 0 = `1`, bytes 1..31 = `0`). -/
def ed25519Identity : Pubkey := ⟨1, 0, 0, 0⟩

/-- Ed25519 canonical basepoint `B` (`y = 4/5 mod p`, encoded as `58 66 66 ... 66` LE). -/
def ed25519Basepoint : Pubkey :=
  ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩

theorem ed25519Basepoint_y_spec :
    (pubkeyToNat ed25519Basepoint * 5) % ed25519P = 4 := by
  decide

theorem ed25519Identity_onCurve : ed25519IsOnCurve ed25519Identity = true := by
  decide

theorem ed25519Basepoint_onCurve : ed25519IsOnCurve ed25519Basepoint = true := by
  decide

/-- System Program `11111111111111111111111111111111` (`y = 0`, order-4 point `(±√-1, 0)`). -/
theorem systemProgId_onCurve : ed25519IsOnCurve systemProgId = true := by
  decide

/-! ===========================================================================
    SECTION 4: SELF-TESTS ON LIVE SOLANA MAINNET-BETA PDAs & SIGNERS
    (Demonstrates 0-hypothesis 1-line `by decide` discharge for real deployments!)
    =========================================================================== -/

namespace CryptoPdaTests

private def testPercProg : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def testOracProg : Pubkey :=
  ⟨0x4f6adbcd32c7519b, 0x073c6aa8e2e04e25, 0x5fde89c6d82ab472, 0x1573318d7419a4f2⟩
private def testRewProg : Pubkey :=
  ⟨0x86648c94a87793a7, 0xbdd2ab928dedeb4e, 0xdbf1440e8856cb30, 0x3ff7f0255055e60b⟩
private def testOwner : Pubkey :=
  ⟨0x3ae798a5ecf85386, 0x16d6422bede3dacd, 0x4b7fb7c7e730be74, 0xe405fe116066aa39⟩
private def testDex : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def testVaultPda : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩
private def testBtcAdpCfg : Pubkey :=
  ⟨0x734f38825787c730, 0x80ee0129adb72197, 0xaf5c872786080380, 0xee93655be57dbc03⟩
private def testEthAdpCfg : Pubkey :=
  ⟨0x597a61e8627ed785, 0xdc9912fa03cc2d08, 0x61780d5ae2052707, 0x1f8a2daa74e4a38c⟩
private def testBtcOracAuth : Pubkey :=
  ⟨0x4e8458c7dd9808a6, 0x1e6025678659a81d, 0xbb86ed3f534c86a7, 0xb8e2b88f18f8cf14⟩
private def testEthOracAuth : Pubkey :=
  ⟨0x0331790ecf2fb2d3, 0xf5ec0c9afaeabefc, 0x45fb8d8c6b8961af, 0x65c8e107e61d0a35⟩
private def testBtcRewCfg : Pubkey :=
  ⟨0xfecdd92cba9d703e, 0x8501f47124c967b0, 0xdf6742705fa0229c, 0x651bb723e7022787⟩
private def testEthRewCfg : Pubkey :=
  ⟨0x28c9d5338daa8812, 0xe897da907c0b9b7a, 0x64e69aa711c0f391, 0x725c5cbe2d7ff31e⟩
private def testBtcRewAuth : Pubkey :=
  ⟨0xc56e7a74a45c5448, 0xe8658d92ffdc4538, 0x208f2ca138453056, 0xbec7708975f5cce8⟩
private def testEthRewAuth : Pubkey :=
  ⟨0xb5a3766999fd62d2, 0x7bbee0498d0baddc, 0xeb6757bea30872e8, 0x1d3e5a06f07f3297⟩

/-- All 5 Round 4 mainnet PDAs verified simultaneously for BOTH exact SHA-256 `pdaDerive`
    equality AND Ed25519 off-curve certification — ZERO hypotheses! -/
theorem test_vault_pda_valid :
    pdaDerive (pda3SeedsBytes 0x746C7664 testDex 255) (pubkeyToBytes testPercProg) =
      pubkeyToBytes testVaultPda ∧
    ConcreteIsOffCurvePda testVaultPda :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem test_btc_oracle_auth_valid :
    pdaDerive (pda3SeedsBytes 0x6361726F testBtcAdpCfg 254) (pubkeyToBytes testOracProg) =
      pubkeyToBytes testBtcOracAuth ∧
    ConcreteIsOffCurvePda testBtcOracAuth :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem test_eth_oracle_auth_valid :
    pdaDerive (pda3SeedsBytes 0x6361726F testEthAdpCfg 255) (pubkeyToBytes testOracProg) =
      pubkeyToBytes testEthOracAuth ∧
    ConcreteIsOffCurvePda testEthOracAuth :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem test_btc_rew_auth_valid :
    pdaDerive (pda3SeedsBytes 0x6D776572 testBtcRewCfg 255) (pubkeyToBytes testRewProg) =
      pubkeyToBytes testBtcRewAuth ∧
    ConcreteIsOffCurvePda testBtcRewAuth :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem test_eth_rew_auth_valid :
    pdaDerive (pda3SeedsBytes 0x6D776572 testEthRewCfg 254) (pubkeyToBytes testRewProg) =
      pubkeyToBytes testEthRewAuth ∧
    ConcreteIsOffCurvePda testEthRewAuth :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

/-- Bounty owner `A3Mu2n...` is provably ON the Ed25519 curve (`¬ ConcreteIsOffCurvePda`). -/
theorem test_bounty_owner_onCurve : ¬ ConcreteIsOffCurvePda testOwner :=
  not_concreteIsOffCurvePda_of_onCurve (by decide)

/-- All 5 Round 4 mainnet PDAs are provably pairwise distinct (`PdaListDistinct`) with ZERO hypotheses! -/
theorem test_all_five_pdas_distinct :
    PdaListDistinct
      ([(pda3SeedsBytes 0x746C7664 testDex 255, testPercProg),
        (pda3SeedsBytes 0x6361726F testBtcAdpCfg 254, testOracProg),
        (pda3SeedsBytes 0x6361726F testEthAdpCfg 255, testOracProg),
        (pda3SeedsBytes 0x6D776572 testBtcRewCfg 255, testRewProg),
        (pda3SeedsBytes 0x6D776572 testEthRewCfg 254, testRewProg)].map
        fun e => (e.1, pubkeyToBytes e.2)) :=
  pdaListDistinct_of_fast _ (by decide)

end CryptoPdaTests

end LeanSVM.Verify
