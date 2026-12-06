-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Challenge Specification — Universal Hadamard-Product `𝔽_2`-Rank Sub-Half Collapse for `(ℤ/4ℤ)^n`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-import, zero-Mathlib literal specification for the Palomar Registry contract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarZ4Hadamard

/-- A finite group represented on `Fin n` with explicit group axioms. -/
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Exact cardinality of a Boolean subset of `Fin n`. -/
def subsetCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

/-- Four-distinct-term right arithmetic progression `{a, a·g, a·g^2, a·g^3}` inside `S`. -/
def FinGroup.Has4AP {n : Nat} (G : FinGroup n) (S : Fin n → Bool) : Prop :=
  ∃ a g : Fin n,
    let t0 := a
    let t1 := G.mul a g
    let t2 := G.mul t1 g
    let t3 := G.mul t2 g
    S t0 = true ∧ S t1 = true ∧ S t2 = true ∧ S t3 = true ∧
    t0 ≠ t1 ∧ t0 ≠ t2 ∧ t0 ≠ t3 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3

/-- `S` avoids every four-distinct-term right progression in `G`. -/
def FinGroup.AP4Free {n : Nat} (G : FinGroup n) (S : Fin n → Bool) : Prop :=
  ¬ G.Has4AP S

/-- `M` is attained by a 4-distinct-AP-free subset of `G`. -/
def FinGroup.LowerBound {n : Nat} (G : FinGroup n) (M : Nat) : Prop :=
  ∃ S : Fin n → Bool, G.AP4Free S ∧ subsetCard S = M

/-- Exact mod-2 dot product `⟨a, b⟩ = ⊕_{i < n} (a_i ∧ b_i)` on `𝔽_2^n`. -/
def parityDot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => xor (parityDot k a b) (a.testBit k && b.testBit k)

private theorem bit_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  revert a b c; decide

private theorem bit_carry_assoc (v1 v2 v3 c1 c2 c3 : Bool) :
    xor (xor (xor (xor v1 v2) (c1 && c2)) v3) ((xor c1 c2) && c3) =
    xor (xor v1 (xor (xor v2 v3) (c2 && c3))) (c1 && (xor c2 c3)) := by
  revert v1 v2 v3 c1 c2 c3; decide

private theorem xor_self_cancel (a : Nat) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp

private theorem xor_assoc_nat (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]; exact bit_xor_assoc _ _ _

theorem pow2_pos_c (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

def z4C (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val / 2 ^ n
def z4V (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val % 2 ^ n

theorem z4C_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4C n x < 2 ^ n :=
  Nat.div_lt_of_lt_mul x.isLt

theorem z4V_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4V n x < 2 ^ n :=
  Nat.mod_lt _ (pow2_pos_c n)

def z4Pack (n : Nat) (c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) : Fin (2 ^ n * 2 ^ n) :=
  ⟨c * 2 ^ n + v, by
    have hm : (c + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hm
    omega⟩

theorem z4Pack_ext {n c1 v1 c2 v2 : Nat} {hc1 : c1 < 2 ^ n} {hv1 : v1 < 2 ^ n}
    {hc2 : c2 < 2 ^ n} {hv2 : v2 < 2 ^ n} (hc : c1 = c2) (hv : v1 = v2) :
    z4Pack n c1 v1 hc1 hv1 = z4Pack n c2 v2 hc2 hv2 := by
  apply Fin.ext; dsimp only [z4Pack]; rw [hc, hv]

theorem z4C_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4C n (z4Pack n c v hc hv) = c := by
  dsimp only [z4C, z4Pack]
  rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos_c n), Nat.div_eq_of_lt hv, Nat.add_zero]

theorem z4V_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4V n (z4Pack n c v hc hv) = v := by
  dsimp only [z4V, z4Pack]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem z4Pack_eta (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) :
    z4Pack n (z4C n x) (z4V n x) (z4C_lt n x) (z4V_lt n x) = x := by
  apply Fin.ext
  change x.val / 2 ^ n * 2 ^ n + x.val % 2 ^ n = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem land_lt_two_pow {a b n : Nat} (ha : a < 2 ^ n) : a &&& b < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

/-- Carry-bit realization of the abelian group `(ℤ/4ℤ)^n` on `Fin (2^n * 2^n)`. -/
def Z4Pow (n : Nat) : FinGroup (2 ^ n * 2 ^ n) where
  mul a b :=
    z4Pack n (z4C n a ^^^ z4C n b)
      (z4V n a ^^^ z4V n b ^^^ (z4C n a &&& z4C n b))
      (Nat.xor_lt_two_pow (z4C_lt n a) (z4C_lt n b))
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (z4V_lt n a) (z4V_lt n b))
        (land_lt_two_pow (z4C_lt n a)))
  one := z4Pack n 0 0 (pow2_pos_c n) (pow2_pos_c n)
  inv a :=
    z4Pack n (z4C n a) (z4V n a ^^^ z4C n a) (z4C_lt n a)
      (Nat.xor_lt_two_pow (z4V_lt n a) (z4C_lt n a))
  mul_assoc a b c := by
    apply z4Pack_ext
    · rw [z4C_pack, z4C_pack]; exact xor_assoc_nat _ _ _
    · rw [z4C_pack, z4V_pack, z4C_pack, z4V_pack]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and]
      exact bit_carry_assoc _ _ _ _ _ _
  one_mul a := by
    rw [← z4Pack_eta n a]; apply z4Pack_ext
    · rw [z4C_pack, z4C_pack, Nat.zero_xor]
    · rw [z4C_pack, z4V_pack, z4V_pack, Nat.zero_xor, Nat.zero_and, Nat.xor_zero]
  mul_one a := by
    rw [← z4Pack_eta n a]; apply z4Pack_ext
    · rw [z4C_pack, z4C_pack, Nat.xor_zero]
    · rw [z4C_pack, z4C_pack, z4V_pack, z4V_pack, Nat.xor_zero, Nat.and_zero, Nat.xor_zero]
  inv_mul a := by
    apply z4Pack_ext
    · rw [z4C_pack, xor_self_cancel]
    · rw [z4C_pack, z4V_pack]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
      cases (z4V n a).testBit i <;> cases (z4C n a).testBit i <;> rfl
  mul_inv a := by
    apply z4Pack_ext
    · rw [z4C_pack, xor_self_cancel]
    · rw [z4C_pack, z4V_pack]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
      cases (z4V n a).testBit i <;> cases (z4C n a).testBit i <;> rfl

/-- Fiber slice `S_c : Fin (2^n) → Bool` of `S ⊆ (ℤ/4ℤ)^n`. -/
def sliceAt (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) (c : Fin (2 ^ n)) : Fin (2 ^ n) → Bool :=
  fun v => S (z4Pack n c.val v.val c.isLt v.isLt)

/-- Boolean test whether `A ⊆ 𝔽_2^n` avoids every XOR-`d` pair `{v, v ⊕ d}`. -/
def avoidsDir (n : Nat) (A : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n)) : Bool :=
  (List.finRange (2 ^ n)).all fun v =>
    !(A v && A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩)

/-- Challenge 1: Half-size subsets of `𝔽_2^n` avoid only directions in a single affine hyperplane coset. -/
def Challenge_HalfHyperplane : Prop :=
  ∀ {n : Nat}, 1 ≤ n → ∀ (A : Fin (2 ^ n) → Bool), 2 * subsetCard A = 2 ^ n →
    ∃ lam : Nat, lam < 2 ^ n ∧
      ∀ d : Fin (2 ^ n), avoidsDir n A d = true → parityDot n lam d.val = true

/-- Challenge 2: Asymmetric hyperplane-separated families in `𝔽_2^n` have cardinality at most `(n + 1)^2`. -/
def Challenge_HadamardRankBound : Prop :=
  ∀ {n m : Nat} (u lam : Nat → Nat),
    (∀ i j, i < m → j < m → i ≠ j →
      parityDot n (lam i) (u i ^^^ u j) = true ∨ parityDot n (lam j) (u i ^^^ u j) = true) →
    m ≤ (n + 1) * (n + 1)

/-- Challenge 3: Universal exponentially growing sub-half collapse in `(ℤ/4ℤ)^n` for every `n ≥ 8`. -/
def Challenge_Z4Pow_SubHalfAllGe8 : Prop :=
  ∀ {n : Nat}, 8 ≤ n → ∀ (S : Fin (2 ^ n * 2 ^ n) → Bool), (Z4Pow n).AP4Free S →
    subsetCard S + (2 ^ (n - 1) - (n + 1) * (n + 1) - 1) ≤ 2 ^ (2 * n - 1) ∧
    subsetCard S < 2 ^ (2 * n - 1)

/-- Challenge 4: Attainability of the exact critical half-density `128` in `(ℤ/4ℤ)^4`. -/
def Challenge_Z4Pow4_Lower128 : Prop :=
  (Z4Pow 4).LowerBound 128

end PalomarZ4Hadamard
