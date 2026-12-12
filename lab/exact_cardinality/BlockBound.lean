-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative estimate for a sum of block energies

The estimate is valid for arbitrary signed cross terms subject to the local
Cauchy--Schwarz inequalities. The block count in the aggregate form is a
real parameter. The individual form takes the cardinality of the index set.
-/
set_option autoImplicit false
namespace BlockBound
open Finset

/-- An elementary absorption estimate with no division by a block energy. -/
theorem one (A C X : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : X^2 ≤ A*C) :
    A - 2*C ≤ 2*(A + 2*X + C) := by
  by_contra! hn
  have h₁ : 0 < -4*X - (A + 4*C) := by linarith
  have h₂ : 0 < -4*X + (A + 4*C) := by linarith
  nlinarith only [mul_pos h₁ h₂, sq_nonneg (A - 4*C), hx]

/-- This scalar inequality uses a smaller budget than 100. -/
theorem allowance (δ N B r m : ℝ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) (hr : 0 ≤ r)
    (hB : 20*r ≤ B*δ) (hmB : m ≤ δ*B*N/4) :
    2*(m+2*r) ≤ δ*N*(B-2*r) - 2*(2*r*N) := by
  have hn : 0 ≤ N := by linarith
  have hrn := mul_le_mul_of_nonneg_left hN hr
  have hd := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hr hn)
  have hb := mul_le_mul_of_nonneg_right hB hn
  linarith only [hrn, hd, hb, hmB]

theorem energy (δ N B r m Q : ℝ) (_hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : 1 ≤ N) (hr : 0 ≤ r) (hB : 100*r ≤ B*δ) (_hm : 0 ≤ m)
    (hmB : m ≤ δ*B*N/4) (hQ : 0 ≤ Q)
    {ι : Type*} (s : Finset ι) (A C X : ι → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hX : ∀ i ∈ s, X i ^ 2 ≤ A i * C i)
    (ha : δ*N*(B-2*r)*Q ≤ ∑ i ∈ s, A i)
    (hc : ∑ i ∈ s, C i ≤ 2*r*N*Q) :
    (m+2*r)*Q ≤ ∑ i ∈ s, (A i + 2*X i + C i) := by
  have hsmall : 20*r ≤ B*δ := by linarith only [hr, hB]
  have ht := mul_le_mul_of_nonneg_right (allowance δ N B r m hδ1 hN hr hsmall hmB) hQ
  have hs : (∑ i ∈ s, (A i - 2*C i)) ≤ ∑ i ∈ s, 2*(A i + 2*X i + C i) :=
    sum_le_sum fun i hi => one (A i) (C i) (X i) (hA i hi) (hC i hi) (hX i hi)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hs
  linarith only [hs, ht, ha, hc]

/-- Version with an error allocated to each block. -/
theorem energy_of_errors {ι : Type*} (s : Finset ι) (δ N r m Q : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) (hr : 0 ≤ r)
    (hB : 100*r ≤ (s.card : ℝ)*δ) (hm : 0 ≤ m)
    (hmB : m ≤ δ*(s.card : ℝ)*N/4) (hQ : 0 ≤ Q)
    (A C X err : ι → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i)
    (hX : ∀ i ∈ s, X i ^ 2 ≤ A i * C i)
    (hA : ∀ i ∈ s, A i = δ*N*(Q - err i))
    (he : ∀ i ∈ s, err i ≤ Q)
    (hc : ∀ i ∈ s, C i ≤ N*err i)
    (hs : ∑ i ∈ s, err i ≤ 2*r*Q) :
    (m+2*r)*Q ≤ ∑ i ∈ s, (A i + 2*X i + C i) := by
  have hn : 0 ≤ N := by linarith
  have hd := mul_nonneg hδ.le hn
  refine energy δ N s.card r m Q hδ hδ1 hN hr hB hm hmB hQ s A C X ?_ hC hX ?_ ?_
  · intro i hi
    rw [hA i hi]
    exact mul_nonneg hd (sub_nonneg.mpr (he i hi))
  · rw [sum_congr rfl hA, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hs hd]
  · have hu : ∑ i ∈ s, C i ≤ ∑ i ∈ s, N*err i := sum_le_sum hc
    rw [← mul_sum] at hu
    linarith only [hu, mul_le_mul_of_nonneg_left hs hn]

#print axioms one
#print axioms allowance
#print axioms energy
#print axioms energy_of_errors
end BlockBound
