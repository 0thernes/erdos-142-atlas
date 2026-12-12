-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-sided interpolation and growth comparison for a positive map. -/
set_option autoImplicit false
open Finset
namespace TwoSided

/-- Compare an interpolated vector with its image, allowing distinct absolute
chord errors on either side. The endpoints can be conservative enclosures. -/
theorem interpolate {ι : Type*} (s : Finset ι) (w f lo hi : ι → ℝ)
    (l u e d x y : ℝ) (nonneg : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 1) (fx : x = ∑ i ∈ s, w i * f i)
    (lower : ∀ i ∈ s, l * f i + e ≤ lo i)
    (upper : ∀ i ∈ s, hi i ≤ u * f i - d)
    (under : (∑ i ∈ s, w i * lo i) - e ≤ y)
    (over : y ≤ (∑ i ∈ s, w i * hi i) + d) :
    l*x ≤ y ∧ y ≤ u*x := by
  have a : (∑ i ∈ s, (l * (w i * f i) + w i * e)) ≤ ∑ i ∈ s, w i * lo i := by
    apply sum_le_sum
    intro i hi'
    exact le_trans (le_of_eq (by ring : l * (w i * f i) + w i * e = w i * (l * f i + e)))
      (mul_le_mul_of_nonneg_left (lower i hi') (nonneg i hi'))
  have b : (∑ i ∈ s, w i * hi i) ≤ ∑ i ∈ s, (u * (w i * f i) - w i * d) := by
    apply sum_le_sum
    intro i hi'
    exact le_trans (mul_le_mul_of_nonneg_left (upper i hi') (nonneg i hi'))
      (le_of_eq (by ring))
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, mass, ← fx] at a
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, mass, ← fx] at b
  constructor <;> linarith only [a, b, under, over]

/-- The witness bounds all iterates without an assumption of compactness,
existence of eigenvectors, or convergence of power iteration. -/
theorem growth {X : Type*} (T : (X → ℝ) → X → ℝ)
    (mono : ∀ g h, (∀ x, g x ≤ h x) → ∀ x, T g x ≤ T h x)
    (hom : ∀ (a : ℝ), 0 ≤ a → ∀ (g : X → ℝ) (x : X), T (fun t => a * g t) x = a * T g x)
    (f : X → ℝ) (l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (bound : ∀ x, l * f x ≤ T f x ∧ T f x ≤ u * f x)
    (n : ℕ) (x : X) :
    l^n * f x ≤ T^[n] f x ∧ T^[n] f x ≤ u^n * f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have a := mono (fun y => l^n * f y) (T^[n] f) (fun y => (ih y).1) x
    have b := mono (T^[n] f) (fun y => u^n * f y) (fun y => (ih y).2) x
    rw [hom _ (pow_nonneg hl n)] at a
    rw [hom _ (pow_nonneg hu n)] at b
    rw [Function.iterate_succ_apply', pow_succ, pow_succ, mul_assoc, mul_assoc]
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (bound x).1 (pow_nonneg hl n)) a,
      le_trans b (mul_le_mul_of_nonneg_left (bound x).2 (pow_nonneg hu n))⟩

#print axioms interpolate
#print axioms growth
end TwoSided
