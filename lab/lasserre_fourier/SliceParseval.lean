-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonality and Parseval for the independently shifted slots

The exposed labels may range over any finite subset of K^I. Each
coordinate has its own uniform shift, with an arbitrary nonzero slope.
All other labels and all background frequencies may be held fixed.
-/

open Finset Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace SliceParseval

variable {K I X : Type*} [Field K] [Fintype K] [Fintype I] [Fintype X]

private theorem sum_zero (χ : K → ℂ) (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hzero : χ 0 = 1) (hinj : Function.Injective χ)
    (z : I → K) (i : I) (hi : z i ≠ 0) :
    ∑ t : I → K, χ (∑ j, t j * z j) = 0 := by
  let e : I → K := fun j => if j = i then 1 else 0
  have hd (t : I → K) : (∑ j, (e + t) j * z j) = z i + ∑ j, t j * z j := by
    simp [Pi.add_apply, add_mul, sum_add_distrib, e, ite_mul]
  let f (t : I → K) := χ (∑ j, t j * z j)
  have hm : χ (z i) * (∑ t, f t) = 1 * (∑ t, f t) := by
    rw [one_mul, mul_sum]
    calc
      _ = ∑ t, f (e + t) := sum_congr rfl fun t _ => by simp only [f, hd, hadd]
      _ = _ := Equiv.sum_comp (Equiv.addLeft e) f
  have hn : χ (z i) ≠ 1 := by
    rw [← hzero]
    exact fun h => hi (hinj h)
  exact (mul_eq_mul_right_iff.mp hm).resolve_left hn

omit [Fintype X] in
/-- Orthogonality of the columns indexed by distinct tuples, allowing
coordinate-dependent nonzero multipliers. -/
theorem independent_orthogonality (χ : K → ℂ)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) (hzero : χ 0 = 1)
    (hneg : ∀ a, χ (-a) = conj (χ a)) (hinj : Function.Injective χ)
    (key : X → I → K) (hkey : Function.Injective key)
    (c : I → K) (hc : ∀ i, c i ≠ 0) (x y : X) :
    (∑ t : I → K, χ (∑ i, (c i * t i) * key x i) *
                    conj (χ (∑ i, (c i * t i) * key y i))) =
      if x = y then (Fintype.card (I → K) : ℂ) else 0 := by
  let z : I → K := fun i => c i * (key x i - key y i)
  have hv (t : I → K) :
      χ (∑ i, (c i * t i) * key x i) * conj (χ (∑ i, (c i * t i) * key y i)) =
      χ (∑ i, t i * z i) := by
    rw [← hneg, ← hadd, ← sub_eq_add_neg, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    dsimp [z]
    ring
  simp_rw [hv]
  split
  next h =>
    subst y
    simp [z, hzero]
  next h =>
    have hn : ¬ ∀ i, key x i = key y i := fun hh => h (hkey (funext hh))
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact sum_zero χ hadd hzero hinj z i (mul_ne_zero (hc i) (sub_ne_zero.mpr hi))

/-- Matrix Parseval with arbitrary fixed unit phases multiplying the
coefficients. No assumption that the column labels fill the full group. -/
theorem matrix_parseval {T : Type*} [Fintype T] [Nonempty T]
    (M : T → X → ℂ)
    (hM : ∀ x y, (∑ t, M t x * conj (M t y)) =
       if x = y then (Fintype.card T : ℂ) else 0)
    (f u : X → ℂ) (hu : ∀ x, normSq (u x) = 1) :
    (∑ t, normSq (∑ x, (f x * u x) * M t x)) / (Fintype.card T : ℝ) =
      ∑ x, normSq (f x) := by
  let a (x : X) := f x * u x
  have haux : (∑ t, (∑ x, a x * M t x) * conj (∑ x, a x * M t x)) =
      (∑ x, a x * conj (a x)) * (Fintype.card T : ℂ) := by
    calc
      _ = ∑ t, ∑ x, ∑ y, (a x * conj (a y)) * (M t x * conj (M t y)) := by
        refine sum_congr rfl fun t _ => ?_
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [map_mul]
        ring
      _ = ∑ x, ∑ y, (a x * conj (a y)) * (∑ t, M t x * conj (M t y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by simp [hM, mul_ite, sum_mul]
  rw [div_eq_iff (by positivity : (Fintype.card T : ℝ) ≠ 0)]
  apply Complex.ofReal_injective
  have hn (x : X) : normSq (f x) = normSq (a x) := by simp [a, hu]
  simp_rw [hn]
  simp only [ofReal_sum, ofReal_mul, ofReal_natCast, ← mul_conj]
  exact haux

set_option maxHeartbeats 800000 in
/-- Averaging one independent frequency per exposed coordinate yields
exactly the sum of squared slice amplitudes. -/
theorem parseval (χ : K → ℂ)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) (hzero : χ 0 = 1)
    (hneg : ∀ a, χ (-a) = conj (χ a)) (hinj : Function.Injective χ)
    (key : X → I → K) (hkey : Function.Injective key)
    (c : I → K) (hc : ∀ i, c i ≠ 0)
    (f u : X → ℂ) (hu : ∀ x, normSq (u x) = 1) :
    (∑ t : I → K, normSq (∑ x, (f x * u x) * χ (∑ i, (c i * t i) * key x i))) /
      (Fintype.card (I → K) : ℝ) = ∑ x, normSq (f x) :=
  matrix_parseval (T := I → K) (X := X) (fun (t : I → K) (x : X) => χ (∑ i, (c i * t i) * key x i))
    (independent_orthogonality χ hadd hzero hneg hinj key hkey c hc) f u hu

end SliceParseval
#print axioms SliceParseval.parseval
