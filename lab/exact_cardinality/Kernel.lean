-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# A falling-factorial overlap identity

All evaluations are in the reals. In particular the factor with argument
x - m retains its sign for x < m. No truncated subtraction on the argument
of a polynomial, no division and no assumption on x are needed.
-/
set_option autoImplicit false

namespace FourierKernel
open Finset

noncomputable def fall (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => fall x n * (x - (n : ℝ))

theorem fall_succ (x : ℝ) (n : ℕ) :
    fall x (n+1) = fall x n * (x - (n : ℝ)) := by rw [fall]

theorem fall_add (x : ℝ) (a b : ℕ) :
    fall x (a + b) = fall x a * fall (x - (a : ℝ)) b := by
  induction b with
  | zero => simp [fall]
  | succ b ih =>
    rw [Nat.add_succ, fall_succ, ih, fall_succ (x - (a : ℝ)) b, Nat.cast_add]
    ring

private theorem pascal (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (n+1+1), ((n+1).choose j : ℝ) * f j) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * (f j + f (j+1)) := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_range_succ' (fun j => ((n+1).choose j : ℝ) * f j) (n+1),
      sum_range_succ (fun j => ((n+1).choose (j+1) : ℝ) * f (j+1)) n,
      sum_range_succ' (fun j => (n.choose j : ℝ) * f j) n,
      sum_range_succ (fun j => (n.choose j : ℝ) * f (j+1)) n]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.choose_succ_succ,
    Nat.cast_one, Nat.cast_add, add_mul, sum_add_distrib]
  ring

theorem vandermonde (a b : ℝ) (h : ℕ) :
    fall (a + b) h =
      ∑ j ∈ range (h+1), (h.choose j : ℝ) * (fall a (h-j) * fall b j) := by
  induction h with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall, ih, sum_mul, pascal n (fun j => fall a (n+1-j) * fall b j)]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - j = n - j + 1 by omega, show n + 1 - (j + 1) = n - j by omega,
        fall_succ a (n-j), fall_succ b j, Nat.cast_sub hjn]
    ring

/-- Polynomial evaluation identity. Both arguments can be real. -/
theorem overlap_real (x m : ℝ) (k h : ℕ) (hhk : h ≤ k) :
    fall m (k-h) * fall (x - ((k-h : ℕ) : ℝ)) h =
      ∑ j ∈ range (h+1), (h.choose j : ℝ) * fall m (k-j) * fall (x - m) j := by
  have hv := vandermonde (m - ((k-h : ℕ) : ℝ)) (x - m) h
  rw [show m - ((k-h : ℕ) : ℝ) + (x - m) = x - ((k-h : ℕ) : ℝ) by ring] at hv
  rw [hv, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjh : j ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show k - j = (k - h) + (h - j) by omega, fall_add m (k-h) (h-j)]
  ring

theorem overlap (x : ℝ) (m k h : ℕ) (hhk : h ≤ k) :
    fall (m : ℝ) (k-h) * fall (x - ((k-h : ℕ) : ℝ)) h =
      ∑ j ∈ range (h+1), (h.choose j : ℝ) * fall (m : ℝ) (k-j) * fall (x - m) j :=
  overlap_real x (m : ℝ) k h hhk

theorem fall_nat (n k : ℕ) : fall (n : ℝ) k = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hk : k ≤ n
    · rw [Nat.cast_sub hk, mul_comm]
    · have hz : n.descFactorial k = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
      simp [hz]

theorem fall_nat_nonneg (n k : ℕ) : 0 ≤ fall (n : ℝ) k := by
  rw [fall_nat]
  exact Nat.cast_nonneg _

#print axioms fall_nat
#print axioms fall_nat_nonneg
#print axioms fall_add
#print axioms vandermonde
#print axioms overlap_real
#print axioms overlap
end FourierKernel
