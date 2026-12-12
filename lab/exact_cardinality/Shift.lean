-- SPDX-License-Identifier: Apache-2.0
import Kernel
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From shifted power positivity to factorial positivity

The weights in every statement may be signed. No restriction is placed on
the cardinalities with nonzero weight. The proof uses a triangular recursion
with nonnegative scalar coefficients and retains an explicit lower bound
for the normalizing mass.
-/
set_option autoImplicit false
namespace FourierKernel
open Finset

variable {V : Type*} [Fintype V]
variable {w g : Finset V → ℝ} {m b : ℝ} {r : ℕ}

private noncomputable def mixed (w g : Finset V → ℝ) (m b : ℝ) (r j k : ℕ) : ℝ :=
  ∑ A : Finset V, w A * fall ((A.card : ℝ) - b) j *
      ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k * (g A)^2

private theorem mixed_succ (w g : Finset V → ℝ) (m b : ℝ) (r j k : ℕ) :
    mixed w g m b r (j+1) k = mixed w g m b r j (k+1) +
        (m - b + 2 * (r : ℝ) - j) * mixed w g m b r j k := by
  unfold mixed
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [fall, pow_succ]
  ring

private theorem mixed_nonneg
    (hp : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A : Finset V, w A * ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k * (g A)^2)
    (hb : b ≤ m) (j k : ℕ) (hj : j + k ≤ 2*r) :
    0 ≤ mixed w g m b r j k := by
  induction j generalizing k with
  | zero =>
    simpa only [mixed, fall, mul_one] using hp k (by omega)
  | succ j ih =>
    have h : (j : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (show j ≤ 2*r by omega)
    rw [mixed_succ]
    exact add_nonneg (ih (k+1) (by omega)) (mul_nonneg (by linarith) (ih k (by omega)))

/-- Mixed moments at every total degree through twice the order. -/
theorem shift_fall_mixed
    (hp : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A : Finset V, w A * ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k * (g A)^2)
    (j k : ℕ) (hjk : j + k ≤ 2*r) :
    0 ≤ ∑ A : Finset V, w A * fall ((A.card : ℝ) - m) j *
      ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k * (g A)^2 :=
  mixed_nonneg hp le_rfl j k hjk

/-- The shift-positivity criterion used for each square in the kernel. -/
theorem shift_fall_nonneg
    (hp : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A : Finset V, w A * ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k * (g A)^2)
    (j : ℕ) (hj : j ≤ 2*r) :
    0 ≤ ∑ A : Finset V, w A * fall ((A.card : ℝ) - m) j * (g A)^2 := by
  simpa only [pow_zero, mul_one] using shift_fall_mixed hp j 0 (by omega)

/-- The normalizing mass is at least one, including the order zero case. -/
theorem shift_fall_total_lower
    (hp : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A : Finset V, w A * ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k)
    (hw : (∑ A : Finset V, w A) = 1) (hm : 1 ≤ m) (j : ℕ) (hj : j ≤ 2*r) :
    1 ≤ ∑ A : Finset V, w A * fall (A.card : ℝ) j := by
  let u : Finset V → ℝ := fun _ => 1
  have hu : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A : Finset V, w A * ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k * (u A)^2 := by
    intro k hk
    simpa only [u, one_pow, mul_one] using hp k hk
  suffices hs : 1 ≤ mixed w u m 0 r j 0 by
    simpa only [mixed, sub_zero, u, pow_zero, one_pow, mul_one] using hs
  induction j with
  | zero =>
    simp only [mixed, fall, mul_one, pow_zero, u, one_pow, hw, le_refl]
  | succ j ih =>
    have ha := mixed_nonneg hu (show 0 ≤ m by linarith) j 1 hj
    have hb : (j : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (show j ≤ 2*r by omega)
    have hc : 1 ≤ m - 0 + 2 * (r : ℝ) - j := by linarith
    have hd := ih (by omega)
    rw [mixed_succ]
    exact le_trans (one_le_mul_of_one_le_of_one_le hc hd) (le_add_of_nonneg_left ha)

/-- The signed factorial mass at degree twice the order is strictly positive. -/
theorem shift_fall_total_pos
    (hp : ∀ k : ℕ, k ≤ 2*r →
      0 ≤ ∑ A : Finset V, w A * ((A.card : ℝ) - m - 2 * (r : ℝ)) ^ k)
    (hw : (∑ A : Finset V, w A) = 1) (hm : 1 ≤ m) :
    0 < ∑ A : Finset V, w A * fall (A.card : ℝ) (2*r) :=
  lt_of_lt_of_le zero_lt_one (shift_fall_total_lower hp hw hm (2*r) le_rfl)

end FourierKernel

#print axioms FourierKernel.shift_fall_mixed
#print axioms FourierKernel.shift_fall_nonneg
#print axioms FourierKernel.shift_fall_total_lower
#print axioms FourierKernel.shift_fall_total_pos
