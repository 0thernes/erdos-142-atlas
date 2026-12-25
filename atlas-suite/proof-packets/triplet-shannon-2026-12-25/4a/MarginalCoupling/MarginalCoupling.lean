import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace MarginalCoupling
/-- Deterministic finite coupling bound. The coupled outcomes need not be
independent of other packet outcomes. Only the marginal weights enter. -/
theorem coupling_error {Ω X : Type*} (T : Finset Ω)
    (p : Ω → ℝ) (s t : Ω → X) (f : X → ℝ) (M : ℝ)
    [DecidableEq X]
    (hp : ∀ x ∈ T, 0 ≤ p x)
    (hM : ∀ x, |f x| ≤ M) :
    |∑ x ∈ T, p x * (f (s x) - f (t x))| ≤
      2 * M * ∑ x ∈ T, (if s x = t x then 0 else p x) := by
  calc
    _ ≤ ∑ x ∈ T, |p x * (f (s x) - f (t x))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, 2 * M * (if s x = t x then 0 else p x) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases he : s x = t x
      · simp [he]
      · rw [ite_eq_right he, abs_mul, abs_of_nonneg (hp x hx)]
        have hh : |f (s x) - f (t x)| ≤ 2 * M := by
          have hs := abs_le.mp (hM (s x))
          have ht := abs_le.mp (hM (t x))
          apply abs_le.mpr
          constructor <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left hh (hp x hx)]
    _ = _ := by rw [Finset.mul_sum]

/-- A finite deterministic negative control for factoring coupled packet
factors. Their mean product is 3, but the product of means is 4. -/
theorem dependent_factor_control :
    ((1 : ℚ)*3 + 3*1)/2 < ((1+3:ℚ)/2)*((3+1:ℚ)/2) := by norm_num
end MarginalCoupling
#print axioms MarginalCoupling.coupling_error
#print axioms MarginalCoupling.dependent_factor_control
