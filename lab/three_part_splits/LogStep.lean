import Extremal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Triple
open Real

/-- Rational lower estimate for the log increment at a single dyadic step.
The substitution is u = (2x-y)/y, including u = 0 at exact doubling. -/
theorem log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    2 * (2 - y / x) / (4 - (2 - y / x)) ≤ log 2 + log x - log y := by
  have hu := div_nonneg (sub_nonneg.mpr h) hy.le
  have ht : 0 < 2 * x := by positivity
  have ha : 0 < 4 - (2 - y / x) := by
    rw [show 4 - (2 - y / x) = 2 + y / x by ring]
    positivity
  have hb : 0 < (2*x - y) / y + 2 := add_pos_of_nonneg_of_pos hu (by positivity)
  calc
    _ = 2 * ((2*x - y) / y) / ((2*x - y) / y + 2) := by
      apply (div_eq_div_iff ha.ne' hb.ne').mpr
      field_simp
      ring
    _ ≤ log (1 + (2*x - y) / y) := le_log_one_add_of_nonneg hu
    _ = log 2 + log x - log y := by
      have he : 1 + (2*x - y) / y = 2*x / y := by field_simp; ring
      rw [he, log_div ht.ne' hy.ne', log_mul (by positivity) hx.ne']

#print axioms log_step

end Triple
