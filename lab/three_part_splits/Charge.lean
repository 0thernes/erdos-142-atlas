import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Triple

/-- The pointwise charge follows by combining the two upper bounds on l.
For small d use weights 2(1-d) and d after multiplying by 2-d.
For large d the upper bound on c is enough. -/
theorem charge {b c d l : ℝ} (hd : 0 ≤ d) (hd2 : d < 2) (hc : c ≤ 1)
    (hr : (2-d)*c ≤ b+2*d) (hl : l ≤ 1) (hf : l ≤ b+d) :
    l ≤ 2*(b-c) + 7*(2*d/(4-d)) := by
  have hp : 0 < 4-d := by linarith only [hd2]
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ hp]
  by_cases hs : d ≤ 1/2
  · have hu : (2-d)*(l-2*(b-c)) ≤ (7-2*d)*d := by
      linarith only [hr, mul_le_mul_of_nonneg_left hl hd,
        mul_le_mul_of_nonneg_left hf (show 0 ≤ 1-d by linarith only [hs])]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd2)
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,
      mul_nonneg (sq_nonneg d) (show 0 ≤ 1-2*d by linarith only [hs])]
  · have hu : l-2*(b-c) ≤ 4*d := by
      linarith only [hr, hf, mul_le_mul_of_nonneg_left hc hd]
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,
      mul_nonneg hd (show 0 ≤ 2*d-1 by linarith only [hs])]

#print axioms charge

end Triple
