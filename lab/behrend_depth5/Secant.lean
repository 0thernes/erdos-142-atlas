-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
# A one-sided secant bound for a rational interval

Use the normalized coordinate t on the interval. The two slope equations
avoid division by zero at the endpoints. A bound on the increase in slope
suffices even when the function is nonmonotone.
-/
namespace Behrend.Secant

theorem defect_le_quarter (t p q D : Rat)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : 0 ≤ D) (hgap : q - p ≤ D) :
    t * (1 - t) * (q - p) ≤ D / 4 := by
  have hw : 0 ≤ t * (1 - t) := Rat.mul_nonneg ht (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_left hgap hw
  have hs : 0 ≤ (2 * t - 1) * (2 * t - 1) := by
    by_cases h : 0 ≤ 2 * t - 1
    · exact Rat.mul_nonneg h h
    · have hn : 0 ≤ 1 - 2 * t := by grind
      have hsq := Rat.mul_nonneg hn hn
      grind
  have hp := Rat.mul_nonneg hs hD
  grind

theorem chord_sub_quarter_le (t p q D a b y : Rat)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : 0 ≤ D) (hgap : q - p ≤ D)
    (hleft : y - a = t * p) (hright : b - y = (1 - t) * q) :
    (1 - t) * a + t * b - D / 4 ≤ y := by
  have h := defect_le_quarter t p q D ht ht' hD hgap
  have he : (1 - t) * a + t * b - y = t * (1 - t) * (q - p) := by grind
  grind

/-- On an interval of length w, p and q are slopes in the original units.
The conclusion includes the factor w in the loss. -/
theorem interval_chord_sub_quarter_le (w t p q D a b y : Rat)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : 0 ≤ D)
    (hgap : q - p ≤ D)
    (hleft : y - a = t * w * p) (hright : b - y = (1 - t) * w * q) :
    (1 - t) * a + t * b - w * D / 4 ≤ y := by
  have h := Rat.mul_le_mul_of_nonneg_left hgap hw
  exact chord_sub_quarter_le t (w * p) (w * q) (w * D) a b y
    ht ht' (Rat.mul_nonneg hw hD) (by grind) (by grind) (by grind)

/-- If both endpoint residuals cover the full loss, the residual at the
test point is nonnegative. The slope hypotheses concern the residual. -/
theorem residual_nonneg (w t p q D a b y : Rat)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : 0 ≤ D)
    (hgap : q - p ≤ D)
    (hleft : y - a = t * w * p) (hright : b - y = (1 - t) * w * q)
    (ha : w * D / 4 ≤ a) (hb : w * D / 4 ≤ b) :
    0 ≤ y := by
  have h := interval_chord_sub_quarter_le w t p q D a b y hw ht ht' hD hgap hleft hright
  have hl := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by grind)
  have hr := Rat.mul_le_mul_of_nonneg_left hb ht
  grind

/-- The normalized defect can attain the quarter loss at a midpoint. -/
theorem quarter_attained (p D : Rat) :
    (1 / 2 : Rat) * (1 - 1 / 2) * ((p + D) - p) = D / 4 := by
  grind

end Behrend.Secant

#print axioms Behrend.Secant.defect_le_quarter
#print axioms Behrend.Secant.chord_sub_quarter_le
#print axioms Behrend.Secant.interval_chord_sub_quarter_le
#print axioms Behrend.Secant.residual_nonneg
#print axioms Behrend.Secant.quarter_attained
