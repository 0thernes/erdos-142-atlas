import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Two-point obstruction for the fixed-rank scalar test.
   x = s/A, v = R/A at B=3A/2 and g=0.  The second low term
   is relaxed to 3/2-x. No upstream analytic estimates are used. -/
namespace Ceiling
set_option maxHeartbeats 1500000

theorem loss (v q C : ℝ) (hv : 0.336282 ≤ v) (hb : v ≤ 1/2)
    (hq : 1+v ≤ q*v) (hc : 2*q*C = (q+1)*(2*q-1)) :
    3 ≤ C ∧ 4.347866 - 10*(v-0.336282) ≤ C := by
  have h3 : 3 ≤ q := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h (show 0 < v by linarith)]
  have qt : 3.973694 - 9*(v-0.336282) ≤ q := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h.le (show 0 ≤ v by linarith),
      sq_nonneg (v-0.336282)]
  have c : 3 ≤ C := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h.le (show 0 ≤ q by linarith)]
  refine ⟨c, ?_⟩
  by_contra! h
  have z := mul_le_mul_of_nonneg_left h.le (show 0 ≤ q by linarith)
  have r := mul_le_mul_of_nonneg_right qt (show 0 ≤ 2*q+0.25 by linarith)
  linarith [mul_nonneg (show 0 ≤ v-0.336282 by linarith)
    (show 0 ≤ 2*q-3 by linarith)]

theorem gain (v l C T : ℝ) (hv : 0.336282 ≤ v)
    (hl : 0 ≤ l) (hu : l ≤ 1/2) (hp : 3*l ≤ 4*v)
    (hc : 3 ≤ C) (ht : 4.347866 - 10*(v-0.336282) ≤ C)
    (he : T*((C+l)*(2-l)) = l^2) :
    T ≤ 0.027015 + (v-0.336282) := by
  have d := show 0 ≤ v-0.336282 by linarith
  have b : 4.5 ≤ (C+l)*(2-l) := by
    linarith [mul_nonneg (show 0 ≤ C+l-3 by linarith) (show 0 ≤ 2-l by linarith)]
  have n : l^2 ≤ 0.448376^2 + 4/3*(v-0.336282) := by
    linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ l+0.448376 by linarith),
      mul_nonneg d (show 0 ≤ 1-(l+0.448376) by linarith)]
  have a : (4.347866+0.448376)*(2-0.448376) - 27*(v-0.336282) ≤ (C+l)*(2-l) := by
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ 2-l by linarith),
      mul_le_mul_of_nonneg_right hp (show 0 ≤ 4.347866+l+0.448376-2 by linarith),
      mul_nonneg d hl, mul_nonneg d (show 0 ≤ 0.5-l by linarith)]
  by_contra! h
  linarith [mul_lt_mul_of_pos_right h (show 0 < (C+l)*(2-l) by linarith),
    mul_le_mul_of_nonneg_left b d]

theorem obstruction (A x v l q C T w : ℝ)
    (ha : 0 < A) (hx : 0 < x) (hr : x ≤ v)
    (hl : 0 ≤ l) (hu : l ≤ 1/2) (hp : 3*l ≤ 4*v)
    (hq : 1+x ≤ q*x) (hc : 2*q*C = (q+1)*(2*q-1))
    (he : T*((C+l)*(2-l)) = l^2) (ht : 0 ≤ T)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (high : 2 < A*(1+x/2))
    (low : 2 < A*(w*(3/2-v+T*(1/2-v))+(1-w)*(3/2-x))) :
    2000000/1168141 < A ∧ 1/(2+A) < 1168141/4336282 := by
  have main : 2000000/1168141 < A := by
    by_contra! bad
    have h0 : A*(1+0.336282/2) ≤ 2 := by linarith
    have h1 : 0.336282 ≤ x := by
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h ha]
    have hv : 0.336282 ≤ v := by linarith
    have bound : 3/2-v+T*(1/2-v) ≤ 1+0.336282/2 := by
      by_cases hb : v ≤ 1/2
      · have hq1 : 1 ≤ q := by
          by_contra! h
          linarith [mul_lt_mul_of_pos_right h hx]
        have hqv : 1+v ≤ q*v := by
          linarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr)]
        obtain ⟨c,e⟩ := loss v q C hv hb hqv hc
        have gt := gain v l C T hv hl hu hp c e he
        linarith [mul_le_mul_of_nonneg_right gt (sub_nonneg.mpr hb),
          sq_nonneg (v-0.336282)]
      · linarith [mul_nonneg ht (show 0 ≤ v-1/2 by linarith)]
    have mix : w*(3/2-v+T*(1/2-v))+(1-w)*(3/2-x) ≤ 1+0.336282/2 := by
      linarith [mul_le_mul_of_nonneg_left bound hw,
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw')]
    linarith [mul_le_mul_of_nonneg_left mix ha.le]
  refine ⟨main, ?_⟩
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2+A)]
  linarith

end Ceiling
#print axioms Ceiling.loss
#print axioms Ceiling.gain
#print axioms Ceiling.obstruction
