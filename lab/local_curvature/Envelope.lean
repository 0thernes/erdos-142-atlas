-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Arithmetic of the relative curvature estimate for consecutive ranks.
Here R = n - k and μ, a are successive mean extension counts. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace StrideOne

/-- Convert the ordered-conflict moment identity into a normalized minor. -/
theorem curvature_identity {n R μ a V B : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hm : μ * (a - μ + 1) = V - B) :
    n^2 * (1 - a * R / (μ * (R - 1))) =
      n^2 * R / ((R - 1) * μ^2) * (B - V + μ * (R - μ) / R) := by
  have hr : 0 < R - 1 := by linarith
  have hr' : 0 < R := by linarith
  rw [show B - V = -(μ * (a - μ + 1)) by linarith only [hm]]
  field_simp
  ring

/-- The factor from the two extension denominators and ambient rank. -/
theorem curvature_scale {n R μ β : ℝ}
    (hn : 0 < n) (hb : 0 ≤ β) (hb' : 48 * β ≤ 1)
    (hr : R ≤ n) (hm : μ ≤ R)
    (h1 : n * (1 - 2*β) ≤ R - 1) (h2 : n * (1 - 2*β) ≤ μ) :
    1 ≤ n^2 * R / ((R - 1) * μ^2) ∧
      n^2 * R / ((R - 1) * μ^2) ≤ 1 + 7*β := by
  have ht : 0 < 1 - 2*β := by linarith
  have hz := mul_pos hn ht
  have hm' := hz.trans_le h2
  have hr' := hz.trans_le h1
  have hd := mul_pos hr' (pow_pos hm' 2)
  constructor
  · apply (le_div_iff₀ hd).2
    rw [one_mul, mul_comm (R-1)]
    exact mul_le_mul (pow_le_pow_left₀ hm'.le (hm.trans hr) 2)
      (by linarith) hr'.le (sq_nonneg _)
  · have ht3 : 1 - 6*β ≤ (1 - 2*β)^3 := by
      linarith only [mul_nonneg (sq_nonneg β) (show 0 ≤ 12 - 8*β by linarith)]
    have hs : 1 ≤ (1 + 7*β)*(1 - 2*β)^3 := by
      have hv : 1 ≤ (1 + 7*β)*(1 - 6*β) := by
        linarith only [mul_nonneg hb (show 0 ≤ 1 - 42*β by linarith)]
      exact hv.trans (mul_le_mul_of_nonneg_left ht3 (by linarith))
    apply (div_le_iff₀ hd).2
    calc
      n^2 * R ≤ n^2 * n := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = 1 * n^3 := by ring
      _ ≤ (1 + 7*β)*(1 - 2*β)^3 * n^3 :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (1 + 7*β)*(n*(1 - 2*β)*(n*(1 - 2*β))^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul h1 (pow_le_pow_left₀ hz.le h2 2) (sq_nonneg _) hr'.le)
        (by linarith)

/-- Uniform explicit error for the scalar comparison. No division by a zero
main term is allowed. -/
theorem curvature_envelope {h β Q B V Z W : ℝ}
    (hh : 3 ≤ h) (hb : 0 ≤ β) (hsmall : 16*h*β ≤ 1) (hq : 0 < Q)
    (hbl : (1 - (h+6)*β)*Q ≤ B) (hbu : B ≤ (1 + 3*(h-2)*β)*Q)
    (hvl : 0 ≤ V) (hvu : V ≤ 2*β*Q)
    (hzl : 0 ≤ Z) (hzu : Z ≤ β*Q)
    (hwl : 1 ≤ W) (hwu : W ≤ 1 + 7*β) :
    |W*(B-V+Z)/Q - 1| ≤ 4*h*β := by
  have hl : (1 - 4*h*β)*Q ≤ B-V+Z := by
    have h1 : h+8 ≤ 4*h := by linarith
    linarith only [hbl, hvu, hzl, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hb) hq.le]
  have hu : B-V+Z ≤ (1+(3*h-5)*β)*Q := by
    linarith only [hbu, hvl, hzu]
  have hz : 0 ≤ B-V+Z :=
    (mul_nonneg (show 0 ≤ 1-4*h*β by linarith) hq.le).trans hl
  have hu' : (1+7*β)*(1+(3*h-5)*β) ≤ 1+4*h*β := by
    have he : 3*h-5 ≤ 2*h*(h-2) := by
      linarith only [mul_nonneg (show 0 ≤ h-1 by linarith) (show 0 ≤ 2*h-5 by linarith)]
    have hf : 7*(3*h-5)*β ≤ h-2 := by
      have hg : 14*h*β ≤ 1 := by linarith
      linarith only [mul_le_mul_of_nonneg_right he hb,
        mul_le_mul_of_nonneg_right hg (show 0 ≤ h-2 by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hf hb]
  rw [abs_le]
  constructor
  · have hw : (1-4*h*β)*Q ≤ W*(B-V+Z) :=
      hl.trans (le_mul_of_one_le_left hz hwl)
    linarith only [(le_div_iff₀ hq).2 hw]
  · have hw : W*(B-V+Z) ≤ (1+4*h*β)*Q := by
      calc
        W*(B-V+Z) ≤ (1+7*β)*((1+(3*h-5)*β)*Q) :=
          mul_le_mul hwu hu hz (by linarith)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu' hq.le
    linarith only [(div_le_iff₀ hq).2 hw]

/-- Numerical factor in the upper bound for the scaled conflict count. -/
theorem uniform_conflict_factor {β : ℝ} (hb : 0 ≤ β) (hsmall : 16*β ≤ 1) :
    (1-β)/((1-2*β)*(1-3*β)) ≤ 1+6*β := by
  have hd : 0 < (1-2*β)*(1-3*β) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hd).2
  have h : 0 ≤ 2-24*β+36*β^2 := by linarith [sq_nonneg β]
  linarith only [mul_nonneg hb h]

/-- Numerical factor in the upper bound for the scaled blocked-site count. -/
theorem uniform_block_factor {β : ℝ} (hb : 0 ≤ β) (hsmall : 16*β ≤ 1) :
    β / (2*(1-2*β)*(1-3*β)) ≤ β := by
  have hd : 1 ≤ 2*(1-2*β)*(1-3*β) := by linarith [sq_nonneg β]
  exact (div_le_iff₀ (zero_lt_one.trans_le hd)).2 (le_mul_of_one_le_right hb hd)

/-- A relative error bound independent of the edge size. The first upper
estimate is on the scaled joint conflicts, the second on the correction. -/
theorem uniform_envelope {β Q B V Z W : ℝ}
    (_hb : 0 ≤ β) (hsmall : 16*β ≤ 1) (hq : 0 < Q)
    (hbl : (1-5*β)*Q ≤ B) (hvl : 0 ≤ V) (hvu : V ≤ 2*β*Q)
    (hzt : 0 ≤ Z) (hw : 1 ≤ W)
    (hbu : W*B ≤ (1+6*β)*Q) (hzu : W*Z ≤ β*Q) :
    |W*(B-V+Z)/Q - 1| ≤ 7*β := by
  have hl : (1-7*β)*Q ≤ B-V+Z := by linarith only [hbl,hvu,hzt]
  have hz : 0 ≤ B-V+Z :=
    (mul_nonneg (show 0 ≤ 1-7*β by linarith) hq.le).trans hl
  have lower := hl.trans (le_mul_of_one_le_left hz hw)
  have upper : W*(B-V+Z) ≤ (1+7*β)*Q := by
    linarith only [hbu,hzu,mul_nonneg (zero_le_one.trans hw) hvl]
  rw [abs_le]
  constructor
  · linarith only [(le_div_iff₀ hq).2 lower]
  · linarith only [(div_le_iff₀ hq).2 upper]

/-- Apply the uniform envelope to the consecutive extension ratios.
The moment identity and the conflict and variance bounds are hypotheses. -/
theorem normalized_curvature {n R μ a V B Q β : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hm : μ * (a - μ + 1) = V - B)
    (hb : 0 ≤ β) (hsmall : 16*β ≤ 1) (hq : 0 < Q)
    (hbl : (1-5*β)*Q ≤ B) (hvl : 0 ≤ V) (hvu : V ≤ 2*β*Q)
    (hμR : μ ≤ R) (hRn : R ≤ n)
    (hbu : n^2 * R / ((R - 1) * μ^2) * B ≤
      (1-β)/((1-2*β)*(1-3*β))*Q)
    (hzu : n^2 * R / ((R - 1) * μ^2) * (μ*(R-μ)/R) ≤
      β/(2*(1-2*β)*(1-3*β))*Q) :
    |n^2 * (1 - a * R / (μ * (R - 1))) / Q - 1| ≤ 7*β ∧
      a * R < μ * (R - 1) := by
  have hr : 0 < R - 1 := by linarith
  have hw : 1 ≤ n^2 * R / ((R - 1) * μ^2) := by
    apply (le_div_iff₀ (mul_pos hr (pow_pos hμ 2))).2
    rw [one_mul, mul_comm (R-1)]
    exact mul_le_mul (pow_le_pow_left₀ hμ.le (hμR.trans hRn) 2)
      (by linarith) hr.le (sq_nonneg _)
  have hz := div_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr hμR)) (zero_le_one.trans hR.le)
  have hbound : |n^2 * (1 - a * R / (μ * (R - 1))) / Q - 1| ≤ 7*β := by
    rw [curvature_identity hR hμ hm]
    exact uniform_envelope hb hsmall hq hbl hvl hvu hz hw
      (hbu.trans (mul_le_mul_of_nonneg_right (uniform_conflict_factor hb hsmall) hq.le))
      (hzu.trans (mul_le_mul_of_nonneg_right (uniform_block_factor hb hsmall) hq.le))
  refine ⟨hbound, ?_⟩
  have hp : 0 < n^2 * (1 - a * R / (μ * (R - 1))) / Q := by
    linarith only [(abs_le.mp hbound).1,hsmall,hb]
  have hp' := (lt_div_iff₀ hq).mp hp
  rw [zero_mul] at hp'
  have hm' : 0 < 1 - a * R / (μ * (R - 1)) :=
    pos_of_mul_pos_right hp' (sq_nonneg n)
  simpa only [one_mul] using (div_lt_iff₀ (mul_pos hμ hr)).mp (sub_pos.mp hm')

#print axioms uniform_conflict_factor
#print axioms uniform_block_factor
#print axioms uniform_envelope
#print axioms normalized_curvature

#print axioms curvature_identity
#print axioms curvature_scale
#print axioms curvature_envelope

end StrideOne
