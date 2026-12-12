-- SPDX-License-Identifier: Apache-2.0
import GreenWolfAsymptotic
import Mathlib.Tactic.NormNum

/-!
# The classical half-circle block

The closed radius-1/4 arc has volume 1/2. It supplies the classical
Behrend coefficient as an unconditional nonvacuity check. Both boundary
representatives are retained. This is not a numerical improvement.
-/
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal
namespace GreenWolfMeasure
noncomputable section

private theorem norm1 (x : Torus 1) : ‖x‖ = ‖x 0‖ := by
  refine le_antisymm ?_ (norm_le_pi_norm x 0)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]

private theorem normeq {x : ℝ} (hx : |x| ≤ 1/2) :
    ‖(x : AddCircle (1 : ℝ))‖ = |x| := by
  apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
  simpa only [abs_one] using hx

private theorem representative (x : AddCircle (1 : ℝ)) (hx : ‖x‖ ≤ 1/4) :
    ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = x ∧ |a| ≤ 1/4 := by
  obtain ⟨a⟩ := x
  change ‖(a : AddCircle (1 : ℝ))‖ ≤ 1/4 at hx
  refine ⟨a - round a, ?_, ?_⟩
  · have hz : (((round a : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      apply (AddCircle.coe_eq_zero_iff _).mpr
      exact ⟨round a, by rw [zsmul_eq_mul, mul_one]⟩
    rw [AddCircle.coe_sub, hz, sub_zero]
    rfl
  · simpa only [AddCircle.norm_eq, inv_one, one_mul, mul_one] using hx

/-- At the two boundary representatives ±1/4, either possible lift of
the doubled midpoint has the same absolute value. -/
theorem half_circle_midpoint (x y z : Torus 1)
    (hx : ‖x‖ ≤ 1/4) (hy : ‖y‖ ≤ 1/4) (hz : ‖z‖ ≤ 1/4) (hm : x+z = y+y) :
    2 * (2 * ‖y‖^2) + ‖z-x‖^2 = 2 * ‖x‖^2 + 2 * ‖z‖^2 := by
  rw [norm1] at hx hy hz
  obtain ⟨a,ha,ha'⟩ := representative (x 0) hx
  obtain ⟨b,hb,hb'⟩ := representative (y 0) hy
  obtain ⟨c,hc,hc'⟩ := representative (z 0) hz
  have hsum : |a+c| ≤ 1/2 := (abs_add_le a c).trans (by linarith)
  have hdbl : |b+b| ≤ 1/2 := (abs_add_le b b).trans (by linarith)
  have hdiff : |c-a| ≤ 1/2 := (abs_sub c a).trans (by linarith)
  have heq : ((a+c : ℝ) : AddCircle (1 : ℝ)) = ((b+b : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add, AddCircle.coe_add, ha, hb, hc]
    exact congrFun hm 0
  have he : (a+c)^2 = (b+b)^2 := by
    rw [← sq_abs, ← sq_abs (b+b), ← normeq hsum, ← normeq hdbl, heq]
  rw [norm1 y, norm1 (z-x), norm1 x, norm1 z, Pi.sub_apply, ← ha, ← hb, ← hc,
      ← AddCircle.coe_sub, normeq hdiff, normeq (x := a) (by linarith),
      normeq (x := b) (by linarith), normeq (x := c) (by linarith)]
  simp only [sq_abs]
  linarith

theorem half_circle_interval {C : ℝ} (hC : 2 * Real.sqrt (2 * Real.log 2) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  let A := Metric.closedBall (0 : Torus 1) (1/4)
  let p : Torus 1 → ℝ := fun x => 2 * ‖x‖^2
  have hp : Measurable p := (continuous_const.mul (continuous_norm.pow 2)).measurable
  have hv : (volume A).toReal = 1/2 := by
    unfold A
    rw [box_volume (by norm_num), pow_one, ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hb (x : Torus 1) (hx : x ∈ A) : ‖x‖ ≤ 1/4 := by
    simpa only [A, Metric.mem_closedBall, dist_zero_right] using hx
  refine asymptotic_interval (A := A) Metric.isClosed_closedBall.measurableSet hp
    (K := 1/8) (by decide) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    unfold p
    exact ⟨by positivity, by nlinarith [hb x hx, norm_nonneg x]⟩
  · intro x hx y hy z hz hm
    exact (half_circle_midpoint x y z (hb x hx) (hb y hy) (hb z hz) hm).le
  · rw [hv]; norm_num
  · rw [hv]; norm_num
  · rw [hv]
    norm_num at hC ⊢
    exact hC

#print axioms half_circle_midpoint
#print axioms half_circle_interval
end
end GreenWolfMeasure
