import Shape
import Budget

/-! # Integrated mass estimate for the actual operator -/

noncomputable section
open MeasureTheory
namespace AffineCap.Tight

private lemma paired_integral (f g : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Icc 0 1)) (hg : AntitoneOn g (Set.Icc (-1) 1)) :
    IntervalIntegrable (fun t => f t + g t + g (-t)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, f t + g t + g (-t)) = 4 * total f g := by
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable f volume 0 1 :=
    MonotoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le h01])
  have hj : IntervalIntegrable g volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact hg.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hk : IntervalIntegrable (fun t => g (-t)) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    intro x hx y hy hxy
    exact hg ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy)
  have hl : IntervalIntegrable g volume (-1) 0 := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact hg.mono (Set.Icc_subset_Icc le_rfl h01)
  refine ⟨(hi.add hj).add hk, ?_⟩
  unfold total
  rw [intervalIntegral.integral_add (hi.add hj) hk, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_neg, neg_zero, ← intervalIntegral.integral_add_adjacent_intervals hl hj]
  ring

theorem total_bound : TotalBound := by
  intro F g b s hb hs hu hm hg hf hn ht
  obtain ⟨ν,hν,hpair⟩ := paired F g b s hs hu hm hg hf ht
  obtain ⟨hl,hh,_⟩ := shape_bound F g b s hb hs hu hm hg hf hn
  obtain ⟨hi,he⟩ := paired_integral _ _ hl hh
  let R : ℝ → ℝ := fun t => ∫ a : Threshold, score b s a t ∂ν
  have hc : Continuous R := by
    have hsc : Continuous (Function.uncurry (fun t (a : Threshold) => score b s a t)) := by
      unfold Function.uncurry score h r
      fun_prop
    simpa [R] using continuous_parametric_integral_of_continuous (μ := ν) hsc
      (isCompact_univ (X := Threshold))
  have hc₀ : IntervalIntegrable (fun _ : ℝ => 2*557/1000 : ℝ → ℝ) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hc₁ := (hc.intervalIntegrable (μ := volume) 0 1).const_mul (1000/1151/4:ℝ)
  have hsum := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi
    (hc₀.add hc₁) hpair
  change _ ≤ (∫ t in (0:ℝ)..1, 2*557/1000 + (1000/1151/4)*R t) at hsum
  rw [he, intervalIntegral.integral_add hc₀ hc₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hsum
  have hR : (∫ t in (0:ℝ)..1, R t) ≤ 387/500 := mixture b s hb hs hu ν
  linarith only [hsum,hR]

#print axioms total_bound
end AffineCap.Tight
