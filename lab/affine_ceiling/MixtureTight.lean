import IntegratedTight

/-!
# Averaging the integrated affine-cut inequality

The threshold law is arbitrary and can have atoms, including at the endpoints.
The two integrals may be taken in either order.
-/

open MeasureTheory
noncomputable section
namespace AffineCap.Tight
abbrev Threshold := Set.Icc (0:ℝ) 1

theorem flat (b a : ℝ) (hb : b ≤ 2) (ha : 0 ≤ a) :
    (∫ t in (0:ℝ)..1, score b 0 a t) ≤ 387/500 := by
  simp only [score, zero_mul, neg_zero, add_zero, sub_self, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have t : max (b-1) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  unfold h r
  linarith only [t, mul_nonneg ha (le_max_right (b-1) 0), le_max_right (b-1-a) 0]

theorem score_le (b s a : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hu : b+s ≤ 2) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ t in (0:ℝ)..1, score b s a t) ≤ 387/500 := by
  rcases hs.eq_or_lt with e|e
  · subst s
    exact flat b a (by linarith) ha
  · rw [score_integral b s a e]
    exact G_le b s a hb e hu ha ha'

theorem avg_integral (f : ℝ → Threshold → ℝ)
    (hc : Continuous (Function.uncurry f)) (ν : Measure Threshold) [IsProbabilityMeasure ν]
    (C : ℝ) (h : ∀ a, (∫ t in (0:ℝ)..1, f t a) ≤ C) :
    (∫ t in (0:ℝ)..1, ∫ a, f t a ∂ν) ≤ C := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc (0:ℝ) 1)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hco := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_univ (X := Threshold))
    have hin : IntegrableOn (Function.uncurry f)
        ((Set.Icc (0:ℝ) 1) ×ˢ (Set.univ : Set Threshold)) (volume.prod ν) :=
      hc.continuousOn.integrableOn_compact hco
    have hi' := hin.mono_set
      (Set.prod_mono (Set.Ioc_subset_Icc_self (a := (0:ℝ)) (b := 1))
        (Set.Subset.refl (Set.univ : Set Threshold)))
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hi'
    exact hi'
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  change (∫ t, ∫ a, f t a ∂ν ∂μ) ≤ C
  rw [integral_integral_swap hi]
  have hi2 : Integrable (fun a => ∫ t, f t a ∂μ) ν := hi.integral_prod_right
  calc
    _ ≤ ∫ _a, C ∂ν := by
      apply MeasureTheory.integral_mono hi2 (integrable_const C)
      intro a
      have ha := h a
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at ha
      exact ha
    _ = C := by simp

theorem mixture (b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) (hu : b+s ≤ 2)
    (ν : Measure Threshold) [IsProbabilityMeasure ν] :
    (∫ t in (0:ℝ)..1, ∫ a : Threshold, score b s a t ∂ν) ≤ 387/500 := by
  apply avg_integral (fun t a => score b s a t) _ ν (387/500)
  · exact fun a => score_le b s a hb hs hu a.property.1 a.property.2
  · unfold Function.uncurry score h r
    fun_prop

#print axioms score_le
#print axioms mixture
end AffineCap.Tight
