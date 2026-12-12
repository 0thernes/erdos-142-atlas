import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# One law of thresholds for all clipped primitives

For a level t, take the length of the strict sublevel set in (0,1].
Monotonicity makes this an initial interval up to endpoint choices.
Pushing Lebesgue measure on (0,1] forward by these lengths handles
arbitrary monotone inputs, including jumps and constant functions.
-/

open MeasureTheory Set
noncomputable section
namespace AffineCap.Layers

private def clip (u : ℝ) := min 1 (max 0 u)

private lemma clipped (u : ℝ) : clip u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma ramp (u a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    max (clip u - a) 0 = max (u - a) 0 - max (u - 1) 0 := by
  unfold clip
  rcases le_total u 0 with hu|hu
  · rw [max_eq_left hu, min_eq_right zero_le_one, max_eq_right (sub_nonpos.mpr ha.1),
      max_eq_right (sub_nonpos.mpr (hu.trans ha.1)),
      max_eq_right (sub_nonpos.mpr (hu.trans zero_le_one)), sub_zero]
  rw [max_eq_right hu]
  rcases le_total u 1 with he|he
  · rw [min_eq_right he, max_eq_right (sub_nonpos.mpr he), sub_zero]
  rw [min_eq_left he, max_eq_left (sub_nonneg.mpr ha.2),
    max_eq_left (sub_nonneg.mpr (ha.2.trans he)), max_eq_left (sub_nonneg.mpr he)]
  linarith

private def initial (g : ℝ → ℝ) (t : ℝ) :=
  {x | g x < t} ∩ Ioc (0 : ℝ) 1

private lemma finiteIoc (v : ℝ) : volume (Ioc 0 v) ≠ ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private lemma bound (g : ℝ → ℝ) (t : ℝ) :
    volume.real (initial g t) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  have h : volume.real (initial g t) ≤ volume.real (Ioc (0 : ℝ) 1) :=
    measureReal_mono inter_subset_right (finiteIoc 1)
  simpa using h

private def cut (g : ℝ → ℝ) (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨volume.real (initial g t), bound g t⟩

private lemma cutMeas (g : ℝ → ℝ) : Measurable (cut g) := by
  have h : Monotone (fun t => volume.real (initial g t)) := by
    intro t v htv
    apply measureReal_mono
    · exact fun x hx => ⟨lt_of_lt_of_le hx.1 htv, hx.2⟩
    · exact ne_top_of_le_ne_top (finiteIoc 1)
        (measure_mono inter_subset_right)
  exact h.measurable.subtype_mk

private lemma slice (g : ℝ → ℝ) (hg : Monotone g)
    (v t : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioc 0 v)).real {x | t ≤ g x} =
      max (v - (cut g t).val) 0 := by
  rw [measureReal_restrict_apply' measurableSet_Ioc]
  change _ = max (v - volume.real (initial g t)) 0
  by_cases h : t ≤ g v
  · have hi : initial g t ⊆ Ioc 0 v := by
      intro x hx
      refine ⟨hx.2.1, le_of_not_gt fun hl => ?_⟩
      exact (not_lt.mpr (h.trans (hg hl.le))) hx.1
    have hm : MeasurableSet (initial g t) :=
      (measurableSet_lt hg.measurable measurable_const).inter measurableSet_Ioc
    have he : {x | t ≤ g x} ∩ Ioc 0 v = Ioc 0 v \ initial g t := by
      ext x
      constructor
      · exact fun hx => ⟨hx.2, fun hn => not_lt.mpr (show t ≤ g x from hx.1) hn.1⟩
      · intro hx
        exact ⟨show t ≤ g x from le_of_not_gt fun hn => hx.2 ⟨hn, hx.1.1, hx.1.2.trans hv.2⟩, hx.1⟩
    have hb := measureReal_mono (μ := volume) hi (finiteIoc v)
    rw [Real.volume_real_Ioc_of_le hv.1, sub_zero] at hb
    rw [he, measureReal_sdiff hi hm (finiteIoc v), Real.volume_real_Ioc_of_le hv.1, sub_zero,
      max_eq_left (sub_nonneg.mpr hb)]
  · have hl : g v < t := lt_of_not_ge h
    have hi : Ioc 0 v ⊆ initial g t := fun x hx =>
      ⟨lt_of_le_of_lt (hg hx.2) hl, hx.1, hx.2.trans hv.2⟩
    have hb := measureReal_mono (μ := volume) hi
      (ne_top_of_le_ne_top (finiteIoc 1)
        (measure_mono inter_subset_right))
    rw [Real.volume_real_Ioc_of_le hv.1, sub_zero] at hb
    have he : {x | t ≤ g x} ∩ Ioc 0 v = ∅ :=
      eq_empty_of_forall_notMem fun x hx => h (hx.1.trans (hg hx.2.2))
    rw [he, measureReal_empty, max_eq_right (sub_nonpos.mpr hb)]

/-- One Borel probability law represents all clipped interval integrals. -/
theorem representation (f : ℝ → ℝ) (hf : MonotoneOn f (Icc 0 1))
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) :
    ∃ ν : Measure (Icc (0 : ℝ) 1), IsProbabilityMeasure ν ∧
      ∀ u : ℝ, (∫ t in (0 : ℝ)..min 1 (max 0 u), f t) =
        ∫ a : Icc (0 : ℝ) 1, max (u-a.val) 0 - max (u-1) 0 ∂ν := by
  let g : ℝ → ℝ := fun x => f (clip x)
  have hg : Monotone g := fun x y hxy =>
    hf (clipped x) (clipped y) (min_le_min le_rfl (max_le_max le_rfl hxy))
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  refine ⟨μ.map (cut g), ?_, ?_⟩
  · constructor
    rw [Measure.map_apply (cutMeas g) MeasurableSet.univ, preimage_univ]
    unfold μ
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  intro u
  have hv := clipped u
  have he : (∫ t in (0 : ℝ)..clip u, f t) = ∫ t in (0 : ℝ)..clip u, g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.1]
    intro t ht
    change f t = f (min 1 (max 0 t))
    rw [max_eq_right ht.1, min_eq_right (ht.2.trans hv.2)]
  have hi : Integrable g (volume.restrict (Ioc 0 (clip u))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).mp hg.intervalIntegrable
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioc 0 (clip u))] g :=
    Filter.Eventually.of_forall fun t => (hb _ (clipped t)).1
  have hg1 : g ≤ᵐ[volume.restrict (Ioc 0 (clip u))] fun _ => (1 : ℝ) :=
    Filter.Eventually.of_forall fun t => (hb _ (clipped t)).2
  have hc : Continuous (fun a : Icc (0 : ℝ) 1 => max (u-a.val) 0 - max (u-1) 0) := by
    fun_prop
  change (∫ t in (0 : ℝ)..clip u, f t) = _
  rw [he, intervalIntegral.integral_of_le hv.1, hi.integral_eq_integral_Ioc_meas_le hg0 hg1,
    integral_map (cutMeas g).aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t =>
    (slice g hg _ t hv).trans (ramp u _ (cut g t).property)

#print axioms representation

end AffineCap.Layers
