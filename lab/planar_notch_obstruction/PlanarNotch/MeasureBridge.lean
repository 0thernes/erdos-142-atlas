-- SPDX-License-Identifier: Apache-2.0
import PlanarNotch.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# 2D Lebesgue Measure Bridge for `PlanarNotch`

Proves:
1. `transTri_measurable`: `TransTri η` is a measurable subset of `ℝ × ℝ`.
2. `volume_transTri`: `volume (TransTri η) = ENNReal.ofReal (η ^ 2 / (2 * 1024 ^ 2))` for `η ≥ 0`.
3. `disjoint_translate_exists`: Outer-measure pairwise-disjoint translation pigeonhole lemma
   (requires ZERO measurability assumption on `S`!): if `F : Finset Pt` has `v + TransTri η ⊆ R`,
   pairwise disjoint footprints `v + TransTri η`, and `volume (R \ S) < volume (TransTri η)`,
   then `∃ u ∈ TransTri η, ∀ v ∈ F, (v.1 + u.1, v.2 + u.2) ∈ S`.
-/

namespace PlanarNotch.MeasureBridge

open PlanarNotch.Palomar MeasureTheory Set

theorem transTri_measurable (η : ℝ) : MeasurableSet (TransTri η) := by
  have heq : TransTri η =
      {u : Pt | 0 ≤ u.2} ∩ {u : Pt | u.2 ≤ u.1} ∩ {u : Pt | u.1 ≤ η / 1024} := by
    ext u; simp only [TransTri, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  rw [heq]
  exact ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)).inter
    (measurableSet_le measurable_fst measurable_const)

theorem volume_transTri {η : ℝ} (hη : 0 ≤ η) :
    volume (TransTri η) = ENNReal.ofReal (η ^ 2 / (2 * 1024 ^ 2)) := by
  let L : ℝ := η / 1024
  have hL : 0 ≤ L := by positivity
  have hvol_prod : (volume : Measure Pt) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [hvol_prod, Measure.prod_apply (transTri_measurable η)]
  have hslice : ∀ p : ℝ,
      volume (Prod.mk p ⁻¹' TransTri η) =
        if p ∈ Set.Icc (0 : ℝ) L then ENNReal.ofReal p else 0 := by
    intro p
    by_cases hp : p ∈ Set.Icc (0 : ℝ) L
    · rw [ite_eq_left hp]
      have hpre : Prod.mk p ⁻¹' TransTri η = Set.Icc (0 : ℝ) p := by
        ext q
        simp only [Set.mem_preimage, TransTri, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hp.2⟩⟩
      rw [hpre, Real.volume_Icc, sub_zero]
    · rw [ite_eq_right hp]
      have hpre : Prod.mk p ⁻¹' TransTri η = ∅ := by
        ext q
        simp only [Set.mem_preimage, TransTri, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, h3⟩
        exact hp ⟨le_trans h1 h2, h3⟩
      rw [hpre, measure_empty]
  simp_rw [hslice]
  have hInd : (fun p : ℝ => if p ∈ Set.Icc (0 : ℝ) L then ENNReal.ofReal p else 0) =
      (Set.Icc (0 : ℝ) L).indicator (fun p => ENNReal.ofReal p) := by
    ext p; simp [Set.indicator]
  rw [hInd, lintegral_indicator measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · have hint : ∫ p in (0 : ℝ)..L, p = L ^ 2 / 2 := by
      simpa using integral_id (a := (0 : ℝ)) (b := L)
    have hIcc : ∫ p in Set.Icc (0 : ℝ) L, p = ∫ p in Set.Ioc (0 : ℝ) L, p :=
      MeasureTheory.integral_Icc_eq_integral_Ioc
    rw [hIcc, ← intervalIntegral.integral_of_le hL, hint]
    congr 1
    simp only [L]; ring
  · exact (continuous_id.continuousOn.integrableOn_Icc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp using hp.1

theorem disjoint_translate_exists (F : Finset Pt) (U R S : Set Pt)
    (hU_meas : MeasurableSet U)
    (hR : ∀ v ∈ F, ∀ u ∈ U, (v.1 + u.1, v.2 + u.2) ∈ R)
    (hDisj : ∀ v ∈ F, ∀ w ∈ F, v ≠ w →
      Disjoint ((fun u : Pt => (v.1 + u.1, v.2 + u.2)) '' U)
               ((fun u : Pt => (w.1 + u.1, w.2 + u.2)) '' U))
    (hDel : volume (R \ S) < volume U) :
    ∃ u ∈ U, ∀ v ∈ F, (v.1 + u.1, v.2 + u.2) ∈ S := by
  by_contra hno
  push Not at hno
  let B : Set Pt := R \ S
  let shift : Pt → Pt → Pt := fun v u => (v.1 + u.1, v.2 + u.2)
  have hmeas_shift : ∀ v : Pt, MeasurableSet (shift v '' U) := by
    intro v
    have heq : shift v '' U = (fun p : Pt => (p.1 - v.1, p.2 - v.2)) ⁻¹' U := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage, shift]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have : (v.1 + u.1 - v.1, v.2 + u.2 - v.2) = u := by ext <;> ring
        rwa [this]
      · intro hp
        exact ⟨(p.1 - v.1, p.2 - v.2), hp, by ext <;> ring⟩
    rw [heq]
    exact hU_meas.preimage (by fun_prop)
  -- Cover U by ⋃ v ∈ F, {u ∈ U | shift v u ∈ B}:
  have hU_sub : U ⊆ ⋃ v ∈ F, (U ∩ shift v ⁻¹' B) := by
    intro u hu
    obtain ⟨v, hvF, hv_notS⟩ := hno u hu
    exact Set.mem_biUnion hvF ⟨hu, hR v hvF u hu, hv_notS⟩
  -- Each piece has volume equal to volume ((shift v '' U) ∩ B) by translation invariance of 2D Lebesgue measure:
  have hvol_inv : (volume : Measure Pt).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hpiece_eq : ∀ v : Pt, volume (U ∩ shift v ⁻¹' B) = (volume.restrict B) (shift v '' U) := by
    intro v
    rw [Measure.restrict_apply (hmeas_shift v)]
    have hpre_eq : (fun u : Pt => v + u) ⁻¹' ((shift v '' U) ∩ B) = U ∩ shift v ⁻¹' B := by
      ext u
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, shift]
      constructor
      · rintro ⟨⟨u', hu', heq⟩, hB⟩
        have hu'_eq : u' = u := by
          ext
          · have := congrArg Prod.fst heq; dsimp at this; linarith
          · have := congrArg Prod.snd heq; dsimp at this; linarith
        exact ⟨hu'_eq ▸ hu', hB⟩
      · rintro ⟨hu, hB⟩
        exact ⟨⟨u, hu, by ext <;> rfl⟩, hB⟩
    rw [← hpre_eq]
    exact measure_preimage_add volume v ((shift v '' U) ∩ B)
  -- Pairwise disjointness + finite additivity of (volume.restrict B):
  have hsum_le : volume U ≤ volume B := by
    calc volume U
        ≤ volume (⋃ v ∈ F, (U ∩ shift v ⁻¹' B)) := measure_mono hU_sub
      _ ≤ ∑ v ∈ F, volume (U ∩ shift v ⁻¹' B) := measure_biUnion_finset_le F _
      _ = ∑ v ∈ F, (volume.restrict B) (shift v '' U) := by
            refine Finset.sum_congr rfl (fun v _ => hpiece_eq v)
      _ = (volume.restrict B) (⋃ v ∈ F, shift v '' U) := by
            symm
            apply measure_biUnion_finset
            · intro v hv w hw hne
              exact hDisj v hv w hw hne
            · intro v _
              exact hmeas_shift v
      _ ≤ (volume.restrict B) Set.univ := measure_mono (Set.subset_univ _)
      _ = volume B := by simp
  exact not_lt_of_ge hsum_le hDel

end PlanarNotch.MeasureBridge
