import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import RowMemoryBehrend.Defs
import RowMemoryBehrend.LatticeBridge
import RowMemoryBehrend.Params
import RowMemoryBehrend.RowTowerGeom

/-!
# Exact Haar-Measure Volume Recursion & Margin Stability (`RowMemoryBehrend.RowTowerVol`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Establishes the exact measure-theoretic transfer from a 1D sub-eigenfunction `f(x, t, h)`
to the full `(d + 1)`-dimensional compact lattice block `inClosedTrimTower d δ 0 0 1 0`:
1. Measure-preserving reflection-doubling map `reflTail` on `[0, 1)^d`;
2. Joint measurability of `inRowTower` and `σ`-independence of `volume (inRowTower d x t σ h)`;
3. Exact 1-step positive linear integral operator `rowOp` and exact Haar-measure recursion
   `(volume (inRowTower (d + 1) x t σ h)).toReal = rowOp (fun s t' h' => (volume (inRowTower d s t' 1 h')).toReal) x t h`;
4. Sub-eigenfunction induction `volume (inRowTower d x t σ h) ≥ ENNReal.ofReal ((1/3) * lamC ^ d * f x t h)`;
5. Explicit linear margin stability
   `volume (inRowTower d x t σ h \ inClosedTrimTower d δ x t σ h) ≤ ENNReal.ofReal (10 * (d + 1)^2 * δ)`;
6. Master block constructor `exists_rowTower_latticeBlock` feeding directly into `LatticeBridge`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set Finset

private lemma mem_inRowTower_succ {d : ℕ} {x t : ℝ} {σ : ℤ} {h : ℝ} {X : Fin (d + 2) → ℝ} :
    X ∈ inRowTower (d + 1) x t σ h ↔
      (pFun x t h < X 0 - 1 / 10 - qShift σ t ∧
        X 0 - 1 / 10 - qShift σ t < min (1 / 2 + pFun x t h) (1 / 2 + uFun x t) ∧
        tailVec X ∈ inRowTower d (xChildLow x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) 1 (hNext x t 1)) ∨
      (1 / 2 + pFun x t h < X 0 - 1 / 10 - qShift σ t ∧
        X 0 - 1 / 10 - qShift σ t < min (3 / 4 + pFun x t h) (1 / 2 + uFun x t) ∧
        (∀ j : Fin (d + 1), (0 : ℝ) ≤ tailVec X j ∧ tailVec X j < 1) ∧
        reflTail (tailVec X) ∈
          inRowTower d (xChildHigh x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) (-2) (hNext x t (-2))) :=
  Iff.rfl

private lemma mem_inClosedTrimTower_succ {d : ℕ} {δ x t : ℝ} {σ : ℤ} {h : ℝ} {X : Fin (d + 2) → ℝ} :
    X ∈ inClosedTrimTower (d + 1) δ x t σ h ↔
      (bFun t * x ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ bFun t * x) ∧
      ((pFun x t h + δ ≤ X 0 - 1 / 10 - qShift σ t ∧
        X 0 - 1 / 10 - qShift σ t ≤ min (1 / 2 + pFun x t h) (1 / 2 + uFun x t) - δ ∧
        tailVec X ∈ inClosedTrimTower d δ (xChildLow x t (X 0 - 1 / 10 - qShift σ t))
          (tNext x t) 1 (hNext x t 1)) ∨
       (1 / 2 + pFun x t h + δ ≤ X 0 - 1 / 10 - qShift σ t ∧
        X 0 - 1 / 10 - qShift σ t ≤ min (3 / 4 + pFun x t h) (1 / 2 + uFun x t) - δ ∧
        (∀ j : Fin (d + 1), δ ≤ tailVec X j ∧ tailVec X j ≤ 1 - δ) ∧
        reflTail (tailVec X) ∈ inClosedTrimTower d δ
          (xChildHigh x t (X 0 - 1 / 10 - qShift σ t)) (tNext x t) (-2) (hNext x t (-2)))) :=
  Iff.rfl

/-! ### Measure-Preserving Reflection-Doubling and Joint Measurability -/

private theorem measurePreserving_fract_two_mul :
    MeasurePreserving (fun u : ℝ => Int.fract (2 * u))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ => Int.fract (2 * u)) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  let A := (fun u : ℝ => 2 * u) ⁻¹' (s ∩ Ico 0 1)
  let B := (fun u : ℝ => 2 * u - 1) ⁻¹' (s ∩ Ico 0 1)
  have hset : (fun u : ℝ => Int.fract (2 * u)) ⁻¹' s ∩ Ico 0 1 = A ∪ B := by
    ext u; simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨hu, h0, h1⟩
      by_cases h : 2 * u < 1
      · left; rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩] at hu; exact ⟨hu, by linarith, h⟩
      · right
        have e : Int.fract (2 * u) = 2 * u - 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
        rw [e] at hu; exact ⟨hu, by linarith, by linarith⟩
    · rintro (⟨hu, h0, h1⟩ | ⟨hu, h0, h1⟩)
      · rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]; exact ⟨hu, by linarith, by linarith⟩
      · have e : Int.fract (2 * u) = 2 * u - 1 :=
          Int.fract_eq_iff.mpr ⟨h0, h1, ⟨1, by push_cast; ring⟩⟩
        rw [e]; exact ⟨hu, by linarith, by linarith⟩
  have hdisj : Disjoint A B := by rw [Set.disjoint_left]; rintro u ⟨-, -, h1⟩ ⟨-, h0, -⟩; linarith
  have hmB : MeasurableSet B := ((measurable_const.mul measurable_id).sub_const 1) (hs.inter measurableSet_Ico)
  have hvolA : volume A = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume (s ∩ Ico 0 1) :=
    Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0) (s ∩ Ico 0 1)
  have hB_eq : B = (fun u : ℝ => u + (-(1 / 2 : ℝ))) ⁻¹' A := by
    ext u; simp only [A, B, Set.mem_preimage]; rw [show 2 * (u + -(1 / 2 : ℝ)) = 2 * u - 1 by ring]
  have hvolB : volume B = ENNReal.ofReal |(2 : ℝ)⁻¹| * volume (s ∩ Ico 0 1) := by
    rw [hB_eq, measure_preimage_add_right, hvolA]
  rw [hset, measure_union hdisj hmB, hvolA, hvolB, ← add_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem measurePreserving_fract_neg :
    MeasurePreserving (fun u : ℝ => Int.fract (-u))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ => Int.fract (-u)) := measurable_fract.comp measurable_neg
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hIoo_ae : Ioo (0 : ℝ) 1 =ᵐ[volume] Ico (0 : ℝ) 1 := Ioo_ae_eq_Ico
  have h1 : volume ((fun u : ℝ => Int.fract (-u)) ⁻¹' s ∩ Ico 0 1)
      = volume ((fun u : ℝ => Int.fract (-u)) ⁻¹' s ∩ Ioo 0 1) :=
    measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl hIoo_ae.symm)
  have h2 : volume (s ∩ Ico 0 1) = volume (s ∩ Ioo 0 1) :=
    measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl hIoo_ae.symm)
  have hset : (fun u : ℝ => Int.fract (-u)) ⁻¹' s ∩ Ioo 0 1 =
      (fun u : ℝ => 1 - u) ⁻¹' (s ∩ Ioo 0 1) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨hu, h0, h1⟩
    · have e : Int.fract (-u) = 1 - u :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [e] at hu; exact ⟨hu, by linarith, by linarith⟩
    · have e : Int.fract (-u) = 1 - u :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [e]; exact ⟨hu, by linarith, by linarith⟩
  rw [h1, h2, hset]
  have hcomp : (fun u : ℝ => 1 - u) ⁻¹' (s ∩ Ioo 0 1) =
      (fun u : ℝ => (-1 : ℝ) * u) ⁻¹' ((fun v : ℝ => v + 1) ⁻¹' (s ∩ Ioo 0 1)) := by
    ext u; simp only [Set.mem_preimage]; rw [show (-1 : ℝ) * u + 1 = 1 - u by ring]
  rw [hcomp, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), measure_preimage_add_right]
  norm_num

theorem measurePreserving_reflTail {d : ℕ} :
    MeasurePreserving (reflTail (d := d))
      (cubeMeasure (Fin d)) (cubeMeasure (Fin d)) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := isProb_unitIco
  unfold cubeMeasure reflTail reflCoord
  refine measurePreserving_pi
    (f := fun (_ : Fin d) (u : ℝ) => Int.fract (4 / 5 - 2 * u))
    (fun _ : Fin d => volume.restrict (Ico (0 : ℝ) 1))
    (fun _ : Fin d => volume.restrict (Ico (0 : ℝ) 1)) fun _ => ?_
  have hcomp := (measurePreserving_fract_add (4 / 5 : ℝ)).comp
    (measurePreserving_fract_neg.comp measurePreserving_fract_two_mul)
  have heq : (fun u : ℝ => Int.fract (Int.fract (-Int.fract (2 * u)) + 4 / 5))
      = fun u : ℝ => Int.fract (4 / 5 - 2 * u) := by
    funext u
    have h1 : Int.fract (2 * u) = 2 * u - (⌊2 * u⌋ : ℤ) := rfl
    have h2 : Int.fract (-Int.fract (2 * u)) = -Int.fract (2 * u) - (⌊-Int.fract (2 * u)⌋ : ℤ) := rfl
    have h3 : Int.fract (-Int.fract (2 * u)) + 4 / 5
        = (4 / 5 - 2 * u) + (((⌊2 * u⌋ - ⌊-Int.fract (2 * u)⌋ : ℤ) : ℝ)) := by
      rw [h2, h1]; push_cast; ring
    rw [h3, Int.fract_add_intCast]
  have hcomp' : MeasurePreserving (fun u : ℝ => Int.fract (Int.fract (-Int.fract (2 * u)) + 4 / 5))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := hcomp
  exact heq ▸ hcomp'

lemma measurable_tailVec {d : ℕ} : Measurable (tailVec (d := d)) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ

lemma measurable_reflTail {d : ℕ} : Measurable (reflTail (d := d)) :=
  (measurePreserving_reflTail (d := d)).measurable

/-- Joint measurability of `{(x, t, h, X) | X ∈ inRowTower d x t σ h}`. -/
theorem measurableSet_inRowTower_joint :
    ∀ (d : ℕ) (σ : ℤ),
      MeasurableSet {p : (ℝ × ℝ × ℝ) × (Fin (d + 1) → ℝ) |
        p.2 ∈ inRowTower d p.1.1 p.1.2.1 σ p.1.2.2}
  | 0, _ => by
      have hm0 : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin 1 → ℝ) => p.2 0 - 1 / 10) :=
        ((measurable_pi_apply 0).comp measurable_snd).sub_const _
      exact (measurableSet_lt measurable_const hm0).inter (measurableSet_lt hm0 measurable_const)
  | d + 1, σ => by
      have ih1 := measurableSet_inRowTower_joint d 1
      have ih2 := measurableSet_inRowTower_joint d (-2)
      have hm_x : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => p.1.1) :=
        measurable_fst.comp measurable_fst
      have hm_t : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => p.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hm_y : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          p.2 0 - 1 / 10 - qShift σ p.1.2.1) :=
        (((measurable_pi_apply 0).comp measurable_snd).sub_const _).sub
          ((continuous_qShift σ).measurable.comp hm_t)
      have hm_p : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          pFun p.1.1 p.1.2.1 p.1.2.2) :=
        continuous_pFun.measurable.comp measurable_fst
      have hm_u : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => uFun p.1.1 p.1.2.1) :=
        continuous_uFun.measurable.comp (hm_x.prodMk hm_t)
      have hm_t' : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tNext p.1.1 p.1.2.1) :=
        continuous_tNext.measurable.comp (hm_x.prodMk hm_t)
      have hm_hnext : ∀ σ' : ℤ,
          Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => hNext p.1.1 p.1.2.1 σ') := by
        intro σ'; unfold hNext
        exact Measurable.ite (isClosed_singleton.measurableSet.preimage hm_t')
          ((measurable_const.mul hm_x).neg) measurable_const
      have hm_xL : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1)) := by
        unfold xChildLow
        exact (((measurable_const.mul hm_x).add (measurable_const.mul hm_y)).sub_const _).sub hm_t'
      have hm_xH : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) =>
          xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1)) := by
        unfold xChildHigh
        exact (((measurable_const.mul hm_x).add_const _).sub (measurable_const.mul hm_y)).add
          (measurable_const.mul hm_t')
      have hm_tail : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => tailVec p.2) :=
        measurable_tailVec.comp measurable_snd
      have hm_refl : Measurable (fun p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) => reflTail (tailVec p.2)) :=
        measurable_reflTail.comp hm_tail
      have hL_tail : MeasurableSet {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
          tailVec p.2 ∈ inRowTower d
            (xChildLow p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
            (tNext p.1.1 p.1.2.1) 1 (hNext p.1.1 p.1.2.1 1)} :=
        ((hm_xL.prodMk (hm_t'.prodMk (hm_hnext 1))).prodMk hm_tail) ih1
      have hH_tail : MeasurableSet {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
          reflTail (tailVec p.2) ∈ inRowTower d
            (xChildHigh p.1.1 p.1.2.1 (p.2 0 - 1 / 10 - qShift σ p.1.2.1))
            (tNext p.1.1 p.1.2.1) (-2) (hNext p.1.1 p.1.2.1 (-2))} :=
        ((hm_xH.prodMk (hm_t'.prodMk (hm_hnext (-2)))).prodMk hm_refl) ih2
      have hcube : MeasurableSet {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
          ∀ j : Fin (d + 1), (0 : ℝ) ≤ tailVec p.2 j ∧ tailVec p.2 j < 1} := by
        have heq : {p : (ℝ × ℝ × ℝ) × (Fin (d + 2) → ℝ) |
            ∀ j : Fin (d + 1), (0 : ℝ) ≤ tailVec p.2 j ∧ tailVec p.2 j < 1} =
            ⋂ j : Fin (d + 1),
              {p | (0 : ℝ) ≤ tailVec p.2 j} ∩ {p | tailVec p.2 j < 1} := by
          ext p; simp
        rw [heq]
        refine MeasurableSet.iInter fun j => ?_
        have hmj := (measurable_pi_apply j).comp hm_tail
        exact (measurableSet_le measurable_const hmj).inter (measurableSet_lt hmj measurable_const)
      have hD := (measurableSet_lt hm_p hm_y).inter
        ((measurableSet_lt hm_y (((measurable_const (a := (1 / 2 : ℝ))).add hm_p).min
          ((measurable_const (a := (1 / 2 : ℝ))).add hm_u))).inter hL_tail)
      have hR := (measurableSet_lt ((measurable_const (a := (1 / 2 : ℝ))).add hm_p) hm_y).inter
        ((measurableSet_lt hm_y (((measurable_const (a := (3 / 4 : ℝ))).add hm_p).min
          ((measurable_const (a := (1 / 2 : ℝ))).add hm_u))).inter (hcube.inter hH_tail))
      exact hD.union hR

theorem measurableSet_inRowTower (d : ℕ) (x t : ℝ) (σ : ℤ) (h : ℝ) :
    MeasurableSet (inRowTower d x t σ h) :=
  ((measurable_const (a := (x, (t, h)))).prodMk measurable_id)
    (measurableSet_inRowTower_joint d σ)

theorem measurable_volume_inRowTower (d : ℕ) (σ : ℤ) :
    Measurable (fun q : ℝ × ℝ × ℝ => volume (inRowTower d q.1 q.2.1 σ q.2.2)) := by
  have h := measurable_measure_prodMk_left (ν := volume) (measurableSet_inRowTower_joint d σ)
  simpa using h

lemma volume_eq_lintegral_headSlice {d : ℕ} {S : Set (Fin (d + 2) → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ u : ℝ, volume {v : Fin (d + 1) → ℝ | Fin.cons u v ∈ S} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (0 : Fin (d + 2))
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (0 : Fin (d + 2))
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm e
  have hpre : volume (e.symm ⁻¹' S) = volume S := hmp_symm.measure_preimage hS.nullMeasurableSet
  rw [← hpre, Measure.volume_eq_prod, Measure.prod_apply (e.symm.measurable hS)]
  refine lintegral_congr fun u => ?_
  congr 1; ext v
  change e.symm (u, v) ∈ S ↔ Fin.cons u v ∈ S
  have hcons : e.symm (u, v) = Fin.cons u v := by
    ext i; refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
  rw [hcons]

private theorem lintegral_affine_subst_pos {a b α β : ℝ} (hα : 0 < α) (_hab : a ≤ b)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ t in Ioo a b, g (α * t + β) = ENNReal.ofReal (1 / α) * ∫⁻ u in Ioo (α * a + β) (α * b + β), g u := by
  let φ : ℝ → ℝ := fun t => α * t + β
  have hφ_meas : Measurable φ := (measurable_const.mul measurable_id).add_const β
  have hφ_eq : Measure.map φ (volume.restrict (Ioo a b)) =
      ENNReal.ofReal (1 / α) • volume.restrict (Ioo (α * a + β) (α * b + β)) := by
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
    have hpre : φ ⁻¹' s ∩ Ioo a b = φ ⁻¹' (s ∩ Ioo (α * a + β) (α * b + β)) := by
      ext t; simp only [φ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
    rw [hpre]
    have hcomp : φ ⁻¹' (s ∩ Ioo (α * a + β) (α * b + β)) =
        (fun t => α * t) ⁻¹' ((fun u => u + β) ⁻¹' (s ∩ Ioo (α * a + β) (α * b + β))) := rfl
    rw [hcomp, Real.volume_preimage_mul_left hα.ne', measure_preimage_add_right,
      abs_of_pos (inv_pos.mpr hα), one_div]
  have h1 := lintegral_map hg hφ_meas (μ := volume.restrict (Ioo a b))
  rw [hφ_eq, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1.symm

private theorem lintegral_affine_subst_neg {a b α β : ℝ} (hα : 0 < α) (_hab : a ≤ b)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ t in Ioo a b, g (-α * t + β) = ENNReal.ofReal (1 / α) * ∫⁻ u in Ioo (-α * b + β) (-α * a + β), g u := by
  let φ : ℝ → ℝ := fun t => -α * t + β
  have hφ_meas : Measurable φ := (measurable_const.mul measurable_id).add_const β
  have hφ_eq : Measure.map φ (volume.restrict (Ioo a b)) =
      ENNReal.ofReal (1 / α) • volume.restrict (Ioo (-α * b + β) (-α * a + β)) := by
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
    have hpre : φ ⁻¹' s ∩ Ioo a b = φ ⁻¹' (s ∩ Ioo (-α * b + β) (-α * a + β)) := by
      ext t; simp only [φ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
      · rintro ⟨hs', h1, h2⟩; exact ⟨hs', by nlinarith, by nlinarith⟩
    rw [hpre]
    have hcomp : φ ⁻¹' (s ∩ Ioo (-α * b + β) (-α * a + β)) =
        (fun t => (-α) * t) ⁻¹' ((fun u => u + β) ⁻¹' (s ∩ Ioo (-α * b + β) (-α * a + β))) := rfl
    rw [hcomp, Real.volume_preimage_mul_left (neg_ne_zero.mpr hα.ne'), measure_preimage_add_right,
      inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hα), one_div]
  have h1 := lintegral_map hg hφ_meas (μ := volume.restrict (Ioo a b))
  rw [hφ_eq, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1.symm

/-- `volume (inRowTower d x t σ h)` is independent of `σ`, because `qShift σ t` only translates `X 0`. -/
theorem volume_inRowTower_indep_sigma (d : ℕ) (x t : ℝ) (σ : ℤ) (h : ℝ) :
    volume (inRowTower d x t σ h) = volume (inRowTower d x t 1 h) := by
  cases d with
  | zero => rfl
  | succ d' =>
    rw [volume_eq_lintegral_headSlice (measurableSet_inRowTower (d' + 1) x t σ h),
        volume_eq_lintegral_headSlice (measurableSet_inRowTower (d' + 1) x t 1 h)]
    set c : ℝ := qShift 1 t - qShift σ t
    have hshift : ∀ u : ℝ,
        {v : Fin (d' + 1) → ℝ | Fin.cons u v ∈ inRowTower (d' + 1) x t σ h} =
        {v : Fin (d' + 1) → ℝ | Fin.cons (u + c) v ∈ inRowTower (d' + 1) x t 1 h} := by
      intro u; ext v
      have hy : u - 1 / 10 - qShift σ t = (u + c) - 1 / 10 - qShift 1 t := by dsimp only [c]; ring
      have ht : tailVec (Fin.cons u v) = tailVec (Fin.cons (u + c) v) := by
        funext j; simp [tailVec]
      simp only [Set.mem_ofPred_eq, mem_inRowTower_succ, Fin.cons_zero, hy, ht]
    simp_rw [hshift]
    exact lintegral_add_right_eq_self (μ := volume)
      (fun u => volume {v : Fin (d' + 1) → ℝ | Fin.cons u v ∈ inRowTower (d' + 1) x t 1 h}) c

/-! ### Exact 1-Step Operator `rowOp` and Haar-Measure Volume Recursion -/

/-- Exact 1-step positive linear integral operator `(R f)(x, t, h)` corresponding to one level
of the seam-free one-row-memory tower `inRowTower`. -/
noncomputable def rowOp (f : ℝ → ℝ → ℝ → ℝ) (x t h : ℝ) : ℝ :=
  let p := pFun x t h
  let u := uFun x t
  let t' := tNext x t
  let aL := xChildLow x t p
  let bL := xChildLow x t (min (1 / 2 + p) (1 / 2 + u))
  let aH := xChildHigh x t (min (3 / 4 + p) (1 / 2 + u))
  let bH := xChildHigh x t (1 / 2 + p)
  (1 / 2) * (∫ s in Ioo aL bL, f s t' (hNext x t 1)) +
  (1 / 4) * (∫ s in Ioo aH bH, f s t' (hNext x t (-2)))

lemma rowOp_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x t h : ℝ) :
    rowOp (fun s t' h' => c * f s t' h') x t h = c * rowOp f x t h := by
  unfold rowOp
  simp only [integral_const_mul]
  ring

/-- On every valid state, the low and high integration intervals of `rowOp` lie inside `[LC, RC]`
(and inside `[loC, hiC]` when `t' > 0`), with child validity on every interior point. -/
lemma rowOp_intervals_subset {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    (∀ s ∈ Ioo (xChildLow x t (pFun x t h)) (xChildLow x t (min (1 / 2 + pFun x t h) (1 / 2 + uFun x t))),
      validState s (tNext x t) 1 (hNext x t 1) ∧ s ∈ Icc LC RC) ∧
    (∀ s ∈ Ioo (xChildHigh x t (min (3 / 4 + pFun x t h) (1 / 2 + uFun x t))) (xChildHigh x t (1 / 2 + pFun x t h)),
      validState s (tNext x t) (-2) (hNext x t (-2)) ∧ s ∈ Icc LC RC) := by
  constructor
  · intro s hs
    set y := (s - gC * x + 1 / 3 + tNext x t) / 2
    have hxy : xChildLow x t y = s := by unfold xChildLow; dsimp only [y]; ring
    have hy1 : pFun x t h < y := by
      have := hs.1; unfold xChildLow at this; dsimp only [y]; linarith
    have hy2 : y < min (1 / 2 + pFun x t h) (1 / 2 + uFun x t) := by
      have := hs.2; unfold xChildLow at this; dsimp only [y]; linarith
    have hvs := validState_child_low hv hy1 hy2
    rw [hxy] at hvs
    have hxb := validState_x_bounds hvs
    exact ⟨hvs, hxb.1, hxb.2.1⟩
  · intro s hs
    set y := (-2 * gC * x + 8 / 3 + 2 * tNext x t - s) / 4
    have hxy : xChildHigh x t y = s := by unfold xChildHigh; dsimp only [y]; ring
    have hy1 : 1 / 2 + pFun x t h < y := by
      have := hs.2; unfold xChildHigh at this; dsimp only [y]; linarith
    have hy2 : y < min (3 / 4 + pFun x t h) (1 / 2 + uFun x t) := by
      have := hs.1; unfold xChildHigh at this; dsimp only [y]; linarith
    have hvs := validState_child_high hv hy1 hy2
    rw [hxy] at hvs
    have hxb := validState_x_bounds hvs
    exact ⟨hvs, hxb.1, hxb.2.1⟩

/-- Monotonicity of `rowOp` on valid states (requiring integrability only on the two child intervals). -/
theorem rowOp_mono {f g : ℝ → ℝ → ℝ → ℝ}
    {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h)
    (hfL : IntegrableOn (fun s => f s (tNext x t) (hNext x t 1))
      (Ioo (xChildLow x t (pFun x t h)) (xChildLow x t (min (1 / 2 + pFun x t h) (1 / 2 + uFun x t)))) volume)
    (hfH : IntegrableOn (fun s => f s (tNext x t) (hNext x t (-2)))
      (Ioo (xChildHigh x t (min (3 / 4 + pFun x t h) (1 / 2 + uFun x t))) (xChildHigh x t (1 / 2 + pFun x t h))) volume)
    (hgL : IntegrableOn (fun s => g s (tNext x t) (hNext x t 1))
      (Ioo (xChildLow x t (pFun x t h)) (xChildLow x t (min (1 / 2 + pFun x t h) (1 / 2 + uFun x t)))) volume)
    (hgH : IntegrableOn (fun s => g s (tNext x t) (hNext x t (-2)))
      (Ioo (xChildHigh x t (min (3 / 4 + pFun x t h) (1 / 2 + uFun x t))) (xChildHigh x t (1 / 2 + pFun x t h))) volume)
    (hle : ∀ x' t' σ' h', validState x' t' σ' h' → f x' t' h' ≤ g x' t' h') :
    rowOp f x t h ≤ rowOp g x t h := by
  obtain ⟨hL, hH⟩ := rowOp_intervals_subset hv
  unfold rowOp
  have h1 := setIntegral_mono_on hfL hgL measurableSet_Ioo (fun s hs => hle s _ 1 _ (hL s hs).1)
  have h2 := setIntegral_mono_on hfH hgH measurableSet_Ioo (fun s hs => hle s _ (-2) _ (hH s hs).1)
  linarith

/-- Simplification of `rowOp` on a marked step (`1/2 < b(t) x`): `(3/4) ∫_{-1/3}^{2/3} f(s, t', 0) ds`. -/
theorem rowOp_eq_mark (f : ℝ → ℝ → ℝ → ℝ) {x t : ℝ} {σ : ℤ} {h : ℝ}
    (hv : validState x t σ h) (hbx : 1 / 2 < bFun t * x) :
    rowOp f x t h = (3 / 4) * ∫ s in Ioo loC hiC, f s (tNext x t) 0 := by
  obtain ⟨hp, h34⟩ := pFun_eq_on_mark hv hbx
  have ht_ne : tNext x t ≠ 0 := fun h0 => not_le_of_gt hbx (tNext_eq_zero_iff.mp h0)
  have hh1 : hNext x t 1 = 0 := by simp [hNext, ht_ne]
  have hh2 : hNext x t (-2) = 0 := by simp [hNext, ht_ne]
  have hmL : min (1 / 2 + pFun x t h) (1 / 2 + uFun x t) = 1 / 2 + pFun x t h :=
    min_eq_left (by linarith)
  have hmH : min (3 / 4 + pFun x t h) (1 / 2 + uFun x t) = 3 / 4 + pFun x t h :=
    min_eq_left h34
  have haL : xChildLow x t (pFun x t h) = loC := by unfold xChildLow loC; rw [hp]; ring
  have hbL : xChildLow x t (min (1 / 2 + pFun x t h) (1 / 2 + uFun x t)) = hiC := by
    rw [hmL]; unfold xChildLow hiC; rw [hp]; ring
  have haH : xChildHigh x t (min (3 / 4 + pFun x t h) (1 / 2 + uFun x t)) = loC := by
    rw [hmH]; unfold xChildHigh loC; rw [hp]; ring
  have hbH : xChildHigh x t (1 / 2 + pFun x t h) = hiC := by
    unfold xChildHigh hiC; rw [hp]; ring
  unfold rowOp
  dsimp only
  rw [hh1, hh2, haL, hbL, haH, hbH]
  ring

/-- Base-level volume: `volume (inRowTower 0 x t σ h) = ENNReal.ofReal (1/3)`. -/
theorem volume_inRowTower_zero (x t : ℝ) (σ : ℤ) (h : ℝ) :
    volume (inRowTower 0 x t σ h) = ENNReal.ofReal (1 / 3) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hset : inRowTower 0 x t σ h = e ⁻¹' Ioo (4 / 15 : ℝ) (3 / 5) := by
    ext X
    change 1 / 6 < X 0 - 1 / 10 ∧ X 0 - 1 / 10 < 1 / 2 ↔
      4 / 15 < X (default : Fin 1) ∧ X (default : Fin 1) < 3 / 5
    have h0 : (default : Fin 1) = 0 := rfl
    rw [h0]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  norm_num

/-- Volume of `inRowTower` on a valid state is bounded by `1`. -/
lemma volume_inRowTower_le_one {d : ℕ} {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    volume (inRowTower d x t σ h) ≤ 1 := by
  have : IsProbabilityMeasure (cubeMeasure (Fin (d + 1))) := isProb_cubeMeasure _
  rw [← cubeMeasure_apply_of_subset (inRowTower_subset_unitCube d x t σ h hv)]
  exact prob_le_one

/-- **Exact 1-Step Haar-Measure Recursion:**
For every depth `d` and valid state `(x, t, σ, h)`:
`volume (inRowTower (d + 1) x t σ h) = ENNReal.ofReal (rowOp (fun s t' h' => (volume (inRowTower d s t' 1 h')).toReal) x t h)`. -/
theorem volume_inRowTower_succ (d : ℕ) {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) :
    volume (inRowTower (d + 1) x t σ h) =
      ENNReal.ofReal (rowOp (fun s t' h' => (volume (inRowTower d s t' 1 h')).toReal) x t h) := by
  rw [volume_eq_lintegral_headSlice (measurableSet_inRowTower (d + 1) x t σ h)]
  set p := pFun x t h
  set u := uFun x t
  set t' := tNext x t
  set sh := 1 / 10 + qShift σ t
  set aL0 := p + sh
  set bL0 := min (1 / 2 + p) (1 / 2 + u) + sh
  set aH0 := 1 / 2 + p + sh
  set bH0 := min (3 / 4 + p) (1 / 2 + u) + sh
  have htail_cons : ∀ (r : ℝ) (v : Fin (d + 1) → ℝ), tailVec (Fin.cons r v) = v := by
    intro r v; funext j; simp [tailVec]
  -- Head-slice decomposition into disjoint low and high intervals
  have hslice_eq : ∀ r : ℝ,
      volume {v : Fin (d + 1) → ℝ | Fin.cons r v ∈ inRowTower (d + 1) x t σ h} =
      (Ioo aL0 bL0).indicator (fun r => volume (inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1))) r +
      (Ioo aH0 bH0).indicator (fun r => volume (inRowTower d (xChildHigh x t (r - sh)) t' 1 (hNext x t (-2)))) r := by
    intro r
    have hr_y : r - 1 / 10 - qShift σ t = r - sh := by dsimp only [sh]; ring
    have hdisj : ¬ (r ∈ Ioo aL0 bL0 ∧ r ∈ Ioo aH0 bH0) := by
      rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
      have : bL0 ≤ aH0 := by dsimp only [bL0, aH0]; linarith [min_le_left (1 / 2 + p) (1 / 2 + u)]
      linarith
    by_cases hL : r ∈ Ioo aL0 bL0
    · have hH : r ∉ Ioo aH0 bH0 := fun hc => hdisj ⟨hL, hc⟩
      rw [Set.indicator_of_mem hL, Set.indicator_of_notMem hH, add_zero]
      congr 1; ext v
      simp only [Set.mem_ofPred_eq, mem_inRowTower_succ, Fin.cons_zero, htail_cons, hr_y]
      constructor
      · rintro (⟨_, _, hv'⟩ | ⟨hHlo, _, _, _⟩)
        · exact hv'
        · exfalso; dsimp only [aL0, bL0, p, u] at hL
          linarith [hL.2, min_le_left (1 / 2 + pFun x t h) (1 / 2 + uFun x t)]
      · intro hv'; left
        dsimp only [aL0, bL0, p, u] at hL
        exact ⟨by linarith [hL.1], by linarith [hL.2], hv'⟩
    · rw [Set.indicator_of_notMem hL, zero_add]
      by_cases hH : r ∈ Ioo aH0 bH0
      · rw [Set.indicator_of_mem hH]
        have hsetH : {v : Fin (d + 1) → ℝ | Fin.cons r v ∈ inRowTower (d + 1) x t σ h} =
            (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) ∩
              reflTail ⁻¹' inRowTower d (xChildHigh x t (r - sh)) t' (-2) (hNext x t (-2)) := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
            Set.mem_univ, Set.mem_Ico, true_implies, mem_inRowTower_succ, Fin.cons_zero, htail_cons, hr_y]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨_, _, hcube, hv'⟩)
            · exfalso; apply hL; dsimp only [aL0, bL0, p, u]; exact ⟨by linarith, by linarith⟩
            · exact ⟨hcube, hv'⟩
          · rintro ⟨hcube, hv'⟩; right
            dsimp only [aH0, bH0, p, u] at hH
            exact ⟨by linarith [hH.1], by linarith [hH.2], hcube, hv'⟩
        rw [hsetH]
        have hv' := validState_child_high hv (y := r - sh)
          (by dsimp only [aH0, p] at hH; linarith [hH.1])
          (by dsimp only [bH0, p, u] at hH; linarith [hH.2])
        have hm_t := measurableSet_inRowTower d (xChildHigh x t (r - sh)) t' (-2) (hNext x t (-2))
        have hsub_t := inRowTower_subset_unitCube d _ _ _ _ hv'
        have hcube_eq : volume ((Set.pi Set.univ fun _ : Fin (d + 1) => Ico (0 : ℝ) 1) ∩
              reflTail ⁻¹' inRowTower d (xChildHigh x t (r - sh)) t' (-2) (hNext x t (-2))) =
            cubeMeasure (Fin (d + 1)) (reflTail ⁻¹' inRowTower d (xChildHigh x t (r - sh)) t' (-2) (hNext x t (-2))) := by
          rw [cubeMeasure_eq_restrict, Measure.restrict_apply (measurable_reflTail hm_t), Set.inter_comm]
        rw [hcube_eq, measurePreserving_reflTail.measure_preimage hm_t.nullMeasurableSet,
            cubeMeasure_apply_of_subset hsub_t, volume_inRowTower_indep_sigma]
      · rw [Set.indicator_of_notMem hH]
        have hempty : {v : Fin (d + 1) → ℝ | Fin.cons r v ∈ inRowTower (d + 1) x t σ h} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, mem_inRowTower_succ,
            Fin.cons_zero, hr_y]
          rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩)
          · apply hL; dsimp only [aL0, bL0, p, u]; exact ⟨by linarith, by linarith⟩
          · apply hH; dsimp only [aH0, bH0, p, u]; exact ⟨by linarith, by linarith⟩
        rw [hempty, measure_empty]
  simp_rw [hslice_eq]
  have hm_vol : ∀ h' : ℝ, Measurable (fun s : ℝ => volume (inRowTower d s t' 1 h')) := fun h' =>
    (measurable_volume_inRowTower d 1).comp (measurable_id.prodMk (measurable_const (a := (t', h'))))
  have hmL : Measurable (fun r : ℝ => volume (inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1))) := by
    have : (fun r : ℝ => volume (inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1))) =
        fun r => volume (inRowTower d (2 * r + (gC * x - 2 * sh - 1 / 3 - t')) t' 1 (hNext x t 1)) := by
      funext r; congr 1; unfold xChildLow; dsimp only [t']; ring
    rw [this]; exact (hm_vol _).comp ((measurable_const.mul measurable_id).add_const _)
  rw [lintegral_add_left (hmL.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
  -- Helper: convert `∫⁻ s in Ioo lo hi, volume (inRowTower d s t' 1 h')` to `ENNReal.ofReal (∫ s in Ioo lo hi, (volume ...).toReal)`
  have hconv : ∀ (lo hi h' : ℝ),
      (∀ s ∈ Ioo lo hi, validState s t' 1 h') →
      ∫⁻ s in Ioo lo hi, volume (inRowTower d s t' 1 h') =
        ENNReal.ofReal (∫ s in Ioo lo hi, (volume (inRowTower d s t' 1 h')).toReal) := by
    intro lo hi h' hval
    have hcongr : ∫⁻ s in Ioo lo hi, volume (inRowTower d s t' 1 h') =
        ∫⁻ s in Ioo lo hi, ENNReal.ofReal (volume (inRowTower d s t' 1 h')).toReal := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hfin : volume (inRowTower d s t' 1 h') ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (volume_inRowTower_le_one (hval s hs)) ENNReal.one_lt_top)
      exact (ENNReal.ofReal_toReal hfin).symm
    rw [hcongr]
    have hint : IntegrableOn (fun s => (volume (inRowTower d s t' 1 h')).toReal) (Ioo lo hi) volume := by
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
        ((hm_vol h').ennreal_toReal).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (volume_inRowTower_le_one (d := d) (hval s hs))
      simpa using h1
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
    exact ENNReal.toReal_nonneg
  obtain ⟨hIntL, hIntH⟩ := rowOp_intervals_subset hv
  -- Low integral substitution (`s = 2 r + (gC x - 2 sh - 1/3 - t')`)
  have hL_val : ∫⁻ r in Ioo aL0 bL0, volume (inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1)) =
      ENNReal.ofReal ((1 / 2) * ∫ s in Ioo (xChildLow x t p) (xChildLow x t (min (1 / 2 + p) (1 / 2 + u))),
        (volume (inRowTower d s t' 1 (hNext x t 1))).toReal) := by
    by_cases hle : aL0 ≤ bL0
    · have hrew : (fun r => volume (inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1))) =
          fun r => volume (inRowTower d (2 * r + (gC * x - 2 * sh - 1 / 3 - t')) t' 1 (hNext x t 1)) := by
        funext r; congr 1; unfold xChildLow; dsimp only [t']; ring
      rw [hrew, lintegral_affine_subst_pos (by norm_num : (0 : ℝ) < 2) hle _ (hm_vol _)]
      have hlo : 2 * aL0 + (gC * x - 2 * sh - 1 / 3 - t') = xChildLow x t p := by
        dsimp only [aL0, t']; unfold xChildLow; ring
      have hhi : 2 * bL0 + (gC * x - 2 * sh - 1 / 3 - t') = xChildLow x t (min (1 / 2 + p) (1 / 2 + u)) := by
        dsimp only [bL0, t']; unfold xChildLow; ring
      rw [hlo, hhi, hconv _ _ _ (fun s hs => (hIntL s hs).1), ← ENNReal.ofReal_mul (by norm_num)]
    · have hle' : xChildLow x t (min (1 / 2 + p) (1 / 2 + u)) ≤ xChildLow x t p := by
        dsimp only [aL0, bL0] at hle; unfold xChildLow; linarith
      rw [Set.Ioo_eq_empty (fun hlt => hle hlt.le), Set.Ioo_eq_empty (not_lt.mpr hle'), setLIntegral_empty,
          setIntegral_empty, mul_zero, ENNReal.ofReal_zero]
  -- High integral substitution (`s = -4 r + (-2 gC x + 8/3 + 4 sh + 2 t')`)
  have hH_val : ∫⁻ r in Ioo aH0 bH0, volume (inRowTower d (xChildHigh x t (r - sh)) t' 1 (hNext x t (-2))) =
      ENNReal.ofReal ((1 / 4) * ∫ s in Ioo (xChildHigh x t (min (3 / 4 + p) (1 / 2 + u))) (xChildHigh x t (1 / 2 + p)),
        (volume (inRowTower d s t' 1 (hNext x t (-2)))).toReal) := by
    by_cases hle : aH0 ≤ bH0
    · have hrew : (fun r => volume (inRowTower d (xChildHigh x t (r - sh)) t' 1 (hNext x t (-2)))) =
          fun r => volume (inRowTower d (-4 * r + (-2 * gC * x + 8 / 3 + 4 * sh + 2 * t')) t' 1 (hNext x t (-2))) := by
        funext r; congr 1; unfold xChildHigh; dsimp only [t']; ring
      rw [hrew, lintegral_affine_subst_neg (by norm_num : (0 : ℝ) < 4) hle _ (hm_vol _)]
      have hlo : -4 * bH0 + (-2 * gC * x + 8 / 3 + 4 * sh + 2 * t') =
          xChildHigh x t (min (3 / 4 + p) (1 / 2 + u)) := by
        dsimp only [bH0, t']; unfold xChildHigh; ring
      have hhi : -4 * aH0 + (-2 * gC * x + 8 / 3 + 4 * sh + 2 * t') = xChildHigh x t (1 / 2 + p) := by
        dsimp only [aH0, t']; unfold xChildHigh; ring
      have hvalH : ∀ s ∈ Ioo (xChildHigh x t (min (3 / 4 + p) (1 / 2 + u))) (xChildHigh x t (1 / 2 + p)),
          validState s t' 1 (hNext x t (-2)) := by
        intro s hs
        have h2 := (hIntH s hs).1
        exact ⟨Or.inl rfl, h2.2⟩
      rw [hlo, hhi, hconv _ _ _ hvalH, ← ENNReal.ofReal_mul (by norm_num)]
    · have hle' : xChildHigh x t (1 / 2 + p) ≤ xChildHigh x t (min (3 / 4 + p) (1 / 2 + u)) := by
        dsimp only [aH0, bH0] at hle; unfold xChildHigh; linarith
      rw [Set.Ioo_eq_empty (fun hlt => hle hlt.le), Set.Ioo_eq_empty (not_lt.mpr hle'), setLIntegral_empty,
          setIntegral_empty, mul_zero, ENNReal.ofReal_zero]
  rw [hL_val, hH_val]
  have hnn1 : 0 ≤ (1 / 2 : ℝ) * ∫ s in Ioo (xChildLow x t p) (xChildLow x t (min (1 / 2 + p) (1 / 2 + u))),
      (volume (inRowTower d s t' 1 (hNext x t 1))).toReal :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun _ _ => ENNReal.toReal_nonneg)
  have hnn2 : 0 ≤ (1 / 4 : ℝ) * ∫ s in Ioo (xChildHigh x t (min (3 / 4 + p) (1 / 2 + u))) (xChildHigh x t (1 / 2 + p)),
      (volume (inRowTower d s t' 1 (hNext x t (-2)))).toReal :=
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun _ _ => ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  rfl

/-- **Sub-Eigenfunction Volume Lower Bound:**
Any bounded integrable sub-eigenfunction `f` (`0 ≤ f ≤ 1`, `lamC * f ≤ rowOp f` on valid states)
yields `ENNReal.ofReal ((1 / 3) * lamC ^ d * f x t h) ≤ volume (inRowTower d x t σ h)` for all `d`. -/
theorem volume_inRowTower_ge_subeigen {f : ℝ → ℝ → ℝ → ℝ}
    (hf_bd : ∀ x t σ h, validState x t σ h → 0 ≤ f x t h ∧ f x t h ≤ 1)
    (hf_int : ∀ t' h', IntegrableOn (fun s => f s t' h') (Icc LC RC) volume)
    (hf_sub : ∀ x t σ h, validState x t σ h → lamC * f x t h ≤ rowOp f x t h) :
    ∀ (d : ℕ) (x t : ℝ) (σ : ℤ) (h : ℝ), validState x t σ h →
      ENNReal.ofReal ((1 / 3) * lamC ^ d * f x t h) ≤ volume (inRowTower d x t σ h)
  | 0, x, t, σ, h, hv => by
      rw [volume_inRowTower_zero]
      apply ENNReal.ofReal_le_ofReal
      have hb := hf_bd x t σ h hv
      rw [pow_zero, mul_one]; linarith
  | d + 1, x, t, σ, h, hv => by
      rw [volume_inRowTower_succ d hv]
      apply ENNReal.ofReal_le_ofReal
      let g : ℝ → ℝ → ℝ → ℝ := fun s t' h' => (volume (inRowTower d s t' 1 h')).toReal
      obtain ⟨hIntL, hIntH⟩ := rowOp_intervals_subset hv
      have hg_int_on : ∀ (lo hi h' : ℝ), (∀ s ∈ Ioo lo hi, validState s (tNext x t) 1 h') →
          IntegrableOn (fun s => g s (tNext x t) h') (Ioo lo hi) volume := by
        intro lo hi h' hval
        have hm : Measurable (fun s => g s (tNext x t) h') :=
          ((measurable_volume_inRowTower d 1).comp
            (measurable_id.prodMk (measurable_const (a := (tNext x t, h'))))).ennreal_toReal
        refine Integrable.mono' (g := fun _ => (1 : ℝ))
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (volume_inRowTower_le_one (d := d) (hval s hs))
        simpa using h1
      have hscale : (1 / 3) * lamC ^ (d + 1) * f x t h ≤
          rowOp (fun s t' h' => (1 / 3) * lamC ^ d * f s t' h') x t h := by
        rw [rowOp_const_mul]
        have hsub := hf_sub x t σ h hv
        have hpow : 0 ≤ (1 / 3 : ℝ) * lamC ^ d := mul_nonneg (by norm_num) (pow_nonneg lamC_pos.le d)
        calc (1 / 3) * lamC ^ (d + 1) * f x t h
            = ((1 / 3) * lamC ^ d) * (lamC * f x t h) := by rw [pow_succ]; ring
          _ ≤ ((1 / 3) * lamC ^ d) * rowOp f x t h := mul_le_mul_of_nonneg_left hsub hpow
      have hmono : rowOp (fun s t' h' => (1 / 3) * lamC ^ d * f s t' h') x t h ≤ rowOp g x t h := by
        apply rowOp_mono (f := fun s t' h' => (1 / 3) * lamC ^ d * f s t' h') (g := g) hv
          (((hf_int (tNext x t) (hNext x t 1)).mono_set (fun s hs => (hIntL s hs).2)).const_mul ((1 / 3) * lamC ^ d))
          (((hf_int (tNext x t) (hNext x t (-2))).mono_set (fun s hs => (hIntH s hs).2)).const_mul ((1 / 3) * lamC ^ d))
          (hg_int_on _ _ _ fun s hs => (hIntL s hs).1)
          (hg_int_on _ _ _ fun s hs => ⟨Or.inl rfl, (hIntH s hs).1.2⟩)
        intro s t' σ' h' hv'
        have ih := volume_inRowTower_ge_subeigen hf_bd hf_int hf_sub d s t' 1 h' ⟨Or.inl rfl, hv'.2⟩
        have hfin : volume (inRowTower d s t' 1 h') ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (volume_inRowTower_le_one ⟨Or.inl rfl, hv'.2⟩) ENNReal.one_lt_top)
        have htr := ENNReal.toReal_mono hfin ih
        have hnn : 0 ≤ (1 / 3) * lamC ^ d * f s t' h' :=
          mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg lamC_pos.le d)) (hf_bd s t' σ' h' hv').1
        rwa [ENNReal.toReal_ofReal hnn] at htr
      exact hscale.trans hmono

/-! ### Explicit Linear Margin Stability `inRowTower \ inClosedTrimTower` -/

/-- Measure of the `δ`-border of `[0, 1)^d` is at most `2 * d * δ`. -/
lemma volume_cube_border_le (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    volume {u : Fin d → ℝ | (∀ j, (0 : ℝ) ≤ u j ∧ u j < 1) ∧
        ¬ (∀ j, δ ≤ u j ∧ u j ≤ 1 - δ)} ≤
      ENNReal.ofReal (2 * (d : ℝ) * δ) := by
  have hsub : {u : Fin d → ℝ | (∀ j, (0 : ℝ) ≤ u j ∧ u j < 1) ∧ ¬ (∀ j, δ ≤ u j ∧ u j ≤ 1 - δ)} ⊆
      ⋃ j : Fin d, {u : Fin d → ℝ | (∀ k, (0 : ℝ) ≤ u k ∧ u k < 1) ∧ (u j < δ ∨ 1 - δ < u j)} := by
    intro u ⟨hcube, hnot⟩
    push_neg at hnot
    rcases hnot with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, hcube, ?_⟩
    by_cases h1 : u j < δ
    · exact Or.inl h1
    · exact Or.inr (hj (not_lt.mp h1))
  have hterm : ∀ j : Fin d,
      volume {u : Fin d → ℝ | (∀ k, (0 : ℝ) ≤ u k ∧ u k < 1) ∧ (u j < δ ∨ 1 - δ < u j)} ≤
        ENNReal.ofReal (2 * δ) := by
    intro j
    let A : Set (Fin d → ℝ) := Set.pi Set.univ fun k => if k = j then Ico (0 : ℝ) δ else Ico 0 1
    let B : Set (Fin d → ℝ) := Set.pi Set.univ fun k => if k = j then Ioo (1 - δ) 1 else Ico 0 1
    have hsub_j : {u : Fin d → ℝ | (∀ k, (0 : ℝ) ≤ u k ∧ u k < 1) ∧ (u j < δ ∨ 1 - δ < u j)} ⊆ A ∪ B := by
      intro u ⟨hcube, hbad⟩
      rcases hbad with h1 | h2
      · left; intro k _; by_cases hkj : k = j
        · subst hkj; simp [h1, (hcube k).1]
        · simp [hkj, (hcube k).1, (hcube k).2]
      · right; intro k _; by_cases hkj : k = j
        · subst hkj; simp [h2, (hcube k).2]
        · simp [hkj, (hcube k).1, (hcube k).2]
    have hvA : volume A = ENNReal.ofReal δ := by
      dsimp only [A]
      rw [volume_pi_pi, Finset.prod_eq_single j]
      · simp [Real.volume_Ico]
      · intro k _ hkj; simp [hkj, Real.volume_Ico]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hvB : volume B = ENNReal.ofReal δ := by
      dsimp only [B]
      rw [volume_pi_pi, Finset.prod_eq_single j]
      · simp [Real.volume_Ioo]
      · intro k _ hkj; simp [hkj, Real.volume_Ico]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    calc volume {u : Fin d → ℝ | (∀ k, (0 : ℝ) ≤ u k ∧ u k < 1) ∧ (u j < δ ∨ 1 - δ < u j)}
        ≤ volume (A ∪ B) := measure_mono hsub_j
      _ ≤ volume A + volume B := measure_union_le _ _
      _ = ENNReal.ofReal (2 * δ) := by
          rw [hvA, hvB, ← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; ring
  calc volume {u : Fin d → ℝ | (∀ j, (0 : ℝ) ≤ u j ∧ u j < 1) ∧ ¬ (∀ j, δ ≤ u j ∧ u j ≤ 1 - δ)}
      ≤ volume (⋃ j : Fin d, {u : Fin d → ℝ | (∀ k, (0 : ℝ) ≤ u k ∧ u k < 1) ∧ (u j < δ ∨ 1 - δ < u j)}) :=
        measure_mono hsub
    _ ≤ ∑ j : Fin d, volume {u : Fin d → ℝ | (∀ k, (0 : ℝ) ≤ u k ∧ u k < 1) ∧ (u j < δ ∨ 1 - δ < u j)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * δ) := Finset.sum_le_sum fun j _ => hterm j
    _ = ENNReal.ofReal (2 * (d : ℝ) * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1; ring

/-- **Explicit Linear Margin Stability:**
For every `0 < δ ≤ 1/20`, `d : ℕ`, and valid state `(x, t, σ, h)` with `|b(t) x - 1/2| ≥ δ`:
`volume (inRowTower d x t σ h \ inClosedTrimTower d δ x t σ h) ≤ ENNReal.ofReal (10 * (d + 1)^2 * δ)`. -/
theorem volume_inRowTower_sdiff_closedTrim_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20) :
    ∀ (d : ℕ) (x t : ℝ) (σ : ℤ) (h : ℝ), validState x t σ h →
      (bFun t * x ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ bFun t * x) →
      volume (inRowTower d x t σ h \ inClosedTrimTower d δ x t σ h) ≤
        ENNReal.ofReal (10 * ((d + 1 : ℕ) : ℝ) ^ 2 * δ)
  | 0, x, t, σ, h, _, _ => by
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hsub : inRowTower 0 x t σ h \ inClosedTrimTower 0 δ x t σ h ⊆
          e ⁻¹' (Ioo (4 / 15 : ℝ) (4 / 15 + δ) ∪ Ioo (3 / 5 - δ) (3 / 5)) := by
        intro X ⟨⟨h1, h2⟩, hnt⟩
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_Ioo, e, MeasurableEquiv.funUnique_apply]
        by_contra hnot; push_neg at hnot
        have h0 : (default : Fin 1) = 0 := rfl
        rw [h0] at hnot
        apply hnt
        exact ⟨by linarith [hnot.1 (by linarith)], by by_contra hlt; have := hnot.2 (by linarith); linarith⟩
      calc volume (inRowTower 0 x t σ h \ inClosedTrimTower 0 δ x t σ h)
          ≤ volume (e ⁻¹' (Ioo (4 / 15 : ℝ) (4 / 15 + δ) ∪ Ioo (3 / 5 - δ) (3 / 5))) := measure_mono hsub
        _ = volume (Ioo (4 / 15 : ℝ) (4 / 15 + δ) ∪ Ioo (3 / 5 - δ) (3 / 5)) :=
            hmp.measure_preimage (measurableSet_Ioo.union measurableSet_Ioo).nullMeasurableSet
        _ ≤ volume (Ioo (4 / 15 : ℝ) (4 / 15 + δ)) + volume (Ioo (3 / 5 - δ) (3 / 5)) := measure_union_le _ _
        _ = ENNReal.ofReal (2 * δ) := by
            rw [Real.volume_Ioo, Real.volume_Ioo]
            simp only [add_sub_cancel_left, sub_sub_cancel]
            rw [← ENNReal.ofReal_add hδ0.le hδ0.le]; congr 1; ring
        _ ≤ ENNReal.ofReal (10 * ((0 + 1 : ℕ) : ℝ) ^ 2 * δ) :=
            ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  | d + 1, x, t, σ, h, hv, hgap => by
      set p := pFun x t h
      set u := uFun x t
      set t' := tNext x t
      set sh := 1 / 10 + qShift σ t
      set aL := p + sh
      set bL := min (1 / 2 + p) (1 / 2 + u) + sh
      set aH := 1 / 2 + p + sh
      set bH := min (3 / 4 + p) (1 / 2 + u) + sh
      have hbt' := bFun_bounds (tNext_bounds x t).1 (tNext_bounds x t).2
      have hbt'_pos : (1 : ℝ) < bFun t' := by linarith [hbt'.1]
      -- Bad r-sets: 4 endpoints of width δ + preimages of |b(t') * xChild(r) - 1/2| < δ!
      let badBdry : Set ℝ :=
        Ioo aL (aL + δ) ∪ Ioo (bL - δ) bL ∪ Ioo aH (aH + δ) ∪ Ioo (bH - δ) bH
      let badCutL : Set ℝ := {r : ℝ | |bFun t' * xChildLow x t (r - sh) - 1 / 2| < δ}
      let badCutH : Set ℝ := {r : ℝ | |bFun t' * xChildHigh x t (r - sh) - 1 / 2| < δ}
      let badR : Set ℝ := badBdry ∪ badCutL ∪ badCutH
      have hm_badBdry : MeasurableSet badBdry :=
        ((measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo).union measurableSet_Ioo
      have hm_badCutL : MeasurableSet badCutL := by
        refine measurableSet_lt (continuous_abs.measurable.comp ?_) measurable_const
        unfold xChildLow
        exact (measurable_const.mul (((measurable_const.add (measurable_const.mul
          (measurable_id.sub_const _))).sub_const _).sub_const _)).sub_const _
      have hm_badCutH : MeasurableSet badCutH := by
        refine measurableSet_lt (continuous_abs.measurable.comp ?_) measurable_const
        unfold xChildHigh
        exact (measurable_const.mul ((((measurable_const.add measurable_const).sub
          (measurable_const.mul (measurable_id.sub_const _))).add_const _))).sub_const _
      have hm_badR : MeasurableSet badR := (hm_badBdry.union hm_badCutL).union hm_badCutH
      have hvol_badBdry : volume badBdry ≤ ENNReal.ofReal (4 * δ) := by
        have h1 := measure_union_le (μ := volume) (Ioo aL (aL + δ) ∪ Ioo (bL - δ) bL ∪ Ioo aH (aH + δ)) (Ioo (bH - δ) bH)
        have h2 := measure_union_le (μ := volume) (Ioo aL (aL + δ) ∪ Ioo (bL - δ) bL) (Ioo aH (aH + δ))
        have h3 := measure_union_le (μ := volume) (Ioo aL (aL + δ)) (Ioo (bL - δ) bL)
        calc volume badBdry
            ≤ volume (Ioo aL (aL + δ)) + volume (Ioo (bL - δ) bL) +
              volume (Ioo aH (aH + δ)) + volume (Ioo (bH - δ) bH) :=
                h1.trans (add_le_add (h2.trans (add_le_add h3 (le_refl _))) (le_refl _))
          _ = ENNReal.ofReal (4 * δ) := by
                rw [Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
                simp only [add_sub_cancel_left, sub_sub_cancel]
                rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by linarith) hδ0.le,
                    ← ENNReal.ofReal_add (by linarith) hδ0.le]; congr 1; ring
      have hvol_badCutL : volume badCutL ≤ ENNReal.ofReal δ := by
        set cL : ℝ := bFun t' * (gC * x - 2 * sh - 1 / 3 - t') - 1 / 2
        have h2b : 0 < 2 * bFun t' := by linarith
        have heq : badCutL = Ioo ((-δ - cL) / (2 * bFun t')) ((δ - cL) / (2 * bFun t')) := by
          ext r; simp only [badCutL, Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
          have hlin : bFun t' * xChildLow x t (r - sh) - 1 / 2 = (2 * bFun t') * r + cL := by
            unfold xChildLow; dsimp only [cL, t']; ring
          rw [hlin, div_lt_iff₀ h2b, lt_div_iff₀ h2b]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [heq, Real.volume_Ioo]
        apply ENNReal.ofReal_le_ofReal
        have hlen : (δ - cL) / (2 * bFun t') - (-δ - cL) / (2 * bFun t') = δ / bFun t' := by
          field_simp [h2b.ne']; ring
        rw [hlen, div_le_iff₀ (by linarith)]; nlinarith
      have hvol_badCutH : volume badCutH ≤ ENNReal.ofReal δ := by
        set cH : ℝ := bFun t' * (-2 * gC * x + 8 / 3 + 4 * sh + 2 * t') - 1 / 2
        have h4b : 0 < 4 * bFun t' := by linarith
        have heq : badCutH = Ioo ((cH - δ) / (4 * bFun t')) ((cH + δ) / (4 * bFun t')) := by
          ext r; simp only [badCutH, Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
          have hlin : bFun t' * xChildHigh x t (r - sh) - 1 / 2 = cH - (4 * bFun t') * r := by
            unfold xChildHigh; dsimp only [cH, t']; ring
          rw [hlin, div_lt_iff₀ h4b, lt_div_iff₀ h4b]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [heq, Real.volume_Ioo]
        apply ENNReal.ofReal_le_ofReal
        have hlen : (cH + δ) / (4 * bFun t') - (cH - δ) / (4 * bFun t') = δ / (2 * bFun t') := by
          field_simp [h4b.ne']; ring
        rw [hlen, div_le_iff₀ (by linarith)]; nlinarith
      have hvol_badR : volume badR ≤ ENNReal.ofReal (6 * δ) := by
        have h1 := measure_union_le (μ := volume) (badBdry ∪ badCutL) badCutH
        have h2 := measure_union_le (μ := volume) badBdry badCutL
        calc volume badR
            ≤ volume badBdry + volume badCutL + volume badCutH := h1.trans (add_le_add h2 (le_refl _))
          _ ≤ ENNReal.ofReal (4 * δ) + ENNReal.ofReal δ + ENNReal.ofReal δ :=
              add_le_add (add_le_add hvol_badBdry hvol_badCutL) hvol_badCutH
          _ = ENNReal.ofReal (6 * δ) := by
              rw [← ENNReal.ofReal_add (by linarith) hδ0.le, ← ENNReal.ofReal_add (by linarith) hδ0.le]
              congr 1; ring
      have hm_diff : MeasurableSet (inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h) :=
        (measurableSet_inRowTower (d + 1) x t σ h).diff
          (isCompact_inClosedTrimTower hδ0 hδ1 hv).measurableSet
      rw [volume_eq_lintegral_headSlice hm_diff]
      set sliceBound : ℝ := (10 * ((d + 1 : ℕ) : ℝ) ^ 2 + 2 * ((d + 1 : ℕ) : ℝ)) * δ
      have hslice_le : ∀ r : ℝ,
          volume {v : Fin (d + 1) → ℝ |
            Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h} ≤
          badR.indicator (fun _ => (1 : ENNReal)) r +
          (Ioo aL bL ∪ Ioo aH bH).indicator (fun _ => ENNReal.ofReal sliceBound) r := by
        intro r
        have hr_y : r - 1 / 10 - qShift σ t = r - sh := by dsimp only [sh]; ring
        have htail_cons : ∀ v : Fin (d + 1) → ℝ, tailVec (Fin.cons r v) = v := fun v => by
          funext j; simp [tailVec]
        have hslice_le1 : volume {v : Fin (d + 1) → ℝ |
            Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h} ≤ 1 := by
          have hsub : {v : Fin (d + 1) → ℝ |
              Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h} ⊆
              Set.pi Set.univ fun _ => Ico (0 : ℝ) 1 := by
            intro v hv_in j _
            exact inRowTower_subset_unitCube (d + 1) x t σ h hv hv_in.1 j.succ (Set.mem_univ _)
          have : IsProbabilityMeasure (cubeMeasure (Fin (d + 1))) := isProb_cubeMeasure _
          rw [← cubeMeasure_apply_of_subset hsub]; exact prob_le_one
        by_cases hbad : r ∈ badR
        · rw [Set.indicator_of_mem hbad]; exact le_trans hslice_le1 le_self_add
        · rw [Set.indicator_of_notMem hbad, zero_add]
          have hnbB : r ∉ badBdry := fun hc => hbad (Or.inl (Or.inl hc))
          have hnbL : r ∉ badCutL := fun hc => hbad (Or.inl (Or.inr hc))
          have hnbH : r ∉ badCutH := fun hc => hbad (Or.inr hc)
          by_cases hL : r ∈ Ioo aL bL
          · rw [Set.indicator_of_mem (Set.mem_union_left _ hL)]
            have hLlo : p + δ ≤ r - sh := by
              by_contra hlt; apply hnbB; left; left; left
              dsimp only [aL] at hL ⊢; exact ⟨hL.1, by linarith⟩
            have hLhi : r - sh ≤ min (1 / 2 + p) (1 / 2 + u) - δ := by
              by_contra hlt; apply hnbB; left; left; right
              dsimp only [bL] at hL ⊢; exact ⟨by linarith, hL.2⟩
            have hsub : {v : Fin (d + 1) → ℝ |
                Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h} ⊆
                inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1) \
                  inClosedTrimTower d δ (xChildLow x t (r - sh)) t' 1 (hNext x t 1) := by
              intro v ⟨hmem, hnt⟩
              rw [mem_inRowTower_succ] at hmem
              simp only [Fin.cons_zero, htail_cons, hr_y] at hmem
              rcases hmem with (⟨_, _, hv'⟩ | ⟨hHlo, _, _, _⟩)
              · refine ⟨hv', fun hvT => hnt (mem_inClosedTrimTower_succ.mpr ⟨hgap, Or.inl ?_⟩)⟩
                simp only [Fin.cons_zero, htail_cons, hr_y]
                exact ⟨hLlo, hLhi, hvT⟩
              · exfalso; dsimp only [bL, p, u] at hL
                linarith [hL.2, min_le_left (1 / 2 + pFun x t h) (1 / 2 + uFun x t)]
            have hvL := validState_child_low hv (y := r - sh)
              (by dsimp only [aL, p] at hL; linarith [hL.1])
              (by dsimp only [bL, p, u] at hL; linarith [hL.2])
            have hgapL : bFun t' * xChildLow x t (r - sh) ≤ 1 / 2 - δ ∨
                1 / 2 + δ ≤ bFun t' * xChildLow x t (r - sh) := by
              have hge : δ ≤ |bFun t' * xChildLow x t (r - sh) - 1 / 2| := not_lt.mp hnbL
              rcases le_abs.mp hge with h1 | h1
              · exact Or.inr (by linarith)
              · exact Or.inl (by linarith)
            calc volume {v : Fin (d + 1) → ℝ |
                    Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h}
                ≤ volume (inRowTower d (xChildLow x t (r - sh)) t' 1 (hNext x t 1) \
                    inClosedTrimTower d δ (xChildLow x t (r - sh)) t' 1 (hNext x t 1)) := measure_mono hsub
              _ ≤ ENNReal.ofReal (10 * ((d + 1 : ℕ) : ℝ) ^ 2 * δ) :=
                  volume_inRowTower_sdiff_closedTrim_le hδ0 hδ1 d _ t' 1 _ hvL hgapL
              _ ≤ ENNReal.ofReal sliceBound := by
                  apply ENNReal.ofReal_le_ofReal; dsimp only [sliceBound]; nlinarith
          · by_cases hH : r ∈ Ioo aH bH
            · rw [Set.indicator_of_mem (Set.mem_union_right _ hH)]
              have hHlo : 1 / 2 + p + δ ≤ r - sh := by
                by_contra hlt; apply hnbB; left; right
                dsimp only [aH] at hH ⊢; exact ⟨hH.1, by linarith⟩
              have hHhi : r - sh ≤ min (3 / 4 + p) (1 / 2 + u) - δ := by
                by_contra hlt; apply hnbB; right
                dsimp only [bH] at hH ⊢; exact ⟨by linarith, hH.2⟩
              let Bdr : Set (Fin (d + 1) → ℝ) :=
                {v | (∀ j, (0 : ℝ) ≤ v j ∧ v j < 1) ∧ ¬ (∀ j, δ ≤ v j ∧ v j ≤ 1 - δ)}
              let DiffH : Set (Fin (d + 1) → ℝ) :=
                inRowTower d (xChildHigh x t (r - sh)) t' (-2) (hNext x t (-2)) \
                  inClosedTrimTower d δ (xChildHigh x t (r - sh)) t' (-2) (hNext x t (-2))
              have hsub : {v : Fin (d + 1) → ℝ |
                  Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h} ⊆
                  Bdr ∪ ((Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) ∩ reflTail ⁻¹' DiffH) := by
                intro v ⟨hmem, hnt⟩
                rw [mem_inRowTower_succ] at hmem
                simp only [Fin.cons_zero, htail_cons, hr_y] at hmem
                rcases hmem with (⟨h1, h2, _⟩ | ⟨_, _, hcube, hv'⟩)
                · exfalso; apply hL; dsimp only [aL, bL, p, u]; exact ⟨by linarith, by linarith⟩
                · by_cases hbox : ∀ j, δ ≤ v j ∧ v j ≤ 1 - δ
                  · right
                    refine ⟨fun j _ => hcube j, hv', fun hvT => hnt (mem_inClosedTrimTower_succ.mpr ⟨hgap, Or.inr ?_⟩)⟩
                    simp only [Fin.cons_zero, htail_cons, hr_y]
                    exact ⟨hHlo, hHhi, hbox, hvT⟩
                  · left; exact ⟨hcube, hbox⟩
              have hvH := validState_child_high hv (y := r - sh)
                (by dsimp only [aH, p] at hH; linarith [hH.1])
                (by dsimp only [bH, p, u] at hH; linarith [hH.2])
              have hgapH : bFun t' * xChildHigh x t (r - sh) ≤ 1 / 2 - δ ∨
                  1 / 2 + δ ≤ bFun t' * xChildHigh x t (r - sh) := by
                have hge : δ ≤ |bFun t' * xChildHigh x t (r - sh) - 1 / 2| := not_lt.mp hnbH
                rcases le_abs.mp hge with h1 | h1
                · exact Or.inr (by linarith)
                · exact Or.inl (by linarith)
              have hm_DiffH : MeasurableSet DiffH :=
                (measurableSet_inRowTower d _ _ _ _).diff
                  (isCompact_inClosedTrimTower hδ0 hδ1 hvH).measurableSet
              have hsub_cube : DiffH ⊆ Set.pi Set.univ fun _ => Ico (0 : ℝ) 1 :=
                Set.diff_subset.trans (inRowTower_subset_unitCube d _ _ _ _ hvH)
              have hv_pre : volume ((Set.pi Set.univ fun _ : Fin (d + 1) => Ico (0 : ℝ) 1) ∩ reflTail ⁻¹' DiffH) =
                  volume DiffH := by
                rw [show volume ((Set.pi Set.univ fun _ : Fin (d + 1) => Ico (0 : ℝ) 1) ∩ reflTail ⁻¹' DiffH) =
                      cubeMeasure (Fin (d + 1)) (reflTail ⁻¹' DiffH) by
                    rw [cubeMeasure_eq_restrict, Measure.restrict_apply (measurable_reflTail hm_DiffH), Set.inter_comm],
                  measurePreserving_reflTail.measure_preimage hm_DiffH.nullMeasurableSet,
                  cubeMeasure_apply_of_subset hsub_cube]
              calc volume {v : Fin (d + 1) → ℝ |
                      Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h}
                  ≤ volume (Bdr ∪ ((Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) ∩ reflTail ⁻¹' DiffH)) :=
                    measure_mono hsub
                _ ≤ volume Bdr + volume DiffH := by rw [← hv_pre]; exact measure_union_le _ _
                _ ≤ ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ) * δ) +
                    ENNReal.ofReal (10 * ((d + 1 : ℕ) : ℝ) ^ 2 * δ) :=
                    add_le_add (volume_cube_border_le (d + 1) hδ0)
                      (volume_inRowTower_sdiff_closedTrim_le hδ0 hδ1 d _ t' (-2) _ hvH hgapH)
                _ = ENNReal.ofReal sliceBound := by
                    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                    congr 1; dsimp only [sliceBound]; ring
            · have hempty : {v : Fin (d + 1) → ℝ |
                  Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h} = ∅ := by
                ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨hmem, _⟩
                rw [mem_inRowTower_succ] at hmem
                simp only [Fin.cons_zero, hr_y] at hmem
                rcases hmem with (⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩)
                · apply hL; dsimp only [aL, bL, p, u]; exact ⟨by linarith, by linarith⟩
                · apply hH; dsimp only [aH, bH, p, u]; exact ⟨by linarith, by linarith⟩
              rw [hempty, measure_empty]; exact bot_le
      have hvol_union_le1 : volume (Ioo aL bL ∪ Ioo aH bH) ≤ 1 := by
        have hsub : Ioo aL bL ∪ Ioo aH bH ⊆ Ioo aL (aL + 3 / 4) := by
          intro r hr
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by dsimp only [aL, bL] at h1 h2 ⊢; linarith [min_le_left (1 / 2 + p) (1 / 2 + u)]⟩
          · exact ⟨by dsimp only [aL, aH] at h1 ⊢; linarith,
              by dsimp only [aL, bH] at h2 ⊢; linarith [min_le_left (3 / 4 + p) (1 / 2 + u)]⟩
        calc volume (Ioo aL bL ∪ Ioo aH bH)
            ≤ volume (Ioo aL (aL + 3 / 4)) := measure_mono hsub
          _ = ENNReal.ofReal (3 / 4) := by rw [Real.volume_Ioo]; simp only [add_sub_cancel_left]
          _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc ∫⁻ r : ℝ, volume {v : Fin (d + 1) → ℝ |
              Fin.cons r v ∈ inRowTower (d + 1) x t σ h \ inClosedTrimTower (d + 1) δ x t σ h}
          ≤ ∫⁻ r : ℝ, (badR.indicator (fun _ => (1 : ENNReal)) r +
              (Ioo aL bL ∪ Ioo aH bH).indicator (fun _ => ENNReal.ofReal sliceBound) r) :=
            lintegral_mono hslice_le
        _ = volume badR + ENNReal.ofReal sliceBound * volume (Ioo aL bL ∪ Ioo aH bH) := by
            rw [lintegral_add_left (measurable_const.indicator hm_badR),
                lintegral_indicator hm_badR, setLIntegral_const, one_mul,
                lintegral_indicator (measurableSet_Ioo.union measurableSet_Ioo), setLIntegral_const]
        _ ≤ ENNReal.ofReal (6 * δ) + ENNReal.ofReal sliceBound * 1 :=
            add_le_add hvol_badR (mul_le_mul_of_nonneg_left hvol_union_le1 bot_le)
        _ ≤ ENNReal.ofReal (10 * ((d + 2 : ℕ) : ℝ) ^ 2 * δ) := by
            rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [sliceBound]
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            push_cast
            nlinarith

/-! ### Master Lattice-Block Constructor from Any 1D Sub-Eigenfunction -/

/-- **Master Tower-Block Theorem:**
Given any bounded integrable sub-eigenfunction `f` (`0 ≤ f ≤ 1`, `lamC * f ≤ rowOp f` on valid states)
with `0 < f 0 0 0`, for every depth `d : ℕ` and every `0 < c < (1 / 3) * f 0 0 0`,
there exists a compact lattice block `B ⊆ [0, 1)^(d + 1)` with potential `F` satisfying
`IsLatticeBlock (2 ^ d) B F` and `ENNReal.ofReal (c * lamC ^ d) < volume B`. -/
theorem exists_rowTower_latticeBlock {f : ℝ → ℝ → ℝ → ℝ}
    (hf_bd : ∀ x t σ h, validState x t σ h → 0 ≤ f x t h ∧ f x t h ≤ 1)
    (hf_int : ∀ t' h', IntegrableOn (fun s => f s t' h') (Icc LC RC) volume)
    (hf_sub : ∀ x t σ h, validState x t σ h → lamC * f x t h ≤ rowOp f x t h)
    (d : ℕ) {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < (1 / 3) * f 0 0 0) :
    ∃ (B : Set (Fin (d + 1) → ℝ)) (F : (Fin (d + 1) → ℝ) → ℝ),
      IsLatticeBlock (2 ^ d) B F ∧ ENNReal.ofReal (c * lamC ^ d) < volume B := by
  set gap : ℝ := ((1 / 3) * f 0 0 0 - c) * lamC ^ d
  have hgap_pos : 0 < gap := mul_pos (by linarith) (pow_pos lamC_pos d)
  set D : ℝ := 10 * ((d + 1 : ℕ) : ℝ) ^ 2
  have hD_pos : 0 < D := by positivity
  set δ : ℝ := min (1 / 20) (gap / (2 * D))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgap_pos (by linarith))
  have hδ1 : δ ≤ 1 / 20 := min_le_left _ _
  have hDδ_lt : D * δ < gap := by
    have hle : δ ≤ gap / (2 * D) := min_le_right _ _
    have hmul : D * δ ≤ D * (gap / (2 * D)) := mul_le_mul_of_nonneg_left hle hD_pos.le
    have hsimp : D * (gap / (2 * D)) = gap / 2 := by field_simp [hD_pos.ne']
    linarith
  obtain ⟨F, hLB⟩ := exists_closedTrimTower_isLatticeBlock (d := d) hδ0 hδ1 validState_root
  refine ⟨inClosedTrimTower d δ 0 0 1 0, F, hLB, ?_⟩
  have hvol_full := volume_inRowTower_ge_subeigen hf_bd hf_int hf_sub d 0 0 1 0 validState_root
  have hgap_root : bFun 0 * 0 ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ bFun 0 * 0 := Or.inl (by simp; linarith)
  have hdiff := volume_inRowTower_sdiff_closedTrim_le hδ0 hδ1 d 0 0 1 0 validState_root hgap_root
  have hsub := inClosedTrimTower_subset_inRowTower d hδ0 0 0 1 0
  have hcov : volume (inRowTower d 0 0 1 0) ≤
      volume (inClosedTrimTower d δ 0 0 1 0) +
      volume (inRowTower d 0 0 1 0 \ inClosedTrimTower d δ 0 0 1 0) := by
    calc volume (inRowTower d 0 0 1 0)
        = volume (inClosedTrimTower d δ 0 0 1 0 ∪
            (inRowTower d 0 0 1 0 \ inClosedTrimTower d δ 0 0 1 0)) := by
              rw [Set.union_diff_cancel hsub]
      _ ≤ volume (inClosedTrimTower d δ 0 0 1 0) +
          volume (inRowTower d 0 0 1 0 \ inClosedTrimTower d δ 0 0 1 0) := measure_union_le _ _
  have hfin_trim : volume (inClosedTrimTower d δ 0 0 1 0) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hLB.volume_le_one ENNReal.one_lt_top)
  have hfin_diff : volume (inRowTower d 0 0 1 0 \ inClosedTrimTower d δ 0 0 1 0) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hdiff ENNReal.ofReal_lt_top)
  have hreal_full : (1 / 3) * lamC ^ d * f 0 0 0 ≤
      (volume (inClosedTrimTower d δ 0 0 1 0)).toReal + D * δ := by
    have hle1 : ENNReal.ofReal ((1 / 3) * lamC ^ d * f 0 0 0) ≤
        volume (inClosedTrimTower d δ 0 0 1 0) + ENNReal.ofReal (D * δ) :=
      hvol_full.trans (hcov.trans (add_le_add (le_refl _) hdiff))
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_trim, ENNReal.ofReal_ne_top⟩) hle1
    rw [ENNReal.toReal_ofReal (by
          exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg lamC_pos.le d))
            (hf_bd 0 0 1 0 validState_root).1),
        ENNReal.toReal_add hfin_trim ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr
  have hstrict_real : c * lamC ^ d < (volume (inClosedTrimTower d δ 0 0 1 0)).toReal := by
    have hgap_eq : (1 / 3) * lamC ^ d * f 0 0 0 - c * lamC ^ d = gap := by dsimp only [gap]; ring
    linarith
  have := (ENNReal.ofReal_lt_ofReal_iff (lt_trans (mul_pos hc_pos (pow_pos lamC_pos d)) hstrict_real)).mpr hstrict_real
  rwa [ENNReal.ofReal_toReal hfin_trim] at this

end RowMemoryBehrend
