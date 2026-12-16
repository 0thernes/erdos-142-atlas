import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import RowMemoryBehrend.Params
import RowMemoryBehrend.RowTowerGeom
import RowMemoryBehrend.RowTowerVol
import RowMemoryBehrend.ReductionCore
import RowMemoryBehrend.ChordLemma

/-!
# Mark-Region Second-Derivative Concavity & Full Sub-Eigenfunction Assembly
(`RowMemoryBehrend.MarkConcavity`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Proves:
1. Closed-form second derivative `Ψ''(b) ≤ -1/32` for the base mark integral
   `Ψ(b) = b * ∫_{loC}^{1/(2b)} baseOpFun P b s ds`;
2. Closed-form second derivative `Ψ_Δ''(b) ≤ 1/200` for the correction mark integral
   `Ψ_Δ(b) = b * ∫_{loC}^{1/(2b)} deltaOpFun P b s ds`;
3. Strict concavity `M''(t) < 0` of `M(t) = b(t) * (GHatFun W P t - lamC * H_mark W t)` on each
   of the 20 affine mark pieces `[markKnot p, markKnot (p + 1)]`, extending the 21 certified
   mark knots to all real `t ∈ [0, TC]`;
4. Exact identity `rowOp (subEigen W P) x t h = GHatFun W P (tNext x t)` on marked steps;
5. **Master Assembly (`subEigenNorm_valid`):** `lamC * subEigenNorm ≤ rowOp subEigenNorm` on
   every valid state `(x, t, σ, h)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set

/-! ### Concavity from Non-Positive Second Derivative -/

/-- If `f` is continuous on `[u, v]`, `f'` is continuous on `(u, v)`, `HasDerivAt f (f' t) t`
and `HasDerivAt f' (f'' t) t` with `f'' t ≤ 0` on `(u, v)`, and `0 ≤ f u`, `0 ≤ f v`,
then `0 ≤ f t` for every `t ∈ [u, v]`. -/
lemma nonneg_of_second_deriv_nonpos {f f' f'' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v))
    (hd1 : ∀ t ∈ Ioo u v, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Ioo u v, HasDerivAt f' (f'' t) t)
    (hneg : ∀ t ∈ Ioo u v, f'' t ≤ 0)
    (hu : 0 ≤ f u) (hv : 0 ≤ f v) :
    ∀ t ∈ Icc u v, 0 ≤ f t := by
  have hlip : ∀ t₁ t₂, u < t₁ → t₁ ≤ t₂ → t₂ < v → f' t₂ - f' t₁ ≤ 0 * (t₂ - t₁) := by
    intro t₁ t₂ ht₁ h12 ht₂
    rw [zero_mul]
    by_cases heq : t₁ = t₂
    · subst heq; simp
    have hlt : t₁ < t₂ := lt_of_le_of_ne h12 heq
    have hcont' : ContinuousOn f' (Icc t₁ t₂) := fun z hz =>
      (hd2 z ⟨lt_of_lt_of_le ht₁ hz.1, lt_of_le_of_lt hz.2 ht₂⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f' f'' hlt hcont'
      (fun z hz => hd2 z ⟨lt_trans ht₁ hz.1, lt_trans hz.2 ht₂⟩)
    have hf'' := hneg c ⟨lt_trans ht₁ hc.1, lt_trans hc.2 ht₂⟩
    have hdiff : f'' c * (t₂ - t₁) = f' t₂ - f' t₁ := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
    rw [← hdiff]
    exact mul_nonpos_of_nonpos_of_nonneg hf'' (sub_nonneg.mpr h12)
  have h := one_sided_chord_of_deriv_lip huv (le_refl 0) hcont hd1 hlip hu hv
  intro t ht
  simpa using h t ht

/-! ### Helper Derivatives for Parameter-Dependent 1D Integrals -/

private lemma hasDerivAt_integral_right_on {g : ℝ → ℝ} {a lo hi : ℝ} {φ : ℝ → ℝ} {b φ' : ℝ}
    (hφ : HasDerivAt φ φ' b)
    (hg_cont : ContinuousOn g (Icc lo hi))
    (ha_mem : a ∈ Icc lo hi) (hφ_mem : φ b ∈ Ioo lo hi) :
    HasDerivAt (fun t => ∫ s in a..(φ t), g s) (g (φ b) * φ') b := by
  have hcontAt : ContinuousAt g (φ b) := hg_cont.continuousAt (Icc_mem_nhds hφ_mem.1 hφ_mem.2)
  have hsm : StronglyMeasurableAtFilter g (nhds (φ b)) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self) (φ b) hφ_mem
  have hint : IntervalIntegrable g volume a (φ b) :=
    (hg_cont.mono (uIcc_subset_Icc ha_mem ⟨hφ_mem.1.le, hφ_mem.2.le⟩)).intervalIntegrable
  have hFTC : HasDerivAt (fun x => ∫ s in a..x, g s) (g (φ b)) (φ b) :=
    intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt
  exact hFTC.comp b hφ

private lemma hasDerivAt_integral_left_on {g : ℝ → ℝ} {c lo hi : ℝ} {φ : ℝ → ℝ} {b φ' : ℝ}
    (hφ : HasDerivAt φ φ' b)
    (hg_cont : ContinuousOn g (Icc lo hi))
    (hc_mem : c ∈ Icc lo hi) (hφ_mem : φ b ∈ Ioo lo hi) :
    HasDerivAt (fun t => ∫ s in (φ t)..c, g s) (-(g (φ b) * φ')) b := by
  have hup := (hasDerivAt_integral_right_on hφ hg_cont hc_mem hφ_mem).neg
  refine hup.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact intervalIntegral.integral_symm (f := g) (μ := volume) c (φ t)

private lemma hasDerivAt_inv_pow {k : ℕ} {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹ ^ k) (-(k : ℝ) * b⁻¹ ^ (k + 1)) b := by
  refine ((hasDerivAt_inv hb).pow k).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, inv_pow]
      field_simp [hb]; ring

/-! ### Exact Closed Form & Second Derivative of Base Mark Integral `Ψ(b)` -/

/-- Dynamic breakpoint `r_b(b) = 1 / (2 * (b - gC))`. -/
noncomputable def rbFun (b : ℝ) : ℝ := 1 / (2 * (b - gC))

lemma rbFun_bounds {b : ℝ} (hb1 : (229 : ℝ) / 200 < b) (_hb2 : b ≤ BC) :
    0 < rbFun b ∧ rbFun b < 2 / 5 ∧ rbFun b < 1 / (2 * b) := by
  unfold rbFun
  have hg := gC_bounds
  have hbg : 0 < b - gC := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

lemma hasDerivAt_rbFun {b : ℝ} (hbg : b - gC ≠ 0) :
    HasDerivAt rbFun (-2 * rbFun b ^ 2) b := by
  have h1 : HasDerivAt (fun x => 2 * (x - gC)) 2 b := by
    simpa using ((hasDerivAt_id b).sub_const gC).const_mul 2
  have h2 := h1.inv (mul_ne_zero two_ne_zero hbg)
  have heq : rbFun = fun x => (2 * (x - gC))⁻¹ := by ext x; unfold rbFun; rw [one_div]
  rw [heq]
  exact h2.congr_deriv (by field_simp [hbg])

/-- Base mark integral `Ψ(b) = b * ∫_{loC}^{1/(2b)} baseOpFun P b s ds`. -/
noncomputable def PsiBase (P : ℝ → ℝ) (b : ℝ) : ℝ :=
  b * ∫ s in loC..(1 / (2 * b)), baseOpFun P b s

/-- Exact closed form of `Ψ(b)` in terms of `H` and `F_pos(u) = (1/2)(P(u+2/3) - P(u-1/3)) + (1/4)P(-2u+2/3)`. -/
noncomputable def FposFun (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2) * (P (u + 2 / 3) - P (u - 1 / 3)) + (1 / 4) * P (-2 * u + 2 / 3)

lemma PsiBase_eq_closed {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {b : ℝ}
    (hb1 : (229 : ℝ) / 200 < b) (hb2 : b ≤ BC) :
    PsiBase P b =
      (1 / 2) * (H (2 / 3) - H (2 / 3 - b / 3)) -
      (b / 2) * (∫ s in loC..(0 : ℝ), P (gC * s + loC)) -
      (1 / 8) * (H (2 / 3) - H (-1 / 3)) +
      (b - gC) * (∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) := by
  have hB : BC < 6 / 5 := BC_bounds.2.2
  have hg := gC_bounds
  have hg_ne : gC ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := by linarith
  have hbg_pos : 0 < b - gC := by linarith
  have hrb := rbFun_bounds hb1 hb2
  have hlo0 : loC ≤ 0 := by unfold loC; norm_num
  have hbr_id : (b - gC) * rbFun b = 1 / 2 := by unfold rbFun; field_simp [hbg_pos.ne']
  -- Split `∫ loC..(1/(2b)) baseOpFun P b s` at `0` and `rbFun b`
  have hbase_cont : ContinuousOn (baseOpFun P b) (Icc loC (1 / (2 * b))) := by
    have hR := continuousOn_RstarFun hW (le_refl 0) TC_bounds.1.le
    -- Direct continuity of `baseOpFun P b` on `[loC, 1/(2b)]`
    have hA_c : Continuous (fun s => max (gC * s) (b * s - 1 / 2) + loC) :=
      ((continuous_const.mul continuous_id).max ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
    have hbg_c : Continuous (fun s => (b - gC) * s) := continuous_const.mul continuous_id
    have hU_c : Continuous (fun s => (max (gC * s) (b * s - 1 / 2) + loC) + 1 + min 0 ((b - gC) * s)) :=
      (hA_c.add continuous_const).add (continuous_const.min hbg_c)
    have hD_c : Continuous (fun s => -2 * (max (gC * s) (b * s - 1 / 2) + loC)) := continuous_const.mul hA_c
    have hE_c : Continuous (fun s => -2 * (max (gC * s) (b * s - 1 / 2) + loC) -
        2 * min (1 / 2) (max 0 ((b - gC) * s))) :=
      hD_c.sub (continuous_const.mul (continuous_const.min (continuous_const.max hbg_c)))
    have hEd : ∀ s ∈ Icc loC (1 / (2 * b)),
        (edgesReal s b).1 ∈ Icc LC RC ∧ (edgesReal s b).2.1 ∈ Icc LC RC ∧
        (edgesReal s b).2.2.1 ∈ Icc LC RC ∧ (edgesReal s b).2.2.2 ∈ Icc LC RC := by
      intro s hs
      have hsb : b * s ≤ 1 / 2 := by have := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs.2; linarith
      have he := edgesReal_bounds hb1 hb2 (le_trans (by unfold LC loC; norm_num) hs.1) hsb
      exact ⟨⟨he.1.le, le_trans he.2.1.le he.2.2.1.le⟩,
             ⟨le_trans he.1.le he.2.1.le, he.2.2.1.le⟩,
             ⟨le_trans he.2.2.2.1.le he.2.2.2.2.1, he.2.2.2.2.2.1.le⟩,
             ⟨he.2.2.2.1.le, le_trans he.2.2.2.2.1 he.2.2.2.2.2.1.le⟩⟩
    unfold baseOpFun; dsimp only [edgesReal]
    exact ContinuousOn.div_const (ContinuousOn.add
      (continuousOn_const.mul ((hW.P_cont.comp hU_c.continuousOn fun s hs => (hEd s hs).2.1).sub
        (hW.P_cont.comp hA_c.continuousOn fun s hs => (hEd s hs).1)))
      ((hW.P_cont.comp hD_c.continuousOn fun s hs => (hEd s hs).2.2.1).sub
        (hW.P_cont.comp hE_c.continuousOn fun s hs => (hEd s hs).2.2.2))) _
  have hI_split : ∫ s in loC..(1 / (2 * b)), baseOpFun P b s =
      (∫ s in loC..(0 : ℝ), baseOpFun P b s) +
      (∫ s in (0 : ℝ)..(rbFun b), baseOpFun P b s) +
      (∫ s in (rbFun b)..(1 / (2 * b)), baseOpFun P b s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hbase_cont.mono (uIcc_subset_Icc ⟨le_refl _, by linarith [hlo0, hrb.1, hrb.2.2]⟩
        ⟨hlo0, by linarith [hrb.1, hrb.2.2]⟩)).intervalIntegrable (μ := volume))
      ((hbase_cont.mono (uIcc_subset_Icc ⟨hlo0, by linarith [hrb.1, hrb.2.2]⟩
        ⟨le_trans hlo0 hrb.1.le, hrb.2.2.le⟩)).intervalIntegrable (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hbase_cont.mono (uIcc_subset_Icc ⟨le_refl _, by linarith [hlo0, hrb.1, hrb.2.2]⟩
        ⟨le_trans hlo0 hrb.1.le, hrb.2.2.le⟩)).intervalIntegrable (μ := volume))
      ((hbase_cont.mono (uIcc_subset_Icc ⟨le_trans hlo0 hrb.1.le, hrb.2.2.le⟩
        ⟨by linarith [hlo0, hrb.1, hrb.2.2], le_refl _⟩)).intervalIntegrable (μ := volume))
    linarith
  -- Piece 1: `[loC, 0]`
  have hP1 : ∫ s in loC..(0 : ℝ), baseOpFun P b s =
      (H (2 / 3) - H (2 / 3 - b / 3)) / (2 * b) - (1 / 2) * ∫ s in loC..(0 : ℝ), P (gC * s + loC) := by
    have hcongr : ∫ s in loC..(0 : ℝ), baseOpFun P b s =
        ∫ s in loC..(0 : ℝ), ((1 / 2) * P (b * s + 2 / 3) - (1 / 2) * P (gC * s + loC)) := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le hlo0] at hs; rcases hs with ⟨hs1, hs2⟩
      unfold baseOpFun edgesReal; dsimp only
      have h1 : max (gC * s) (b * s - 1 / 2) = gC * s := max_eq_left (by nlinarith only [hs2, hbg_pos])
      have h2 : min 0 ((b - gC) * s) = (b - gC) * s := min_eq_right (by nlinarith only [hs2, hbg_pos])
      have h3 : max 0 ((b - gC) * s) = 0 := max_eq_left (by nlinarith only [hs2, hbg_pos])
      rw [h1, h2, h3, min_eq_right (by norm_num)]
      have hU : gC * s + loC + 1 + (b - gC) * s = b * s + 2 / 3 := by unfold loC; ring
      rw [hU]; ring
    rw [hcongr]
    have hPU_ii : IntervalIntegrable (fun s => (1 / 2) * P (b * s + 2 / 3)) volume loC 0 := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul (hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_)
      intro s hs; rw [Set.uIcc_of_le hlo0] at hs; rcases hs with ⟨hs1, hs2⟩
      unfold LC RC loC at *; constructor <;> nlinarith only [hs1, hs2, hb1, hb2, hB]
    have hPA_ii : IntervalIntegrable (fun s => (1 / 2) * P (gC * s + loC)) volume loC 0 := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul (hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_)
      intro s hs; rw [Set.uIcc_of_le hlo0] at hs; rcases hs with ⟨hs1, hs2⟩
      unfold LC RC loC at *; constructor <;> nlinarith only [hs1, hs2, hg.1, hg.2]
    rw [intervalIntegral.integral_sub hPU_ii hPA_ii, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hU_ev : ∫ s in loC..(0 : ℝ), P (b * s + 2 / 3) = (H (2 / 3) - H (2 / 3 - b / 3)) / b := by
      have hsub := intervalIntegral.integral_comp_mul_add (f := P) (a := loC) (b := 0) hb_ne (2 / 3)
      have hlo_v : b * loC + 2 / 3 = 2 / 3 - b / 3 := by unfold loC; ring
      have hhi_v : b * (0 : ℝ) + 2 / 3 = 2 / 3 := by ring
      rw [hlo_v, hhi_v, hW.integral_P _ _ (by unfold LC; linarith) (by unfold RC; linarith)
        (by unfold LC; norm_num) (by unfold RC; norm_num)] at hsub
      rw [show (∫ s in loC..(0 : ℝ), P (b * s + 2 / 3)) = b⁻¹ * (H (2 / 3) - H (2 / 3 - b / 3)) by
        simpa [smul_eq_mul] using hsub]
      ring
    rw [hU_ev]; ring
  -- Piece 2 + Piece 3: on `[0, rbFun b]` and `[rbFun b, 1/(2b)]`
  have hE_all : ∫ s in (0 : ℝ)..(1 / (2 * b)), P (-2 * b * s + 2 / 3) = (H (2 / 3) - H (-1 / 3)) / (2 * b) := by
    have h2b_ne : -2 * b ≠ 0 := by linarith
    have hsub := intervalIntegral.integral_comp_mul_add (f := P) (a := 0) (b := 1 / (2 * b)) h2b_ne (2 / 3)
    have hlo_v : -2 * b * (0 : ℝ) + 2 / 3 = 2 / 3 := by ring
    have hhi_v : -2 * b * (1 / (2 * b)) + 2 / 3 = -1 / 3 := by field_simp [hb_ne]; ring
    rw [hlo_v, hhi_v, hW.integral_P _ _ (by unfold LC; norm_num) (by unfold RC; norm_num)
      (by unfold LC; norm_num) (by unfold RC; norm_num)] at hsub
    rw [show (∫ s in (0 : ℝ)..(1 / (2 * b)), P (-2 * b * s + 2 / 3)) = (-2 * b)⁻¹ * (H (-1 / 3) - H (2 / 3)) by
      simpa [smul_eq_mul] using hsub]
    field_simp [hb_ne]; ring
  have hP2 : ∫ s in (0 : ℝ)..(rbFun b), baseOpFun P b s =
      (∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) - (1 / 4) * ∫ s in (0 : ℝ)..(rbFun b), P (-2 * b * s + 2 / 3) := by
    have hcongr : ∫ s in (0 : ℝ)..(rbFun b), baseOpFun P b s =
        ∫ s in (0 : ℝ)..(rbFun b), (FposFun P (gC * s) - (1 / 4) * P (-2 * b * s + 2 / 3)) := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le hrb.1.le] at hs; rcases hs with ⟨hs1, hs2⟩
      unfold baseOpFun edgesReal FposFun; dsimp only
      have h1 : max (gC * s) (b * s - 1 / 2) = gC * s := max_eq_left (by nlinarith only [hs2, hbg_pos, hbr_id])
      have h2 : min 0 ((b - gC) * s) = 0 := min_eq_left (by nlinarith only [hs1, hbg_pos])
      have h3 : max 0 ((b - gC) * s) = (b - gC) * s := max_eq_right (by nlinarith only [hs1, hbg_pos])
      have h4 : min (1 / 2) ((b - gC) * s) = (b - gC) * s := min_eq_right (by nlinarith only [hs2, hbg_pos, hbr_id])
      rw [h1, h2, h3, h4]; unfold loC; ring
    rw [hcongr]
    have hFp_ii : IntervalIntegrable (fun s => FposFun P (gC * s)) volume 0 (rbFun b) := by
      apply ContinuousOn.intervalIntegrable; unfold FposFun
      refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)) (continuousOn_const.mul ?_)
      · exact hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
          fun s hs => by rw [Set.uIcc_of_le hrb.1.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC; constructor <;> nlinarith only [hs1, hs2, hrb.2.1, hg.1, hg.2]
      · exact hW.P_cont.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          fun s hs => by rw [Set.uIcc_of_le hrb.1.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC; constructor <;> nlinarith only [hs1, hs2, hrb.2.1, hg.1, hg.2]
      · exact hW.P_cont.comp ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const).continuousOn
          fun s hs => by rw [Set.uIcc_of_le hrb.1.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC; constructor <;> nlinarith only [hs1, hs2, hrb.2.1, hg.1, hg.2]
    have hPE_ii : IntervalIntegrable (fun s => (1 / 4) * P (-2 * b * s + 2 / 3)) volume 0 (rbFun b) := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul (hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_)
      intro s hs; rw [Set.uIcc_of_le hrb.1.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC
      have hs_hi : b * s ≤ 1 / 2 := by
        have h1 := le_trans hs2 hrb.2.2.le
        have h2 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp h1; linarith
      constructor <;> nlinarith only [hs1, hs_hi, hb1]
    rw [intervalIntegral.integral_sub hFp_ii hPE_ii, intervalIntegral.integral_const_mul]
  have hP3 : ∫ s in (rbFun b)..(1 / (2 * b)), baseOpFun P b s =
      -(gC / b) * (∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) -
      (1 / 4) * ∫ s in (rbFun b)..(1 / (2 * b)), P (-2 * b * s + 2 / 3) := by
    have hcongr : ∫ s in (rbFun b)..(1 / (2 * b)), baseOpFun P b s =
        ∫ s in (rbFun b)..(1 / (2 * b)), (FposFun P (b * s - 1 / 2) - (1 / 4) * P (-2 * b * s + 2 / 3)) := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le hrb.2.2.le] at hs; rcases hs with ⟨hs1, hs2⟩
      unfold baseOpFun edgesReal FposFun; dsimp only
      have h1 : max (gC * s) (b * s - 1 / 2) = b * s - 1 / 2 := max_eq_right (by nlinarith only [hs1, hbg_pos, hbr_id])
      have h2 : min 0 ((b - gC) * s) = 0 := min_eq_left (by nlinarith only [hs1, hrb.1, hbg_pos])
      have h3 : max 0 ((b - gC) * s) = (b - gC) * s := max_eq_right (by nlinarith only [hs1, hrb.1, hbg_pos])
      have h4 : min (1 / 2) ((b - gC) * s) = 1 / 2 := min_eq_left (by nlinarith only [hs1, hbg_pos, hbr_id])
      rw [h1, h2, h3, h4]; unfold loC; ring
    rw [hcongr]
    have hFp_ii : IntervalIntegrable (fun s => FposFun P (b * s - 1 / 2)) volume (rbFun b) (1 / (2 * b)) := by
      apply ContinuousOn.intervalIntegrable; unfold FposFun
      have hbd : ∀ s ∈ uIcc (rbFun b) (1 / (2 * b)), gC * rbFun b ≤ b * s - 1 / 2 ∧ b * s - 1 / 2 ≤ 0 := by
        intro s hs; rw [Set.uIcc_of_le hrb.2.2.le] at hs; rcases hs with ⟨hs1, hs2⟩
        have hhi : b * s ≤ 1 / 2 := by have h1 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs2; linarith
        constructor <;> nlinarith only [hs1, hhi, hb1, hbr_id]
      refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)) (continuousOn_const.mul ?_)
      · exact hW.P_cont.comp (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const).continuousOn
          fun s hs => by obtain ⟨hl, hr⟩ := hbd s hs; unfold LC RC; constructor <;> nlinarith only [hl, hr, hrb.1, hrb.2.1, hg.1, hg.2]
      · exact hW.P_cont.comp (((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const).continuousOn
          fun s hs => by obtain ⟨hl, hr⟩ := hbd s hs; unfold LC RC; constructor <;> nlinarith only [hl, hr, hrb.1, hrb.2.1, hg.1, hg.2]
      · exact hW.P_cont.comp ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const).continuousOn
          fun s hs => by obtain ⟨hl, hr⟩ := hbd s hs; unfold LC RC; constructor <;> nlinarith only [hl, hr, hrb.1, hrb.2.1, hg.1, hg.2]
    have hPE_ii : IntervalIntegrable (fun s => (1 / 4) * P (-2 * b * s + 2 / 3)) volume (rbFun b) (1 / (2 * b)) := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul (hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_)
      intro s hs; rw [Set.uIcc_of_le hrb.2.2.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC
      have hhi : b * s ≤ 1 / 2 := by have h1 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs2; linarith
      constructor <;> nlinarith only [hs1, hrb.1, hhi, hb1]
    rw [intervalIntegral.integral_sub hFp_ii hPE_ii, intervalIntegral.integral_const_mul]
    have hsub1 := intervalIntegral.integral_comp_mul_sub (f := FposFun P) (a := rbFun b) (b := 1 / (2 * b)) hb_ne (1 / 2)
    have hsub2 := intervalIntegral.integral_comp_mul_left (f := FposFun P) (a := 0) (b := rbFun b) (c := gC) hg_ne
    have hlo_v : b * rbFun b - 1 / 2 = gC * rbFun b := by linarith
    have hhi_v : b * (1 / (2 * b)) - 1 / 2 = 0 := by field_simp [hb_ne]; ring
    rw [hlo_v, hhi_v, intervalIntegral.integral_symm 0 (gC * rbFun b)] at hsub1
    have h2' : ∫ x in (0 : ℝ)..(gC * rbFun b), FposFun P x = gC * ∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s) := by
      rw [mul_zero] at hsub2
      have h := congrArg (gC * ·) hsub2
      simp only [smul_eq_mul] at h
      field_simp [hg_ne] at h
      linarith
    have h1' : ∫ s in (rbFun b)..(1 / (2 * b)), FposFun P (b * s - 1 / 2) =
        -(gC / b) * ∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s) := by
      simp only [smul_eq_mul] at hsub1
      rw [hsub1, mul_neg, h2']; ring
    rw [h1']
  have hE_split : (∫ s in (0 : ℝ)..(rbFun b), P (-2 * b * s + 2 / 3)) +
      (∫ s in (rbFun b)..(1 / (2 * b)), P (-2 * b * s + 2 / 3)) = (H (2 / 3) - H (-1 / 3)) / (2 * b) := by
    rw [← hE_all]
    exact intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable (hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        fun s hs => by rw [Set.uIcc_of_le hrb.1.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC
                       have hhi : b * s ≤ 1 / 2 := by have h1 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp (le_trans hs2 hrb.2.2.le); linarith
                       constructor <;> nlinarith only [hs1, hhi, hb1]))
      (ContinuousOn.intervalIntegrable (hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        fun s hs => by rw [Set.uIcc_of_le hrb.2.2.le] at hs; rcases hs with ⟨hs1, hs2⟩; unfold LC RC
                       have hhi : b * s ≤ 1 / 2 := by have h1 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs2; linarith
                       constructor <;> nlinarith only [hs1, hrb.1, hhi, hb1]))
  unfold PsiBase
  rw [hI_split, hP1, hP2, hP3]
  have halg : b * (((H (2 / 3) - H (2 / 3 - b / 3)) / (2 * b) - (1 / 2) * ∫ s in loC..(0 : ℝ), P (gC * s + loC)) +
      ((∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) - (1 / 4) * ∫ s in (0 : ℝ)..(rbFun b), P (-2 * b * s + 2 / 3)) +
      (-(gC / b) * (∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) - (1 / 4) * ∫ s in (rbFun b)..(1 / (2 * b)), P (-2 * b * s + 2 / 3))) =
      (1 / 2) * (H (2 / 3) - H (2 / 3 - b / 3)) - (b / 2) * (∫ s in loC..(0 : ℝ), P (gC * s + loC)) -
      (b / 4) * ((∫ s in (0 : ℝ)..(rbFun b), P (-2 * b * s + 2 / 3)) + (∫ s in (rbFun b)..(1 / (2 * b)), P (-2 * b * s + 2 / 3))) +
      (b - gC) * (∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) := by
    field_simp [hb_ne]; ring
  rw [halg, hE_split]
  field_simp [hb_ne]; ring

/-- **Exact Closed-Form Second Derivative of `Ψ(b)`:**
For all `b ∈ (229/200, BC)`: `Ψ''(b) = -(1/18) W(2/3 - b/3) + (-gC) * rbFun(b)^3 * W(gC * rbFun(b) - 1/3) < -1/32`. -/
theorem PsiBase_second_deriv {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) :
    ∃ Psi' Psi'' : ℝ → ℝ,
      (∀ b ∈ Ioo ((229 : ℝ) / 200) BC, HasDerivAt (PsiBase P) (Psi' b) b) ∧
      (∀ b ∈ Ioo ((229 : ℝ) / 200) BC, HasDerivAt Psi' (Psi'' b) b) ∧
      (∀ b ∈ Ioo ((229 : ℝ) / 200) BC, Psi'' b ≤ -(1 : ℝ) / 32) := by
  let C1 : ℝ := ∫ s in loC..(0 : ℝ), P (gC * s + loC)
  let Psi' : ℝ → ℝ := fun b =>
    (1 / 6) * P (2 / 3 - b / 3) - C1 / 2 +
    (∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) - rbFun b * FposFun P (gC * rbFun b)
  let Psi'' : ℝ → ℝ := fun b =>
    -(1 / 18) * W (2 / 3 - b / 3) + (-gC) * rbFun b ^ 3 * W (gC * rbFun b - 1 / 3)
  refine ⟨Psi', Psi'', ?_, ?_, ?_⟩
  · intro b hb
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hbg_ne : b - gC ≠ 0 := by linarith [hb.1]
    have hrb := rbFun_bounds hb.1 hb.2.le
    have hH_d : HasDerivAt (fun x => (1 / 2) * (H (2 / 3) - H (2 / 3 - x / 3)))
        ((1 / 6) * P (2 / 3 - b / 3)) b := by
      have harg : HasDerivAt (fun x : ℝ => 2 / 3 - x / 3) (-1 / 3) b :=
        ((hasDerivAt_const b (2 / 3 : ℝ)).sub ((hasDerivAt_id b).div_const 3)).congr_deriv (by ring)
      have hHP : HasDerivAt H (P (2 / 3 - b / 3)) (2 / 3 - b / 3) := by
        have hI : ∀ z ∈ Ioo LC RC, H z = H LC + ∫ s in LC..z, P s := fun z hz => by
          rw [hW.integral_P LC z (le_refl _) (by unfold LC RC; norm_num) hz.1.le hz.2.le]; ring
        have hy1 : LC < 2 / 3 - b / 3 := by unfold LC; linarith [hb.2, hB]
        have hy2 : 2 / 3 - b / 3 < RC := by unfold RC; linarith [hb.1]
        have hd := ((hasDerivAt_integral_right_on (hasDerivAt_id (2 / 3 - b / 3)) hW.P_cont
          ⟨le_refl _, by unfold LC RC; norm_num⟩ ⟨hy1, hy2⟩).congr_deriv (by ring)).const_add (H LC)
        exact hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds hy1 hy2) fun z hz => hI z hz)
      have hHc : HasDerivAt (fun x => H (2 / 3 - x / 3)) (P (2 / 3 - b / 3) * (-1 / 3)) b := hHP.comp b harg
      exact (((hasDerivAt_const b (H (2 / 3))).sub hHc).const_mul (1 / 2)).congr_deriv (by ring)
    have hF_int_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(rbFun x), FposFun P (gC * s))
        (FposFun P (gC * rbFun b) * (-2 * rbFun b ^ 2)) b := by
      have hrb_d := hasDerivAt_rbFun hbg_ne
      have hI_cont : ContinuousOn (fun s => FposFun P (gC * s)) (Icc (-1 / 2) (9 / 20)) := by
        unfold FposFun
        refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)) (continuousOn_const.mul ?_)
        · exact hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
            fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2]
        · exact hW.P_cont.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
            fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2]
        · exact hW.P_cont.comp ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const).continuousOn
            fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2]
      exact hasDerivAt_integral_right_on hrb_d hI_cont ⟨by norm_num, by norm_num⟩ ⟨by linarith [hrb.1], by linarith [hrb.2.1]⟩
    have hprod_d : HasDerivAt (fun x => (x - gC) * ∫ s in (0 : ℝ)..(rbFun x), FposFun P (gC * s))
        ((∫ s in (0 : ℝ)..(rbFun b), FposFun P (gC * s)) - rbFun b * FposFun P (gC * rbFun b)) b := by
      have h1 := ((hasDerivAt_id b).sub_const gC).mul hF_int_d
      have hbr : (b - gC) * rbFun b = 1 / 2 := by unfold rbFun; field_simp [hbg_ne]
      exact h1.congr_deriv (by rw [id_eq]; linear_combination -2 * rbFun b * FposFun P (gC * rbFun b) * hbr)
    have hfull_d : HasDerivAt (fun x =>
        (1 / 2) * (H (2 / 3) - H (2 / 3 - x / 3)) - (x / 2) * C1 -
        (1 / 8) * (H (2 / 3) - H (-1 / 3)) + (x - gC) * ∫ s in (0 : ℝ)..(rbFun x), FposFun P (gC * s))
        (Psi' b) b := by
      have hlin := ((hasDerivAt_id b).div_const 2).mul_const C1
      exact (((hH_d.sub hlin).sub_const _).add hprod_d).congr_deriv (by dsimp only [Psi']; ring)
    refine hfull_d.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with x hx
    exact PsiBase_eq_closed hW hx.1 hx.2.le
  · intro b hb
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hbg_ne : b - gC ≠ 0 := by linarith [hb.1]
    have hrb := rbFun_bounds hb.1 hb.2.le
    have hrb_d := hasDerivAt_rbFun hbg_ne
    have hP1_d : HasDerivAt (fun x => (1 / 6) * P (2 / 3 - x / 3) - C1 / 2)
        (-(1 / 18) * W (2 / 3 - b / 3)) b := by
      have harg : HasDerivAt (fun x : ℝ => 2 / 3 - x / 3) (-1 / 3) b :=
        ((hasDerivAt_const b (2 / 3 : ℝ)).sub ((hasDerivAt_id b).div_const 3)).congr_deriv (by ring)
      have hPd := (hasDerivAt_P hW (by unfold LC; linarith [hb.2, hB]) (by unfold RC; linarith [hb.1])).comp b harg
      exact ((hPd.const_mul (1 / 6)).sub_const (C1 / 2)).congr_deriv (by ring)
    have hI_cont : ContinuousOn (fun s => FposFun P (gC * s)) (Icc (-1 / 2) (9 / 20)) := by
      unfold FposFun
      refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)) (continuousOn_const.mul ?_)
      · exact hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
          fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2]
      · exact hW.P_cont.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2]
      · exact hW.P_cont.comp ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const).continuousOn
          fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2]
    have hInt_d : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(rbFun x), FposFun P (gC * s))
        (FposFun P (gC * rbFun b) * (-2 * rbFun b ^ 2)) b :=
      hasDerivAt_integral_right_on hrb_d hI_cont ⟨by norm_num, by norm_num⟩ ⟨by linarith [hrb.1], by linarith [hrb.2.1]⟩
    -- Derivative of `FposFun P (gC * rbFun x)` — using `W(g*r_b + 2/3) = 1` and `W(-2*g*r_b + 2/3) = 1`!
    have hW_u1 : W (gC * rbFun b + 2 / 3) = 1 :=
      hW.W_eq_one _ ⟨by linarith [mCutC_bounds.2.1, show gC * rbFun b > -1 / 10 by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]],
                     by unfold RC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
    have hW_u2 : W (-2 * (gC * rbFun b) + 2 / 3) = 1 :=
      hW.W_eq_one _ ⟨by linarith [mCutC_bounds.2.1, show -2 * (gC * rbFun b) > 0 by nlinarith only [hg.1, hg.2, hrb.1]],
                     by unfold RC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
    have hFpos_d : HasDerivAt (fun x => FposFun P (gC * rbFun x))
        ((-(1 / 2) * W (gC * rbFun b - 1 / 3)) * (gC * (-2 * rbFun b ^ 2))) b := by
      have harg := hrb_d.const_mul gC
      have hu1 : HasDerivAt (fun x => P (gC * rbFun x + 2 / 3))
          (W (gC * rbFun b + 2 / 3) * (gC * (-2 * rbFun b ^ 2))) b :=
        (hasDerivAt_P hW (by unfold LC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])
          (by unfold RC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])).comp b (harg.add_const (2 / 3))
      have hu2 : HasDerivAt (fun x => P (gC * rbFun x - 1 / 3))
          (W (gC * rbFun b - 1 / 3) * (gC * (-2 * rbFun b ^ 2))) b :=
        (hasDerivAt_P hW (by unfold LC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])
          (by unfold RC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])).comp b (harg.sub_const (1 / 3))
      have hu3 : HasDerivAt (fun x => P (-2 * (gC * rbFun x) + 2 / 3))
          (W (-2 * (gC * rbFun b) + 2 / 3) * (-2 * (gC * (-2 * rbFun b ^ 2)))) b :=
        (hasDerivAt_P hW (by unfold LC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])
          (by unfold RC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])).comp b ((harg.const_mul (-2)).add_const (2 / 3))
      unfold FposFun
      exact (((hu1.sub hu2).const_mul (1 / 2)).add (hu3.const_mul (1 / 4))).congr_deriv (by rw [hW_u1, hW_u2]; ring)
    have hsub_d := hInt_d.sub (hrb_d.mul hFpos_d)
    exact ((hP1_d.add hsub_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Psi', Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)).congr_deriv (by dsimp only [Psi'']; ring)
  · intro b hb
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hrb := rbFun_bounds hb.1 hb.2.le
    have hW1 : (4 : ℝ) / 5 ≤ W (2 / 3 - b / 3) := by
      have hmc := mark_concavity_params.2.1; unfold hiC at hmc
      exact hW.W_ge_45 _ ⟨by linarith [hmc, hb.2], by unfold RC; linarith [hb.1]⟩
    have hW2 : 0 ≤ W (gC * rbFun b - 1 / 3) ∧ W (gC * rbFun b - 1 / 3) ≤ 1 := by
      have h := hW.W_bounds (gC * rbFun b - 1 / 3) ⟨by unfold LC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1],
                               by unfold RC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
      exact ⟨by linarith [h.1], h.2⟩
    have hrb3 : rbFun b ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hrb.1.le hrb.2.1.le 3
    have hterm2 : (-gC) * rbFun b ^ 3 * W (gC * rbFun b - 1 / 3) ≤ (17 / 100) * (2 / 5) ^ 3 := by
      have h1 : (-gC) * rbFun b ^ 3 ≤ (17 / 100) * (2 / 5) ^ 3 := by
        have hpos : 0 < -gC := by linarith
        nlinarith only [hg.1, hrb3, hpos, pow_nonneg hrb.1.le 3]
      nlinarith only [h1, hW2.1, hW2.2, hg.2, pow_nonneg hrb.1.le 3]
    dsimp only [Psi'']
    linarith [mark_concavity_params.2.2.1]

/-! ### Exact Closed Form & Second Derivative Bound `Ψ_Δ''(b) ≤ 1/200` -/

/-- Shifted sensitivity primitive `F_0(s) = FFun P s - FFun P rC` (vanishes at `rC`, `|F_0| ≤ 4/10` on `[LC, rC]`). -/
noncomputable def F0Fun (P : ℝ → ℝ) (s : ℝ) : ℝ := FFun P s - FFun P rC

lemma F0Fun_at_rC (P : ℝ → ℝ) : F0Fun P rC = 0 := sub_self _

lemma F0Fun_abs_le {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {s : ℝ}
    (hs1 : LC ≤ s) (hs2 : s ≤ rC) : |F0Fun P s| ≤ 4 / 10 := by
  unfold F0Fun
  have h := abs_FFun_sub_le hW (u := s) (v := rC) hs1 (by unfold LC rC; norm_num)
  rw [min_self, min_eq_left hs2] at h
  rw [abs_sub_comm (FFun P s) (FFun P rC)]
  have hlen : |rC - s| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs2)]
    unfold LC at hs1; linarith [rC_bounds.2]
  nlinarith only [h, hlen]

/-- Correction mark integral `Ψ_Δ(b) = b * ∫_{loC}^{1/(2b)} deltaOpFun P b s ds`. -/
noncomputable def PsiDelta (P : ℝ → ℝ) (b : ℝ) : ℝ :=
  b * ∫ s in loC..(1 / (2 * b)), deltaOpFun P b s

set_option maxHeartbeats 800000 in
/-- Exact closed form of `Ψ_Δ(b)` as a sum of 7 elementary parameter-dependent pieces. -/
lemma PsiDelta_eq_closed {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {b : ℝ}
    (hb1 : (229 : ℝ) / 200 < b) (hb2 : b ≤ BC) :
    PsiDelta P b =
      (κC / 2) * (
        (1 / b) * (∫ v in (2 / 3 - b / 3)..rC, (v - 2 / 3) * F0Fun P v)
        - (b * (∫ s in loC..(rbFun b), s * F0Fun P (gC * s + loC))
           + (1 / b) * (∫ u in (gC * rbFun b)..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC)))
        + (1 / (4 * b)) * (∫ v in loC..rC, (2 / 3 - v) * F0Fun P v))
      - κC ^ 2 * (
        (1 / 2) * (b * (∫ s in loC..(rbFun b), quadIntReal (gC * s + loC) * s ^ 2)
                   + (1 / b ^ 2) * (∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2))
        + (1 / (8 * b ^ 2)) * (∫ v in loC..rC, quadIntReal v * (2 / 3 - v) ^ 2)
        + (b * χNegC / 81 + χPosC / (24 * b ^ 2))
        + mMixC * (b / 18 + 1 / (8 * b))) := by
  have hB : BC < 6 / 5 := BC_bounds.2.2
  have hg := gC_bounds
  have hb_pos : 0 < b := by linarith
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hbg_pos : 0 < b - gC := by linarith
  have hrb := rbFun_bounds hb1 hb2
  have hbr_id : (b - gC) * rbFun b = 1 / 2 := by unfold rbFun; field_simp [hbg_pos.ne']
  set cut : ℝ := (2 / 3 - rC) / b
  have hcut_pos : 0 < cut := div_pos (by linarith [rC_bounds.2]) hb_pos
  have hcut_order : loC < -cut ∧ -cut < 0 ∧ (0 : ℝ) < cut / 2 ∧ cut / 2 < rbFun b ∧ rbFun b < 1 / (2 * b) := by
    refine ⟨?_, by linarith, by linarith, ?_, hrb.2.2⟩
    · unfold loC cut; rw [neg_div, lt_neg, div_lt_iff₀ hb_pos]; linarith [rC_bounds.1]
    · dsimp only [cut]; unfold rbFun
      rw [div_div, div_lt_div_iff₀ (by linarith) (by linarith)]
      have h1 : (2 / 3 - rC) * (b - gC) < b / 2 := by
        have hr := rC_bounds; nlinarith
      linarith
  have hF0_cont : ContinuousOn (F0Fun P) (Icc LC RC) := by
    unfold F0Fun FFun
    refine (ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.div_const ?_ _) ?_) _).sub continuousOn_const
    · exact hW.P_cont.comp ((continuous_const.mul (continuous_id.min continuous_const)).add continuous_const).continuousOn
        fun s hs => A_box_sub_Icc (gs_lo_in_A_box (le_min hs.1 (by unfold LC rC; norm_num)) (min_le_right _ _))
    · exact (continuous_const.mul (((continuous_const.mul ((continuous_id.min continuous_const).pow 2)).div_const _).add
        ((continuous_const.mul ((continuous_id.min continuous_const).pow 3)).div_const _))).continuousOn
  have hq_cont : Continuous quadIntReal := by
    unfold quadIntReal
    exact (continuous_const.mul (continuous_const.sub continuous_id)).add
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).div_const _)
  -- Rewrite `deltaOpFun P b s` term-by-term using `F0Fun` and integrate each of the 7 terms on `[loC, 1/(2b)]`!
  have hEd_cont : ∀ s ∈ Icc loC (1 / (2 * b)),
      (edgesReal s b).1 ∈ Icc LC RC ∧ (edgesReal s b).2.1 ∈ Icc LC RC ∧
      (edgesReal s b).2.2.2 ∈ Icc LC RC := by
    intro s hs
    have hsb : b * s ≤ 1 / 2 := by have := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs.2; linarith
    have he := edgesReal_bounds hb1 hb2 (le_trans (by unfold LC loC; norm_num) hs.1) hsb
    exact ⟨⟨he.1.le, le_trans he.2.1.le he.2.2.1.le⟩,
           ⟨le_trans he.1.le he.2.1.le, he.2.2.1.le⟩,
           ⟨he.2.2.2.1.le, le_trans he.2.2.2.2.1 he.2.2.2.2.2.1.le⟩⟩
  let fTU : ℝ → ℝ := fun s => s * F0Fun P (edgesReal s b).2.1
  let fTA : ℝ → ℝ := fun s => s * F0Fun P (edgesReal s b).1
  let fTE : ℝ → ℝ := fun s => s * F0Fun P (min rC (edgesReal s b).2.2.2)
  let fQA : ℝ → ℝ := fun s => quadIntReal (edgesReal s b).1 * s ^ 2
  let fQE : ℝ → ℝ := fun s => quadIntReal (min rC (edgesReal s b).2.2.2) * s ^ 2
  let fChi : ℝ → ℝ := fun s => (if 0 < s then χPosC else χNegC) * s ^ 2
  let fMix : ℝ → ℝ := fun s => mMixC * |s|
  have hdelta_eq : ∀ s, deltaOpFun P b s =
      (κC / 2) * (fTU s - fTA s + fTE s) - κC ^ 2 * (fQA s / 2 + fQE s + fChi s + fMix s) := by
    intro s; unfold deltaOpFun; dsimp only [fTU, fTA, fTE, fQA, fQE, fChi, fMix, F0Fun]
    rcases edgesReal s b with ⟨A, U, D, E⟩; ring
  -- Helper continuity for edges
  have hA_c : Continuous (fun s => (edgesReal s b).1) := by
    unfold edgesReal; dsimp only; fun_prop
  have hU_c : Continuous (fun s => (edgesReal s b).2.1) := by
    unfold edgesReal; dsimp only; fun_prop
  have hE_c : Continuous (fun s => (edgesReal s b).2.2.2) := by
    unfold edgesReal; dsimp only; fun_prop
  have hE0_c : Continuous (fun s => min rC (edgesReal s b).2.2.2) := continuous_const.min hE_c
  have hlo_hi : loC ≤ 1 / (2 * b) := by linarith [hcut_order.1, hcut_order.2.1, hcut_order.2.2.1, hcut_order.2.2.2.1, hcut_order.2.2.2.2]
  have hii_TU : IntervalIntegrable fTU volume loC (1 / (2 * b)) :=
    (continuousOn_id.mul (hF0_cont.comp hU_c.continuousOn fun s hs => (hEd_cont s (by rwa [Set.uIcc_of_le hlo_hi] at hs)).2.1)).intervalIntegrable
  have hii_TA : IntervalIntegrable fTA volume loC (1 / (2 * b)) :=
    (continuousOn_id.mul (hF0_cont.comp hA_c.continuousOn fun s hs => (hEd_cont s (by rwa [Set.uIcc_of_le hlo_hi] at hs)).1)).intervalIntegrable
  have hii_TE : IntervalIntegrable fTE volume loC (1 / (2 * b)) :=
    (continuousOn_id.mul (hF0_cont.comp hE0_c.continuousOn fun s hs => by
      have h := (hEd_cont s (by rwa [Set.uIcc_of_le hlo_hi] at hs)).2.2
      exact ⟨le_min (by unfold LC rC; norm_num) h.1, le_trans (min_le_left _ _) (by unfold rC RC; norm_num)⟩)).intervalIntegrable
  have hii_QA : IntervalIntegrable (fun s => fQA s / 2) volume loC (1 / (2 * b)) :=
    (((hq_cont.comp hA_c).mul (continuous_pow 2)).div_const 2).intervalIntegrable _ _
  have hii_QE : IntervalIntegrable fQE volume loC (1 / (2 * b)) :=
    ((hq_cont.comp hE0_c).mul (continuous_pow 2)).intervalIntegrable _ _
  have hii_Chi : IntervalIntegrable fChi volume loC (1 / (2 * b)) := by
    have h1 : IntervalIntegrable fChi volume loC 0 := by
      have hcongr : EqOn fChi (fun s => χNegC * s ^ 2) (Icc loC 0) := fun s hs => by
        dsimp only [fChi]; rw [if_neg (not_lt.mpr hs.2)]
      exact ((continuous_const.mul (continuous_pow 2)).continuousOn.congr hcongr).intervalIntegrable_of_Icc (by unfold loC; norm_num)
    have h2 : IntervalIntegrable fChi volume 0 (1 / (2 * b)) := by
      have hcongr : ∀ s ∈ Ioc (0 : ℝ) (1 / (2 * b)), fChi s = χPosC * s ^ 2 := fun s hs => by
        dsimp only [fChi]; rw [if_pos hs.1]
      have hpos_i : IntervalIntegrable (fun s => χPosC * s ^ 2) volume 0 (1 / (2 * b)) :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hpos_i ⊢
      exact hpos_i.congr_fun (fun s hs => (hcongr s hs).symm) measurableSet_Ioc
    exact h1.trans h2
  have hii_Mix : IntervalIntegrable fMix volume loC (1 / (2 * b)) :=
    (continuous_const.mul continuous_abs).intervalIntegrable _ _
  -- Evaluate each of the 7 integrals!
  have hmem_mcut : -cut ∈ uIcc loC (1 / (2 * b)) :=
    Set.mem_uIcc_of_le hcut_order.1.le (by linarith [hcut_order.2.1, hcut_order.2.2.1, hcut_order.2.2.2.1, hcut_order.2.2.2.2])
  have hmem_rb : rbFun b ∈ uIcc loC (1 / (2 * b)) :=
    Set.mem_uIcc_of_le (by unfold loC; linarith [hrb.1]) hrb.2.2.le
  have hmem_cut2 : cut / 2 ∈ uIcc loC (1 / (2 * b)) :=
    Set.mem_uIcc_of_le (by linarith [hcut_order.1, hcut_order.2.1, hcut_order.2.2.1]) (by linarith [hcut_order.2.2.2.1, hrb.2.2])
  have hmem_zero : (0 : ℝ) ∈ uIcc loC (1 / (2 * b)) :=
    Set.mem_uIcc_of_le (by unfold loC; norm_num) (by positivity)
  -- 1. `fTU`
  have hI_TU : b * ∫ s in loC..(1 / (2 * b)), fTU s =
      (1 / b) * ∫ v in (2 / 3 - b / 3)..rC, (v - 2 / 3) * F0Fun P v := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_TU.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_mcut))
      (hii_TU.mono_set (uIcc_subset_uIcc hmem_mcut right_mem_uIcc))
    have hzero : ∫ s in (-cut)..(1 / (2 * b)), fTU s = 0 := by
      have h0 : ∀ s ∈ uIcc (-cut) (1 / (2 * b)), fTU s = 0 := by
        intro s hs; rw [Set.uIcc_of_le (by linarith [hcut_order.2.1, hcut_order.2.2.1, hcut_order.2.2.2.1, hcut_order.2.2.2.2])] at hs
        rcases hs with ⟨hs1, hs2⟩
        have hU_ge : rC ≤ (edgesReal s b).2.1 := by
          unfold edgesReal; dsimp only
          by_cases hs0 : s ≤ 0
          · have h1 : max (gC * s) (b * s - 1 / 2) = gC * s := max_eq_left (by nlinarith only [hs0, hbg_pos])
            have h2 : min 0 ((b - gC) * s) = (b - gC) * s := min_eq_right (by nlinarith only [hs0, hbg_pos])
            rw [h1, h2]; unfold loC; dsimp only [cut] at hs1
            have h3 : -(2 / 3 - rC) ≤ b * s := by rw [neg_le, le_div_iff₀ hb_pos] at hs1; linarith
            linarith
          · have hs_pos : 0 < s := lt_of_not_ge hs0
            have h1 : gC * s + loC ≤ max (gC * s) (b * s - 1 / 2) + loC := add_le_add (le_max_left _ _) (le_refl _)
            have h2 : min 0 ((b - gC) * s) = 0 := min_eq_left (by nlinarith only [hs_pos, hbg_pos])
            rw [h2]; unfold loC at h1 ⊢
            have hsb : b * s ≤ 1 / 2 := by have h3 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs2; linarith
            have hgs : gC * s > -1 / 10 := by nlinarith only [hs_pos, hsb, hb1, hg.1, hg.2]
            linarith [rC_bounds.2]
        dsimp only [fTU, F0Fun]; unfold FFun; rw [min_eq_right hU_ge, min_self, sub_self, mul_zero]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hleft : ∫ s in loC..(-cut), fTU s = (1 / b ^ 2) * ∫ v in (2 / 3 - b / 3)..rC, (v - 2 / 3) * F0Fun P v := by
      have hcongr : ∫ s in loC..(-cut), fTU s = ∫ s in loC..(-cut), s * F0Fun P (b * s + 2 / 3) := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le hcut_order.1.le] at hs; rcases hs with ⟨hs1, hs2⟩
        have hs0 : s ≤ 0 := le_trans hs2 hcut_order.2.1.le
        dsimp only [fTU]; unfold edgesReal; dsimp only
        have h1 : max (gC * s) (b * s - 1 / 2) = gC * s := max_eq_left (by nlinarith only [hs0, hbg_pos])
        have h2 : min 0 ((b - gC) * s) = (b - gC) * s := min_eq_right (by nlinarith only [hs0, hbg_pos])
        rw [h1, h2]; congr 2; unfold loC; ring
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_add (f := fun v => ((v - 2 / 3) / b) * F0Fun P v)
        (a := loC) (b := -cut) hb_ne (2 / 3)
      have hlo_v : b * loC + 2 / 3 = 2 / 3 - b / 3 := by unfold loC; ring
      have hhi_v : b * (-cut) + 2 / 3 = rC := by dsimp only [cut]; field_simp [hb_ne]; ring
      have hsimp_lhs : (fun s => ((b * s + 2 / 3 - 2 / 3) / b) * F0Fun P (b * s + 2 / 3)) =
          fun s => s * F0Fun P (b * s + 2 / 3) := by ext s; field_simp [hb_ne]; ring
      rw [hsimp_lhs, hlo_v, hhi_v] at hsub
      have hpull : ∫ v in (2 / 3 - b / 3)..rC, ((v - 2 / 3) / b) * F0Fun P v =
          b⁻¹ * ∫ v in (2 / 3 - b / 3)..rC, (v - 2 / 3) * F0Fun P v := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext v; ring
      rw [hsub, smul_eq_mul, hpull]; ring
    rw [← hsp, hzero, add_zero, hleft]
    set I0 := ∫ v in (2 / 3 - b / 3)..rC, (v - 2 / 3) * F0Fun P v
    field_simp [hb_ne]
  -- 2. `fTA`
  have hI_TA : b * ∫ s in loC..(1 / (2 * b)), fTA s =
      b * (∫ s in loC..(rbFun b), s * F0Fun P (gC * s + loC)) +
      (1 / b) * (∫ u in (gC * rbFun b)..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC)) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_TA.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_rb))
      (hii_TA.mono_set (uIcc_subset_uIcc hmem_rb right_mem_uIcc))
    have hL : ∫ s in loC..(rbFun b), fTA s = ∫ s in loC..(rbFun b), s * F0Fun P (gC * s + loC) := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le (by unfold loC; linarith [hrb.1])] at hs
      rcases hs with ⟨_, hs2⟩
      dsimp only [fTA]; unfold edgesReal; dsimp only
      rw [max_eq_left (by nlinarith only [hs2, hbg_pos, hbr_id])]
    have hR : ∫ s in (rbFun b)..(1 / (2 * b)), fTA s =
        (1 / b ^ 2) * ∫ u in (gC * rbFun b)..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC) := by
      have hcongr : ∫ s in (rbFun b)..(1 / (2 * b)), fTA s =
          ∫ s in (rbFun b)..(1 / (2 * b)), s * F0Fun P (b * s - 1 / 2 + loC) := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le hrb.2.2.le] at hs; rcases hs with ⟨hs1, _⟩
        dsimp only [fTA]; unfold edgesReal; dsimp only
        rw [max_eq_right (by nlinarith only [hs1, hbg_pos, hbr_id])]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_sub (f := fun u => ((u + 1 / 2) / b) * F0Fun P (u + loC))
        (a := rbFun b) (b := 1 / (2 * b)) hb_ne (1 / 2)
      have hlo_v : b * rbFun b - 1 / 2 = gC * rbFun b := by linarith
      have hhi_v : b * (1 / (2 * b)) - 1 / 2 = 0 := by field_simp [hb_ne]; ring
      have hsimp : (fun s => ((b * s - 1 / 2 + 1 / 2) / b) * F0Fun P (b * s - 1 / 2 + loC)) =
          fun s => s * F0Fun P (b * s - 1 / 2 + loC) := by ext s; field_simp [hb_ne]; ring
      rw [hsimp, hlo_v, hhi_v] at hsub
      have hpull : ∫ u in (gC * rbFun b)..(0 : ℝ), ((u + 1 / 2) / b) * F0Fun P (u + loC) =
          b⁻¹ * ∫ u in (gC * rbFun b)..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
      rw [hsub, smul_eq_mul, hpull]; ring
    rw [← hsp, hL, hR]
    set I1 := ∫ s in loC..(rbFun b), s * F0Fun P (gC * s + loC)
    set I2 := ∫ u in (gC * rbFun b)..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC)
    field_simp [hb_ne]
  -- 3. `fTE`
  have hI_TE : b * ∫ s in loC..(1 / (2 * b)), fTE s =
      (1 / (4 * b)) * ∫ v in loC..rC, (2 / 3 - v) * F0Fun P v := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_TE.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_cut2))
      (hii_TE.mono_set (uIcc_subset_uIcc hmem_cut2 right_mem_uIcc))
    have hzero : ∫ s in loC..(cut / 2), fTE s = 0 := by
      have h0 : ∀ s ∈ uIcc loC (cut / 2), fTE s = 0 := by
        intro s hs; rw [Set.uIcc_of_le (by linarith [hcut_order.1, hcut_order.2.1, hcut_order.2.2.1])] at hs
        rcases hs with ⟨hs1, hs2⟩
        have hE_ge : rC ≤ (edgesReal s b).2.2.2 := by
          unfold edgesReal; dsimp only
          by_cases hs0 : s ≤ 0
          · have h1 : max (gC * s) (b * s - 1 / 2) = gC * s := max_eq_left (by nlinarith only [hs0, hbg_pos])
            have h2 : max 0 ((b - gC) * s) = 0 := max_eq_left (by nlinarith only [hs0, hbg_pos])
            rw [h1, h2, min_eq_right (by norm_num)]; unfold loC at hs1 ⊢
            nlinarith only [hs0, hs1, hg.1, hg.2, rC_bounds.2]
          · have hs_pos : 0 < s := lt_of_not_ge hs0
            have hs_rb : s ≤ rbFun b := le_trans hs2 hcut_order.2.2.2.1.le
            have h1 : max (gC * s) (b * s - 1 / 2) = gC * s := max_eq_left (by nlinarith only [hs_rb, hbg_pos, hbr_id])
            have h2 : max 0 ((b - gC) * s) = (b - gC) * s := max_eq_right (by nlinarith only [hs_pos, hbg_pos])
            have h3 : min (1 / 2) ((b - gC) * s) = (b - gC) * s := min_eq_right (by nlinarith only [hs_rb, hbg_pos, hbr_id])
            rw [h1, h2, h3]; unfold loC; dsimp only [cut] at hs2
            have h4 : 2 * b * s ≤ 2 / 3 - rC := by
              rw [div_div, le_div_iff₀ (by linarith : 0 < b * 2)] at hs2; linarith
            linarith
        dsimp only [fTE]; rw [min_eq_left hE_ge, F0Fun_at_rC, mul_zero]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hR : ∫ s in (cut / 2)..(1 / (2 * b)), fTE s =
        (1 / (4 * b ^ 2)) * ∫ v in loC..rC, (2 / 3 - v) * F0Fun P v := by
      have hcongr : ∫ s in (cut / 2)..(1 / (2 * b)), fTE s =
          ∫ s in (cut / 2)..(1 / (2 * b)), s * F0Fun P (-2 * b * s + 2 / 3) := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le (by linarith [hcut_order.2.2.2.1, hrb.2.2])] at hs
        rcases hs with ⟨hs1, hs2⟩
        have hE_eq : (edgesReal s b).2.2.2 = -2 * b * s + 2 / 3 := by
          unfold edgesReal; dsimp only
          have hs0 : 0 ≤ s := le_trans hcut_order.2.2.1.le hs1
          have h2 : max 0 ((b - gC) * s) = (b - gC) * s := max_eq_right (by nlinarith only [hs0, hbg_pos])
          rw [h2]
          by_cases hsr : s ≤ rbFun b
          · rw [max_eq_left (by nlinarith only [hsr, hbg_pos, hbr_id]),
                min_eq_right (by nlinarith only [hsr, hbg_pos, hbr_id])]; unfold loC; ring
          · have hsr' : rbFun b ≤ s := le_of_not_ge hsr
            rw [max_eq_right (by nlinarith only [hsr', hbg_pos, hbr_id]),
                min_eq_left (by nlinarith only [hsr', hbg_pos, hbr_id])]; unfold loC; ring
        have hE_le : -2 * b * s + 2 / 3 ≤ rC := by
          dsimp only [cut] at hs1
          have h4 : 2 / 3 - rC ≤ 2 * b * s := by
            rw [div_div, div_le_iff₀ (by linarith : 0 < b * 2)] at hs1; linarith
          linarith
        dsimp only [fTE]; rw [hE_eq, min_eq_right hE_le]
      rw [hcongr]
      have h2b_ne : -2 * b ≠ 0 := by linarith
      have hsub := intervalIntegral.integral_comp_mul_add (f := fun v => ((2 / 3 - v) / (2 * b)) * F0Fun P v)
        (a := cut / 2) (b := 1 / (2 * b)) h2b_ne (2 / 3)
      have hlo_v : -2 * b * (cut / 2) + 2 / 3 = rC := by dsimp only [cut]; field_simp [hb_ne]; ring
      have hhi_v : -2 * b * (1 / (2 * b)) + 2 / 3 = loC := by unfold loC; field_simp [hb_ne]; ring
      have hsimp : (fun s => ((2 / 3 - (-2 * b * s + 2 / 3)) / (2 * b)) * F0Fun P (-2 * b * s + 2 / 3)) =
          fun s => s * F0Fun P (-2 * b * s + 2 / 3) := by ext s; field_simp [hb_ne]; ring
      rw [hsimp, hlo_v, hhi_v, intervalIntegral.integral_symm loC rC] at hsub
      have hpull : ∫ v in loC..rC, ((2 / 3 - v) / (2 * b)) * F0Fun P v =
          (2 * b)⁻¹ * ∫ v in loC..rC, (2 / 3 - v) * F0Fun P v := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext v; ring
      rw [hsub, smul_eq_mul, mul_neg, hpull]; field_simp [hb_ne]; ring
    rw [← hsp, hzero, zero_add, hR]; field_simp [hb_ne]
  -- 4. `fQA`
  have hI_QA : b * ∫ s in loC..(1 / (2 * b)), fQA s =
      b * (∫ s in loC..(rbFun b), quadIntReal (gC * s + loC) * s ^ 2) +
      (1 / b ^ 2) * (∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2) := by
    have hii_QA' : IntervalIntegrable fQA volume loC (1 / (2 * b)) :=
      ((hq_cont.comp hA_c).mul (continuous_pow 2)).intervalIntegrable _ _
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_QA'.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_rb))
      (hii_QA'.mono_set (uIcc_subset_uIcc hmem_rb right_mem_uIcc))
    have hL : ∫ s in loC..(rbFun b), fQA s = ∫ s in loC..(rbFun b), quadIntReal (gC * s + loC) * s ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le (by unfold loC; linarith [hrb.1])] at hs
      rcases hs with ⟨_, hs2⟩
      dsimp only [fQA]; unfold edgesReal; dsimp only; rw [max_eq_left (by nlinarith only [hs2, hbg_pos, hbr_id])]
    have hR : ∫ s in (rbFun b)..(1 / (2 * b)), fQA s =
        (1 / b ^ 3) * ∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2 := by
      have hcongr : ∫ s in (rbFun b)..(1 / (2 * b)), fQA s =
          ∫ s in (rbFun b)..(1 / (2 * b)), quadIntReal (b * s - 1 / 2 + loC) * s ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le hrb.2.2.le] at hs; rcases hs with ⟨hs1, _⟩
        dsimp only [fQA]; unfold edgesReal; dsimp only; rw [max_eq_right (by nlinarith only [hs1, hbg_pos, hbr_id])]
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_mul_sub
        (f := fun u => quadIntReal (u + loC) * ((u + 1 / 2) / b) ^ 2)
        (a := rbFun b) (b := 1 / (2 * b)) hb_ne (1 / 2)
      have hlo_v : b * rbFun b - 1 / 2 = gC * rbFun b := by linarith
      have hhi_v : b * (1 / (2 * b)) - 1 / 2 = 0 := by field_simp [hb_ne]; ring
      have hsimp : (fun s => quadIntReal (b * s - 1 / 2 + loC) * ((b * s - 1 / 2 + 1 / 2) / b) ^ 2) =
          fun s => quadIntReal (b * s - 1 / 2 + loC) * s ^ 2 := by ext s; field_simp [hb_ne]; ring
      rw [hsimp, hlo_v, hhi_v] at hsub
      have hpull : ∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * ((u + 1 / 2) / b) ^ 2 =
          (1 / b ^ 2) * ∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
      rw [hsub, smul_eq_mul, hpull]; ring
    rw [← hsp, hL, hR]
    set I1 := ∫ s in loC..(rbFun b), quadIntReal (gC * s + loC) * s ^ 2
    set I2 := ∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2
    field_simp [hb_ne]
  -- 5. `fQE`
  have hI_QE : b * ∫ s in loC..(1 / (2 * b)), fQE s =
      (1 / (8 * b ^ 2)) * ∫ v in loC..rC, quadIntReal v * (2 / 3 - v) ^ 2 := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_QE.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_cut2))
      (hii_QE.mono_set (uIcc_subset_uIcc hmem_cut2 right_mem_uIcc))
    have hzero : ∫ s in loC..(cut / 2), fQE s = 0 := by
      have h0 : ∀ s ∈ uIcc loC (cut / 2), fQE s = 0 := by
        intro s hs; rw [Set.uIcc_of_le (by linarith [hcut_order.1, hcut_order.2.1, hcut_order.2.2.1])] at hs
        rcases hs with ⟨hs1, hs2⟩
        have hE_ge : rC ≤ (edgesReal s b).2.2.2 := by
          unfold edgesReal; dsimp only
          by_cases hs0 : s ≤ 0
          · rw [max_eq_left (by nlinarith only [hs0, hbg_pos]),
                max_eq_left (by nlinarith only [hs0, hbg_pos]), min_eq_right (by norm_num)]
            unfold loC at hs1 ⊢; nlinarith only [hs0, hs1, hg.1, hg.2, rC_bounds.2]
          · have hs_pos : 0 < s := lt_of_not_ge hs0
            have hs_rb : s ≤ rbFun b := le_trans hs2 hcut_order.2.2.2.1.le
            rw [max_eq_left (by nlinarith only [hs_rb, hbg_pos, hbr_id]),
                max_eq_right (by nlinarith only [hs_pos, hbg_pos]),
                min_eq_right (by nlinarith only [hs_rb, hbg_pos, hbr_id])]
            unfold loC; dsimp only [cut] at hs2
            have h4 : 2 * b * s ≤ 2 / 3 - rC := by
              rw [div_div, le_div_iff₀ (by linarith : 0 < b * 2)] at hs2; linarith
            linarith
        dsimp only [fQE]; rw [min_eq_left hE_ge]; unfold quadIntReal; ring
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hR : ∫ s in (cut / 2)..(1 / (2 * b)), fQE s =
        (1 / (8 * b ^ 3)) * ∫ v in loC..rC, quadIntReal v * (2 / 3 - v) ^ 2 := by
      have hcongr : ∫ s in (cut / 2)..(1 / (2 * b)), fQE s =
          ∫ s in (cut / 2)..(1 / (2 * b)), quadIntReal (-2 * b * s + 2 / 3) * s ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le (by linarith [hcut_order.2.2.2.1, hrb.2.2])] at hs
        rcases hs with ⟨hs1, hs2⟩
        have hE_eq : (edgesReal s b).2.2.2 = -2 * b * s + 2 / 3 := by
          unfold edgesReal; dsimp only
          have hs0 : 0 ≤ s := le_trans hcut_order.2.2.1.le hs1
          have h2 : max 0 ((b - gC) * s) = (b - gC) * s := max_eq_right (by nlinarith only [hs0, hbg_pos])
          rw [h2]
          by_cases hsr : s ≤ rbFun b
          · rw [max_eq_left (by nlinarith only [hsr, hbg_pos, hbr_id]),
                min_eq_right (by nlinarith only [hsr, hbg_pos, hbr_id])]; unfold loC; ring
          · have hsr' : rbFun b ≤ s := le_of_not_ge hsr
            rw [max_eq_right (by nlinarith only [hsr', hbg_pos, hbr_id]),
                min_eq_left (by nlinarith only [hsr', hbg_pos, hbr_id])]; unfold loC; ring
        have hE_le : -2 * b * s + 2 / 3 ≤ rC := by
          dsimp only [cut] at hs1
          have h4 : 2 / 3 - rC ≤ 2 * b * s := by
            rw [div_div, div_le_iff₀ (by linarith : 0 < b * 2)] at hs1; linarith
          linarith
        dsimp only [fQE]; rw [hE_eq, min_eq_right hE_le]
      rw [hcongr]
      have h2b_ne : -2 * b ≠ 0 := by linarith
      have hsub := intervalIntegral.integral_comp_mul_add
        (f := fun v => quadIntReal v * ((2 / 3 - v) / (2 * b)) ^ 2)
        (a := cut / 2) (b := 1 / (2 * b)) h2b_ne (2 / 3)
      have hlo_v : -2 * b * (cut / 2) + 2 / 3 = rC := by dsimp only [cut]; field_simp [hb_ne]; ring
      have hhi_v : -2 * b * (1 / (2 * b)) + 2 / 3 = loC := by unfold loC; field_simp [hb_ne]; ring
      have hsimp : (fun s => quadIntReal (-2 * b * s + 2 / 3) * ((2 / 3 - (-2 * b * s + 2 / 3)) / (2 * b)) ^ 2) =
          fun s => quadIntReal (-2 * b * s + 2 / 3) * s ^ 2 := by ext s; field_simp [hb_ne]; ring
      rw [hsimp, hlo_v, hhi_v, intervalIntegral.integral_symm loC rC] at hsub
      have hpull : ∫ v in loC..rC, quadIntReal v * ((2 / 3 - v) / (2 * b)) ^ 2 =
          (1 / (4 * b ^ 2)) * ∫ v in loC..rC, quadIntReal v * (2 / 3 - v) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext v; ring
      rw [hsub, smul_eq_mul, mul_neg, hpull]; field_simp [hb_ne]; ring
    rw [← hsp, hzero, zero_add, hR]; field_simp [hb_ne]
  -- 6. `fChi`
  have hI_Chi : b * ∫ s in loC..(1 / (2 * b)), fChi s = b * χNegC / 81 + χPosC / (24 * b ^ 2) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_Chi.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_zero))
      (hii_Chi.mono_set (uIcc_subset_uIcc hmem_zero right_mem_uIcc))
    have hL : ∫ s in loC..(0 : ℝ), fChi s = χNegC / 81 := by
      have hcongr : ∫ s in loC..(0 : ℝ), fChi s = ∫ s in loC..(0 : ℝ), χNegC * s ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le (by unfold loC; norm_num)] at hs
        dsimp only [fChi]; rw [if_neg (not_lt.mpr hs.2)]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; unfold loC; ring
    have hR : ∫ s in (0 : ℝ)..(1 / (2 * b)), fChi s = χPosC / (24 * b ^ 3) := by
      have hcongr : ∫ s in Ioc (0 : ℝ) (1 / (2 * b)), fChi s =
          ∫ s in Ioc (0 : ℝ) (1 / (2 * b)), χPosC * s ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by dsimp only [fChi]; rw [if_pos hs.1]
      rw [intervalIntegral.integral_of_le (by positivity), hcongr,
          ← intervalIntegral.integral_of_le (by positivity),
          intervalIntegral.integral_const_mul, integral_pow]
      have hpow : (1 / (2 * b)) ^ (2 + 1) = 1 / (8 * b ^ 3) := by ring
      rw [hpow]; field_simp [hb_ne]; ring
    rw [← hsp, hL, hR]; field_simp [hb_ne]
  -- 7. `fMix`
  have hI_Mix : b * ∫ s in loC..(1 / (2 * b)), fMix s = mMixC * (b / 18 + 1 / (8 * b)) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hii_Mix.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_zero))
      (hii_Mix.mono_set (uIcc_subset_uIcc hmem_zero right_mem_uIcc))
    have hL : ∫ s in loC..(0 : ℝ), fMix s = mMixC / 18 := by
      have hcongr : ∫ s in loC..(0 : ℝ), fMix s = ∫ s in loC..(0 : ℝ), mMixC * (-s) := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le (by unfold loC; norm_num)] at hs
        dsimp only [fMix]; rw [abs_of_nonpos hs.2]
      rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]
      unfold loC; ring
    have hR : ∫ s in (0 : ℝ)..(1 / (2 * b)), fMix s = mMixC / (8 * b ^ 2) := by
      have hcongr : ∫ s in (0 : ℝ)..(1 / (2 * b)), fMix s = ∫ s in (0 : ℝ)..(1 / (2 * b)), mMixC * s := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le (by positivity)] at hs
        dsimp only [fMix]; rw [abs_of_nonneg hs.1]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
      field_simp [hb_ne]; ring
    rw [← hsp, hL, hR]; field_simp [hb_ne]
  -- Combine all 7 terms!
  unfold PsiDelta
  simp_rw [hdelta_eq]
  rw [intervalIntegral.integral_sub
        (((hii_TU.sub hii_TA).add hii_TE).const_mul (κC / 2))
        ((((hii_QA.add hii_QE).add hii_Chi).add hii_Mix).const_mul (κC ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hii_TU.sub hii_TA) hii_TE,
      intervalIntegral.integral_sub hii_TU hii_TA,
      intervalIntegral.integral_add ((hii_QA.add hii_QE).add hii_Chi) hii_Mix,
      intervalIntegral.integral_add (hii_QA.add hii_QE) hii_Chi,
      intervalIntegral.integral_add hii_QA hii_QE]
  have hQA_half : ∫ s in loC..(1 / (2 * b)), fQA s / 2 = (1 / 2) * ∫ s in loC..(1 / (2 * b)), fQA s := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
  rw [hQA_half]
  have hdist : b * ((κC / 2) * ((∫ s in loC..(1 / (2 * b)), fTU s) - (∫ s in loC..(1 / (2 * b)), fTA s) +
        (∫ s in loC..(1 / (2 * b)), fTE s)) -
      κC ^ 2 * ((1 / 2) * (∫ s in loC..(1 / (2 * b)), fQA s) + (∫ s in loC..(1 / (2 * b)), fQE s) +
        (∫ s in loC..(1 / (2 * b)), fChi s) + (∫ s in loC..(1 / (2 * b)), fMix s))) =
      (κC / 2) * (b * (∫ s in loC..(1 / (2 * b)), fTU s) - b * (∫ s in loC..(1 / (2 * b)), fTA s) +
        b * (∫ s in loC..(1 / (2 * b)), fTE s)) -
      κC ^ 2 * ((1 / 2) * (b * (∫ s in loC..(1 / (2 * b)), fQA s)) + b * (∫ s in loC..(1 / (2 * b)), fQE s) +
        b * (∫ s in loC..(1 / (2 * b)), fChi s) + b * (∫ s in loC..(1 / (2 * b)), fMix s)) := by ring
  rw [hdist, hI_TU, hI_TA, hI_TE, hI_QA, hI_QE, hI_Chi, hI_Mix]

set_option maxHeartbeats 800000 in
/-- **Closed-Form Second-Derivative Bound `Ψ_Δ''(b) ≤ 1/200`:**
For all `b ∈ (229/200, BC)`, `PsiDelta P` is twice differentiable with `Ψ_Δ''(b) ≤ 1/200`. -/
theorem PsiDelta_second_deriv {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) :
    ∃ D' D'' : ℝ → ℝ,
      (∀ b ∈ Ioo ((229 : ℝ) / 200) BC, HasDerivAt (PsiDelta P) (D' b) b) ∧
      (∀ b ∈ Ioo ((229 : ℝ) / 200) BC, HasDerivAt D' (D'' b) b) ∧
      (∀ b ∈ Ioo ((229 : ℝ) / 200) BC, D'' b ≤ (1 : ℝ) / 200) := by
  let IU : ℝ → ℝ := fun b => ∫ v in (2 / 3 - b / 3)..rC, (v - 2 / 3) * F0Fun P v
  let IA1 : ℝ → ℝ := fun b => ∫ s in loC..(rbFun b), s * F0Fun P (gC * s + loC)
  let IA2 : ℝ → ℝ := fun b => ∫ u in (gC * rbFun b)..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC)
  let CE : ℝ := (1 / 4) * ∫ v in loC..rC, (2 / 3 - v) * F0Fun P v
  let IQ1 : ℝ → ℝ := fun b => ∫ s in loC..(rbFun b), quadIntReal (gC * s + loC) * s ^ 2
  let IQ2 : ℝ → ℝ := fun b => ∫ u in (gC * rbFun b)..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2
  let CQE : ℝ := (1 / 8) * ∫ v in loC..rC, quadIntReal v * (2 / 3 - v) ^ 2
  -- First derivatives
  let TU' : ℝ → ℝ := fun b => -(1 / b ^ 2) * IU b - (1 / 9) * F0Fun P (2 / 3 - b / 3)
  let TA' : ℝ → ℝ := fun b => IA1 b - (1 / b ^ 2) * IA2 b - rbFun b ^ 2 * F0Fun P (gC * rbFun b + loC)
  let TE' : ℝ → ℝ := fun b => -CE / b ^ 2
  let QA' : ℝ → ℝ := fun b => IQ1 b - (2 / b ^ 3) * IQ2 b - rbFun b ^ 3 * quadIntReal (gC * rbFun b + loC)
  let QE' : ℝ → ℝ := fun b => -2 * CQE / b ^ 3
  let Qchi' : ℝ → ℝ := fun b => χNegC / 81 - χPosC / (12 * b ^ 3)
  let Qmix' : ℝ → ℝ := fun b => mMixC * (1 / 18 - 1 / (8 * b ^ 2))
  -- Second derivatives
  let TU'' : ℝ → ℝ := fun b =>
    (2 / b ^ 3) * IU b + (1 / (9 * b)) * F0Fun P (2 / 3 - b / 3) + (1 / 27) * SFun W (2 / 3 - b / 3)
  let TA'' : ℝ → ℝ := fun b =>
    (2 / b ^ 3) * IA2 b + (2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b) * F0Fun P (gC * rbFun b + loC) +
    2 * rbFun b ^ 4 * gC * SFun W (gC * rbFun b + loC)
  let TE'' : ℝ → ℝ := fun b => 2 * CE / b ^ 3
  let QA'' : ℝ → ℝ := fun b =>
    (6 / b ^ 4) * IQ2 b + (4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b) * quadIntReal (gC * rbFun b + loC) -
    2 * rbFun b ^ 5 * gC * (γ0C + γ1C * (gC * rbFun b + loC))
  let QE'' : ℝ → ℝ := fun b => 6 * CQE / b ^ 4
  let Qchi'' : ℝ → ℝ := fun b => χPosC / (4 * b ^ 4)
  let Qmix'' : ℝ → ℝ := fun b => mMixC / (4 * b ^ 3)
  let D' : ℝ → ℝ := fun b =>
    (κC / 2) * (TU' b - TA' b + TE' b) - κC ^ 2 * (QA' b / 2 + QE' b + Qchi' b + Qmix' b)
  let D'' : ℝ → ℝ := fun b =>
    (κC / 2) * (TU'' b - TA'' b + TE'' b) - κC ^ 2 * (QA'' b / 2 + QE'' b + Qchi'' b + Qmix'' b)
  -- ContinuousOn for `F0Fun P` on `Icc LC RC`
  have hF0_cont : ContinuousOn (F0Fun P) (Icc LC RC) := by
    unfold F0Fun FFun
    refine (ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.div_const ?_ _) ?_) _).sub continuousOn_const
    · exact hW.P_cont.comp ((continuous_const.mul (continuous_id.min continuous_const)).add continuous_const).continuousOn
        fun s hs => A_box_sub_Icc (gs_lo_in_A_box (le_min hs.1 (by unfold LC rC; norm_num)) (min_le_right _ _))
    · exact (continuous_const.mul (((continuous_const.mul ((continuous_id.min continuous_const).pow 2)).div_const _).add
        ((continuous_const.mul ((continuous_id.min continuous_const).pow 3)).div_const _))).continuousOn
  have hq_cont : Continuous quadIntReal := by
    unfold quadIntReal
    exact (continuous_const.mul (continuous_const.sub continuous_id)).add
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).div_const _)
  -- Helper derivatives of `IU, IA1, IA2, IQ1, IQ2` for any `b ∈ Ioo (229/200) BC`
  have hHelpers : ∀ b ∈ Ioo ((229 : ℝ) / 200) BC,
      HasDerivAt IU (-(b / 9) * F0Fun P (2 / 3 - b / 3)) b ∧
      HasDerivAt IA1 (rbFun b * F0Fun P (gC * rbFun b + loC) * (-2 * rbFun b ^ 2)) b ∧
      HasDerivAt IA2 (-(b * rbFun b * gC * (-2 * rbFun b ^ 2) * F0Fun P (gC * rbFun b + loC))) b ∧
      HasDerivAt IQ1 (quadIntReal (gC * rbFun b + loC) * rbFun b ^ 2 * (-2 * rbFun b ^ 2)) b ∧
      HasDerivAt IQ2 (-(quadIntReal (gC * rbFun b + loC) * (b * rbFun b) ^ 2 * gC * (-2 * rbFun b ^ 2))) b := by
    intro b hb
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hbg_ne : b - gC ≠ 0 := by linarith [hb.1]
    have hrb := rbFun_bounds hb.1 hb.2.le
    have hrb_d := hasDerivAt_rbFun hbg_ne
    have hbr_id : gC * rbFun b + 1 / 2 = b * rbFun b := by
      have : (b - gC) * rbFun b = 1 / 2 := by unfold rbFun; field_simp [hbg_ne]
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- IU
      have harg : HasDerivAt (fun x : ℝ => 2 / 3 - x / 3) (-1 / 3) b :=
        ((hasDerivAt_const b (2 / 3 : ℝ)).sub ((hasDerivAt_id b).div_const 3)).congr_deriv (by ring)
      have hmem : 2 / 3 - b / 3 ∈ Ioo LC RC := ⟨by unfold LC; linarith [hb.2], by unfold RC; linarith [hb.1]⟩
      have hgc : ContinuousOn (fun v => (v - 2 / 3) * F0Fun P v) (Icc LC RC) :=
        (continuous_id.sub continuous_const).continuousOn.mul hF0_cont
      exact (hasDerivAt_integral_left_on harg hgc ⟨by unfold LC rC; norm_num, by unfold rC RC; norm_num⟩ hmem).congr_deriv (by ring)
    · -- IA1
      have hgc : ContinuousOn (fun s => s * F0Fun P (gC * s + loC)) (Icc (-1 / 2) (1 / 2)) :=
        continuousOn_id.mul (hF0_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
          fun s hs => by unfold LC RC loC; constructor <;> nlinarith only [hs.1, hs.2, hg.1, hg.2])
      exact hasDerivAt_integral_right_on hrb_d hgc ⟨by unfold loC; norm_num, by unfold loC; norm_num⟩
        ⟨by linarith [hrb.1], by linarith [hrb.2.1]⟩
    · -- IA2
      have hgc : ContinuousOn (fun u => (u + 1 / 2) * F0Fun P (u + loC)) (Icc (-1 / 6) (1 / 6)) :=
        (continuous_id.add continuous_const).continuousOn.mul
          (hF0_cont.comp (continuous_id.add continuous_const).continuousOn
            fun u hu => by unfold LC RC loC; constructor <;> linarith [hu.1, hu.2])
      have hmem : gC * rbFun b ∈ Ioo (-1 / 6 : ℝ) (1 / 6) :=
        ⟨by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1], by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
      exact (hasDerivAt_integral_left_on (hrb_d.const_mul gC) hgc ⟨by norm_num, by norm_num⟩ hmem).congr_deriv
        (by rw [hbr_id]; ring)
    · -- IQ1
      have hgc : Continuous (fun s => quadIntReal (gC * s + loC) * s ^ 2) :=
        (hq_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).mul (continuous_pow 2)
      exact hasDerivAt_integral_right_on hrb_d (hgc.continuousOn (s := Icc (-1 / 2) (1 / 2)))
        ⟨by unfold loC; norm_num, by unfold loC; norm_num⟩
        ⟨by linarith [hrb.1], by linarith [hrb.2.1]⟩
    · -- IQ2
      have hgc : Continuous (fun u => quadIntReal (u + loC) * (u + 1 / 2) ^ 2) :=
        (hq_cont.comp (continuous_id.add continuous_const)).mul ((continuous_id.add continuous_const).pow 2)
      have hmem : gC * rbFun b ∈ Ioo (-1 / 6 : ℝ) (1 / 6) :=
        ⟨by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1], by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
      exact (hasDerivAt_integral_left_on (hrb_d.const_mul gC) (hgc.continuousOn (s := Icc (-1 / 6) (1 / 6)))
        ⟨by norm_num, by norm_num⟩ hmem).congr_deriv (by rw [hbr_id]; ring)
  refine ⟨D', D'', ?_, ?_, ?_⟩
  · -- First derivative `HasDerivAt (PsiDelta P) (D' b) b`
    intro b hb
    have hb_ne : b ≠ 0 := by linarith [hb.1]
    have hbg_ne : b - gC ≠ 0 := by linarith [hb.1, gC_bounds.2]
    have hbr_id : (b - gC) * rbFun b = 1 / 2 := by unfold rbFun; field_simp [hbg_ne]
    obtain ⟨hIU, hIA1, hIA2, hIQ1, hIQ2⟩ := hHelpers b hb
    have hTU_d : HasDerivAt (fun x => (1 / x) * IU x) (TU' b) b := by
      have h1 := (hasDerivAt_inv hb_ne).mul hIU
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.mul_apply, one_div])).congr_deriv ?_
      dsimp only [TU']; field_simp [hb_ne]; ring
    have hTA_d : HasDerivAt (fun x => x * IA1 x + (1 / x) * IA2 x) (TA' b) b := by
      have h1 := ((hasDerivAt_id b).mul hIA1).add ((hasDerivAt_inv hb_ne).mul hIA2)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply, Pi.mul_apply, id_eq, one_div])).congr_deriv ?_
      dsimp only [TA']
      have hcancel : b * (rbFun b * F0Fun P (gC * rbFun b + loC) * (-2 * rbFun b ^ 2)) +
          b⁻¹ * -(b * rbFun b * gC * (-2 * rbFun b ^ 2) * F0Fun P (gC * rbFun b + loC)) =
          -(rbFun b ^ 2 * F0Fun P (gC * rbFun b + loC)) := by
        have hstep : b * (rbFun b * F0Fun P (gC * rbFun b + loC) * (-2 * rbFun b ^ 2)) +
            b⁻¹ * -(b * rbFun b * gC * (-2 * rbFun b ^ 2) * F0Fun P (gC * rbFun b + loC)) =
            -2 * ((b - gC) * rbFun b) * (rbFun b ^ 2 * F0Fun P (gC * rbFun b + loC)) := by
          field_simp [hb_ne]; ring
        rw [hstep, hbr_id]; ring
      rw [one_mul, id_eq]
      linear_combination hcancel
    have hTE_d : HasDerivAt (fun x => (1 / (4 * x)) * ∫ v in loC..rC, (2 / 3 - v) * F0Fun P v) (TE' b) b := by
      have h1 := (hasDerivAt_inv hb_ne).const_mul CE
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by dsimp only [CE]; ring)).congr_deriv ?_
      dsimp only [TE']; field_simp [hb_ne]
    have hQA_d : HasDerivAt (fun x => x * IQ1 x + (1 / x ^ 2) * IQ2 x) (QA' b) b := by
      have hinv2 := hasDerivAt_inv_pow (k := 2) hb_ne
      have h1 := ((hasDerivAt_id b).mul hIQ1).add (hinv2.mul hIQ2)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply, Pi.mul_apply, id_eq, one_div, inv_pow])).congr_deriv ?_
      dsimp only [QA']
      have hcancel : b * (quadIntReal (gC * rbFun b + loC) * rbFun b ^ 2 * (-2 * rbFun b ^ 2)) +
          b⁻¹ ^ 2 * -(quadIntReal (gC * rbFun b + loC) * (b * rbFun b) ^ 2 * gC * (-2 * rbFun b ^ 2)) =
          -(rbFun b ^ 3 * quadIntReal (gC * rbFun b + loC)) := by
        have hstep : b * (quadIntReal (gC * rbFun b + loC) * rbFun b ^ 2 * (-2 * rbFun b ^ 2)) +
            b⁻¹ ^ 2 * -(quadIntReal (gC * rbFun b + loC) * (b * rbFun b) ^ 2 * gC * (-2 * rbFun b ^ 2)) =
            -2 * ((b - gC) * rbFun b) * (rbFun b ^ 3 * quadIntReal (gC * rbFun b + loC)) := by
          field_simp [hb_ne]; ring
        rw [hstep, hbr_id]; ring
      have hpow : -(2 : ℝ) * b⁻¹ ^ 3 * IQ2 b = -(2 / b ^ 3 * IQ2 b) := by rw [inv_pow]; ring
      rw [one_mul, id_eq, show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, hpow]
      linear_combination hcancel
    have hQE_d : HasDerivAt (fun x => (1 / (8 * x ^ 2)) * ∫ v in loC..rC, quadIntReal v * (2 / 3 - v) ^ 2) (QE' b) b := by
      have h1 := (hasDerivAt_inv_pow (k := 2) hb_ne).const_mul CQE
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        dsimp only [CQE]; rw [inv_pow]; ring)).congr_deriv ?_
      dsimp only [QE']; rw [show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]
    have hQchi_d : HasDerivAt (fun x => x * χNegC / 81 + χPosC / (24 * x ^ 2)) (Qchi' b) b := by
      have h1 := (((hasDerivAt_id b).mul_const χNegC).div_const 81).add
        ((hasDerivAt_inv_pow (k := 2) hb_ne).const_mul (χPosC / 24))
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply, id_eq, inv_pow]; ring)).congr_deriv ?_
      dsimp only [Qchi']; rw [show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    have hQmix_d : HasDerivAt (fun x => mMixC * (x / 18 + 1 / (8 * x))) (Qmix' b) b := by
      have h1 := (((hasDerivAt_id b).div_const 18).add ((hasDerivAt_inv hb_ne).const_mul (1 / 8))).const_mul mMixC
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply, id_eq]; ring)).congr_deriv ?_
      dsimp only [Qmix']; field_simp [hb_ne]; ring
    have htot := (((hTU_d.sub hTA_d).add hTE_d).const_mul (κC / 2)).sub
      ((((hQA_d.const_mul (1 / 2)).add hQE_d).add hQchi_d).add hQmix_d |>.const_mul (κC ^ 2))
    refine (htot.congr_of_eventuallyEq ?_).congr_deriv (by dsimp only [D']; ring)
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with x hx
    rw [PsiDelta_eq_closed hW hx.1 hx.2.le]
    simp only [Pi.sub_apply, Pi.add_apply, IU, IA1, IA2, IQ1, IQ2]
  · -- Second derivative `HasDerivAt D' (D'' b) b`
    intro b hb
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hb_ne : b ≠ 0 := by linarith [hb.1]
    have hbg_ne : b - gC ≠ 0 := by linarith [hb.1]
    have hrb := rbFun_bounds hb.1 hb.2.le
    have hrb_d := hasDerivAt_rbFun hbg_ne
    obtain ⟨hIU, hIA1, hIA2, hIQ1, hIQ2⟩ := hHelpers b hb
    -- Derivatives of `F0Fun P (2/3 - x/3)` and `F0Fun P (gC * rbFun x + loC)`
    have hF0_U : HasDerivAt (fun x => F0Fun P (2 / 3 - x / 3)) (-(1 / 3) * SFun W (2 / 3 - b / 3)) b := by
      have hle_r : 2 / 3 - b / 3 < rC := by linarith [hb.1, rC_bounds.1]
      have hge_L : LC ≤ 2 / 3 - b / 3 := by unfold LC; linarith [hb.2, hB]
      have hF_d := hasDerivAt_FFun_affine hW (e₀ := 2 / 3) (c := -(1 / 3)) (x := b)
        (by linarith) (by linarith)
        (Filter.Eventually.mono (Ioo_mem_nhds hb.1 hb.2) fun x hx => by linarith [hx.1, rC_bounds.1])
      refine ((hF_d.sub_const (FFun P rC)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · unfold F0Fun; congr 1; ring
      · have harg : 2 / 3 + -(1 / 3) * b = 2 / 3 - b / 3 := by ring
        rw [harg]
    have hF0_A : HasDerivAt (fun x => F0Fun P (gC * rbFun x + loC))
        (SFun W (gC * rbFun b + loC) * (gC * (-2 * rbFun b ^ 2))) b := by
      have hval_lo : LC ≤ gC * rbFun b + loC := by unfold LC loC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]
      have hval_hi : gC * rbFun b + loC < rC := by unfold loC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1, rC_bounds.1]
      have hF_pt : HasDerivAt (F0Fun P) (SFun W (gC * rbFun b + loC)) (gC * rbFun b + loC) := by
        have h1 := hasDerivAt_FFun_affine hW (e₀ := 0) (c := 1) (x := gC * rbFun b + loC)
          (by simpa using hval_lo) (by simpa using hval_hi.le)
          (Filter.Eventually.mono (Iio_mem_nhds hval_hi) fun y hy => by simpa using hy.le)
        refine ((h1.sub_const (FFun P rC)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
        · unfold F0Fun; simp
        · simp
      exact hF_pt.comp b ((hrb_d.const_mul gC).add_const loC)
    have hq_A : HasDerivAt (fun x => quadIntReal (gC * rbFun x + loC))
        (-(γ0C + γ1C * (gC * rbFun b + loC)) * (gC * (-2 * rbFun b ^ 2))) b := by
      have harg := (hrb_d.const_mul gC).add_const loC
      unfold quadIntReal
      have h1 := ((hasDerivAt_const b rC).sub harg).const_mul γ0C
      have h2 := (((hasDerivAt_const b (rC ^ 2)).sub (harg.pow 2)).const_mul γ1C).div_const 2
      exact (h1.add h2).congr_deriv (by norm_num; ring)
    have hTU''_d : HasDerivAt TU' (TU'' b) b := by
      have h1 := ((hasDerivAt_inv_pow (k := 2) hb_ne).neg.mul hIU).sub (hF0_U.const_mul (1 / 9))
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [TU', Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, one_div, inv_pow]
      · simp only [TU'', Pi.neg_apply, show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    have hTA''_d : HasDerivAt TA' (TA'' b) b := by
      have hrb2 := hrb_d.pow 2
      have h1 := (hIA1.sub ((hasDerivAt_inv_pow (k := 2) hb_ne).mul hIA2)).sub (hrb2.mul hF0_A)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [TA', Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, one_div, inv_pow]
      · simp only [TA'', Pi.pow_apply, show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    have hTE''_d : HasDerivAt TE' (TE'' b) b := by
      have h1 := (hasDerivAt_inv_pow (k := 2) hb_ne).const_mul (-CE)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [TE', inv_pow]; ring
      · dsimp only [TE'']; rw [show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]
    have hQA''_d : HasDerivAt QA' (QA'' b) b := by
      have hrb3 := hrb_d.pow 3
      have h1 := (hIQ1.sub (((hasDerivAt_inv_pow (k := 3) hb_ne).const_mul 2).mul hIQ2)).sub (hrb3.mul hq_A)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [QA', Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, inv_pow]; ring
      · simp only [QA'', Pi.pow_apply, show (3 : ℕ) + 1 = 4 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    have hQE''_d : HasDerivAt QE' (QE'' b) b := by
      have h1 := (hasDerivAt_inv_pow (k := 3) hb_ne).const_mul (-2 * CQE)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [QE', inv_pow]; ring
      · dsimp only [QE'']; rw [show (3 : ℕ) + 1 = 4 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    have hQchi''_d : HasDerivAt Qchi' (Qchi'' b) b := by
      have h1 := (hasDerivAt_const b (χNegC / 81)).sub ((hasDerivAt_inv_pow (k := 3) hb_ne).const_mul (χPosC / 12))
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [Qchi', Pi.sub_apply, inv_pow]; ring
      · dsimp only [Qchi'']; rw [show (3 : ℕ) + 1 = 4 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    have hQmix''_d : HasDerivAt Qmix' (Qmix'' b) b := by
      have h1 := ((hasDerivAt_const b (1 / 18 : ℝ)).sub ((hasDerivAt_inv_pow (k := 2) hb_ne).const_mul (1 / 8))).const_mul mMixC
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [Qmix', Pi.sub_apply, inv_pow]; ring
      · dsimp only [Qmix'']; rw [show (2 : ℕ) + 1 = 3 from rfl, Nat.cast_ofNat, inv_pow]; field_simp [hb_ne]; ring
    exact ((((hTU''_d.sub hTA''_d).add hTE''_d).const_mul (κC / 2)).sub
      ((((hQA''_d.div_const 2).add hQE''_d).add hQchi''_d).add hQmix''_d |>.const_mul (κC ^ 2)))
  · -- Numerical bound `D'' b ≤ 1 / 200`!
    intro b hb
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hr := rC_bounds
    have hrb := rbFun_bounds hb.1 hb.2.le
    have hb_gt1 : 1 < b := by linarith [hb.1]
    have hinv_le1 : 1 / b ≤ 1 := by rw [div_le_one (by linarith)]; exact hb_gt1.le
    have hinv2_le1 : 1 / b ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; have h := pow_le_pow_left₀ (by norm_num) hb_gt1.le 2; simpa using h
    have hinv3_le1 : 1 / b ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; have h := pow_le_pow_left₀ (by norm_num) hb_gt1.le 3; simpa using h
    have hinv4_le1 : 1 / b ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; have h := pow_le_pow_left₀ (by norm_num) hb_gt1.le 4; simpa using h
    -- Nonnegativity of `QE'', Qchi'', Qmix''` (so `-κC^2 * (...) ≤ 0`!)
    have hCQE_nn : 0 ≤ CQE := by
      dsimp only [CQE]
      apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg (by unfold loC; linarith)
      intro v hv
      have hv_in : v ≤ rC := hv.2
      have hq_nn : 0 ≤ quadIntReal v := by
        have heq : quadIntReal v = ∫ s in v..rC, (γ0C + γ1C * s) := by
          rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun _ : ℝ => γ0C).intervalIntegrable _ _)
                ((by fun_prop : Continuous fun s : ℝ => γ1C * s).intervalIntegrable _ _),
              intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
          unfold quadIntReal; ring
        rw [heq]; exact intervalIntegral.integral_nonneg hv_in (fun s hs => gamma_nonneg hs.2)
      exact mul_nonneg hq_nn (sq_nonneg _)
    have hQE''_nn : 0 ≤ QE'' b := by dsimp only [QE'']; positivity
    have hQchi''_nn : 0 ≤ Qchi'' b := by dsimp only [Qchi'']; unfold χPosC; positivity
    have hQmix''_nn : 0 ≤ Qmix'' b := by dsimp only [Qmix'']; unfold mMixC; positivity
    -- Bound `|IU b| ≤ 1/25`, `|IA2 b| ≤ 1/25`, `|CE| ≤ 1/10`, `|IQ2 b| ≤ 1/5`
    have hIU_bd : |IU b| ≤ 1 / 25 := by
      have hbd : ∀ v ∈ uIoc (2 / 3 - b / 3) rC, ‖(v - 2 / 3) * F0Fun P v‖ ≤ 1 / 5 := by
        intro v hv
        have hlo : 2 / 3 - b / 3 ≤ rC := by linarith [hb.1]
        rw [Set.uIoc_of_le hlo] at hv
        have hF := F0Fun_abs_le hW (by unfold LC; linarith [hv.1, hb.2]) hv.2
        have hv23 : |v - 2 / 3| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1, hb.2], by linarith [hv.2]⟩
        rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (v - 2 / 3), abs_nonneg (F0Fun P v)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs] at h1
      have hlen : |rC - (2 / 3 - b / 3)| ≤ 1 / 5 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
      nlinarith
    have hIA2_bd : |IA2 b| ≤ 1 / 25 := by
      have hbd : ∀ u ∈ uIoc (gC * rbFun b) 0, ‖(u + 1 / 2) * F0Fun P (u + loC)‖ ≤ 1 / 4 := by
        intro u hu
        rw [Set.uIoc_of_le (by nlinarith only [hg.2, hrb.1])] at hu
        have hF := F0Fun_abs_le hW (s := u + loC)
          (by unfold LC loC; nlinarith only [hu.1, hg.1, hg.2, hrb.1, hrb.2.1]) (by unfold loC; linarith only [hu.2, hr.1])
        have hu12 : |u + 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by nlinarith only [hu.1, hg.1, hg.2, hrb.1, hrb.2.1], by linarith only [hu.2]⟩
        rw [Real.norm_eq_abs, abs_mul]; nlinarith only [hF, hu12, abs_nonneg (u + 1 / 2), abs_nonneg (F0Fun P (u + loC))]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs] at h1
      have hlen : |0 - gC * rbFun b| ≤ 1 / 10 := abs_le.mpr ⟨by nlinarith only [hg.2, hrb.1], by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
      nlinarith only [h1, hlen]
    have hCE_bd : |CE| ≤ 1 / 10 := by
      have hbd : ∀ v ∈ uIoc loC rC, ‖(2 / 3 - v) * F0Fun P v‖ ≤ 4 / 10 := by
        intro v hv
        rw [Set.uIoc_of_le (by unfold loC; linarith only [hr.1])] at hv
        have hF := F0Fun_abs_le hW (s := v) (by unfold LC loC at *; linarith only [hv.1]) hv.2
        have hv23 : |2 / 3 - v| ≤ 1 := abs_le.mpr ⟨by linarith only [hv.2, hr.2], by unfold loC at hv; linarith only [hv.1]⟩
        rw [Real.norm_eq_abs, abs_mul]; nlinarith only [hF, hv23, abs_nonneg (2 / 3 - v), abs_nonneg (F0Fun P v)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs] at h1
      have hlen : |rC - loC| ≤ 1 := abs_le.mpr ⟨by unfold loC; linarith only [hr.1], by unfold loC; linarith only [hr.2]⟩
      dsimp only [CE]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; nlinarith only [h1, hlen]
    have hIQ2_bd : |IQ2 b| ≤ 1 / 5 := by
      have hg0 : (0 : ℝ) < γ0C ∧ γ0C < 1 / 2 := by unfold γ0C b0C b1C κC lamC; norm_num
      have hg1 : -(1 : ℝ) / 10 < γ1C ∧ γ1C < 0 := by unfold γ1C b1C gC lamC; norm_num
      have hbd : ∀ u ∈ uIoc (gC * rbFun b) 0, ‖quadIntReal (u + loC) * (u + 1 / 2) ^ 2‖ ≤ 1 := by
        intro u hu
        rw [Set.uIoc_of_le (by nlinarith only [hg.2, hrb.1])] at hu
        have hu_lo : -(1 : ℝ) / 10 < u := by nlinarith only [hu.1, hg.1, hg.2, hrb.1, hrb.2.1]
        have hq : |quadIntReal (u + loC)| ≤ 1 := by
          unfold quadIntReal; unfold loC
          exact abs_le.mpr ⟨by nlinarith only [hu_lo, hu.2, hg0.1, hg0.2, hg1.1, hg1.2, hr.1, hr.2],
                            by nlinarith only [hu_lo, hu.2, hg0.1, hg0.2, hg1.1, hg1.2, hr.1, hr.2]⟩
        have hu2 : (u + 1 / 2) ^ 2 ≤ 1 := by nlinarith only [hu_lo, hu.2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u + 1 / 2))]
        nlinarith only [hq, hu2, abs_nonneg (quadIntReal (u + loC))]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs] at h1
      have hlen : |0 - gC * rbFun b| ≤ 1 / 10 := abs_le.mpr ⟨by nlinarith only [hg.2, hrb.1], by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]⟩
      nlinarith only [h1, hlen]
    -- Pointwise bounds on `TU'', TA'', TE'', QA''`
    have hF_U := F0Fun_abs_le hW (s := 2 / 3 - b / 3) (by unfold LC; linarith only [hb.2, hB]) (by linarith only [hb.1, hr.1])
    have hS_U := SFun_bounds hW (s := 2 / 3 - b / 3) (by unfold LC; linarith only [hb.2, hB]) (by linarith only [hb.1, hr.1])
    have hF_A := F0Fun_abs_le hW (s := gC * rbFun b + loC)
      (by unfold LC loC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])
      (by unfold loC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1, hr.1])
    have hS_A := SFun_bounds hW (s := gC * rbFun b + loC)
      (by unfold LC loC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1])
      (by unfold loC; nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1, hr.1])
    have hTU''_bd : |TU'' b| ≤ 1 / 4 := by
      dsimp only [TU'']
      have h1 : |(2 / b ^ 3) * IU b| ≤ 2 / 25 := by
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) (pow_pos (by linarith only [hb_gt1]) 3))]
        have h2b : 2 / b ^ 3 ≤ 2 := by rw [show (2 : ℝ) / b ^ 3 = 2 * (1 / b ^ 3) by ring]; linarith only [hinv3_le1]
        nlinarith only [h2b, hIU_bd, abs_nonneg (IU b)]
      have h2 : |(1 / (9 * b)) * F0Fun P (2 / 3 - b / 3)| ≤ 4 / 90 := by
        rw [abs_mul, abs_of_pos (div_pos one_pos (by linarith only [hb_gt1]))]
        have h9 : 1 / (9 * b) ≤ 1 / 9 := by rw [div_le_div_iff₀ (by linarith only [hb_gt1]) (by norm_num)]; linarith only [hb_gt1]
        nlinarith only [h9, hF_U, abs_nonneg (F0Fun P (2 / 3 - b / 3))]
      have h3 : |(1 / 27) * SFun W (2 / 3 - b / 3)| ≤ 4 / 270 := by
        rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hS_U.1]; linarith only [hS_U.2]
      have ht1 := abs_add_le ((2 / b ^ 3) * IU b + (1 / (9 * b)) * F0Fun P (2 / 3 - b / 3))
        ((1 / 27) * SFun W (2 / 3 - b / 3))
      have ht2 := abs_add_le ((2 / b ^ 3) * IU b) ((1 / (9 * b)) * F0Fun P (2 / 3 - b / 3))
      linarith only [h1, h2, h3, ht1, ht2]
    have hTA''_bd : |TA'' b| ≤ 1 / 4 := by
      dsimp only [TA'']
      have hrb3 : rbFun b ^ 3 ≤ 8 / 125 := by
        have h := pow_le_pow_left₀ hrb.1.le hrb.2.1.le 3; norm_num at h; exact h
      have hrb4 : rbFun b ^ 4 ≤ 16 / 625 := by
        have h := pow_le_pow_left₀ hrb.1.le hrb.2.1.le 4; norm_num at h; exact h
      have h1 : |(2 / b ^ 3) * IA2 b| ≤ 2 / 25 := by
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) (pow_pos (by linarith only [hb_gt1]) 3))]
        have h2b : 2 / b ^ 3 ≤ 2 := by rw [show (2 : ℝ) / b ^ 3 = 2 * (1 / b ^ 3) by ring]; linarith only [hinv3_le1]
        nlinarith only [h2b, hIA2_bd, abs_nonneg (IA2 b)]
      have h2 : |(2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b) * F0Fun P (gC * rbFun b + loC)| ≤ 1 / 10 := by
        rw [abs_mul]
        have hc : 0 ≤ 2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b := by
          have hgdiv : 0 ≤ -gC / b := div_nonneg (by linarith only [hg.2]) (by linarith only [hb_gt1])
          have hpos : 0 ≤ rbFun b ^ 3 := pow_nonneg hrb.1.le 3
          have heq : 2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b = 2 * rbFun b ^ 3 * (1 + (-gC / b)) := by ring
          rw [heq]; nlinarith only [hpos, hgdiv]
        have hcu : 2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b ≤ 1 / 4 := by
          have hgdiv : -gC / b ≤ 17 / 100 := by rw [div_le_iff₀ (by linarith only [hb_gt1])]; linarith only [hg.1, hb_gt1]
          have hpos : 0 ≤ rbFun b ^ 3 := pow_nonneg hrb.1.le 3
          have heq : 2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b = 2 * rbFun b ^ 3 * (1 + (-gC / b)) := by ring
          rw [heq]; nlinarith only [hrb3, hpos, hgdiv]
        rw [abs_of_nonneg hc]; nlinarith only [hc, hcu, hF_A, abs_nonneg (F0Fun P (gC * rbFun b + loC))]
      have h3 : |2 * rbFun b ^ 4 * gC * SFun W (gC * rbFun b + loC)| ≤ 1 / 50 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (pow_nonneg hrb.1.le 4),
            abs_of_neg (by linarith only [hg.2]), abs_of_nonneg hS_A.1]
        have hprod : 2 * rbFun b ^ 4 * (-gC) ≤ 2 * (16 / 625) * (17 / 100) := by
          nlinarith only [hrb4, hg.1, hg.2, pow_nonneg hrb.1.le 4]
        nlinarith only [hprod, hS_A.1, hS_A.2]
      have ht1 := abs_add_le ((2 / b ^ 3) * IA2 b +
        (2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b) * F0Fun P (gC * rbFun b + loC))
        (2 * rbFun b ^ 4 * gC * SFun W (gC * rbFun b + loC))
      have ht2 := abs_add_le ((2 / b ^ 3) * IA2 b)
        ((2 * rbFun b ^ 3 - 2 * rbFun b ^ 3 * gC / b) * F0Fun P (gC * rbFun b + loC))
      linarith only [h1, h2, h3, ht1, ht2]
    have hTE''_bd : |TE'' b| ≤ 1 / 4 := by
      dsimp only [TE'']
      rw [show 2 * CE / b ^ 3 = (2 / b ^ 3) * CE by ring, abs_mul,
          abs_of_pos (div_pos (by norm_num) (pow_pos (by linarith only [hb_gt1]) 3))]
      have h2b : 2 / b ^ 3 ≤ 2 := by rw [show (2 : ℝ) / b ^ 3 = 2 * (1 / b ^ 3) by ring]; linarith only [hinv3_le1]
      nlinarith only [h2b, hCE_bd, abs_nonneg CE]
    have hQA''_bd : |QA'' b| ≤ 10 := by
      dsimp only [QA'']
      have hg0 : (0 : ℝ) < γ0C ∧ γ0C < 1 / 2 := by unfold γ0C b0C b1C κC lamC; norm_num
      have hg1 : -(1 : ℝ) / 10 < γ1C ∧ γ1C < 0 := by unfold γ1C b1C gC lamC; norm_num
      have hgrb_lo : -(1 : ℝ) / 10 < gC * rbFun b := by nlinarith only [hg.1, hg.2, hrb.1, hrb.2.1]
      have hgrb_hi : gC * rbFun b < 0 := by nlinarith only [hg.2, hrb.1]
      have hq : |quadIntReal (gC * rbFun b + loC)| ≤ 1 := by
        unfold quadIntReal loC
        exact abs_le.mpr ⟨by nlinarith only [hgrb_lo, hgrb_hi, hg0.1, hg0.2, hg1.1, hg1.2, hr.1, hr.2],
                          by nlinarith only [hgrb_lo, hgrb_hi, hg0.1, hg0.2, hg1.1, hg1.2, hr.1, hr.2]⟩
      have hrb4 : rbFun b ^ 4 ≤ 1 := by
        have h := pow_le_pow_left₀ hrb.1.le (by linarith only [hrb.2.1] : rbFun b ≤ 1) 4; simpa using h
      have hrb5 : rbFun b ^ 5 ≤ 1 := by
        have h := pow_le_pow_left₀ hrb.1.le (by linarith only [hrb.2.1] : rbFun b ≤ 1) 5; simpa using h
      have h1 : |(6 / b ^ 4) * IQ2 b| ≤ 2 := by
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) (pow_pos (by linarith only [hb_gt1]) 4))]
        have h6b : 6 / b ^ 4 ≤ 6 := by rw [show (6 : ℝ) / b ^ 4 = 6 * (1 / b ^ 4) by ring]; linarith only [hinv4_le1]
        nlinarith only [h6b, hIQ2_bd, abs_nonneg (IQ2 b)]
      have h2 : |(4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b) * quadIntReal (gC * rbFun b + loC)| ≤ 6 := by
        rw [abs_mul]
        have hc : 0 ≤ 4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b := by
          have hgdiv : 0 ≤ -gC / b := div_nonneg (by linarith only [hg.2]) (by linarith only [hb_gt1])
          have heq : 4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b = 4 * rbFun b ^ 4 * (1 + (-gC / b)) := by ring
          rw [heq]; nlinarith only [pow_nonneg hrb.1.le 4, hgdiv]
        have hcu : 4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b ≤ 6 := by
          have hgdiv : -gC / b ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith only [hb_gt1])]; linarith only [hg.1, hb_gt1]
          have heq : 4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b = 4 * rbFun b ^ 4 * (1 + (-gC / b)) := by ring
          rw [heq]; nlinarith only [hrb4, pow_nonneg hrb.1.le 4, hgdiv]
        rw [abs_of_nonneg hc]; nlinarith only [hc, hcu, hq, abs_nonneg (quadIntReal (gC * rbFun b + loC))]
      have h3 : |2 * rbFun b ^ 5 * gC * (γ0C + γ1C * (gC * rbFun b + loC))| ≤ 2 := by
        have hgnn := gamma_nonneg (show gC * rbFun b + loC ≤ rC by unfold loC; linarith only [hgrb_hi, hr.1])
        have hgle := le_trans (gamma_le_max (show LC ≤ gC * rbFun b + loC by unfold LC loC; linarith only [hgrb_lo]))
          ch2MaxC_bounds.2.le
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (pow_nonneg hrb.1.le 5),
            abs_of_neg (by linarith only [hg.2]), abs_of_nonneg hgnn]
        have hprod : 2 * rbFun b ^ 5 * (-gC) ≤ 2 * 1 * (17 / 100) := by
          nlinarith only [hrb5, hg.1, hg.2, pow_nonneg hrb.1.le 5]
        nlinarith only [hprod, hgnn, hgle]
      have ht1 := abs_sub ((6 / b ^ 4) * IQ2 b +
        (4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b) * quadIntReal (gC * rbFun b + loC))
        (2 * rbFun b ^ 5 * gC * (γ0C + γ1C * (gC * rbFun b + loC)))
      have ht2 := abs_add_le ((6 / b ^ 4) * IQ2 b)
        ((4 * rbFun b ^ 4 - 4 * rbFun b ^ 4 * gC / b) * quadIntReal (gC * rbFun b + loC))
      linarith only [h1, h2, h3, ht1, ht2]
    dsimp only [D'']
    have hκ : κC = 67 / 10000 := rfl
    have h1 := (abs_le.mp hTU''_bd).2
    have h2 := (abs_le.mp hTA''_bd).1
    have h3 := (abs_le.mp hTE''_bd).2
    have h4 := (abs_le.mp hQA''_bd).1
    rw [hκ]; linarith only [h1, h2, h3, h4, hQE''_nn, hQchi''_nn, hQmix''_nn]

/-! ### Global Mark Concavity on `[0, TC]` & Master Sub-Eigenfunction Assembly -/

/-- **Global Mark-Region Theorem:**
For EVERY real `t ∈ [0, TC]`, `lamC * H_mark W t ≤ GHatFun W P t`. -/
theorem mark_GHat_ge_lam_H {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ TC) :
    lamC * H_mark W t ≤ GHatFun W P t := by
  have hT_pos : 0 < TC := TC_bounds.1
  have hnp : (0 : ℝ) < (nPieces : ℝ) := by unfold nPieces; norm_num
  have hknot0 : markKnot 0 = 0 := by unfold markKnot; simp
  have hknotN : markKnot nPieces = TC := by unfold markKnot; field_simp [hnp.ne']
  by_cases htop : t = TC
  · rw [htop, ← hknotN]; exact hW.mark_knots nPieces (le_refl _)
  have ht_lt : t < TC := lt_of_le_of_ne ht1 htop
  -- Locate mark piece `p < nPieces` with `t ∈ [markKnot p, markKnot (p + 1)]`
  set p : ℕ := Nat.floor (t * (nPieces : ℝ) / TC)
  have hp_le : markKnot p ≤ t := by
    unfold markKnot
    have hfl := Nat.floor_le (show 0 ≤ t * (nPieces : ℝ) / TC by positivity)
    rw [div_le_iff₀ hnp]
    have h1 := (le_div_iff₀ hT_pos).mp hfl
    linarith
  have ht_lt_p1 : t < markKnot (p + 1) := by
    unfold markKnot
    have hfl := Nat.lt_floor_add_one (t * (nPieces : ℝ) / TC)
    rw [lt_div_iff₀ hnp]; push_cast
    have := (div_lt_iff₀ hT_pos).mp hfl; linarith
  have hp_lt : p < nPieces := by
    by_contra hge; push Not at hge
    have : TC ≤ markKnot p := by
      rw [← hknotN]; unfold markKnot
      have : (nPieces : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hT_pos.le) hnp.le
    linarith
  obtain ⟨m, hm_le, hH_aff⟩ := hW.H_mark_affine_piece p hp_lt
  obtain ⟨Psi', Psi'', hPsi1, hPsi2, hPsi_neg⟩ := PsiBase_second_deriv hW
  obtain ⟨D', D'', hD1, hD2, hD_le⟩ := PsiDelta_second_deriv hW
  set u := markKnot p
  set v := markKnot (p + 1)
  have huv : u ≤ v := by
    unfold u v markKnot; apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ p) hT_pos.le
    · exact hnp.le
  have hu0 : 0 ≤ u := by unfold u markKnot; positivity
  have hvT : v ≤ TC := by
    rw [← hknotN]; unfold v markKnot
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_lt) hT_pos.le) hnp.le
  -- Define `M(τ) = bFun τ * (GHatFun W P τ - lamC * H_mark W τ)`
  let area : ℝ := BC * (P mCutC - P (1 / (2 * BC)))
  let M : ℝ → ℝ := fun τ => bFun τ * (GHatFun W P τ - lamC * H_mark W τ)
  let M_sm : ℝ → ℝ := fun τ =>
    (3 / 4) * (bFun τ * hiC + area - 1 / 2 - TC) +
    (3 / (4 * lamC)) * (PsiBase P (bFun τ) + PsiDelta P (bFun τ)) -
    lamC * bFun τ * (H_mark W u + m * (τ - u))
  let M' : ℝ → ℝ := fun τ =>
    (3 / 4) * (-3 * BC * hiC) +
    (3 / (4 * lamC)) * (-3 * BC) * (Psi' (bFun τ) + D' (bFun τ)) -
    lamC * ((-3 * BC) * (H_mark W u + m * (τ - u)) + bFun τ * m)
  let M'' : ℝ → ℝ := fun τ =>
    (3 / (4 * lamC)) * (9 * BC ^ 2) * (Psi'' (bFun τ) + D'' (bFun τ)) + 6 * lamC * BC * m
  have hM_eq : ∀ τ ∈ Icc u v, M τ = M_sm τ := by
    intro τ hτ
    have hbt := bFun_bounds (le_trans hu0 hτ.1) (le_trans hτ.2 hvT)
    have hb_ne : bFun τ ≠ 0 := by linarith [hbt.1]
    have hlam_ne : lamC ≠ 0 := lamC_pos.ne'
    have hsplit_int : ∫ s in loC..(1 / (2 * bFun τ)), RstarFun P (bFun τ) s =
        (∫ s in loC..(1 / (2 * bFun τ)), baseOpFun P (bFun τ) s) +
        (∫ s in loC..(1 / (2 * bFun τ)), deltaOpFun P (bFun τ) s) := by
      have hlo_hi : loC ≤ 1 / (2 * bFun τ) := by
        unfold loC
        have hpos : (0 : ℝ) < 1 / (2 * bFun τ) := div_pos one_pos (by linarith [hbt.1])
        linarith
      have hR_c := (continuousOn_RstarFun hW (le_trans hu0 hτ.1) (le_trans hτ.2 hvT)).mono
        (Icc_subset_Icc_left (a₁ := LC) (a₂ := loC) (by unfold LC loC; norm_num))
      have hb_c : ContinuousOn (baseOpFun P (bFun τ)) (Icc loC (1 / (2 * bFun τ))) := by
        have hA_c : Continuous (fun s => (edgesReal s (bFun τ)).1) := by unfold edgesReal; dsimp only; fun_prop
        have hU_c : Continuous (fun s => (edgesReal s (bFun τ)).2.1) := by unfold edgesReal; dsimp only; fun_prop
        have hD_c : Continuous (fun s => (edgesReal s (bFun τ)).2.2.1) := by unfold edgesReal; dsimp only; fun_prop
        have hE_c : Continuous (fun s => (edgesReal s (bFun τ)).2.2.2) := by unfold edgesReal; dsimp only; fun_prop
        have hEd : ∀ s ∈ Icc loC (1 / (2 * bFun τ)),
            (edgesReal s (bFun τ)).1 ∈ Icc LC RC ∧ (edgesReal s (bFun τ)).2.1 ∈ Icc LC RC ∧
            (edgesReal s (bFun τ)).2.2.1 ∈ Icc LC RC ∧ (edgesReal s (bFun τ)).2.2.2 ∈ Icc LC RC := by
          intro s hs
          have hsb : bFun τ * s ≤ 1 / 2 := by have := (le_div_iff₀ (by linarith [hbt.1] : 0 < 2 * bFun τ)).mp hs.2; linarith
          have he := edgesReal_bounds hbt.1 hbt.2.1 (le_trans (by unfold LC loC; norm_num) hs.1) hsb
          exact ⟨⟨he.1.le, le_trans he.2.1.le he.2.2.1.le⟩, ⟨le_trans he.1.le he.2.1.le, he.2.2.1.le⟩,
                 ⟨le_trans he.2.2.2.1.le he.2.2.2.2.1, he.2.2.2.2.2.1.le⟩, ⟨he.2.2.2.1.le, le_trans he.2.2.2.2.1 he.2.2.2.2.2.1.le⟩⟩
        unfold baseOpFun
        exact ContinuousOn.div_const (ContinuousOn.add
          (continuousOn_const.mul ((hW.P_cont.comp hU_c.continuousOn fun s hs => (hEd s hs).2.1).sub
            (hW.P_cont.comp hA_c.continuousOn fun s hs => (hEd s hs).1)))
          ((hW.P_cont.comp hD_c.continuousOn fun s hs => (hEd s hs).2.2.1).sub
            (hW.P_cont.comp hE_c.continuousOn fun s hs => (hEd s hs).2.2.2))) _
      have hd_c : ContinuousOn (deltaOpFun P (bFun τ)) (Icc loC (1 / (2 * bFun τ))) :=
        (hR_c.sub hb_c).congr (fun s _ => by simp only [Pi.sub_apply, RstarFun]; ring)
      exact intervalIntegral.integral_add
        (hb_c.intervalIntegrable_of_Icc hlo_hi) (hd_c.intervalIntegrable_of_Icc hlo_hi)
    dsimp only [M, M_sm, area, GHatFun, PsiBase, PsiDelta]
    rw [hsplit_int, hH_aff τ hτ]
    field_simp [hb_ne, hlam_ne]; ring
  have hb_in_Ioo : ∀ τ ∈ Ioo u v, bFun τ ∈ Ioo ((229 : ℝ) / 200) BC := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_of_le_of_lt hu0 hτ.1
    have hτT : τ ≤ TC := le_trans hτ.2.le hvT
    have hbt := bFun_bounds hτ0.le hτT
    refine ⟨hbt.1, ?_⟩
    unfold bFun; have hB : 0 < BC := by unfold BC; norm_num
    nlinarith
  have hM_d1 : ∀ τ ∈ Ioo u v, HasDerivAt M_sm (M' τ) τ := by
    intro τ hτ
    have hb_d : HasDerivAt bFun (-3 * BC) τ := by
      unfold bFun
      exact (((hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id τ).const_mul 3)).const_mul BC).congr_deriv (by ring)
    have hbi := hb_in_Ioo τ hτ
    have h1 : HasDerivAt (fun x => (3 / 4) * (bFun x * hiC + area - 1 / 2 - TC))
        ((3 / 4) * (-3 * BC * hiC)) τ :=
      (((((hb_d.mul_const hiC).add_const area).sub_const (1 / 2)).sub_const TC).const_mul (3 / 4)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => (3 / (4 * lamC)) * (PsiBase P (bFun x) + PsiDelta P (bFun x)))
        ((3 / (4 * lamC)) * (-3 * BC) * (Psi' (bFun τ) + D' (bFun τ))) τ := by
      have hp : HasDerivAt (fun x => PsiBase P (bFun x)) (Psi' (bFun τ) * (-3 * BC)) τ := (hPsi1 (bFun τ) hbi).comp τ hb_d
      have hd : HasDerivAt (fun x => PsiDelta P (bFun x)) (D' (bFun τ) * (-3 * BC)) τ := (hD1 (bFun τ) hbi).comp τ hb_d
      exact ((hp.add hd).const_mul (3 / (4 * lamC))).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => lamC * bFun x * (H_mark W u + m * (x - u)))
        (lamC * ((-3 * BC) * (H_mark W u + m * (τ - u)) + bFun τ * m)) τ := by
      have ha : HasDerivAt (fun x => H_mark W u + m * (x - u)) m τ :=
        ((hasDerivAt_const τ (H_mark W u)).add (((hasDerivAt_id τ).sub_const u).const_mul m)).congr_deriv (by ring)
      exact ((hb_d.const_mul lamC).mul ha).congr_deriv (by ring)
    exact (h1.add h2).sub h3
  have hM_d2 : ∀ τ ∈ Ioo u v, HasDerivAt M' (M'' τ) τ := by
    intro τ hτ
    have hb_d : HasDerivAt bFun (-3 * BC) τ := by
      unfold bFun
      exact (((hasDerivAt_const τ (1 : ℝ)).sub ((hasDerivAt_id τ).const_mul 3)).const_mul BC).congr_deriv (by ring)
    have hbi := hb_in_Ioo τ hτ
    have hp2 : HasDerivAt (fun x => Psi' (bFun x)) (Psi'' (bFun τ) * (-3 * BC)) τ := (hPsi2 (bFun τ) hbi).comp τ hb_d
    have hd2 : HasDerivAt (fun x => D' (bFun x)) (D'' (bFun τ) * (-3 * BC)) τ := (hD2 (bFun τ) hbi).comp τ hb_d
    have h2 := (hp2.add hd2).const_mul ((3 / (4 * lamC)) * (-3 * BC))
    have ha : HasDerivAt (fun x => H_mark W u + m * (x - u)) m τ :=
      ((hasDerivAt_const τ (H_mark W u)).add (((hasDerivAt_id τ).sub_const u).const_mul m)).congr_deriv (by ring)
    have h3 := ((ha.const_mul (-3 * BC)).add (hb_d.mul_const m)).const_mul lamC
    exact (((hasDerivAt_const τ _).add h2).sub h3).congr_deriv (by dsimp only [M'']; ring)
  have hM_neg : ∀ τ ∈ Ioo u v, M'' τ ≤ 0 := by
    intro τ hτ
    have hbi := hb_in_Ioo τ hτ
    have h1 := hPsi_neg (bFun τ) hbi
    have h2 := hD_le (bFun τ) hbi
    have h3 := mark_concavity_params.2.2.2
    have hB_pos : 0 < BC := by unfold BC; norm_num
    have hlam_pos : 0 < lamC := lamC_pos
    have hcoeff_pos : 0 < (3 / (4 * lamC)) * (9 * BC ^ 2) := by positivity
    have hterm1 : (3 / (4 * lamC)) * (9 * BC ^ 2) * (Psi'' (bFun τ) + D'' (bFun τ)) ≤
        (3 / (4 * lamC)) * (9 * BC ^ 2) * (-(1 / 32) + 1 / 200) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff_pos.le
    have hterm2 : 6 * lamC * BC * m ≤ 6 * lamC * BC / 16 := by
      have : 0 ≤ 6 * lamC * BC := by positivity
      have := mul_le_mul_of_nonneg_left hm_le this; linarith
    dsimp only [M'']
    have h3' : (3 / (4 * lamC)) * (9 * BC ^ 2) * (1 / 32 - 1 / 200) > 6 * lamC * BC / 16 := by
      have : (3 / (4 * lamC)) * (9 * BC ^ 2) * (1 / 32 - 1 / 200) =
          (3 : ℝ) / 4 * 9 * BC ^ 2 * (1 / 32 - 1 / 200) / lamC := by ring
      linarith
    linarith
  -- Continuity of `M_sm` on `[u, v]` (via closed forms of `PsiBase` and `PsiDelta`!)
  have hM_cont : ContinuousOn M_sm (Icc u v) := by
    -- Every `τ ∈ [u, v]` has `bFun τ ∈ [BC(1-3T), BC] ⊂ (229/200, 6/5)`, where `PsiBase` & `PsiDelta` are differentiable!
    have hopen : ∀ τ ∈ Icc u v, bFun τ ∈ Ioo ((229 : ℝ) / 200) (6 / 5) := fun τ hτ => by
      have hbt := bFun_bounds (le_trans hu0 hτ.1) (le_trans hτ.2 hvT)
      exact ⟨hbt.1, lt_of_le_of_lt hbt.2.1 hbt.2.2⟩
    -- Even cleaner: `PsiBase` & `PsiDelta` are continuous on `[BC(1-3T), BC]` by closed-form continuity!
    -- Wait: at `u = 0`, `bFun 0 = BC` is the right endpoint of `(229/200, BC)`. Use closed-form continuity on `Icc (229/200) BC`?
    -- Actually `PsiBase_eq_closed` and `PsiDelta_eq_closed` hold for ALL `b ∈ Ioo (229/200) (6/5)`?
    -- Check: `PsiBase_eq_closed` uses `hb2 : b ≤ BC`, which holds for ALL `τ ∈ Icc u v` (`bFun τ ≤ BC`)!
    -- And all pieces in `PsiBase_eq_closed` and `PsiDelta_eq_closed` are continuous functions of `b` on `Ioc (229/200) BC`!
    -- We prove `ContinuousOn (PsiBase P) (Ioc (229/200) BC)` and `ContinuousOn (PsiDelta P) (Ioc (229/200) BC)` cleanly!
    have hrb_c : ContinuousOn rbFun (Ioc ((229 : ℝ) / 200) BC) := by
      unfold rbFun
      refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) ?_
      intro b hb; have := gC_bounds.2; linarith [hb.1]
    have hF0_c : ContinuousOn (F0Fun P) (Icc LC RC) := by
      unfold F0Fun FFun
      refine (ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.div_const ?_ _) ?_) _).sub continuousOn_const
      · exact hW.P_cont.comp ((continuous_const.mul (continuous_id.min continuous_const)).add continuous_const).continuousOn
          fun s hs => A_box_sub_Icc (gs_lo_in_A_box (le_min hs.1 (by unfold LC rC; norm_num)) (min_le_right _ _))
      · exact (continuous_const.mul (((continuous_const.mul ((continuous_id.min continuous_const).pow 2)).div_const _).add
          ((continuous_const.mul ((continuous_id.min continuous_const).pow 3)).div_const _))).continuousOn
    have hq_c : Continuous quadIntReal := by
      unfold quadIntReal
      exact (continuous_const.mul (continuous_const.sub continuous_id)).add
        ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).div_const _)
    have hPsi_c : ContinuousOn (PsiBase P) (Ioc ((229 : ℝ) / 200) BC) := by
      have hFpos_c : ContinuousOn (fun s => FposFun P (gC * s)) (Icc (-1 / 2) (9 / 20)) := by
        unfold FposFun
        refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)) (continuousOn_const.mul ?_)
        · exact hW.P_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
            fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, gC_bounds.1, gC_bounds.2]
        · exact hW.P_cont.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
            fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, gC_bounds.1, gC_bounds.2]
        · exact hW.P_cont.comp ((continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const).continuousOn
            fun s hs => by unfold LC RC; constructor <;> nlinarith only [hs.1, hs.2, gC_bounds.1, gC_bounds.2]
      have hIntF_c : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, FposFun P (gC * s)) (Icc (-1 / 2) (9 / 20)) :=
        (intervalIntegral.continuousOn_primitive_interval' (μ := volume)
          (hFpos_c.intervalIntegrable_of_Icc (by norm_num))
          (Set.mem_uIcc_of_le (a := (-1 / 2 : ℝ)) (b := (9 / 20 : ℝ)) (x := (0 : ℝ)) (by norm_num) (by norm_num))).mono
          (by rw [Set.uIcc_of_le (by norm_num)])
      refine ContinuousOn.congr ?_ (fun b hb => PsiBase_eq_closed hW hb.1 hb.2)
      refine (((continuousOn_const.mul (continuousOn_const.sub
        (hW.H_cont.comp (continuous_const.sub (continuous_id.div_const 3)).continuousOn
          fun b hb => by simp only [Pi.sub_apply, id_eq]; unfold LC RC; constructor <;> linarith [hb.1, hb.2, BC_bounds.2.2]))).sub
        ((continuousOn_id.div_const 2).mul continuousOn_const)).sub continuousOn_const).add
        ((continuousOn_id.sub continuousOn_const).mul
          (hIntF_c.comp hrb_c fun b hb => by have h := rbFun_bounds hb.1 hb.2; constructor <;> linarith [h.1, h.2.1]))
    have hDel_c : ContinuousOn (PsiDelta P) (Ioc ((229 : ℝ) / 200) BC) := by
      have hIU_p : ContinuousOn (fun x => ∫ v in x..rC, (v - 2 / 3) * F0Fun P v) (Icc LC RC) := by
        have hgc : ContinuousOn (fun v => (v - 2 / 3) * F0Fun P v) (Icc LC RC) :=
          (continuous_id.sub continuous_const).continuousOn.mul hF0_c
        have h1 : ContinuousOn (fun x => ∫ v in rC..x, (v - 2 / 3) * F0Fun P v) (Icc LC RC) :=
          (intervalIntegral.continuousOn_primitive_interval' (μ := volume)
            (hgc.intervalIntegrable_of_Icc (by unfold LC RC; norm_num))
            (Set.mem_uIcc_of_le (a := LC) (b := RC) (x := rC) (by unfold LC rC; norm_num) (by unfold rC RC; norm_num))).mono
            (by rw [Set.uIcc_of_le (by unfold LC RC; norm_num)])
        exact h1.neg.congr (fun x _ => intervalIntegral.integral_symm rC x)
      have hIA1_p : ContinuousOn (fun x => ∫ s in loC..x, s * F0Fun P (gC * s + loC)) (Icc (-1 / 2) (1 / 2)) := by
        have hgc : ContinuousOn (fun s => s * F0Fun P (gC * s + loC)) (Icc (-1 / 2) (1 / 2)) :=
          continuousOn_id.mul (hF0_c.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
            fun s hs => by unfold LC RC loC; constructor <;> nlinarith only [hs.1, hs.2, gC_bounds.1, gC_bounds.2])
        exact (intervalIntegral.continuousOn_primitive_interval' (μ := volume)
          (hgc.intervalIntegrable_of_Icc (by norm_num))
          (Set.mem_uIcc_of_le (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (x := loC) (by unfold loC; norm_num) (by unfold loC; norm_num))).mono
          (by rw [Set.uIcc_of_le (by norm_num)])
      have hIA2_p : ContinuousOn (fun x => ∫ u in x..(0 : ℝ), (u + 1 / 2) * F0Fun P (u + loC)) (Icc (-1 / 6) (1 / 6)) := by
        have hgc : ContinuousOn (fun u => (u + 1 / 2) * F0Fun P (u + loC)) (Icc (-1 / 6) (1 / 6)) :=
          (continuous_id.add continuous_const).continuousOn.mul
            (hF0_c.comp (continuous_id.add continuous_const).continuousOn
              fun u hu => by unfold LC RC loC; constructor <;> linarith [hu.1, hu.2])
        have h1 := (intervalIntegral.continuousOn_primitive_interval' (μ := volume)
          (hgc.intervalIntegrable_of_Icc (by norm_num))
          (Set.mem_uIcc_of_le (a := (-1 / 6 : ℝ)) (b := (1 / 6 : ℝ)) (x := (0 : ℝ)) (by norm_num) (by norm_num))).mono
          (by rw [Set.uIcc_of_le (by norm_num)])
        exact h1.neg.congr (fun x _ => intervalIntegral.integral_symm 0 x)
      have hIQ1_p : Continuous (fun x => ∫ s in loC..x, quadIntReal (gC * s + loC) * s ^ 2) :=
        intervalIntegral.continuous_primitive (fun a b => ((hq_c.comp ((continuous_const.mul continuous_id).add continuous_const)).mul (continuous_pow 2)).intervalIntegrable a b) loC
      have hIQ2_p : Continuous (fun x => ∫ u in x..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2) := by
        have heq : (fun x => ∫ u in x..(0 : ℝ), quadIntReal (u + loC) * (u + 1 / 2) ^ 2) =
            fun x => -(∫ u in (0 : ℝ)..x, quadIntReal (u + loC) * (u + 1 / 2) ^ 2) := by
          ext x; exact intervalIntegral.integral_symm 0 x
        rw [heq]
        exact (intervalIntegral.continuous_primitive (fun a b => ((hq_c.comp (continuous_id.add continuous_const)).mul ((continuous_id.add continuous_const).pow 2)).intervalIntegrable a b) 0).neg
      have hinv1 : ContinuousOn (fun b : ℝ => 1 / b) (Ioc ((229 : ℝ) / 200) BC) :=
        continuousOn_const.div continuousOn_id (fun b hb => by linarith [hb.1])
      have hinv2 : ContinuousOn (fun b : ℝ => 1 / b ^ 2) (Ioc ((229 : ℝ) / 200) BC) :=
        continuousOn_const.div (continuous_pow 2).continuousOn (fun b hb => pow_ne_zero 2 (by linarith [hb.1]))
      refine ContinuousOn.congr ?_ (fun b hb => PsiDelta_eq_closed hW hb.1 hb.2)
      have hgrb_mem : ∀ b ∈ Ioc ((229 : ℝ) / 200) BC, gC * rbFun b ∈ Icc (-1 / 6 : ℝ) (1 / 6) := fun b hb => by
        have h := rbFun_bounds hb.1 hb.2; have hg := gC_bounds; constructor <;> nlinarith
      have hrb_mem : ∀ b ∈ Ioc ((229 : ℝ) / 200) BC, rbFun b ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun b hb => by
        have h := rbFun_bounds hb.1 hb.2; constructor <;> linarith [h.1, h.2.1]
      have hU_mem : ∀ b ∈ Ioc ((229 : ℝ) / 200) BC, 2 / 3 - b / 3 ∈ Icc LC RC := fun b hb => by
        unfold LC RC; constructor <;> linarith [hb.1, hb.2, BC_bounds.2.2]
      refine (continuousOn_const.mul (((hinv1.mul (hIU_p.comp (continuous_const.sub (continuous_id.div_const 3)).continuousOn hU_mem)).sub
        ((continuousOn_id.mul (hIA1_p.comp hrb_c hrb_mem)).add (hinv1.mul (hIA2_p.comp (continuousOn_const.mul hrb_c) hgrb_mem)))).add
        ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun b hb => by simp only [Pi.mul_apply, id_eq]; linarith [hb.1])).mul continuousOn_const))).sub
        (continuousOn_const.mul ((((continuousOn_const.mul ((continuousOn_id.mul (hIQ1_p.continuousOn.comp hrb_c (fun _ _ => mem_univ _))).add
          (hinv2.mul (hIQ2_p.continuousOn.comp (continuousOn_const.mul hrb_c) (fun _ _ => mem_univ _))))).add
          ((continuousOn_const.div (continuousOn_const.mul (continuous_pow 2).continuousOn)
            (fun b hb => by simp only [Pi.mul_apply]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith [hb.1])))).mul continuousOn_const)).add
          (((continuousOn_id.mul continuousOn_const).div_const 81).add
            (continuousOn_const.div (continuousOn_const.mul (continuous_pow 2).continuousOn)
              (fun b hb => by simp only [Pi.mul_apply]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith [hb.1])))))).add
          (continuousOn_const.mul ((continuousOn_id.div_const 18).add
            (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
              (fun b hb => mul_ne_zero (by norm_num) (by linarith [hb.1])))))))
    have hb_cont : Continuous bFun := by unfold bFun; fun_prop
    have hb_maps : ∀ τ ∈ Icc u v, bFun τ ∈ Ioc ((229 : ℝ) / 200) BC := fun τ hτ => by
      have hbt := bFun_bounds (le_trans hu0 hτ.1) (le_trans hτ.2 hvT)
      exact ⟨hbt.1, hbt.2.1⟩
    dsimp only [M_sm]
    exact (((continuousOn_const.mul ((((hb_cont.continuousOn.mul continuousOn_const).add continuousOn_const).sub continuousOn_const).sub continuousOn_const)).add
      (continuousOn_const.mul ((hPsi_c.comp hb_cont.continuousOn hb_maps).add (hDel_c.comp hb_cont.continuousOn hb_maps)))).sub
      ((continuousOn_const.mul hb_cont.continuousOn).mul (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))))
  have hMu : 0 ≤ M_sm u := by
    rw [← hM_eq u ⟨le_refl u, huv⟩]
    have hbu := (bFun_bounds hu0 (le_trans huv hvT)).1
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (hW.mark_knots p hp_lt.le))
  have hMv : 0 ≤ M_sm v := by
    rw [← hM_eq v ⟨huv, le_refl v⟩]
    have hbv := (bFun_bounds (le_trans hu0 huv) hvT).1
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (hW.mark_knots (p + 1) hp_lt))
  have hM_nn := nonneg_of_second_deriv_nonpos huv hM_cont hM_d1 hM_d2 hM_neg hMu hMv t ⟨hp_le, ht_lt_p1.le⟩
  rw [← hM_eq t ⟨hp_le, ht_lt_p1.le⟩] at hM_nn
  have hbt := (bFun_bounds ht0 ht1).1
  have hsub_nn : 0 ≤ GHatFun W P t - lamC * H_mark W t :=
    nonneg_of_mul_nonneg_right hM_nn (by linarith)
  linarith

/-! ### Exact Mark Identity & Master 4-Region Sub-Eigenfunction Theorem -/

/-- On every marked step (`1/2 < b(t) * x`), `rowOp (subEigen W P) x t h = GHatFun W P (tNext x t)`. -/
theorem rowOp_subEigen_eq_GHat_on_mark {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {x t : ℝ} {σ : ℤ} {h : ℝ} (hv : validState x t σ h) (hbx : 1 / 2 < bFun t * x) :
    rowOp (subEigen W P) x t h = GHatFun W P (tNext x t) := by
  rw [rowOp_eq_mark (subEigen W P) hv hbx]
  set t' := tNext x t
  have ht'_pos : 0 < t' := by
    have hne : t' ≠ 0 := fun h0 => not_le_of_gt hbx (tNext_eq_zero_iff.mp h0)
    exact lt_of_le_of_ne (tNext_bounds x t).1 (Ne.symm hne)
  have ht'_le : t' ≤ TC := (tNext_bounds x t).2
  have hbt := bFun_bounds ht'_pos.le ht'_le
  set b := bFun t'
  have hb_pos : 0 < b := by linarith [hbt.1]
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hc1 : loC ≤ 1 / (2 * b) := by
    unfold loC; have : 0 < 1 / (2 * b) := by positivity
    linarith
  have hc2 : 1 / (2 * b) ≤ (1 / 2 + TC) / b := by
    rw [div_le_div_iff₀ (by linarith) hb_pos]; nlinarith [TC_bounds.1, hb_pos]
  have hc3 : (1 / 2 + TC) / b ≤ hiC := by
    have h1 := high_branch_in_J
    have h2 : BC * (1 - 3 * TC) ≤ b := by
      unfold b bFun; have hB : 0 < BC := (by unfold BC; norm_num); nlinarith
    have h3 : (1 / 2 + TC) / b ≤ (1 / 2 + TC) / (BC * (1 - 3 * TC)) :=
      div_le_div_of_nonneg_left (by linarith [TC_bounds.1]) (by linarith [BC_bounds.1]) h2
    linarith
  have hII : IntervalIntegrable (fun s => subEigen W P s t' 0) volume loC hiC := by
    have h2 : IntegrableOn (fun s => (2 : ℝ) * subEigenNorm W P s t' 0) (Icc LC RC) volume :=
      (integrableOn_subEigenNorm hW t' 0).const_mul 2
    have h : IntegrableOn (fun s => subEigen W P s t' 0) (Icc LC RC) volume :=
      MeasureTheory.IntegrableOn.congr_fun h2
        (fun s _ => by unfold subEigenNorm; ring) measurableSet_Icc
    exact (h.mono_set (uIcc_subset_Icc (by unfold LC loC RC; constructor <;> norm_num)
      (by unfold LC hiC RC; constructor <;> norm_num))).intervalIntegrable
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by unfold loC hiC; norm_num)]
  have hm1 : 1 / (2 * b) ∈ uIcc loC hiC := Set.mem_uIcc_of_le hc1 (le_trans hc2 hc3)
  have hm2 : (1 / 2 + TC) / b ∈ uIcc loC hiC := Set.mem_uIcc_of_le (le_trans hc1 hc2) hc3
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hII.mono_set (uIcc_subset_uIcc left_mem_uIcc hm1))
    (hII.mono_set (uIcc_subset_uIcc hm1 right_mem_uIcc))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hII.mono_set (uIcc_subset_uIcc hm1 hm2))
    (hII.mono_set (uIcc_subset_uIcc hm2 right_mem_uIcc))
  -- 1. `[loC, 1/(2b)]`
  have hI1 : ∫ s in loC..(1 / (2 * b)), subEigen W P s t' 0 =
      (1 / lamC) * ∫ s in loC..(1 / (2 * b)), RstarFun P b s := by
    have hcongr : ∫ s in loC..(1 / (2 * b)), subEigen W P s t' 0 =
        ∫ s in loC..(1 / (2 * b)), (1 / lamC) * RstarFun P b s := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le hc1] at hs
      have hsb : bFun t' * s ≤ 1 / 2 := by
        have h1 := (le_div_iff₀ (by linarith : 0 < 2 * b)).mp hs.2; dsimp only [b] at h1; linarith
      dsimp only; unfold subEigen; rw [if_neg ht'_pos.ne', if_pos ⟨ht'_pos, ht'_le⟩, if_pos hsb]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  -- 2. `[1/(2b), (1/2 + TC)/b]`
  have hI2 : ∫ s in (1 / (2 * b))..((1 / 2 + TC) / b), subEigen W P s t' 0 =
      (BC * (P mCutC - P (1 / (2 * BC)))) / b := by
    have hcongr2 : ∫ s in Ioc (1 / (2 * b)) ((1 / 2 + TC) / b), subEigen W P s t' 0 =
        ∫ s in Ioc (1 / (2 * b)) ((1 / 2 + TC) / b), H_mark W (b * s - 1 / 2) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        have hsb : ¬ bFun t' * s ≤ 1 / 2 := by
          have h1 := (div_lt_iff₀ (by linarith : 0 < 2 * b)).mp hs.1; dsimp only [b] at h1; linarith
        have hst : bFun t' * s - 1 / 2 ≤ TC := by
          have h1 := (le_div_iff₀ hb_pos).mp hs.2; dsimp only [b] at h1; linarith
        unfold subEigen; rw [if_neg ht'_pos.ne', if_pos ⟨ht'_pos, ht'_le⟩, if_neg hsb, min_eq_right hst]
    rw [intervalIntegral.integral_of_le hc2, hcongr2, ← intervalIntegral.integral_of_le hc2]
    have hsub := intervalIntegral.integral_comp_mul_sub (f := H_mark W) (a := 1 / (2 * b)) (b := (1 / 2 + TC) / b) hb_ne (1 / 2)
    have hlo_v : b * (1 / (2 * b)) - 1 / 2 = 0 := by field_simp [hb_ne]; ring
    have hhi_v : b * ((1 / 2 + TC) / b) - 1 / 2 = TC := by field_simp [hb_ne]; ring
    rw [hlo_v, hhi_v] at hsub
    have hH_area : ∫ u in (0 : ℝ)..TC, H_mark W u = BC * (P mCutC - P (1 / (2 * BC))) := by
      have hB_ne : BC ≠ 0 := by unfold BC; norm_num
      have hsub2 := intervalIntegral.integral_comp_mul_add (f := W) (a := 0) (b := TC)
        (inv_ne_zero hB_ne) (1 / (2 * BC))
      have hsimp : (fun u => W (BC⁻¹ * u + 1 / (2 * BC))) = H_mark W := by
        ext u; unfold H_mark; congr 1; ring
      have hlo2 : BC⁻¹ * (0 : ℝ) + 1 / (2 * BC) = 1 / (2 * BC) := by ring
      have hhi2 : BC⁻¹ * TC + 1 / (2 * BC) = mCutC := by unfold mCutC; ring
      rw [hsimp, hlo2, hhi2, hW.integral_W _ _ (by unfold LC BC; norm_num) (by unfold BC RC; norm_num)
        (by unfold LC mCutC BC TC; norm_num) (by unfold mCutC BC TC RC; norm_num)] at hsub2
      simpa [smul_eq_mul, inv_inv] using hsub2
    rw [hsub, smul_eq_mul, hH_area]; ring
  -- 3. `[(1/2 + TC)/b, hiC]`
  have hI3 : ∫ s in ((1 / 2 + TC) / b)..hiC, subEigen W P s t' 0 = hiC - (1 / 2 + TC) / b := by
    have hcongr3 : ∫ s in Ioc ((1 / 2 + TC) / b) hiC, subEigen W P s t' 0 =
        ∫ _ in Ioc ((1 / 2 + TC) / b) hiC, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        have hst : TC < bFun t' * s - 1 / 2 := by
          have h1 := (div_lt_iff₀ hb_pos).mp hs.1; dsimp only [b] at h1; linarith
        have hsb : ¬ bFun t' * s ≤ 1 / 2 := by linarith [TC_bounds.1]
        unfold subEigen H_mark
        rw [if_neg ht'_pos.ne', if_pos ⟨ht'_pos, ht'_le⟩, if_neg hsb, min_eq_left hst.le,
            show 1 / (2 * BC) + TC / BC = mCutC from rfl]
        exact hW.W_eq_one mCutC ⟨le_refl _, by unfold mCutC BC TC RC; norm_num⟩
    rw [intervalIntegral.integral_of_le hc3, hcongr3,
        ← intervalIntegral.integral_of_le hc3, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  unfold GHatFun; dsimp only
  rw [show bFun t' = b from rfl]
  rw [← hsp1, ← hsp2, hI1, hI2, hI3]
  set I_R := ∫ s in loC..(1 / (2 * b)), RstarFun P b s
  field_simp [hb_ne]; ring

/-- **Master 4-Region Sub-Eigenfunction Theorem (`subEigenNorm_valid`):**
Given any certified witness `(W, P, H, J)` satisfying `WitnessHyp W P H J`,
`subEigenNorm W P` satisfies ALL hypotheses of `exists_rowTower_latticeBlock`:
1. `0 ≤ subEigenNorm W P x t h ≤ 1` on every valid state;
2. `IntegrableOn` on `Icc LC RC` for all `(t', h')`;
3. `lamC * subEigenNorm W P x t h ≤ rowOp (subEigenNorm W P) x t h` on every valid state;
4. `3 / 40 ≤ subEigenNorm W P 0 0 0`. -/
theorem subEigenNorm_valid {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) :
    (∀ x t σ h, validState x t σ h → 0 ≤ subEigenNorm W P x t h ∧ subEigenNorm W P x t h ≤ 1) ∧
    (∀ t' h', IntegrableOn (fun s => subEigenNorm W P s t' h') (Icc LC RC) volume) ∧
    (∀ x t σ h, validState x t σ h →
      lamC * subEigenNorm W P x t h ≤ rowOp (subEigenNorm W P) x t h) ∧
    (3 : ℝ) / 40 ≤ subEigenNorm W P 0 0 0 := by
  refine ⟨subEigenNorm_bounds hW, integrableOn_subEigenNorm hW, ?_, subEigenNorm_root_pos hW⟩
  intro x t σ h hv
  unfold subEigenNorm
  rw [rowOp_const_mul]
  suffices hmain : lamC * subEigen W P x t h ≤ rowOp (subEigen W P) x t h by linarith
  by_cases hbx : bFun t * x ≤ 1 / 2
  · -- Unmarked step (`b(t) * x ≤ 1/2`)
    rcases hv.2.2.2 with (⟨rfl, hx1, hx2, hh⟩ | ⟨htpos, hx1, hx2, rfl⟩)
    · -- Case 1: `t = 0, BC * x ≤ 1/2, |h| ≤ κC`
      have hb0 : bFun 0 = BC := by unfold bFun; ring
      have hbx' : BC * x ≤ 1 / 2 := by rwa [hb0] at hbx
      have hv0 : validState x 0 σ 0 := ⟨hv.1, hv.2.1, hv.2.2.1, Or.inl ⟨rfl, hx1, hx2, by rw [abs_zero]; exact κC_pos.le⟩⟩
      have hA := prop2A_shift_bound hW hx1 hbx' hh
      have hB := prop2B_zero_h_bound hW hv0 hbx
      rw [hb0] at hB
      have hC := ord_Rstar_ge_lam_W hW hx1 hbx'
      have hsub0 : subEigen W P x 0 h = fhFun W x h := if_pos rfl
      rw [hsub0]; rw [mul_sub] at hA; linarith
    · -- Case 2: `0 < t ≤ TC, b(t) * x ≤ 1/2, h = 0`
      have hB := prop2B_zero_h_bound hW hv hbx
      unfold subEigen; rw [if_neg htpos.ne', if_pos ⟨htpos, hv.2.2.1⟩, if_pos hbx]
      have hlp := lamC_pos.ne'
      rw [mul_div_cancel₀ _ hlp]
      exact hB
  · -- Marked step (`1/2 < b(t) * x`)
    have hbx_gt : 1 / 2 < bFun t * x := lt_of_not_ge hbx
    rw [rowOp_subEigen_eq_GHat_on_mark hW hv hbx_gt]
    have ht'_eq : tNext x t = min TC (bFun t * x - 1 / 2) := by
      unfold tNext; exact max_eq_right (le_min TC_bounds.1.le (by linarith))
    have ht'_b := tNext_bounds x t
    have hmark := mark_GHat_ge_lam_H hW ht'_b.1 ht'_b.2
    -- Show `subEigen W P x t h = H_mark W (tNext x t)` for BOTH `t = 0` and `0 < t ≤ TC`!
    have hsub_eq : subEigen W P x t h = H_mark W (tNext x t) := by
      rw [ht'_eq]
      rcases hv.2.2.2 with (⟨rfl, hx1, hx2, hh⟩ | ⟨htpos, _, _, rfl⟩)
      · unfold subEigen; rw [if_pos rfl]
        have hb0 : bFun 0 = BC := by unfold bFun; ring
        rw [hb0] at hbx_gt ⊢
        have hx_ge : 1 / (2 * BC) ≤ x := (div_le_iff₀ (by unfold BC; norm_num : (0 : ℝ) < 2 * BC)).mpr (by linarith)
        rw [fhFun_eq_W_on_high hx_ge hh]
        unfold H_mark
        by_cases hT : BC * x - 1 / 2 ≤ TC
        · rw [min_eq_right hT]
          congr 1; have hB_ne : BC ≠ 0 := (by unfold BC; norm_num); field_simp [hB_ne]; ring
        · rw [min_eq_left (le_of_not_ge hT)]
          have hx_cut : mCutC ≤ x := by
            unfold mCutC; have hB_pos : 0 < BC := (by unfold BC; norm_num)
            rw [show 1 / (2 * BC) + TC / BC = (1 / 2 + TC) / BC by ring, div_le_iff₀ hB_pos]; linarith
          rw [show 1 / (2 * BC) + TC / BC = mCutC from rfl,
              hW.W_eq_one x ⟨hx_cut, hx2⟩, hW.W_eq_one mCutC ⟨le_refl _, by unfold mCutC BC TC RC; norm_num⟩]
      · unfold subEigen; rw [if_neg htpos.ne', if_pos ⟨htpos, hv.2.2.1⟩, if_neg hbx]
    rw [hsub_eq]; exact hmark

end RowMemoryBehrend
