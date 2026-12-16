import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import RowMemoryBehrend.Params
import RowMemoryBehrend.ReductionCore

/-!
# One-Sided Chord Lemma for `R_B^* W(x) ≥ λ W(x)` (`RowMemoryBehrend.ChordLemma`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Extends the certified finite ordinary-node inequalities (`R_B^* W(x_i) ≥ aux * W(x_i)` for
`0 ≤ i ≤ 22,640` and `R_B^* W ≥ λ W + curvUB / (8 n^2)` at the two exact non-grid breakpoints
`xStarC`, `xDStarC`) to all real `x ∈ [LC, 1/(2 BC)]` via the exact one-sided MVT chord bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set

/-! ### Abstract One-Sided MVT Chord Lemma -/

/-- If `φ` is continuous on `[u, v]`, has derivative `φ'` on `(u, v)`, and
`φ' x₂ - φ' x₁ ≤ K * (x₂ - x₁)` for all `u < x₁ ≤ x₂ < v` (`0 ≤ K`),
then `φ x ≥ min (φ u) (φ v) - (K / 8) * (v - u)^2` for all `x ∈ [u, v]`. -/
theorem one_sided_chord_of_deriv_lip {φ φ' : ℝ → ℝ} {u v K M : ℝ}
    (huv : u ≤ v) (hK : 0 ≤ K)
    (hcont : ContinuousOn φ (Icc u v))
    (hderiv : ∀ x ∈ Ioo u v, HasDerivAt φ (φ' x) x)
    (hlip : ∀ x₁ x₂, u < x₁ → x₁ ≤ x₂ → x₂ < v → φ' x₂ - φ' x₁ ≤ K * (x₂ - x₁))
    (hMu : M ≤ φ u) (hMv : M ≤ φ v) :
    ∀ x ∈ Icc u v, M - (K / 8) * (v - u) ^ 2 ≤ φ x := by
  intro x ⟨hux, hxv⟩
  by_cases hxu : x = u
  · subst hxu; nlinarith [sq_nonneg (v - x)]
  by_cases hxv_eq : x = v
  · subst hxv_eq; nlinarith [sq_nonneg (x - u)]
  have hux' : u < x := lt_of_le_of_ne hux (Ne.symm hxu)
  have hxv' : x < v := lt_of_le_of_ne hxv hxv_eq
  let ψ : ℝ → ℝ := fun t => φ t - (K / 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t => φ' t - K * t
  have hcont_ψ : ContinuousOn ψ (Icc u v) :=
    hcont.sub (continuousOn_const.mul (continuous_pow 2).continuousOn)
  have hderiv_ψ : ∀ t ∈ Ioo u v, HasDerivAt ψ (ψ' t) t := fun t ht => by
    have hsq : HasDerivAt (fun s : ℝ => (K / 2) * s ^ 2) (K * t) t := by
      have h1 := (hasDerivAt_pow 2 t).const_mul (K / 2)
      convert h1 using 1; ring
    exact (hderiv t ht).sub hsq
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' hux'
    (hcont_ψ.mono (Icc_subset_Icc_right hxv))
    (fun t ht => hderiv_ψ t ⟨ht.1, lt_trans ht.2 hxv'⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' hxv'
    (hcont_ψ.mono (Icc_subset_Icc_left hux))
    (fun t ht => hderiv_ψ t ⟨lt_trans hux' ht.1, ht.2⟩)
  have hc12 : c₁ ≤ c₂ := le_of_lt (lt_trans hc₁.2 hc₂.1)
  have hanti : ψ' c₂ ≤ ψ' c₁ := by
    dsimp only [ψ']
    have := hlip c₁ c₂ hc₁.1 hc12 hc₂.2
    linarith
  have hdiv_le : (ψ v - ψ x) / (v - x) ≤ (ψ x - ψ u) / (x - u) := by linarith
  have hcross : (ψ v - ψ x) * (x - u) ≤ (ψ x - ψ u) * (v - x) := by
    have h1 := (div_le_div_iff₀ (sub_pos.mpr hxv') (sub_pos.mpr hux')).mp hdiv_le
    linarith
  have hcomb : (v - u) * ψ x ≥ (v - x) * ψ u + (x - u) * ψ v := by linarith
  have hquad_id : (v - u) * ((K / 2) * x ^ 2) - (v - x) * ((K / 2) * u ^ 2) - (x - u) * ((K / 2) * v ^ 2) =
      -(K / 2) * (v - u) * (x - u) * (v - x) := by ring
  have hφ_comb : (v - u) * φ x ≥ (v - x) * φ u + (x - u) * φ v - (K / 2) * (v - u) * (x - u) * (v - x) := by
    dsimp only [ψ] at hcomb; linarith
  have hM_comb : (v - u) * M ≤ (v - x) * φ u + (x - u) * φ v := by nlinarith
  have hprod_le : (x - u) * (v - x) ≤ (v - u) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((x - u) - (v - x))]
  have hvu_pos : 0 < v - u := by linarith
  have hK_term : (K / 2) * (v - u) * (x - u) * (v - x) ≤ (v - u) * ((K / 8) * (v - u) ^ 2) := by
    have h1 : (K / 2) * (v - u) ≥ 0 := by nlinarith
    have h2 : (K / 2) * (v - u) * ((x - u) * (v - x)) ≤ (K / 2) * (v - u) * ((v - u) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hprod_le h1
    linarith
  nlinarith

/-! ### Derivatives of `P` and `FFun P` and One-Sided Slope Helpers -/

/-- `P` is differentiable at every interior point `y ∈ (LC, RC)` with derivative `W y`. -/
lemma hasDerivAt_P {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {y : ℝ}
    (hy1 : LC < y) (hy2 : y < RC) : HasDerivAt P (W y) y := by
  have hI : ∀ z ∈ Ioo LC RC, P z = P LC + ∫ s in LC..z, W s := fun z hz => by
    rw [hW.integral_W LC z (le_refl _) (by unfold LC RC; norm_num) hz.1.le hz.2.le]; ring
  have hcontAt : ContinuousAt W y := hW.W_cont.continuousAt (Icc_mem_nhds hy1 hy2)
  have hint : IntervalIntegrable W volume LC y :=
    (hW.W_cont.mono (uIcc_subset_Icc ⟨le_refl _, by unfold LC RC; norm_num⟩ ⟨hy1.le, hy2.le⟩)).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter W (nhds y) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hW.W_cont.mono Ioo_subset_Icc_self) y ⟨hy1, hy2⟩
  have hd := (intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt).const_add (P LC)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy1 hy2] with z hz
  exact hI z hz

/-- `FFun P` composed with an affine map `e(x) = e₀ + c * x` staying inside `[LC, rC]` has derivative `c * SFun W (e x)`. -/
lemma hasDerivAt_FFun_affine {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {e₀ c x : ℝ} (h1 : LC ≤ e₀ + c * x) (h2 : e₀ + c * x ≤ rC)
    (hstay : ∀ᶠ y in nhds x, e₀ + c * y ≤ rC) :
    HasDerivAt (fun y => FFun P (e₀ + c * y)) (c * SFun W (e₀ + c * x)) x := by
  have hg_neg : gC < 0 := gC_bounds.2.trans (by norm_num)
  have hg_ne : gC ≠ 0 := hg_neg.ne
  have hgs_lo : LC < gC * (e₀ + c * x) + loC := by
    have := (gs_lo_in_A_box h1 h2).1; rw [A_loC_eq] at this; unfold LC; linarith
  have hgs_hi : gC * (e₀ + c * x) + loC < RC := by
    have := (gs_lo_in_A_box h1 h2).2; rw [A_hiC_eq] at this; unfold RC; linarith
  have he_d : HasDerivAt (fun y => e₀ + c * y) c x := by
    simpa using (hasDerivAt_id x |>.const_mul c).const_add e₀
  have hgs_d : HasDerivAt (fun y => gC * (e₀ + c * y) + loC) (gC * c) x := by
    simpa using (he_d.const_mul gC).add_const loC
  have hP_d : HasDerivAt (fun y => P (gC * (e₀ + c * y) + loC)) (W (gC * (e₀ + c * x) + loC) * (gC * c)) x :=
    (hasDerivAt_P hW hgs_lo hgs_hi).comp x hgs_d
  have hP_div : HasDerivAt (fun y => P (gC * (e₀ + c * y) + loC) / gC)
      (c * W (gC * (e₀ + c * x) + loC)) x := by
    convert hP_d.div_const gC using 1
    field_simp [hg_ne]
  have hpoly_d : HasDerivAt (fun y => κC * (p1C * (e₀ + c * y) ^ 2 / 2 + p2C * (e₀ + c * y) ^ 3 / 3))
      (c * (κC * (e₀ + c * x) * (p1C + p2C * (e₀ + c * x)))) x := by
    have h2d := ((he_d.pow 2).const_mul p1C).div_const 2
    have h3d := ((he_d.pow 3).const_mul p2C).div_const 3
    exact ((h2d.add h3d).const_mul κC).congr_deriv (by norm_num; ring)
  have hsum_d : HasDerivAt (fun y => (P (gC * (e₀ + c * y) + loC) / gC +
        κC * (p1C * (e₀ + c * y) ^ 2 / 2 + p2C * (e₀ + c * y) ^ 3 / 3)) / (2 * lamC))
      (c * SFun W (e₀ + c * x)) x := by
    convert (hP_div.add hpoly_d).div_const (2 * lamC) using 1
    unfold SFun; ring
  refine hsum_d.congr_of_eventuallyEq ?_
  filter_upwards [hstay] with y hy
  unfold FFun; rw [min_eq_left hy]

/-- One-sided Lipschitz bound for `α * W(e₀ + c * x)` given `W' ∈ [-3/1000, 108/100]`. -/
private lemma signed_W_affine_lip {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {α e₀ c x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (h1 : e₀ + c * x₁ ∈ Icc LC RC) (h2 : e₀ + c * x₂ ∈ Icc LC RC) :
    α * (W (e₀ + c * x₂) - W (e₀ + c * x₁)) ≤
      ((if 0 ≤ α * c then (108 : ℝ) / 100 else (3 : ℝ) / 1000) * |α * c|) * (x₂ - x₁) := by
  by_cases hc : 0 ≤ c
  · have hle : e₀ + c * x₁ ≤ e₀ + c * x₂ := by nlinarith
    have hs := hW.W_slope _ _ h1.1 hle h2.2
    have hdiff : (e₀ + c * x₂) - (e₀ + c * x₁) = c * (x₂ - x₁) := by ring
    rw [hdiff] at hs
    by_cases hα : 0 ≤ α
    · have hαc : 0 ≤ α * c := mul_nonneg hα hc
      rw [if_pos hαc, abs_of_nonneg hαc]
      nlinarith [hs.2]
    · have hα' : α ≤ 0 := le_of_not_ge hα
      by_cases hcz : c = 0
      · subst hcz; simp
      · have hαc : α * c < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hα) (lt_of_le_of_ne hc (Ne.symm hcz))
        rw [if_neg (not_le_of_gt hαc), abs_of_neg hαc]
        nlinarith [hs.1]
  · have hc' : c < 0 := lt_of_not_ge hc
    have hle : e₀ + c * x₂ ≤ e₀ + c * x₁ := by nlinarith
    have hs := hW.W_slope _ _ h2.1 hle h1.2
    have hdiff : (e₀ + c * x₁) - (e₀ + c * x₂) = (-c) * (x₂ - x₁) := by ring
    rw [hdiff] at hs
    by_cases hα : 0 ≤ α
    · by_cases hαz : α = 0
      · subst hαz; simp
      · have hαc : α * c < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hα (Ne.symm hαz)) hc'
        rw [if_neg (not_le_of_gt hαc), abs_of_neg hαc]
        nlinarith [hs.1]
    · have hαc : 0 ≤ α * c := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hα) hc'.le
      rw [if_pos hαc, abs_of_nonneg hαc]
      nlinarith [hs.2]

/-- Lipschitz bound on `SFun W` on `[LC, rC]`: `|SFun W s₂ - SFun W s₁| ≤ (2/10) * |s₂ - s₁|`. -/
lemma SFun_lip {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {s₁ s₂ : ℝ}
    (h1 : s₁ ∈ Icc LC rC) (h2 : s₂ ∈ Icc LC rC) :
    |SFun W s₂ - SFun W s₁| ≤ (2 : ℝ) / 10 * |s₂ - s₁| := by
  have hWlip : |W (gC * s₂ + loC) - W (gC * s₁ + loC)| ≤ (108 / 100) * |gC| * |s₂ - s₁| := by
    have ha := A_box_sub_Icc (gs_lo_in_A_box h1.1 h1.2)
    have hb := A_box_sub_Icc (gs_lo_in_A_box h2.1 h2.2)
    have hdiff : (gC * s₂ + loC) - (gC * s₁ + loC) = gC * (s₂ - s₁) := by ring
    rcases le_total (gC * s₁ + loC) (gC * s₂ + loC) with hle | hle
    · have hs := hW.W_slope _ _ ha.1 hle hb.2
      rw [abs_le]; constructor
      · have : -((108 / 100) * |gC| * |s₂ - s₁|) ≤ -(3 / 1000) * ((gC * s₂ + loC) - (gC * s₁ + loC)) := by
          rw [hdiff, mul_assoc (108 / 100 : ℝ), ← abs_mul, abs_of_nonneg (by linarith [hle, hdiff])]
          nlinarith [hle, hdiff]
        linarith
      · have : (108 / 100) * ((gC * s₂ + loC) - (gC * s₁ + loC)) = (108 / 100) * |gC| * |s₂ - s₁| := by
          rw [hdiff, mul_assoc (108 / 100 : ℝ), ← abs_mul, abs_of_nonneg (by linarith [hle, hdiff])]
        linarith
    · have hs := hW.W_slope _ _ hb.1 hle ha.2
      rw [abs_le]; constructor
      · have : (108 / 100) * ((gC * s₁ + loC) - (gC * s₂ + loC)) = (108 / 100) * |gC| * |s₂ - s₁| := by
          have hd' : (gC * s₁ + loC) - (gC * s₂ + loC) = -(gC * (s₂ - s₁)) := by ring
          rw [hd', mul_assoc (108 / 100 : ℝ), ← abs_mul, ← abs_neg (gC * (s₂ - s₁)), abs_of_nonneg (by linarith [hle, hd'])]
        linarith
      · have : (3 / 1000) * ((gC * s₁ + loC) - (gC * s₂ + loC)) ≤ (108 / 100) * |gC| * |s₂ - s₁| := by
          have hd' : (gC * s₁ + loC) - (gC * s₂ + loC) = -(gC * (s₂ - s₁)) := by ring
          rw [hd', mul_assoc (108 / 100 : ℝ), ← abs_mul, ← abs_neg (gC * (s₂ - s₁)), abs_of_nonneg (by linarith [hle, hd'])]
          nlinarith [hle, hd']
        linarith
  have hpoly_lip : |κC * s₂ * (p1C + p2C * s₂) - κC * s₁ * (p1C + p2C * s₁)| ≤ (1 / 100) * |s₂ - s₁| := by
    have hfac : κC * s₂ * (p1C + p2C * s₂) - κC * s₁ * (p1C + p2C * s₁) =
        κC * (p1C + p2C * (s₂ + s₁)) * (s₂ - s₁) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos κC_pos]
    have hp1 : |p1C| ≤ 1 / 2 := by unfold p1C α0C α1C; norm_num
    have hp2 : |p2C| ≤ 1 / 10 := by unfold p2C α1C gC; norm_num
    have hs12 : |s₂ + s₁| ≤ 1 := by
      have hL : LC = -1 / 2 := rfl
      have hr : rC < 1 / 2 := by unfold rC; norm_num
      exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have hmid : |p1C + p2C * (s₂ + s₁)| ≤ 1 :=
      (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg p2C, abs_nonneg (s₂ + s₁)])
    have hκ : κC = 67 / 10000 := rfl
    rw [hκ]; nlinarith [abs_nonneg (s₂ - s₁)]
  have hSF_diff : SFun W s₂ - SFun W s₁ =
      ((W (gC * s₂ + loC) - W (gC * s₁ + loC)) +
       (κC * s₂ * (p1C + p2C * s₂) - κC * s₁ * (p1C + p2C * s₁))) / (2 * lamC) := by
    unfold SFun; ring
  rw [hSF_diff, abs_div, abs_of_pos (by linarith [lamC_pos] : 0 < 2 * lamC)]
  have hnum := (abs_add_le _ _).trans (add_le_add hWlip hpoly_lip)
  have hg_abs : |gC| < 17 / 100 := by unfold gC; norm_num
  have hlamV : lamC = 116103669 / 200000000 := rfl
  rw [div_le_iff₀ (by linarith [lamC_pos] : 0 < 2 * lamC), hlamV]
  nlinarith [abs_nonneg (s₂ - s₁)]

/-! ### Unified Smooth-Piece Chord Bound for `RstarFun P BC x - lamC * W x` -/

/-- Unified chord lemma on any elementary subinterval `[u, v] ⊆ [LC, 1/(2 BC)]` (`v - u ≤ 1/nGrid`)
where `W` and all 6 endpoints `(A, U, D, E, min rC U, min rC E)` are affine and `x` has fixed sign. -/
theorem RstarFun_chord_on_piece {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {u v : ℝ} (huv : u ≤ v) (hvu_len : v - u ≤ 1 / (nGrid : ℝ))
    (huL : LC ≤ u) (hvR : BC * v ≤ 1 / 2)
    (a₀ cA u₀ cU d₀ cD e₀ cE tp₀ cTp e0₀ cE0 w₀ mW χc sgnX : ℝ)
    (hW_aff : ∀ x ∈ Icc u v, W x = w₀ + mW * x)
    (hEd_aff : ∀ x ∈ Icc u v,
      edgesReal x BC = (a₀ + cA * x, u₀ + cU * x, d₀ + cD * x, e₀ + cE * x))
    (hTp_aff : ∀ x ∈ Icc u v, min rC (u₀ + cU * x) = tp₀ + cTp * x)
    (hE0_aff : ∀ x ∈ Icc u v, min rC (e₀ + cE * x) = e0₀ + cE0 * x)
    (hTp_le : ∀ x ∈ Icc u v, tp₀ + cTp * x ≤ rC)
    (hE0_le : ∀ x ∈ Icc u v, e0₀ + cE0 * x ≤ rC)
    (hChi_eq : ∀ x ∈ Icc u v, (if 0 < x then χPosC else χNegC) * x ^ 2 = χc * x ^ 2)
    (hAbs_eq : ∀ x ∈ Icc u v, |x| = sgnX * x)
    (hχc_bd : |χc| ≤ 1 / 5)
    (hpos_sq : (if d₀ = e₀ ∧ cD = cE then (1 / 2) * cU ^ 2 else (1 / 2) * cU ^ 2 + (1 / 4) * cD ^ 2) ≤ (3 / 2) * BC ^ 2)
    (hneg_sq : (if d₀ = e₀ ∧ cD = cE then (1 / 2) * cA ^ 2 else (1 / 2) * cA ^ 2 + (1 / 4) * cE ^ 2) ≤ (3 / 2) * BC ^ 2)
    (hc_bd : |cA| ≤ 2 * BC ∧ |cU| ≤ 2 * BC ∧ |cD| ≤ 2 * BC ∧ |cE| ≤ 2 * BC ∧ |cTp| ≤ 2 * BC ∧ |cE0| ≤ 2 * BC)
    (hMu : curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC u - lamC * W u)
    (hMv : curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC v - lamC * W v) :
    ∀ x ∈ Icc u v, lamC * W x ≤ RstarFun P BC x := by
  have hBpos : (229 : ℝ) / 200 < BC := by unfold BC; norm_num
  have hB_lt : BC < 6 / 5 := BC_bounds.2.2
  -- Define smooth expression `φ(x)` agreeing with `RstarFun P BC x - lamC * W x` on `[u, v]`
  let qA : ℝ → ℝ := fun x => quadIntReal (a₀ + cA * x)
  let qE0 : ℝ → ℝ := fun x => quadIntReal (e0₀ + cE0 * x)
  let qA' : ℝ → ℝ := fun x => -(γ0C + γ1C * (a₀ + cA * x)) * cA
  let qE0' : ℝ → ℝ := fun x => -(γ0C + γ1C * (e0₀ + cE0 * x)) * cE0
  let jV : ℝ → ℝ := fun x =>
    FFun P (tp₀ + cTp * x) - FFun P (a₀ + cA * x) - FFun P rC + FFun P (e0₀ + cE0 * x)
  let jV' : ℝ → ℝ := fun x =>
    cTp * SFun W (tp₀ + cTp * x) - cA * SFun W (a₀ + cA * x) + cE0 * SFun W (e0₀ + cE0 * x)
  let baseS : ℝ → ℝ := fun x =>
    (2 * (P (u₀ + cU * x) - P (a₀ + cA * x)) + (P (d₀ + cD * x) - P (e₀ + cE * x))) / 4
  let baseS' : ℝ → ℝ := fun x =>
    (2 * (cU * W (u₀ + cU * x) - cA * W (a₀ + cA * x)) + (cD * W (d₀ + cD * x) - cE * W (e₀ + cE * x))) / 4
  let ch : ℝ → ℝ := fun x => qA x / 2 + qE0 x + χc
  let ch' : ℝ → ℝ := fun x => qA' x / 2 + qE0' x
  let φ : ℝ → ℝ := fun x =>
    baseS x + κC * x * jV x / 2 - κC ^ 2 * (ch x * x ^ 2 + mMixC * (sgnX * x)) - lamC * (w₀ + mW * x)
  let φ' : ℝ → ℝ := fun x =>
    baseS' x + (κC / 2) * (jV x + x * jV' x) -
      κC ^ 2 * (ch' x * x ^ 2 + 2 * ch x * x + mMixC * sgnX) - lamC * mW
  -- Agreement `φ x = RstarFun P BC x - lamC * W x` on `Icc u v`
  have hφ_eq : ∀ x ∈ Icc u v, φ x = RstarFun P BC x - lamC * W x := by
    intro x hx
    have hed := hEd_aff x hx
    unfold RstarFun baseOpFun deltaOpFun
    rw [hed]
    have htp := hTp_aff x hx
    have he0 := hE0_aff x hx
    have hF_tp : FFun P (u₀ + cU * x) = FFun P (tp₀ + cTp * x) := by
      unfold FFun; rw [min_comm (u₀ + cU * x) rC, htp, min_eq_left (hTp_le x hx)]
    have hF_e0 : FFun P (min rC (e₀ + cE * x)) = FFun P (e0₀ + cE0 * x) := by rw [he0]
    have hch_eq := hChi_eq x hx
    have habs_eq := hAbs_eq x hx
    have hW_eq := hW_aff x hx
    dsimp only [φ, baseS, jV, ch, qA, qE0]
    rw [hF_tp, hF_e0, he0, habs_eq, hW_eq]
    have hlin : (qA x / 2 + qE0 x + if 0 < x then χPosC else χNegC) * x ^ 2 =
        (qA x / 2 + qE0 x + χc) * x ^ 2 := by
      dsimp only [qA, qE0]; linarith
    dsimp only [qA, qE0] at hlin
    rw [hlin]; ring
  -- Edge interior bounds on `Icc u v`
  have hIn : ∀ x ∈ Icc u v,
      LC < a₀ + cA * x ∧ a₀ + cA * x < RC ∧ a₀ + cA * x ≤ rC ∧
      LC < u₀ + cU * x ∧ u₀ + cU * x < RC ∧
      LC < d₀ + cD * x ∧ d₀ + cD * x < RC ∧
      LC < e₀ + cE * x ∧ e₀ + cE * x < RC ∧
      LC ≤ tp₀ + cTp * x ∧ LC ≤ e0₀ + cE0 * x ∧ |x| ≤ 1 / 2 := by
    intro x hx
    have hbx : BC * x ≤ 1 / 2 := by nlinarith [hx.2, hBpos]
    have heb := edgesReal_bounds hBpos (le_refl BC) (le_trans huL hx.1) hbx
    rw [hEd_aff x hx] at heb
    have hA_r : a₀ + cA * x ≤ rC := by linarith [heb.2.2.2.2.2.2.1, rC_bounds.1]
    have hTp_L : LC ≤ tp₀ + cTp * x := by
      rw [← hTp_aff x hx]; exact le_min (by unfold LC rC; norm_num) (le_trans heb.1.le heb.2.1.le)
    have hE0_L : LC ≤ e0₀ + cE0 * x := by
      rw [← hE0_aff x hx]; exact le_min (by unfold LC rC; norm_num) heb.2.2.2.1.le
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by unfold LC at huL; linarith [hx.1], by nlinarith⟩
    exact ⟨heb.1, lt_trans heb.2.1 heb.2.2.1, hA_r,
           lt_trans heb.1 heb.2.1, heb.2.2.1,
           lt_of_lt_of_le heb.2.2.2.1 heb.2.2.2.2.1, heb.2.2.2.2.2.1,
           heb.2.2.2.1, lt_of_le_of_lt heb.2.2.2.2.1 heb.2.2.2.2.2.1,
           hTp_L, hE0_L, hx_abs⟩
  -- Continuity of `φ` on `Icc u v`
  have hcont_φ : ContinuousOn φ (Icc u v) := by
    have hR := (continuousOn_RstarFun hW (le_refl 0) TC_bounds.1.le)
    have hb0 : bFun 0 = BC := by unfold bFun; ring
    rw [hb0] at hR
    have hsub : Icc u v ⊆ Icc LC (1 / (2 * BC)) := fun x hx =>
      ⟨le_trans huL hx.1, (le_div_iff₀ (by linarith [hBpos] : 0 < 2 * BC)).mpr (by nlinarith [hx.2])⟩
    have hsubW : Icc u v ⊆ Icc LC RC := fun x hx =>
      ⟨le_trans huL hx.1, le_trans (hsub hx).2 (by unfold BC RC; norm_num)⟩
    have hc := (hR.mono hsub).sub ((continuousOn_const (c := lamC)).mul (hW.W_cont.mono hsubW))
    exact hc.congr hφ_eq
  -- Derivative `HasDerivAt φ (φ' x) x` for every `x ∈ Ioo u v`
  have hderiv_φ : ∀ x ∈ Ioo u v, HasDerivAt φ (φ' x) x := by
    intro x hx
    have hI := hIn x ⟨hx.1.le, hx.2.le⟩
    have haff_d : ∀ (a b : ℝ), HasDerivAt (fun y => a + b * y) b x := fun a b => by
      simpa using (hasDerivAt_id x |>.const_mul b).const_add a
    have hPA : HasDerivAt (fun y => P (a₀ + cA * y)) (W (a₀ + cA * x) * cA) x :=
      (hasDerivAt_P hW hI.1 hI.2.1).comp x (haff_d a₀ cA)
    have hPU : HasDerivAt (fun y => P (u₀ + cU * y)) (W (u₀ + cU * x) * cU) x :=
      (hasDerivAt_P hW hI.2.2.2.1 hI.2.2.2.2.1).comp x (haff_d u₀ cU)
    have hPD : HasDerivAt (fun y => P (d₀ + cD * y)) (W (d₀ + cD * x) * cD) x :=
      (hasDerivAt_P hW hI.2.2.2.2.2.1 hI.2.2.2.2.2.2.1).comp x (haff_d d₀ cD)
    have hPE : HasDerivAt (fun y => P (e₀ + cE * y)) (W (e₀ + cE * x) * cE) x :=
      (hasDerivAt_P hW hI.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.1).comp x (haff_d e₀ cE)
    have hbase_d : HasDerivAt baseS (baseS' x) x := by
      dsimp only [baseS, baseS']
      exact ((((hPU.sub hPA).const_mul 2).add (hPD.sub hPE)).div_const 4).congr_deriv (by ring)
    have hFA := hasDerivAt_FFun_affine hW hI.1.le hI.2.2.1
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy => (hIn y ⟨hy.1.le, hy.2.le⟩).2.2.1)
    have hFTp := hasDerivAt_FFun_affine hW hI.2.2.2.2.2.2.2.2.2.1 (hTp_le x ⟨hx.1.le, hx.2.le⟩)
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy => hTp_le y ⟨hy.1.le, hy.2.le⟩)
    have hFE0 := hasDerivAt_FFun_affine hW hI.2.2.2.2.2.2.2.2.2.2.1 (hE0_le x ⟨hx.1.le, hx.2.le⟩)
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy => hE0_le y ⟨hy.1.le, hy.2.le⟩)
    have hjV_d : HasDerivAt jV (jV' x) x := by
      dsimp only [jV, jV']
      exact ((hFTp.sub hFA).sub (hasDerivAt_const x _)).add hFE0 |>.congr_deriv (by ring)
    have hxjV_d : HasDerivAt (fun y => κC * y * jV y / 2) ((κC / 2) * (jV x + x * jV' x)) x := by
      have h1 : HasDerivAt (fun y => y * jV y) (1 * jV x + x * jV' x) x := (hasDerivAt_id x).mul hjV_d
      have h2 : HasDerivAt (fun y => κC * y * jV y) (κC * (1 * jV x + x * jV' x)) x := by
        simpa only [mul_assoc] using h1.const_mul κC
      exact (h2.div_const 2).congr_deriv (by ring)
    have hq_d : ∀ (a b : ℝ), HasDerivAt (fun y => quadIntReal (a + b * y))
        (-(γ0C + γ1C * (a + b * x)) * b) x := fun a b => by
      unfold quadIntReal
      have h1 := ((hasDerivAt_const x rC).sub (haff_d a b)).const_mul γ0C
      have h2 := (((hasDerivAt_const x (rC ^ 2)).sub ((haff_d a b).pow 2)).const_mul γ1C).div_const 2
      exact (h1.add h2).congr_deriv (by norm_num; ring)
    have hch_d : HasDerivAt ch (ch' x) x := by
      dsimp only [ch, ch', qA, qE0, qA', qE0']
      exact (((hq_d a₀ cA).div_const 2).add (hq_d e0₀ cE0)).add_const χc
    have hchx2_d : HasDerivAt (fun y => ch y * y ^ 2 + mMixC * (sgnX * y))
        (ch' x * x ^ 2 + 2 * ch x * x + mMixC * sgnX) x := by
      have h1 := hch_d.mul (hasDerivAt_pow 2 x)
      have h2 := ((hasDerivAt_id x).const_mul sgnX).const_mul mMixC
      exact (h1.add h2).congr_deriv (by norm_num; ring)
    have hW_d : HasDerivAt (fun y => lamC * (w₀ + mW * y)) (lamC * mW) x :=
      ((haff_d w₀ mW).const_mul lamC)
    exact ((hbase_d.add hxjV_d).sub (hchx2_d.const_mul (κC ^ 2))).sub hW_d
  -- One-sided Lipschitz bound `φ' x₂ - φ' x₁ ≤ curvUBC * (x₂ - x₁)` on `Ioo u v`!
  have hlip_φ : ∀ x₁ x₂, u < x₁ → x₁ ≤ x₂ → x₂ < v → φ' x₂ - φ' x₁ ≤ curvUBC * (x₂ - x₁) := by
    intro x₁ x₂ hx₁ h12 hx₂
    have hI₁ := hIn x₁ ⟨hx₁.le, le_trans h12 hx₂.le⟩
    have hI₂ := hIn x₂ ⟨le_trans hx₁.le h12, hx₂.le⟩
    have hdx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr h12
    -- 1. `baseS' x₂ - baseS' x₁ ≤ ((108/100) * (3/2) * BC^2 + (3/1000) * (3/2) * BC^2) * (x₂ - x₁)`
    have hbase_lip : baseS' x₂ - baseS' x₁ ≤
        ((108 : ℝ) / 100 * (3 / 2) * BC ^ 2 + (3 : ℝ) / 1000 * (3 / 2) * BC ^ 2) * (x₂ - x₁) := by
      have hU := signed_W_affine_lip hW (α := (1 / 2) * cU) (e₀ := u₀) (c := cU) h12
        ⟨hI₁.2.2.2.1.le, hI₁.2.2.2.2.1.le⟩ ⟨hI₂.2.2.2.1.le, hI₂.2.2.2.2.1.le⟩
      have hA := signed_W_affine_lip hW (α := -(1 / 2) * cA) (e₀ := a₀) (c := cA) h12
        ⟨hI₁.1.le, hI₁.2.1.le⟩ ⟨hI₂.1.le, hI₂.2.1.le⟩
      have hU_s : 0 ≤ (1 / 2) * cU * cU := by nlinarith only [sq_nonneg cU]
      have hU_r : (1 / 2) * cU * (W (u₀ + cU * x₂) - W (u₀ + cU * x₁)) ≤
          ((108 : ℝ) / 100 * ((1 / 2) * cU ^ 2)) * (x₂ - x₁) := by
        rw [if_pos hU_s, abs_of_nonneg hU_s] at hU
        have hsq : (1 / 2) * cU * cU = (1 / 2) * cU ^ 2 := by ring
        rw [hsq] at hU; linarith only [hU]
      have hA_r : -(1 / 2) * cA * (W (a₀ + cA * x₂) - W (a₀ + cA * x₁)) ≤
          ((3 : ℝ) / 1000 * ((1 / 2) * cA ^ 2)) * (x₂ - x₁) := by
        by_cases hcAz : cA = 0
        · simp only [hcAz, mul_zero, zero_mul, neg_zero, pow_two, le_refl]
        · have hneg : -(1 / 2) * cA * cA < 0 := by nlinarith only [sq_pos_of_ne_zero hcAz]
          rw [if_neg (not_le_of_gt hneg), abs_of_neg hneg] at hA
          have hsq : -(-(1 / 2) * cA * cA) = (1 / 2) * cA ^ 2 := by ring
          rw [hsq] at hA; linarith only [hA]
      by_cases hDE : d₀ = e₀ ∧ cD = cE
      · rcases hDE with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩] at hpos_sq hneg_sq
        have hdiff : baseS' x₂ - baseS' x₁ =
            (1 / 2) * cU * (W (u₀ + cU * x₂) - W (u₀ + cU * x₁)) +
            (-(1 / 2) * cA) * (W (a₀ + cA * x₂) - W (a₀ + cA * x₁)) := by dsimp only [baseS']; ring
        rw [hdiff]; nlinarith only [hU_r, hA_r, hpos_sq, hneg_sq, hdx]
      · rw [if_neg hDE] at hpos_sq hneg_sq
        have hD := signed_W_affine_lip hW (α := (1 / 4) * cD) (e₀ := d₀) (c := cD) h12
          ⟨hI₁.2.2.2.2.2.1.le, hI₁.2.2.2.2.2.2.1.le⟩ ⟨hI₂.2.2.2.2.2.1.le, hI₂.2.2.2.2.2.2.1.le⟩
        have hE := signed_W_affine_lip hW (α := -(1 / 4) * cE) (e₀ := e₀) (c := cE) h12
          ⟨hI₁.2.2.2.2.2.2.2.1.le, hI₁.2.2.2.2.2.2.2.2.1.le⟩ ⟨hI₂.2.2.2.2.2.2.2.1.le, hI₂.2.2.2.2.2.2.2.2.1.le⟩
        have hD_s : 0 ≤ (1 / 4) * cD * cD := by nlinarith only [sq_nonneg cD]
        have hD_r : (1 / 4) * cD * (W (d₀ + cD * x₂) - W (d₀ + cD * x₁)) ≤
            ((108 : ℝ) / 100 * ((1 / 4) * cD ^ 2)) * (x₂ - x₁) := by
          rw [if_pos hD_s, abs_of_nonneg hD_s] at hD
          have hsq : (1 / 4) * cD * cD = (1 / 4) * cD ^ 2 := by ring
          rw [hsq] at hD; linarith only [hD]
        have hE_r : -(1 / 4) * cE * (W (e₀ + cE * x₂) - W (e₀ + cE * x₁)) ≤
            ((3 : ℝ) / 1000 * ((1 / 4) * cE ^ 2)) * (x₂ - x₁) := by
          by_cases hcEz : cE = 0
          · simp only [hcEz, mul_zero, zero_mul, neg_zero, pow_two, le_refl]
          · have hneg : -(1 / 4) * cE * cE < 0 := by nlinarith only [sq_pos_of_ne_zero hcEz]
            rw [if_neg (not_le_of_gt hneg), abs_of_neg hneg] at hE
            have hsq : -(-(1 / 4) * cE * cE) = (1 / 4) * cE ^ 2 := by ring
            rw [hsq] at hE; linarith only [hE]
        have hdiff : baseS' x₂ - baseS' x₁ =
            (1 / 2) * cU * (W (u₀ + cU * x₂) - W (u₀ + cU * x₁)) +
            (-(1 / 2) * cA) * (W (a₀ + cA * x₂) - W (a₀ + cA * x₁)) +
            (1 / 4) * cD * (W (d₀ + cD * x₂) - W (d₀ + cD * x₁)) +
            (-(1 / 4) * cE) * (W (e₀ + cE * x₂) - W (e₀ + cE * x₁)) := by dsimp only [baseS']; ring
        rw [hdiff]; nlinarith only [hU_r, hA_r, hD_r, hE_r, hpos_sq, hneg_sq, hdx]
    -- 2. Bound `|(κC/2) * ((jV x₂ + x₂ * jV' x₂) - (jV x₁ + x₁ * jV' x₁))| ≤ (10/100) * (x₂ - x₁)`
    have hjV_term_lip :
        |(κC / 2) * ((jV x₂ + x₂ * jV' x₂) - (jV x₁ + x₁ * jV' x₁))| ≤ (10 : ℝ) / 100 * (x₂ - x₁) := by
      have hF_lip : ∀ (p₀ cP : ℝ), |cP| ≤ 2 * BC →
          p₀ + cP * x₁ ∈ Icc LC rC → p₀ + cP * x₂ ∈ Icc LC rC →
          |FFun P (p₀ + cP * x₂) - FFun P (p₀ + cP * x₁)| ≤ 1 * (x₂ - x₁) := by
        intro p₀ cP hcP h1 h2
        have h := abs_FFun_sub_le hW h1.1 h2.1
        rw [min_eq_left h1.2, min_eq_left h2.2] at h
        have hsub : (p₀ + cP * x₂) - (p₀ + cP * x₁) = cP * (x₂ - x₁) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hdx] at h
        nlinarith only [h, hcP, hB_lt, hdx, abs_nonneg cP]
      have hxS_lip : ∀ (p₀ cP : ℝ), |cP| ≤ 2 * BC →
          p₀ + cP * x₁ ∈ Icc LC rC → p₀ + cP * x₂ ∈ Icc LC rC →
          |cP * (x₂ * SFun W (p₀ + cP * x₂) - x₁ * SFun W (p₀ + cP * x₁))| ≤ 3 * (x₂ - x₁) := by
        intro p₀ cP hcP h1 h2
        have hS2 := SFun_bounds hW h2.1 h2.2
        have hSl := SFun_lip hW h1 h2
        have hsub : (p₀ + cP * x₂) - (p₀ + cP * x₁) = cP * (x₂ - x₁) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hdx] at hSl
        have hsplit : x₂ * SFun W (p₀ + cP * x₂) - x₁ * SFun W (p₀ + cP * x₁) =
            (x₂ - x₁) * SFun W (p₀ + cP * x₂) + x₁ * (SFun W (p₀ + cP * x₂) - SFun W (p₀ + cP * x₁)) := by ring
        rw [abs_mul]
        have htri := abs_add_le ((x₂ - x₁) * SFun W (p₀ + cP * x₂))
          (x₁ * (SFun W (p₀ + cP * x₂) - SFun W (p₀ + cP * x₁)))
        rw [← hsplit, abs_mul, abs_of_nonneg hdx, abs_of_nonneg hS2.1, abs_mul] at htri
        have hcP12 : |cP| ≤ 12 / 5 := by linarith only [hcP, hB_lt]
        have hSl2 : |SFun W (p₀ + cP * x₂) - SFun W (p₀ + cP * x₁)| ≤ 12 / 25 * (x₂ - x₁) := by
          nlinarith only [hSl, hcP12, hdx]
        have hinner : |x₂ * SFun W (p₀ + cP * x₂) - x₁ * SFun W (p₀ + cP * x₁)| ≤ 1 * (x₂ - x₁) := by
          have hx1b : |x₁| ≤ 1 / 2 := hI₁.2.2.2.2.2.2.2.2.2.2.2
          nlinarith only [htri, hS2.2, hSl2, hx1b, hdx, abs_nonneg x₁]
        nlinarith only [hcP12, hinner, hdx, abs_nonneg cP,
          abs_nonneg (x₂ * SFun W (p₀ + cP * x₂) - x₁ * SFun W (p₀ + cP * x₁))]
      have hTp1 : tp₀ + cTp * x₁ ∈ Icc LC rC := ⟨hI₁.2.2.2.2.2.2.2.2.2.1, hTp_le x₁ ⟨hx₁.le, le_trans h12 hx₂.le⟩⟩
      have hTp2 : tp₀ + cTp * x₂ ∈ Icc LC rC := ⟨hI₂.2.2.2.2.2.2.2.2.2.1, hTp_le x₂ ⟨le_trans hx₁.le h12, hx₂.le⟩⟩
      have hA1 : a₀ + cA * x₁ ∈ Icc LC rC := ⟨hI₁.1.le, hI₁.2.2.1⟩
      have hA2 : a₀ + cA * x₂ ∈ Icc LC rC := ⟨hI₂.1.le, hI₂.2.2.1⟩
      have hE1 : e0₀ + cE0 * x₁ ∈ Icc LC rC := ⟨hI₁.2.2.2.2.2.2.2.2.2.2.1, hE0_le x₁ ⟨hx₁.le, le_trans h12 hx₂.le⟩⟩
      have hE2 : e0₀ + cE0 * x₂ ∈ Icc LC rC := ⟨hI₂.2.2.2.2.2.2.2.2.2.2.1, hE0_le x₂ ⟨le_trans hx₁.le h12, hx₂.le⟩⟩
      have hjv_d : |jV x₂ - jV x₁| ≤ 3 * (x₂ - x₁) := by
        have hs : jV x₂ - jV x₁ =
            (FFun P (tp₀ + cTp * x₂) - FFun P (tp₀ + cTp * x₁)) -
            (FFun P (a₀ + cA * x₂) - FFun P (a₀ + cA * x₁)) +
            (FFun P (e0₀ + cE0 * x₂) - FFun P (e0₀ + cE0 * x₁)) := by dsimp only [jV]; ring
        rw [hs]
        have h1 := hF_lip tp₀ cTp hc_bd.2.2.2.2.1 hTp1 hTp2
        have h2 := hF_lip a₀ cA hc_bd.1 hA1 hA2
        have h3 := hF_lip e0₀ cE0 hc_bd.2.2.2.2.2 hE1 hE2
        have ht1 := abs_add_le ((FFun P (tp₀ + cTp * x₂) - FFun P (tp₀ + cTp * x₁)) -
          (FFun P (a₀ + cA * x₂) - FFun P (a₀ + cA * x₁)))
          (FFun P (e0₀ + cE0 * x₂) - FFun P (e0₀ + cE0 * x₁))
        have ht2 := abs_sub (FFun P (tp₀ + cTp * x₂) - FFun P (tp₀ + cTp * x₁))
          (FFun P (a₀ + cA * x₂) - FFun P (a₀ + cA * x₁))
        linarith only [h1, h2, h3, ht1, ht2]
      have hxj_d : |x₂ * jV' x₂ - x₁ * jV' x₁| ≤ 9 * (x₂ - x₁) := by
        have hs : x₂ * jV' x₂ - x₁ * jV' x₁ =
            cTp * (x₂ * SFun W (tp₀ + cTp * x₂) - x₁ * SFun W (tp₀ + cTp * x₁)) -
            cA * (x₂ * SFun W (a₀ + cA * x₂) - x₁ * SFun W (a₀ + cA * x₁)) +
            cE0 * (x₂ * SFun W (e0₀ + cE0 * x₂) - x₁ * SFun W (e0₀ + cE0 * x₁)) := by dsimp only [jV']; ring
        rw [hs]
        have h1 := hxS_lip tp₀ cTp hc_bd.2.2.2.2.1 hTp1 hTp2
        have h2 := hxS_lip a₀ cA hc_bd.1 hA1 hA2
        have h3 := hxS_lip e0₀ cE0 hc_bd.2.2.2.2.2 hE1 hE2
        have ht1 := abs_add_le (cTp * (x₂ * SFun W (tp₀ + cTp * x₂) - x₁ * SFun W (tp₀ + cTp * x₁)) -
          cA * (x₂ * SFun W (a₀ + cA * x₂) - x₁ * SFun W (a₀ + cA * x₁)))
          (cE0 * (x₂ * SFun W (e0₀ + cE0 * x₂) - x₁ * SFun W (e0₀ + cE0 * x₁)))
        have ht2 := abs_sub (cTp * (x₂ * SFun W (tp₀ + cTp * x₂) - x₁ * SFun W (tp₀ + cTp * x₁)))
          (cA * (x₂ * SFun W (a₀ + cA * x₂) - x₁ * SFun W (a₀ + cA * x₁)))
        linarith only [h1, h2, h3, ht1, ht2]
      have hsplit : (jV x₂ + x₂ * jV' x₂) - (jV x₁ + x₁ * jV' x₁) =
          (jV x₂ - jV x₁) + (x₂ * jV' x₂ - x₁ * jV' x₁) := by ring
      rw [hsplit, abs_mul, abs_of_pos (by linarith only [κC_pos] : 0 < κC / 2)]
      have htri := (abs_add_le _ _).trans (add_le_add hjv_d hxj_d)
      have hκ : κC = 67 / 10000 := rfl
      rw [hκ]; linarith only [htri, hdx]
    -- 3. Bound `|κC^2 * ((ch' x₂ * x₂^2 + 2 * ch x₂ * x₂) - (ch' x₁ * x₁^2 + 2 * ch x₁ * x₁))| ≤ (10/100) * (x₂ - x₁)`
    have hch_term_lip :
        |κC ^ 2 * ((ch' x₂ * x₂ ^ 2 + 2 * ch x₂ * x₂ + mMixC * sgnX) -
                   (ch' x₁ * x₁ ^ 2 + 2 * ch x₁ * x₁ + mMixC * sgnX))| ≤ (10 : ℝ) / 100 * (x₂ - x₁) := by
      -- Bound via `exists_hasDerivAt_eq_slope` on `f(x) = ch' x * x^2 + 2 * ch x * x`!
      by_cases heq : x₁ = x₂
      · simp only [heq, sub_self, mul_zero, abs_zero, le_refl]
      have hlt : x₁ < x₂ := lt_of_le_of_ne h12 heq
      let g : ℝ → ℝ := fun y => ch' y * y ^ 2 + 2 * ch y * y
      let ch'' : ℝ := (-γ1C * cA ^ 2) / 2 + (-γ1C * cE0 ^ 2)
      let g' : ℝ → ℝ := fun y => ch'' * y ^ 2 + 4 * ch' y * y + 2 * ch y
      have hg_d : ∀ y ∈ Ioo x₁ x₂, HasDerivAt g (g' y) y := by
        intro y _
        have hqA_d : HasDerivAt qA (qA' y) y := by
          dsimp only [qA, qA']; unfold quadIntReal
          have ha : HasDerivAt (fun t => a₀ + cA * t) cA y := by simpa using (hasDerivAt_id y |>.const_mul cA).const_add a₀
          have h1 := ((hasDerivAt_const y rC).sub ha).const_mul γ0C
          have h2 := (((hasDerivAt_const y (rC ^ 2)).sub (ha.pow 2)).const_mul γ1C).div_const 2
          exact (h1.add h2).congr_deriv (by norm_num; ring)
        have hqE_d : HasDerivAt qE0 (qE0' y) y := by
          dsimp only [qE0, qE0']; unfold quadIntReal
          have ha : HasDerivAt (fun t => e0₀ + cE0 * t) cE0 y := by simpa using (hasDerivAt_id y |>.const_mul cE0).const_add e0₀
          have h1 := ((hasDerivAt_const y rC).sub ha).const_mul γ0C
          have h2 := (((hasDerivAt_const y (rC ^ 2)).sub (ha.pow 2)).const_mul γ1C).div_const 2
          exact (h1.add h2).congr_deriv (by norm_num; ring)
        have hch_d : HasDerivAt ch (ch' y) y := ((hqA_d.div_const 2).add hqE_d).add_const χc
        have hqA'_d : HasDerivAt qA' (-γ1C * cA ^ 2) y := by
          dsimp only [qA']
          have ha : HasDerivAt (fun t => a₀ + cA * t) cA y := by simpa using (hasDerivAt_id y |>.const_mul cA).const_add a₀
          exact (((ha.const_mul γ1C).const_add γ0C).neg.mul_const cA).congr_deriv (by ring)
        have hqE'_d : HasDerivAt qE0' (-γ1C * cE0 ^ 2) y := by
          dsimp only [qE0']
          have ha : HasDerivAt (fun t => e0₀ + cE0 * t) cE0 y := by simpa using (hasDerivAt_id y |>.const_mul cE0).const_add e0₀
          exact (((ha.const_mul γ1C).const_add γ0C).neg.mul_const cE0).congr_deriv (by ring)
        have hch'_d : HasDerivAt ch' ch'' y := (hqA'_d.div_const 2).add hqE'_d
        have h1 := hch'_d.mul (hasDerivAt_pow 2 y)
        have h2 := (hch_d.const_mul 2).mul (hasDerivAt_id y)
        exact (h1.add h2).congr_deriv (by norm_num; ring)
      have hg_cont : ContinuousOn g (Icc x₁ x₂) := by
        dsimp only [g, ch, ch', qA, qE0, qA', qE0', quadIntReal]
        fun_prop
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_d
      have hc_in : c ∈ Icc u v := ⟨le_trans hx₁.le hc.1.le, le_trans hc.2.le hx₂.le⟩
      have hIc := hIn c hc_in
      have hg0 : (0 : ℝ) < γ0C ∧ γ0C < 1 / 2 := by unfold γ0C b0C b1C κC lamC; norm_num
      have hg1 : -(1 : ℝ) / 10 < γ1C ∧ γ1C < 0 := by unfold γ1C b1C gC lamC; norm_num
      have hr := rC_bounds
      have hq_bd : ∀ z : ℝ, LC ≤ z → z ≤ rC → |quadIntReal z| ≤ 1 := fun z hz1 hz2 => by
        unfold quadIntReal; unfold LC at hz1
        exact abs_le.mpr ⟨by nlinarith only [hz1, hz2, hg0.1, hg0.2, hg1.1, hg1.2, hr.1, hr.2],
                          by nlinarith only [hz1, hz2, hg0.1, hg0.2, hg1.1, hg1.2, hr.1, hr.2]⟩
      have hch_bd : |ch c| ≤ 2 := by
        have h1 := hq_bd (a₀ + cA * c) hIc.1.le hIc.2.2.1
        have h2 := hq_bd (e0₀ + cE0 * c) hIc.2.2.2.2.2.2.2.2.2.2.1 (hE0_le c hc_in)
        dsimp only [ch, qA, qE0]
        have ha1 := abs_add_le (quadIntReal (a₀ + cA * c) / 2 + quadIntReal (e0₀ + cE0 * c)) χc
        have ha2 := abs_add_le (quadIntReal (a₀ + cA * c) / 2) (quadIntReal (e0₀ + cE0 * c))
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
        linarith only [h1, h2, hχc_bd, ha1, ha2]
      have hch'_bd : |ch' c| ≤ 2 := by
        have h1 : |qA' c| ≤ 6 / 5 := by
          dsimp only [qA']
          rw [abs_mul, abs_neg, abs_of_nonneg (gamma_nonneg hIc.2.2.1)]
          have hgm := le_trans (gamma_le_max hIc.1.le) ch2MaxC_bounds.2.le
          have hgn := gamma_nonneg hIc.2.2.1
          nlinarith only [hgm, hgn, hc_bd.1, hB_lt, abs_nonneg cA]
        have h2 : |qE0' c| ≤ 6 / 5 := by
          dsimp only [qE0']
          rw [abs_mul, abs_neg, abs_of_nonneg (gamma_nonneg (hE0_le c hc_in))]
          have hgm := le_trans (gamma_le_max hIc.2.2.2.2.2.2.2.2.2.2.1) ch2MaxC_bounds.2.le
          have hgn := gamma_nonneg (hE0_le c hc_in)
          nlinarith only [hgm, hgn, hc_bd.2.2.2.2.2, hB_lt, abs_nonneg cE0]
        dsimp only [ch']
        have ha := abs_add_le (qA' c / 2) (qE0' c)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        linarith only [h1, h2, ha]
      have hch''_bd : |ch''| ≤ 2 := by
        dsimp only [ch'']
        have h1 : |-γ1C * cA ^ 2| ≤ 1 := by
          rw [abs_mul, abs_neg, abs_of_neg hg1.2, abs_pow]
          have hca : |cA| ≤ 12 / 5 := by linarith only [hc_bd.1, hB_lt]
          nlinarith only [hg1.1, hg1.2, hca, abs_nonneg cA]
        have h2 : |-γ1C * cE0 ^ 2| ≤ 1 := by
          rw [abs_mul, abs_neg, abs_of_neg hg1.2, abs_pow]
          have hce : |cE0| ≤ 12 / 5 := by linarith only [hc_bd.2.2.2.2.2, hB_lt]
          nlinarith only [hg1.1, hg1.2, hce, abs_nonneg cE0]
        have ha := abs_add_le (-γ1C * cA ^ 2 / 2) (-γ1C * cE0 ^ 2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        linarith only [h1, h2, ha]
      have hg'_bd : |g' c| ≤ 10 := by
        dsimp only [g']
        have hc_abs : |c| ≤ 1 / 2 := hIc.2.2.2.2.2.2.2.2.2.2.2
        have h1 := abs_add_le (ch'' * c ^ 2 + 4 * ch' c * c) (2 * ch c)
        have h2 := abs_add_le (ch'' * c ^ 2) (4 * ch' c * c)
        rw [abs_mul, abs_pow] at h2
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        have hc2 : |c| ^ 2 ≤ 1 / 4 := by nlinarith only [hc_abs, abs_nonneg c]
        nlinarith only [h1, h2, hc_abs, hc2, hch_bd, hch'_bd, hch''_bd, abs_nonneg c, abs_nonneg ch'', abs_nonneg (ch' c)]
      have hgeq : (ch' x₂ * x₂ ^ 2 + 2 * ch x₂ * x₂ + mMixC * sgnX) -
                  (ch' x₁ * x₁ ^ 2 + 2 * ch x₁ * x₁ + mMixC * sgnX) = g' c * (x₂ - x₁) := by
        have hge1 : g' c * (x₂ - x₁) = g x₂ - g x₁ := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl
        dsimp only [g] at hge1; linarith only [hge1]
      rw [hgeq, abs_mul, abs_mul, abs_of_pos (pow_pos κC_pos 2), abs_of_nonneg hdx]
      have hκ : κC = 67 / 10000 := rfl
      rw [hκ]; nlinarith only [hg'_bd, hdx]
    -- Combine all 3 Lipschitz bounds with `curvUBC_bound`!
    have hdiff_φ' : φ' x₂ - φ' x₁ =
        (baseS' x₂ - baseS' x₁) +
        (κC / 2) * ((jV x₂ + x₂ * jV' x₂) - (jV x₁ + x₁ * jV' x₁)) -
        κC ^ 2 * ((ch' x₂ * x₂ ^ 2 + 2 * ch x₂ * x₂ + mMixC * sgnX) -
                  (ch' x₁ * x₁ ^ 2 + 2 * ch x₁ * x₁ + mMixC * sgnX)) := by
      dsimp only [φ']; ring
    rw [hdiff_φ']
    have h2 := (abs_le.mp hjV_term_lip).2
    have h3 := (abs_le.mp hch_term_lip).1
    have hcu := curvUBC_bound
    nlinarith only [hbase_lip, h2, h3, hcu, hdx]
  -- Apply `one_sided_chord_of_deriv_lip`!
  have hMu' : curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ φ u := by
    rw [hφ_eq u ⟨le_refl u, huv⟩]; exact hMu
  have hMv' : curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ φ v := by
    rw [hφ_eq v ⟨huv, le_refl v⟩]; exact hMv
  have hcurv_nn : 0 ≤ curvUBC := by unfold curvUBC; norm_num
  have hres := one_sided_chord_of_deriv_lip huv hcurv_nn hcont_φ hderiv_φ hlip_φ hMu' hMv'
  intro x hx
  have hge := hres x hx
  rw [hφ_eq x hx] at hge
  have hlen_sq : (v - u) ^ 2 ≤ 1 / (nGrid : ℝ) ^ 2 := by
    have h1 : 0 ≤ v - u := sub_nonneg.mpr huv
    have h2 : (v - u) ^ 2 ≤ (1 / (nGrid : ℝ)) ^ 2 := pow_le_pow_left₀ h1 hvu_len 2
    simpa [one_div, inv_pow] using h2
  have hallow : (curvUBC / 8) * (v - u) ^ 2 ≤ curvUBC / (8 * (nGrid : ℝ) ^ 2) := by
    have : (curvUBC / 8) * (1 / (nGrid : ℝ) ^ 2) = curvUBC / (8 * (nGrid : ℝ) ^ 2) := by ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hlen_sq (by linarith)
  linarith

/-! ### Global Ordinary Continuum Bound on `[LC, 1/(2 BC)]` -/

private lemma gridPt_margin {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {i : ℕ} (hi : i ≤ firstIdx) :
    curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC (gridPt i) - lamC * W (gridPt i) := by
  have hord := hW.ord_nodes i hi
  have hx_in : gridPt i ∈ Icc LC RC := by
    unfold gridPt LC RC
    have h1 : (0 : ℝ) ≤ (i : ℝ) / (nGrid : ℝ) := by positivity
    have h2 : (i : ℝ) ≤ (firstIdx : ℝ) := by exact_mod_cast hi
    have h3 : (firstIdx : ℝ) / (nGrid : ℝ) ≤ 4 / 3 := by unfold firstIdx nGrid; norm_num
    have h4 : (i : ℝ) / (nGrid : ℝ) ≤ (firstIdx : ℝ) / (nGrid : ℝ) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    constructor <;> linarith
  have hW_lo := (hW.W_bounds (gridPt i) hx_in).1
  have haux := auxC_gt_lamC
  have hch := chord_allowance_bound
  nlinarith

/-- **Global Ordinary Continuum Theorem:**
For EVERY real `x ∈ [LC, 1 / (2 * BC)]`, `lamC * W x ≤ RstarFun P BC x`. -/
theorem ord_Rstar_ge_lam_W {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {x : ℝ} (hx1 : LC ≤ x) (hbx : BC * x ≤ 1 / 2) :
    lamC * W x ≤ RstarFun P BC x := by
  have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
  have hx2 : x ≤ 1 / (2 * BC) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hfirst_eq : gridPt firstIdx = 1 / (2 * BC) := by
    unfold gridPt firstIdx LC nGrid BC; norm_num
  have h0_eq : gridPt 12288 = 0 := by unfold gridPt LC nGrid; norm_num
  have hr_eq : gridPt 21346 = rC := by unfold gridPt LC nGrid rC; norm_num
  have hstar_cell : gridPt 6116 < xStarC ∧ xStarC < gridPt 6117 := by
    unfold gridPt LC nGrid xStarC; constructor <;> norm_num
  have hdstar_cell : gridPt 15373 < xDStarC ∧ xDStarC < gridPt 15374 := by
    unfold gridPt LC nGrid xDStarC; constructor <;> norm_num
  have hn_pos : (0 : ℝ) < (nGrid : ℝ) := by unfold nGrid; norm_num
  -- Locate grid cell `i < firstIdx` with `x ∈ [gridPt i, gridPt (i + 1)]`
  by_cases htop : x = 1 / (2 * BC)
  · rw [htop, ← hfirst_eq]
    have hm := gridPt_margin hW (le_refl firstIdx)
    have : 0 ≤ curvUBC / (8 * (nGrid : ℝ) ^ 2) := by unfold curvUBC; positivity
    linarith
  have hx_lt : x < gridPt firstIdx := by rw [hfirst_eq]; exact lt_of_le_of_ne hx2 htop
  set i : ℕ := Nat.floor ((x - LC) * (nGrid : ℝ))
  have hi_le_x : gridPt i ≤ x := by
    unfold gridPt
    have hnn : 0 ≤ (x - LC) * (nGrid : ℝ) := mul_nonneg (sub_nonneg.mpr hx1) hn_pos.le
    have hfl := Nat.floor_le hnn
    have : (i : ℝ) / (nGrid : ℝ) ≤ x - LC := (div_le_iff₀ hn_pos).mpr hfl
    linarith
  have hx_lt_succ : x < gridPt (i + 1) := by
    unfold gridPt
    have hfl := Nat.lt_floor_add_one ((x - LC) * (nGrid : ℝ))
    have : x - LC < ((i + 1 : ℕ) : ℝ) / (nGrid : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    linarith
  have hi_lt_first : i < firstIdx := by
    by_contra hge; push Not at hge
    have : gridPt firstIdx ≤ gridPt i := by
      unfold gridPt
      have : (firstIdx : ℝ) ≤ (i : ℝ) := by exact_mod_cast hge
      linarith [div_le_div_of_nonneg_right this hn_pos.le]
    linarith
  have hi_lt_last : i < lastIdx := lt_trans hi_lt_first (by unfold firstIdx lastIdx; norm_num)
  have hcell_len : gridPt (i + 1) - gridPt i = 1 / (nGrid : ℝ) := by
    unfold gridPt; push_cast; ring
  have hW_aff_cell : ∃ w₀ mW, ∀ y ∈ Icc (gridPt i) (gridPt (i + 1)), W y = w₀ + mW * y := by
    refine ⟨W (gridPt i) - (W (gridPt (i + 1)) - W (gridPt i)) * (nGrid : ℝ) * gridPt i,
            (W (gridPt (i + 1)) - W (gridPt i)) * (nGrid : ℝ), fun y hy => ?_⟩
    rw [hW.W_affine_cell i hi_lt_last y hy]; ring
  obtain ⟨w₀, mW, hW_cell⟩ := hW_aff_cell
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  have hBr : (BC - gC) * rC = 1 / 2 := by rw [rC_eq]; field_simp [hBg.ne']
  have hg_lt_B : |gC| ≤ 2 * BC := by unfold gC BC; norm_num
  have h2g_lt_B : |-2 * gC| ≤ 2 * BC := by unfold gC BC; norm_num
  have hB_abs : |BC| ≤ 2 * BC := by rw [abs_of_pos hBpos]; linarith
  have h2B_abs : |-2 * BC| ≤ 2 * BC := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hBpos]
  have h0_abs : |(0 : ℝ)| ≤ 2 * BC := by rw [abs_zero]; linarith only [hBpos]
  have hgB_sq : gC ^ 2 ≤ BC ^ 2 := by unfold gC BC; norm_num
  have hBstar : BC * xStarC = rC - 2 / 3 := by rw [xStarC_eq]; unfold hiC; field_simp [hBpos.ne']
  have h2Bdstar : 2 * BC * xDStarC = 2 / 3 - rC := by rw [xDStarC_eq]; unfold hiC; field_simp [hBpos.ne']
  -- Helper lemmas for each of the 5 regimes!
  have hReg1 : ∀ {u v : ℝ}, u ≤ v → v - u ≤ 1 / (nGrid : ℝ) → LC ≤ u → v ≤ xStarC →
      Icc u v ⊆ Icc (gridPt i) (gridPt (i + 1)) →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC u - lamC * W u →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC v - lamC * W v →
      x ∈ Icc u v → lamC * W x ≤ RstarFun P BC x := by
    intro u v huv hlen huL hvS hsub hMu hMv hxuv
    have hv0 : v ≤ 0 := le_trans hvS (by unfold xStarC; norm_num)
    have hvr : v ≤ rC := le_trans hv0 (by unfold rC; norm_num)
    refine RstarFun_chord_on_piece hW huv hlen huL (by nlinarith only [hv0, hBpos])
      loC gC (2 / 3) BC (2 / 3) (-2 * gC) (2 / 3) (-2 * gC) (2 / 3) BC rC 0
      w₀ mW χNegC (-1)
      (fun y hy => hW_cell y (hsub hy)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by unfold χNegC; norm_num) ?_ ?_
      ⟨hg_lt_B, hB_abs, h2g_lt_B, h2g_lt_B, hB_abs, h0_abs⟩ hMu hMv x hxuv
    · intro y hy
      have hy0 : y ≤ 0 := le_trans hy.2 hv0
      have hyr : y ≤ rC := le_trans hy.2 hvr
      unfold edgesReal; dsimp only
      have h1 : max (gC * y) (BC * y - 1 / 2) = gC * y := max_eq_left (by nlinarith only [hy0, hyr, hBg, hBr])
      have h2 : min 0 ((BC - gC) * y) = (BC - gC) * y := min_eq_right (by nlinarith only [hy0, hBg])
      have h3 : max 0 ((BC - gC) * y) = 0 := max_eq_left (by nlinarith only [hy0, hBg])
      rw [h1, h2, h3, min_eq_right (by norm_num)]; unfold loC; ext <;> ring
    · intro y hy
      have hyS : y ≤ xStarC := le_trans hy.2 hvS
      exact min_eq_right (by nlinarith only [hyS, hBpos, hBstar])
    · intro y hy
      have hy0 : y ≤ 0 := le_trans hy.2 hv0
      have hyL : LC ≤ y := le_trans huL hy.1; unfold LC at hyL
      have hg := gC_bounds; have hr := rC_bounds
      rw [min_eq_left (by nlinarith only [hy0, hyL, hg.1, hg.2, hr.2])]; ring
    · intro y hy
      have hyS : y ≤ xStarC := le_trans hy.2 hvS
      nlinarith only [hyS, hBpos, hBstar]
    · intro y _; ring_nf; exact le_refl rC
    · intro y hy; rw [if_neg (not_lt.mpr (le_trans hy.2 hv0))]
    · intro y hy; rw [abs_of_nonpos (le_trans hy.2 hv0)]; ring
    · rw [if_pos ⟨rfl, rfl⟩]; nlinarith only [sq_nonneg BC]
    · rw [if_pos ⟨rfl, rfl⟩]; nlinarith only [hgB_sq, sq_nonneg BC]
  have hReg2 : ∀ {u v : ℝ}, u ≤ v → v - u ≤ 1 / (nGrid : ℝ) → xStarC ≤ u → v ≤ 0 →
      Icc u v ⊆ Icc (gridPt i) (gridPt (i + 1)) →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC u - lamC * W u →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC v - lamC * W v →
      x ∈ Icc u v → lamC * W x ≤ RstarFun P BC x := by
    intro u v huv hlen huS hv0 hsub hMu hMv hxuv
    have huL : LC ≤ u := le_trans (by unfold LC xStarC; norm_num) huS
    have hvr : v ≤ rC := le_trans hv0 (by unfold rC; norm_num)
    refine RstarFun_chord_on_piece hW huv hlen huL (by nlinarith only [hv0, hBpos])
      loC gC (2 / 3) BC (2 / 3) (-2 * gC) (2 / 3) (-2 * gC) rC 0 rC 0
      w₀ mW χNegC (-1)
      (fun y hy => hW_cell y (hsub hy)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by unfold χNegC; norm_num) ?_ ?_
      ⟨hg_lt_B, hB_abs, h2g_lt_B, h2g_lt_B, h0_abs, h0_abs⟩ hMu hMv x hxuv
    · intro y hy
      have hy0 : y ≤ 0 := le_trans hy.2 hv0
      have hyr : y ≤ rC := le_trans hy.2 hvr
      unfold edgesReal; dsimp only
      have h1 : max (gC * y) (BC * y - 1 / 2) = gC * y := max_eq_left (by nlinarith only [hy0, hyr, hBg, hBr])
      have h2 : min 0 ((BC - gC) * y) = (BC - gC) * y := min_eq_right (by nlinarith only [hy0, hBg])
      have h3 : max 0 ((BC - gC) * y) = 0 := max_eq_left (by nlinarith only [hy0, hBg])
      rw [h1, h2, h3, min_eq_right (by norm_num)]; unfold loC; ext <;> ring
    · intro y hy
      have hyS : xStarC ≤ y := le_trans huS hy.1
      rw [min_eq_left (by nlinarith only [hyS, hBpos, hBstar])]; ring
    · intro y hy
      have hy0 : y ≤ 0 := le_trans hy.2 hv0
      have hyL : LC ≤ y := le_trans huL hy.1; unfold LC at hyL
      have hg := gC_bounds; have hr := rC_bounds
      rw [min_eq_left (by nlinarith only [hy0, hyL, hg.1, hg.2, hr.2])]; ring
    · intro y _; ring_nf; exact le_refl rC
    · intro y _; ring_nf; exact le_refl rC
    · intro y hy; rw [if_neg (not_lt.mpr (le_trans hy.2 hv0))]
    · intro y hy; rw [abs_of_nonpos (le_trans hy.2 hv0)]; ring
    · rw [if_pos ⟨rfl, rfl⟩]; nlinarith only [sq_nonneg BC]
    · rw [if_pos ⟨rfl, rfl⟩]; nlinarith only [hgB_sq, sq_nonneg BC]
  have hReg3 : ∀ {u v : ℝ}, u ≤ v → v - u ≤ 1 / (nGrid : ℝ) → 0 ≤ u → v ≤ xDStarC →
      Icc u v ⊆ Icc (gridPt i) (gridPt (i + 1)) →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC u - lamC * W u →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC v - lamC * W v →
      x ∈ Icc u v → lamC * W x ≤ RstarFun P BC x := by
    intro u v huv hlen hu0 hvD hsub hMu hMv hxuv
    have huL : LC ≤ u := le_trans (by unfold LC; norm_num) hu0
    have hvr : v ≤ rC := le_trans hvD (by unfold xDStarC rC; norm_num)
    refine RstarFun_chord_on_piece hW huv hlen huL (by have h1 : BC * xDStarC < 1 / 2 := (by unfold BC xDStarC; norm_num); nlinarith only [hvD, hBpos, h1])
      loC gC (2 / 3) gC (2 / 3) (-2 * gC) (2 / 3) (-2 * BC) rC 0 rC 0
      w₀ mW χPosC 1
      (fun y hy => hW_cell y (hsub hy)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by unfold χPosC; norm_num) ?_ ?_
      ⟨hg_lt_B, hg_lt_B, h2g_lt_B, h2B_abs, h0_abs, h0_abs⟩ hMu hMv x hxuv
    · intro y hy
      have hy0 : 0 ≤ y := le_trans hu0 hy.1
      have hyr : y ≤ rC := le_trans hy.2 hvr
      unfold edgesReal; dsimp only
      have h1 : max (gC * y) (BC * y - 1 / 2) = gC * y := max_eq_left (by nlinarith only [hyr, hBg, hBr])
      have h2 : min 0 ((BC - gC) * y) = 0 := min_eq_left (by nlinarith only [hy0, hBg])
      have h3 : max 0 ((BC - gC) * y) = (BC - gC) * y := max_eq_right (by nlinarith only [hy0, hBg])
      have h4 : min (1 / 2) ((BC - gC) * y) = (BC - gC) * y := min_eq_right (by nlinarith only [hyr, hBg, hBr])
      rw [h1, h2, h3, h4]; unfold loC; ext <;> ring
    · intro y hy
      have hyr : y ≤ rC := le_trans hy.2 hvr
      have hg := gC_bounds; have hr := rC_bounds
      rw [min_eq_left (by nlinarith only [hyr, hg.1, hg.2, hr.2])]; ring
    · intro y hy
      have hyD : y ≤ xDStarC := le_trans hy.2 hvD
      rw [min_eq_left (by nlinarith only [hyD, hBpos, h2Bdstar])]; ring
    · intro y _; ring_nf; exact le_refl rC
    · intro y _; ring_nf; exact le_refl rC
    · intro y hy
      by_cases hyz : y = 0
      · simp only [hyz, sq, mul_zero]
      · rw [if_pos (lt_of_le_of_ne (le_trans hu0 hy.1) (Ne.symm hyz))]
    · intro y hy; rw [abs_of_nonneg (le_trans hu0 hy.1)]; ring
    · split_ifs <;> nlinarith only [hgB_sq, sq_nonneg BC]
    · split_ifs <;> nlinarith only [hgB_sq, sq_nonneg BC]
  have hReg4 : ∀ {u v : ℝ}, u ≤ v → v - u ≤ 1 / (nGrid : ℝ) → xDStarC ≤ u → v ≤ rC →
      Icc u v ⊆ Icc (gridPt i) (gridPt (i + 1)) →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC u - lamC * W u →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC v - lamC * W v →
      x ∈ Icc u v → lamC * W x ≤ RstarFun P BC x := by
    intro u v huv hlen huD hvr hsub hMu hMv hxuv
    have hu0 : 0 ≤ u := le_trans (by unfold xDStarC; norm_num) huD
    have huL : LC ≤ u := le_trans (by unfold LC; norm_num) hu0
    refine RstarFun_chord_on_piece hW huv hlen huL (by have h1 : BC * rC < 1 / 2 := (by unfold BC rC; norm_num); nlinarith only [hvr, hBpos, h1])
      loC gC (2 / 3) gC (2 / 3) (-2 * gC) (2 / 3) (-2 * BC) rC 0 (2 / 3) (-2 * BC)
      w₀ mW χPosC 1
      (fun y hy => hW_cell y (hsub hy)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by unfold χPosC; norm_num) ?_ ?_
      ⟨hg_lt_B, hg_lt_B, h2g_lt_B, h2B_abs, h0_abs, h2B_abs⟩ hMu hMv x hxuv
    · intro y hy
      have hy0 : 0 ≤ y := le_trans hu0 hy.1
      have hyr : y ≤ rC := le_trans hy.2 hvr
      unfold edgesReal; dsimp only
      have h1 : max (gC * y) (BC * y - 1 / 2) = gC * y := max_eq_left (by nlinarith only [hyr, hBg, hBr])
      have h2 : min 0 ((BC - gC) * y) = 0 := min_eq_left (by nlinarith only [hy0, hBg])
      have h3 : max 0 ((BC - gC) * y) = (BC - gC) * y := max_eq_right (by nlinarith only [hy0, hBg])
      have h4 : min (1 / 2) ((BC - gC) * y) = (BC - gC) * y := min_eq_right (by nlinarith only [hyr, hBg, hBr])
      rw [h1, h2, h3, h4]; unfold loC; ext <;> ring
    · intro y hy
      have hyr : y ≤ rC := le_trans hy.2 hvr
      have hg := gC_bounds; have hr := rC_bounds
      rw [min_eq_left (by nlinarith only [hyr, hg.1, hg.2, hr.2])]; ring
    · intro y hy
      have hyD : xDStarC ≤ y := le_trans huD hy.1
      exact min_eq_right (by nlinarith only [hyD, hBpos, h2Bdstar])
    · intro y _; ring_nf; exact le_refl rC
    · intro y hy
      have hyD : xDStarC ≤ y := le_trans huD hy.1
      nlinarith only [hyD, hBpos, h2Bdstar]
    · intro y hy; rw [if_pos (lt_of_lt_of_le (by unfold xDStarC; norm_num) (le_trans huD hy.1))]
    · intro y hy; rw [abs_of_nonneg (le_trans hu0 hy.1)]; ring
    · split_ifs <;> nlinarith only [hgB_sq, sq_nonneg BC]
    · split_ifs <;> nlinarith only [hgB_sq, sq_nonneg BC]
  have hReg5 : ∀ {u v : ℝ}, u ≤ v → v - u ≤ 1 / (nGrid : ℝ) → rC ≤ u → BC * v ≤ 1 / 2 →
      Icc u v ⊆ Icc (gridPt i) (gridPt (i + 1)) →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC u - lamC * W u →
      curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC v - lamC * W v →
      x ∈ Icc u v → lamC * W x ≤ RstarFun P BC x := by
    intro u v huv hlen hur hvB hsub hMu hMv hxuv
    have hu0 : 0 < u := lt_of_lt_of_le (by unfold rC; norm_num) hur
    have huL : LC ≤ u := by unfold LC; linarith only [hu0]
    refine RstarFun_chord_on_piece hW huv hlen huL hvB
      (-(5 / 6)) BC (1 / 6) BC (5 / 3) (-2 * BC) (2 / 3) (-2 * BC) rC 0 (2 / 3) (-2 * BC)
      w₀ mW χPosC 1
      (fun y hy => hW_cell y (hsub hy)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by unfold χPosC; norm_num) ?_ ?_
      ⟨hB_abs, hB_abs, h2B_abs, h2B_abs, h0_abs, h2B_abs⟩ hMu hMv x hxuv
    · intro y hy
      have hyr : rC ≤ y := le_trans hur hy.1
      unfold edgesReal; dsimp only
      have h1 : max (gC * y) (BC * y - 1 / 2) = BC * y - 1 / 2 := max_eq_right (by nlinarith only [hyr, hBg, hBr])
      have h2 : min 0 ((BC - gC) * y) = 0 := min_eq_left (by nlinarith only [hyr, hBg, rC_bounds.1])
      have h3 : max 0 ((BC - gC) * y) = (BC - gC) * y := max_eq_right (by nlinarith only [hyr, hBg, rC_bounds.1])
      have h4 : min (1 / 2) ((BC - gC) * y) = 1 / 2 := min_eq_left (by nlinarith only [hyr, hBg, hBr])
      rw [h1, h2, h3, h4]; unfold loC; ext <;> ring
    · intro y hy
      have hyr : rC ≤ y := le_trans hur hy.1
      have h1 : rC ≤ 1 / 6 + BC * rC := by unfold rC BC; norm_num
      rw [min_eq_left (by nlinarith only [hyr, hBpos, h1])]; ring
    · intro y hy
      have hyr : rC ≤ y := le_trans hur hy.1
      have h1 : 2 / 3 + -2 * BC * rC ≤ rC := by unfold rC BC; norm_num
      exact min_eq_right (by nlinarith only [hyr, hBpos, h1])
    · intro y _; ring_nf; exact le_refl rC
    · intro y hy
      have hyr : rC ≤ y := le_trans hur hy.1
      have h1 : 2 / 3 + -2 * BC * rC ≤ rC := by unfold rC BC; norm_num
      nlinarith only [hyr, hBpos, h1]
    · intro y hy; rw [if_pos (lt_of_lt_of_le hu0 hy.1)]
    · intro y hy; rw [abs_of_nonneg (le_trans hu0.le hy.1)]; ring
    · split_ifs <;> nlinarith only [sq_nonneg BC]
    · split_ifs <;> nlinarith only [sq_nonneg BC]
  -- Dispatch on the 7 ranges of cell index `i < firstIdx = 22640`!
  have hgrid_mono : ∀ {a b : ℕ}, a ≤ b → gridPt a ≤ gridPt b := fun {a b} hab => by
    unfold gridPt
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [div_le_div_of_nonneg_right this hn_pos.le]
  have hMu_i := gridPt_margin hW hi_lt_first.le
  have hMv_i := gridPt_margin hW hi_lt_first
  have hM_star : curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC xStarC - lamC * W xStarC := by
    linarith [hW.bp_star]
  have hM_dstar : curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC xDStarC - lamC * W xDStarC := by
    linarith [hW.bp_dstar]
  by_cases h1 : i < 6116
  · exact hReg1 (hgrid_mono (Nat.le_succ i)) hcell_len.le
      (by unfold gridPt; exact le_add_of_nonneg_right (by positivity))
      (le_trans (hgrid_mono h1) hstar_cell.1.le) (Subset.refl _) hMu_i hMv_i ⟨hi_le_x, hx_lt_succ.le⟩
  by_cases h2 : i = 6116
  · rw [h2] at hReg1 hReg2 hcell_len hMu_i hMv_i hi_le_x hx_lt_succ
    by_cases hxs : x ≤ xStarC
    · exact hReg1 hstar_cell.1.le (by linarith [hstar_cell.2, hcell_len])
        (by unfold gridPt; exact le_add_of_nonneg_right (by positivity))
        (le_refl _) (Icc_subset_Icc_right hstar_cell.2.le) hMu_i hM_star ⟨hi_le_x, hxs⟩
    · exact hReg2 hstar_cell.2.le (by linarith [hstar_cell.1, hcell_len])
        (le_refl _) (le_trans (hgrid_mono (by norm_num : 6117 ≤ 12288)) h0_eq.le)
        (Icc_subset_Icc_left hstar_cell.1.le) hM_star hMv_i ⟨le_of_not_ge hxs, hx_lt_succ.le⟩
  by_cases h3 : i < 12288
  · exact hReg2 (hgrid_mono (Nat.le_succ i)) hcell_len.le
      (le_trans hstar_cell.2.le (hgrid_mono (by omega : 6117 ≤ i)))
      (le_trans (hgrid_mono h3) h0_eq.le) (Subset.refl _) hMu_i hMv_i ⟨hi_le_x, hx_lt_succ.le⟩
  by_cases h4 : i < 15373
  · exact hReg3 (hgrid_mono (Nat.le_succ i)) hcell_len.le
      (le_trans h0_eq.symm.le (hgrid_mono (by omega : 12288 ≤ i)))
      (le_trans (hgrid_mono h4) hdstar_cell.1.le) (Subset.refl _) hMu_i hMv_i ⟨hi_le_x, hx_lt_succ.le⟩
  by_cases h5 : i = 15373
  · rw [h5] at hReg3 hReg4 hcell_len hMu_i hMv_i hi_le_x hx_lt_succ
    by_cases hxd : x ≤ xDStarC
    · exact hReg3 hdstar_cell.1.le (by linarith [hdstar_cell.2, hcell_len])
        (le_trans h0_eq.symm.le (hgrid_mono (by norm_num : 12288 ≤ 15373)))
        (le_refl _) (Icc_subset_Icc_right hdstar_cell.2.le) hMu_i hM_dstar ⟨hi_le_x, hxd⟩
    · exact hReg4 hdstar_cell.2.le (by linarith [hdstar_cell.1, hcell_len])
        (le_refl _) (le_trans (hgrid_mono (by norm_num : 15374 ≤ 21346)) hr_eq.le)
        (Icc_subset_Icc_left hdstar_cell.1.le) hM_dstar hMv_i ⟨le_of_not_ge hxd, hx_lt_succ.le⟩
  by_cases h6 : i < 21346
  · exact hReg4 (hgrid_mono (Nat.le_succ i)) hcell_len.le
      (le_trans hdstar_cell.2.le (hgrid_mono (by omega : 15374 ≤ i)))
      (le_trans (hgrid_mono h6) hr_eq.le) (Subset.refl _) hMu_i hMv_i ⟨hi_le_x, hx_lt_succ.le⟩
  · exact hReg5 (hgrid_mono (Nat.le_succ i)) hcell_len.le
      (le_trans hr_eq.symm.le (hgrid_mono (by omega : 21346 ≤ i)))
      (by have hle := hgrid_mono hi_lt_first; rw [hfirst_eq] at hle
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * BC)).mp hle; linarith)
      (Subset.refl _) hMu_i hMv_i ⟨hi_le_x, hx_lt_succ.le⟩

end RowMemoryBehrend
