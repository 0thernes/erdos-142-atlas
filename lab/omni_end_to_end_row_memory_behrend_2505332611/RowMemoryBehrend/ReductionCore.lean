import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import RowMemoryBehrend.Defs
import RowMemoryBehrend.Params
import RowMemoryBehrend.RowTowerGeom
import RowMemoryBehrend.RowTowerVol

/-!
# Sharpened One-Dimensional Reduction Core (`RowMemoryBehrend.ReductionCore`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Defines the abstract `WitnessHyp W P H J` interface (discharged by `PiecewiseBridge.lean` from
the pure-kernel `CertAll` witness certificates), defines the 4-region one-row-memory
sub-eigenfunction `subEigen` and normalized `subEigenNorm := (1/2) * subEigen`, and proves:
1. Boundedness `0 ≤ subEigenNorm ≤ 1`, positivity `0 < subEigenNorm 0 0 0`, and `IntegrableOn`;
2. Exact upper-endpoint cancellation:
   `rowOp (subEigen W P) x 0 h - rowOp (subEigen W P) x 0 0 = -(1/2) ∫ s in A₀..Aₕ, fhFun W s (-κC x)`;
3. **Proposition 2A:** `lamC * (fhFun W x h - W x) ≤ rowOp (subEigen W P) x 0 h - rowOp (subEigen W P) x 0 0`
   for every `x ∈ [LC, 1/(2 BC)]` and `|h| ≤ κC`;
4. **Proposition 2B:** `RstarFun P (bFun t) x ≤ rowOp (subEigen W P) x t 0` for every
   valid state `(x, t, σ, 0)` with `b(t) * x ≤ 1/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend

open MeasureTheory Set

/-! ### Auxiliary Constants & Operators -/

/-- Exact endpoints of `[A_lo, A_hi]` covering all `s` between `A(x)` and `A(x) + h` for `x ≤ rC`. -/
noncomputable def A_loC : ℝ := gC * rC + loC - κC
noncomputable def A_hiC : ℝ := gC * LC + loC + κC

/-- Grid box `[Ac_lo, Ac_hi]` (`cells 2374..2746`) covering all `s` in the `χ`-shift interval. -/
noncomputable def Ac_loC : ℝ := LC + (2374 : ℝ) / (nGrid : ℝ)
noncomputable def Ac_hiC : ℝ := LC + (2746 : ℝ) / (nGrid : ℝ)

/-- Cutoff `M_cut = 1/(2 B) + T/B` above which `W = 1` identically. -/
noncomputable def mCutC : ℝ := 1 / (2 * BC) + TC / BC

/-- Mark profile `H_mark W t = W (1/(2 B) + t / B)` on `[0, TC]`. -/
noncomputable def H_mark (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  W (1 / (2 * BC) + t / BC)

/-- One-sided lower-endpoint kink excess `χ(x, h) ≥ 0`. -/
noncomputable def chiFun (x h : ℝ) : ℝ :=
  if x ≤ rC then max 0 ((BC - gC) * (x - rC) - h)
  else max 0 (h - (BC - gC) * (x - rC))

/-- First-order sensitivity function `S(s) = (W(g s - 1/3) + κ s (p1 + p2 s)) / (2 λ)`. -/
noncomputable def SFun (W : ℝ → ℝ) (s : ℝ) : ℝ :=
  (W (gC * s + loC) + κC * s * (p1C + p2C * s)) / (2 * lamC)

/-- Memory-corrected ansatz `f_h(x)` on the `t = 0` sheet. -/
noncomputable def fhFun (W : ℝ → ℝ) (x h : ℝ) : ℝ :=
  W x - (if x ≤ rC then h * SFun W x + (γ0C + γ1C * x) * h ^ 2 + εmC * κC * |x * h| else 0)
    - cχC * chiFun x h

/-- Exact 4-endpoint tuple `(A, U, D, E)` at state `(x, b)`. -/
noncomputable def edgesReal (x b : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let A := max (gC * x) (b * x - 1 / 2) + loC
  let bgx := (b - gC) * x
  let U := A + 1 + min 0 bgx
  let D := -2 * A
  let E := D - 2 * min (1 / 2) (max 0 bgx)
  (A, U, D, E)

/-- Exact antiderivative `∫_u^{rC} (γ0 + γ1 s) ds`. -/
noncomputable def quadIntReal (u : ℝ) : ℝ :=
  γ0C * (rC - u) + γ1C * (rC ^ 2 - u ^ 2) / 2

/-- Antiderivative of `1_{s ≤ rC} S(s)`. -/
noncomputable def FFun (P : ℝ → ℝ) (s : ℝ) : ℝ :=
  let s0 := min s rC
  (P (gC * s0 + loC) / gC + κC * (p1C * s0 ^ 2 / 2 + p2C * s0 ^ 3 / 3)) / (2 * lamC)

/-- Base 1D operator `R_b W(x) = (2(P U - P A) + (P D - P E)) / 4`. -/
noncomputable def baseOpFun (P : ℝ → ℝ) (b x : ℝ) : ℝ :=
  let (A, U, D, E) := edgesReal x b
  (2 * (P U - P A) + (P D - P E)) / 4

/-- Correction term `Δ_b(x)` in the 1D lower operator `R_b^* W(x) = R_b W(x) + Δ_b(x)`. -/
noncomputable def deltaOpFun (P : ℝ → ℝ) (b x : ℝ) : ℝ :=
  let (A, U, _, E) := edgesReal x b
  let E0 := min rC E
  let jV := FFun P U - FFun P A - FFun P rC + FFun P E0
  let chiC := if 0 < x then χPosC else χNegC
  let ch := quadIntReal A / 2 + quadIntReal E0 + chiC
  κC * x * jV / 2 - κC ^ 2 * (ch * x ^ 2 + mMixC * |x|)

/-- Full reduced 1D operator `R_b^* W(x)`. -/
noncomputable def RstarFun (P : ℝ → ℝ) (b x : ℝ) : ℝ :=
  baseOpFun P b x + deltaOpFun P b x

/-- Unnormalized 4-region sub-eigenfunction `f(x, t, h)`.
Note: for `t = 0` and `BC * x > 1/2`, `fhFun W x h = W x = H_mark W (min TC (BC * x - 1/2))`,
so the `t = 0` sheet is uniformly given by `fhFun W x h` on the entire interval `[LC, RC]`. -/
noncomputable def subEigen (W P : ℝ → ℝ) (x t h : ℝ) : ℝ :=
  if t = 0 then fhFun W x h
  else if 0 < t ∧ t ≤ TC then
    if bFun t * x ≤ 1 / 2 then RstarFun P (bFun t) x / lamC
    else H_mark W (min TC (bFun t * x - 1 / 2))
  else 0

/-- Normalized sub-eigenfunction `f_norm = (1/2) * subEigen` satisfying `0 ≤ f_norm ≤ 1`. -/
noncomputable def subEigenNorm (W P : ℝ → ℝ) (x t h : ℝ) : ℝ :=
  (1 / 2) * subEigen W P x t h

/-- Exact mark integral `G_hat(t) = (3/4) * ∫_{loC}^{hiC} subEigen(s, t, 0) ds` for `t ∈ [0, TC]`. -/
noncomputable def GHatFun (W P : ℝ → ℝ) (t : ℝ) : ℝ :=
  let b := bFun t
  let area := BC * (P mCutC - P (1 / (2 * BC)))
  (3 / 4) * (hiC + (area - 1 / 2 - TC) / b +
    (1 / lamC) * ∫ s in loC..(1 / (2 * b)), RstarFun P b s)

/-- Grid node `x_i = LC + i / nGrid`. -/
noncomputable def gridPt (i : ℕ) : ℝ := LC + (i : ℝ) / (nGrid : ℝ)

/-- Mark knot `t_m = m * TC / 20`. -/
noncomputable def markKnot (m : ℕ) : ℝ := (m : ℝ) * TC / (nPieces : ℝ)

/-! ### Certified Witness Interface `WitnessHyp` -/

/-- All finite & piecewise-polynomial properties of the certified witness `(W, P, H, J)`
discharged from pure-kernel `CertAll` by `RowMemoryBehrend.PiecewiseBridge`. -/
structure WitnessHyp (W P H J : ℝ → ℝ) : Prop where
  W_cont : ContinuousOn W (Icc LC RC)
  P_cont : ContinuousOn P (Icc LC RC)
  H_cont : ContinuousOn H (Icc LC RC)
  J_cont : ContinuousOn J (Icc LC RC)
  integral_W : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, W s = P v - P u
  integral_P : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, P s = H v - H u
  integral_H : ∀ u v, LC ≤ u → u ≤ RC → LC ≤ v → v ≤ RC → ∫ s in u..v, H s = J v - J u
  W_bounds : ∀ x ∈ Icc LC RC, (3 : ℝ) / 20 ≤ W x ∧ W x ≤ 1
  W_slope : ∀ x y, LC ≤ x → x ≤ y → y ≤ RC →
    -(3 : ℝ) / 1000 * (y - x) ≤ W y - W x ∧ W y - W x ≤ (108 : ℝ) / 100 * (y - x)
  W_ge_45 : ∀ x ∈ Icc (1 / 4 : ℝ) RC, (4 : ℝ) / 5 ≤ W x
  W_eq_one : ∀ x ∈ Icc mCutC RC, W x = 1
  W_le_42 : ∀ x ∈ Icc A_loC A_hiC, W x ≤ (42 : ℝ) / 100
  W_affine_slope : ∀ x y, A_loC ≤ x → x ≤ y → y ≤ A_hiC →
    W y - W x ≤ (b0C + b1C * y) * (y - x)
  W_chi_le : ∀ x ∈ Icc Ac_loC Ac_hiC, W x ≤ (26 : ℝ) / 100
  S_proxy : ∀ s ∈ Icc A_loC A_hiC, |SFun W s - (α0C + α1C * s)| ≤ (85 : ℝ) / 1000000
  W_affine_cell : ∀ i : ℕ, i < lastIdx → ∀ x ∈ Icc (gridPt i) (gridPt (i + 1)),
    W x = W (gridPt i) + (W (gridPt (i + 1)) - W (gridPt i)) * (nGrid : ℝ) * (x - gridPt i)
  H_mark_affine_piece : ∀ p : ℕ, p < nPieces →
    (∃ m : ℝ, m ≤ (1 : ℝ) / 16 ∧ ∀ t ∈ Icc (markKnot p) (markKnot (p + 1)),
      H_mark W t = H_mark W (markKnot p) + m * (t - markKnot p))
  ord_nodes : ∀ i : ℕ, i ≤ firstIdx → auxC * W (gridPt i) ≤ RstarFun P BC (gridPt i)
  bp_star : lamC * W xStarC + curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC xStarC
  bp_dstar : lamC * W xDStarC + curvUBC / (8 * (nGrid : ℝ) ^ 2) ≤ RstarFun P BC xDStarC
  mark_knots : ∀ m : ℕ, m ≤ nPieces → lamC * H_mark W (markKnot m) ≤ GHatFun W P (markKnot m)

/-! ### Basic Numerical Parameter Lemmas -/

lemma A_loC_eq : A_loC = -(3019 : ℝ) / 7500 := by
  unfold A_loC gC rC loC κC; norm_num

lemma A_hiC_eq : A_hiC = -(32859671 : ℝ) / 135870000 := by
  unfold A_hiC gC LC loC κC; norm_num

lemma A_box_sub_Icc : Icc A_loC A_hiC ⊆ Icc LC RC := by
  intro s ⟨h1, h2⟩
  rw [A_loC_eq] at h1; rw [A_hiC_eq] at h2
  unfold LC RC; constructor <;> linarith

lemma Ac_box_sub_Icc : Icc Ac_loC Ac_hiC ⊆ Icc LC RC := by
  intro s ⟨h1, h2⟩
  unfold Ac_loC Ac_hiC LC RC nGrid at *
  constructor <;> linarith

lemma Ac_box_bounds :
    Ac_loC < A_loC ∧ A_loC < gC * rC + loC ∧ gC * rC + loC + κC < Ac_hiC ∧ Ac_hiC < A_hiC := by
  rw [A_loC_eq, A_hiC_eq]
  unfold Ac_loC Ac_hiC LC nGrid gC rC loC κC
  norm_num

lemma mCutC_bounds : (1 : ℝ) / (2 * BC) < mCutC ∧ mCutC < 44 / 100 ∧ mCutC < 1 / 2 := by
  unfold mCutC BC TC; norm_num

lemma gamma_nonneg {s : ℝ} (hs : s ≤ rC) : 0 ≤ γ0C + γ1C * s := by
  have h1 : γ1C < 0 := by unfold γ1C b1C gC lamC; norm_num
  have h2 : 0 ≤ γ0C + γ1C * rC := by unfold γ0C γ1C b0C b1C κC gC lamC rC; norm_num
  nlinarith

lemma gamma_le_max {s : ℝ} (hs : LC ≤ s) : γ0C + γ1C * s ≤ ch2MaxC := by
  have h1 : γ1C < 0 := by unfold γ1C b1C gC lamC; norm_num
  unfold ch2MaxC; nlinarith

lemma ch2MaxC_bounds : (0 : ℝ) < ch2MaxC ∧ ch2MaxC < 1 / 2 := by
  unfold ch2MaxC γ0C γ1C b0C b1C κC gC lamC LC; norm_num

lemma eps_m_master_bound :
    ((85 : ℝ) / 1000000 + |α1C| * κC / 2 + ch2MaxC * κC / 2 + εmC * κC / 2) / (2 * lamC) ≤ εmC := by
  have habs : |α1C| = 15179 / 100000 := by unfold α1C; norm_num
  rw [habs]
  unfold ch2MaxC γ0C γ1C b0C b1C κC gC lamC LC εmC
  norm_num

lemma c_chi_master_bound :
    ((26 : ℝ) / 100 + κC * (374 / 1000) * (33 / 100)) / (2 * lamC) ≤ cχC := by
  unfold κC lamC cχC; norm_num

lemma gs_lo_in_A_box {s : ℝ} (hs1 : LC ≤ s) (hs2 : s ≤ rC) :
    gC * s + loC ∈ Icc A_loC A_hiC := by
  have hg : gC < 0 := by unfold gC; norm_num
  have hκ : 0 < κC := κC_pos
  unfold A_loC A_hiC
  constructor <;> nlinarith

lemma SFun_bounds {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {s : ℝ}
    (hs1 : LC ≤ s) (hs2 : s ≤ rC) :
    (0 : ℝ) ≤ SFun W s ∧ SFun W s ≤ 4 / 10 := by
  have hgs := gs_lo_in_A_box hs1 hs2
  have hW1 := (hW.W_bounds _ (A_box_sub_Icc hgs)).1
  have hW2 := hW.W_le_42 _ hgs
  unfold SFun
  have hlam : (0 : ℝ) < 2 * lamC := by linarith [lamC_pos]
  have hs_lo : -(1 : ℝ) / 2 ≤ s := by unfold LC at hs1; exact hs1
  have hs_hi : s ≤ 37 / 100 := le_trans hs2 rC_bounds.2.le
  have hp1 : (31 : ℝ) / 100 < p1C ∧ p1C < 32 / 100 := by unfold p1C α0C α1C; norm_num
  have hp2 : (2 : ℝ) / 100 < p2C ∧ p2C < 3 / 100 := by unfold p2C α1C gC; norm_num
  have hκ : κC = 67 / 10000 := rfl
  have hlamV : lamC = 116103669 / 200000000 := rfl
  have hlin_lo : (28 : ℝ) / 100 ≤ p1C + p2C * s := by nlinarith
  have hlin_hi : p1C + p2C * s ≤ 34 / 100 := by nlinarith
  have hpoly_lo : -(1 : ℝ) / 500 ≤ κC * s * (p1C + p2C * s) := by rw [hκ]; nlinarith
  have hpoly_hi : κC * s * (p1C + p2C * s) ≤ 1 / 500 := by rw [hκ]; nlinarith
  constructor
  · exact div_nonneg (by linarith) hlam.le
  · rw [div_le_iff₀ hlam, hlamV]; linarith

lemma SFun_le_33_on_chi {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {s : ℝ}
    (hs1 : A_loC ≤ s) (hs2 : s ≤ Ac_hiC) : SFun W s ≤ 33 / 100 := by
  have hmem : s ∈ Icc A_loC A_hiC := ⟨hs1, le_trans hs2 Ac_box_bounds.2.2.2.le⟩
  have hp := (abs_le.mp (hW.S_proxy s hmem)).2
  have hα : α0C + α1C * s + 85 / 1000000 ≤ 33 / 100 := by
    have hα1 : α1C < 0 := by unfold α1C; norm_num
    have h1 : α0C + α1C * A_loC + 85 / 1000000 ≤ 33 / 100 := by
      rw [A_loC_eq]; unfold α0C α1C; norm_num
    nlinarith
  linarith

/-! ### Properties of `chiFun`, `fhFun`, `edgesReal`, `FFun`, `RstarFun`, and `subEigen` -/

lemma chiFun_nonneg (x h : ℝ) : 0 ≤ chiFun x h := by
  unfold chiFun; split_ifs <;> exact le_max_left _ _

lemma chiFun_le_abs (x h : ℝ) : chiFun x h ≤ |h| := by
  unfold chiFun
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  split_ifs with hx
  · apply max_le (abs_nonneg h)
    have : (BC - gC) * (x - rC) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBg.le (by linarith)
    linarith [neg_le_abs h]
  · apply max_le (abs_nonneg h)
    have : 0 ≤ (BC - gC) * (x - rC) := mul_nonneg hBg.le (by linarith)
    linarith [le_abs_self h]

lemma chiFun_zero_of_lt {x h : ℝ} (hx : x ≤ rC - κC / (BC - gC)) (hh : |h| ≤ κC) :
    chiFun x h = 0 := by
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  have hxr : x ≤ rC := by
    have : 0 < κC / (BC - gC) := div_pos κC_pos hBg
    linarith
  unfold chiFun; rw [if_pos hxr]
  apply max_eq_left
  have h1 : (BC - gC) * (x - rC) ≤ -κC := by
    have h2 : x - rC ≤ -(κC / (BC - gC)) := by linarith
    calc (BC - gC) * (x - rC) ≤ (BC - gC) * (-(κC / (BC - gC))) :=
          mul_le_mul_of_nonneg_left h2 hBg.le
      _ = -κC := by field_simp [hBg.ne']
  linarith [(abs_le.mp hh).1]

lemma chiFun_zero_of_gt {x h : ℝ} (hx : rC + κC / (BC - gC) ≤ x) (hh : |h| ≤ κC) :
    chiFun x h = 0 := by
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  have hxr : rC < x := by
    have : 0 < κC / (BC - gC) := div_pos κC_pos hBg
    linarith
  unfold chiFun; rw [if_neg (not_le_of_gt hxr)]
  apply max_eq_left
  have h1 : κC ≤ (BC - gC) * (x - rC) := by
    have h2 : κC / (BC - gC) ≤ x - rC := by linarith
    calc κC = (BC - gC) * (κC / (BC - gC)) := by field_simp [hBg.ne']
      _ ≤ (BC - gC) * (x - rC) := mul_le_mul_of_nonneg_left h2 hBg.le
  linarith [(abs_le.mp hh).2]

lemma chiFun_zero_at_h0 (x : ℝ) : chiFun x 0 = 0 := by
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  unfold chiFun
  split_ifs with hx
  · exact max_eq_left (by nlinarith)
  · exact max_eq_left (by nlinarith)

lemma fhFun_at_h0 (W : ℝ → ℝ) (x : ℝ) : fhFun W x 0 = W x := by
  unfold fhFun; rw [chiFun_zero_at_h0]; split_ifs <;> simp

/-- For `BC * x > 1/2` (in fact `x ≥ 1/(2*BC)`) and `|h| ≤ κC`, `fhFun W x h = W x`. -/
lemma fhFun_eq_W_on_high {W : ℝ → ℝ} {x h : ℝ} (hx : 1 / (2 * BC) ≤ x) (hh : |h| ≤ κC) :
    fhFun W x h = W x := by
  have hcut : rC + κC / (BC - gC) < 1 / (2 * BC) := by
    unfold rC κC BC gC; norm_num
  have hxr : rC < x := by
    have : 0 < κC / (BC - gC) := div_pos κC_pos (by unfold BC gC; norm_num)
    linarith
  unfold fhFun
  rw [if_neg (not_le_of_gt hxr), chiFun_zero_of_gt (le_trans hcut.le hx) hh]
  ring

/-- For `x ≥ mCutC` and `x ≤ RC` and `|h| ≤ κC`, `fhFun W x h = 1`. -/
lemma fhFun_eq_one_on_plateau {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {x h : ℝ} (hx1 : mCutC ≤ x) (hx2 : x ≤ RC) (hh : |h| ≤ κC) :
    fhFun W x h = 1 := by
  rw [fhFun_eq_W_on_high (le_trans mCutC_bounds.1.le hx1) hh]
  exact hW.W_eq_one x ⟨hx1, hx2⟩

/-- Exact edge containment inside `[LC, RC]` for any `b ∈ [BC(1-3T), BC]` and `x ∈ [LC, 1/(2b)]`. -/
lemma edgesReal_bounds {x b : ℝ} (hb1 : (229 : ℝ) / 200 < b) (hb2 : b ≤ BC)
    (hx1 : LC ≤ x) (hx2 : b * x ≤ 1 / 2) :
    let (A, U, D, E) := edgesReal x b
    LC < A ∧ A < U ∧ U < RC ∧ LC < E ∧ E ≤ D ∧ D < RC ∧
    A < -24 / 100 ∧ 48 / 100 < D ∧ (x ≤ 0 → E = D) ∧ (0 ≤ x → loC ≤ E) := by
  dsimp only [edgesReal]
  set A := max (gC * x) (b * x - 1 / 2) + loC
  set bgx := (b - gC) * x
  set U := A + 1 + min 0 bgx
  set D := -2 * A
  set E := D - 2 * min (1 / 2) (max 0 bgx)
  have hg := gC_bounds
  have hB : BC < 6 / 5 := BC_bounds.2.2
  have hLC : LC = -1 / 2 := rfl
  have hRC : RC = 5 / 6 := rfl
  have hlo : loC = -1 / 3 := rfl
  have hBg : 0 < b - gC := by linarith
  have hx_hi : x ≤ 1 / (2 * b) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hx_hi_num : x < 44 / 100 := by
    have : 1 / (2 * b) < 44 / 100 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hA_lo : -5 / 12 < A := by
    have h1 : gC * x > -1 / 12 := by nlinarith
    have h2 : gC * x + loC ≤ A := add_le_add (le_max_left _ _) (le_refl _)
    linarith
  have hA_hi : A < -24 / 100 := by
    have h1 : gC * x + loC < -24 / 100 := by nlinarith
    have h2 : (b * x - 1 / 2) + loC ≤ -1 / 3 := by linarith
    have : max (gC * x) (b * x - 1 / 2) + loC = max (gC * x + loC) ((b * x - 1 / 2) + loC) :=
      (max_add_add_right _ _ _).symm
    rw [show A = max (gC * x) (b * x - 1 / 2) + loC from rfl, this]
    exact max_lt h1 (by linarith)
  have hU_gt : A < U := by
    dsimp only [U]
    have hbg_lo : -1 < bgx := by dsimp only [bgx]; nlinarith
    have : -1 < min 0 bgx := lt_min (by norm_num) hbg_lo
    linarith
  have hU_lt : U < RC := by
    dsimp only [U]
    have : min 0 bgx ≤ 0 := min_le_left _ _
    linarith
  have hD_lo : 48 / 100 < D := by dsimp only [D]; linarith
  have hD_lt : D < RC := by dsimp only [D]; linarith
  have hE_le_D : E ≤ D := by
    dsimp only [E]
    have : 0 ≤ min (1 / 2) (max 0 bgx) := le_min (by norm_num) (le_max_left _ _)
    linarith
  have hE_gt_LC : LC < E := by
    by_cases hx0 : 0 ≤ x
    · have hbg_nn : 0 ≤ bgx := mul_nonneg hBg.le hx0
      have hmax : max 0 bgx = bgx := max_eq_right hbg_nn
      dsimp only [E, D]; rw [hmax]
      by_cases h12 : bgx ≤ 1 / 2
      · rw [min_eq_right h12]
        have hA_eq : A = gC * x + loC := by
          dsimp only [A]; congr 1; apply max_eq_left; dsimp only [bgx] at h12; linarith
        rw [hA_eq]; dsimp only [bgx]; linarith
      · rw [min_eq_left (le_of_not_ge h12)]
        have hA_eq : A = b * x - 1 / 2 + loC := by
          dsimp only [A]; congr 1; apply max_eq_right; dsimp only [bgx] at h12; linarith
        rw [hA_eq]; linarith
    · have hbg_np : bgx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBg.le (le_of_not_ge hx0)
      have hmax : max 0 bgx = 0 := max_eq_left hbg_np
      dsimp only [E]; rw [hmax, min_eq_right (by norm_num)]; linarith
  refine ⟨by linarith, hU_gt, hU_lt, hE_gt_LC, hE_le_D, hD_lt, hA_hi, hD_lo, ?_, ?_⟩
  · intro hx0
    have hbg_np : bgx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBg.le hx0
    dsimp only [E]; rw [max_eq_left hbg_np, min_eq_right (by norm_num)]; ring
  · intro hx0
    have hbg_nn : 0 ≤ bgx := mul_nonneg hBg.le hx0
    dsimp only [E, D]; rw [max_eq_right hbg_nn]
    by_cases h12 : bgx ≤ 1 / 2
    · rw [min_eq_right h12]
      have hA_eq : A = gC * x + loC := by
        dsimp only [A]; congr 1; apply max_eq_left; dsimp only [bgx] at h12; linarith
      rw [hA_eq]; dsimp only [bgx]; linarith
    · rw [min_eq_left (le_of_not_ge h12)]
      have hA_eq : A = b * x - 1 / 2 + loC := by
        dsimp only [A]; congr 1; apply max_eq_right; dsimp only [bgx] at h12; linarith
      rw [hA_eq]; linarith

/-- Exact FTC identity for `FFun P`: for `LC ≤ u ≤ v ≤ rC`, `∫ s in u..v, SFun W s = FFun P v - FFun P u`. -/
lemma integral_SFun_eq {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {u v : ℝ}
    (hu1 : LC ≤ u) (hu2 : u ≤ rC) (hv1 : LC ≤ v) (hv2 : v ≤ rC) :
    ∫ s in u..v, SFun W s = FFun P v - FFun P u := by
  have hg_neg : gC < 0 := gC_bounds.2.trans (by norm_num)
  have hg_ne : gC ≠ 0 := hg_neg.ne
  have h1 : ∫ s in u..v, W (gC * s + loC) = (P (gC * v + loC) - P (gC * u + loC)) / gC := by
    have hsub := intervalIntegral.integral_comp_mul_add (f := W) (a := u) (b := v) hg_ne loC
    have hgu := A_box_sub_Icc (gs_lo_in_A_box hu1 hu2)
    have hgv := A_box_sub_Icc (gs_lo_in_A_box hv1 hv2)
    rw [hW.integral_W _ _ hgu.1 hgu.2 hgv.1 hgv.2] at hsub
    rw [show (∫ s in u..v, W (gC * s + loC)) = gC⁻¹ * (P (gC * v + loC) - P (gC * u + loC)) by
      simpa [smul_eq_mul] using hsub]
    ring
  have h2 : ∫ s in u..v, (κC * s * (p1C + p2C * s)) =
      κC * (p1C * v ^ 2 / 2 + p2C * v ^ 3 / 3) - κC * (p1C * u ^ 2 / 2 + p2C * u ^ 3 / 3) := by
    have hpoly : ∀ s : ℝ, κC * s * (p1C + p2C * s) = (κC * p1C) * s ^ 1 + (κC * p2C) * s ^ 2 := by
      intro s; ring
    simp_rw [hpoly]
    have hi1 : IntervalIntegrable (fun s : ℝ => (κC * p1C) * s ^ 1) volume u v :=
      (by fun_prop : Continuous fun s : ℝ => (κC * p1C) * s ^ 1).intervalIntegrable u v
    have hi2 : IntervalIntegrable (fun s : ℝ => (κC * p2C) * s ^ 2) volume u v :=
      (by fun_prop : Continuous fun s : ℝ => (κC * p2C) * s ^ 2).intervalIntegrable u v
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    ring
  have hW_int : IntervalIntegrable (fun s => W (gC * s + loC)) volume u v := by
    apply ContinuousOn.intervalIntegrable
    refine hW.W_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_
    intro s hs
    have hlo : min u v ≤ s ∧ s ≤ max u v := by simpa [Set.uIcc] using hs
    have hs1 : LC ≤ s := le_trans (le_min hu1 hv1) hlo.1
    have hs2 : s ≤ rC := le_trans hlo.2 (max_le hu2 hv2)
    exact A_box_sub_Icc (gs_lo_in_A_box hs1 hs2)
  have hp_int : IntervalIntegrable (fun s => κC * s * (p1C + p2C * s)) volume u v :=
    ((continuous_const.mul continuous_id).mul (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hSF : ∀ s, SFun W s = (2 * lamC)⁻¹ * (W (gC * s + loC) + κC * s * (p1C + p2C * s)) := by
    intro s; unfold SFun; ring
  simp_rw [hSF]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hW_int hp_int, h1, h2]
  unfold FFun
  rw [min_eq_left hv2, min_eq_left hu2]
  ring

/-- `|FFun P v - FFun P u| ≤ (4/10) * |min v rC - min u rC|` for `u, v ≥ LC`. -/
lemma abs_FFun_sub_le {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {u v : ℝ}
    (hu : LC ≤ u) (hv : LC ≤ v) :
    |FFun P v - FFun P u| ≤ (4 : ℝ) / 10 * |min v rC - min u rC| := by
  have hr : LC ≤ rC := by unfold LC rC; norm_num
  have hu' : LC ≤ min u rC ∧ min u rC ≤ rC := ⟨le_min hu hr, min_le_right _ _⟩
  have hv' : LC ≤ min v rC ∧ min v rC ≤ rC := ⟨le_min hv hr, min_le_right _ _⟩
  have hF : FFun P v - FFun P u = FFun P (min v rC) - FFun P (min u rC) := by
    unfold FFun; simp [min_eq_left (min_le_right _ _)]
  rw [hF, ← integral_SFun_eq hW hu'.1 hu'.2 hv'.1 hv'.2]
  have hbd : ∀ s ∈ uIoc (min u rC) (min v rC), ‖SFun W s‖ ≤ (4 : ℝ) / 10 := by
    intro s hs
    have hlo : min (min u rC) (min v rC) ≤ s ∧ s ≤ max (min u rC) (min v rC) :=
      ⟨le_of_lt hs.1, hs.2⟩
    have hs1 : LC ≤ s := le_trans (le_min hu'.1 hv'.1) hlo.1
    have hs2 : s ≤ rC := le_trans hlo.2 (max_le hu'.2 hv'.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (SFun_bounds hW hs1 hs2).1]
    exact (SFun_bounds hW hs1 hs2).2
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-! ### Boundedness, Positivity, and Integrability of `subEigenNorm` -/

lemma fhFun_bounds {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {x h : ℝ}
    (hx1 : LC ≤ x) (hx2 : x ≤ RC) (hh : |h| ≤ κC) :
    (0 : ℝ) ≤ fhFun W x h ∧ fhFun W x h ≤ 2 := by
  have hWb := hW.W_bounds x ⟨hx1, hx2⟩
  have hchi0 : 0 ≤ chiFun x h := chiFun_nonneg x h
  have hchi1 : chiFun x h ≤ κC := le_trans (chiFun_le_abs x h) hh
  have hcχ : cχC = 225 / 1000 := rfl
  have hκ : κC = 67 / 10000 := rfl
  unfold fhFun
  split_ifs with hxr
  · have hSb := SFun_bounds hW hx1 hxr
    have hg0 : 0 ≤ γ0C + γ1C * x := gamma_nonneg hxr
    have hg1 : γ0C + γ1C * x ≤ 1 / 2 := le_trans (gamma_le_max hx1) ch2MaxC_bounds.2.le
    have hxh : |x * h| ≤ κC := by
      rw [abs_mul]
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by unfold LC at hx1; linarith, by unfold RC at hx2; linarith⟩
      nlinarith [abs_nonneg h]
    have hh2 : h ^ 2 ≤ κC ^ 2 := by nlinarith [(abs_le.mp hh).1, (abs_le.mp hh).2]
    have hhS_lo : -(4 / 10) * κC ≤ h * SFun W x := by nlinarith [(abs_le.mp hh).1]
    have hhS_hi : h * SFun W x ≤ (4 / 10) * κC := by nlinarith [(abs_le.mp hh).2]
    have hε : εmC = 19 / 10000 := rfl
    have h1 : 0 ≤ (γ0C + γ1C * x) * h ^ 2 ∧ (γ0C + γ1C * x) * h ^ 2 ≤ (1 / 2) * κC ^ 2 :=
      ⟨mul_nonneg hg0 (sq_nonneg h), mul_le_mul hg1 hh2 (sq_nonneg h) (by norm_num)⟩
    have h2 : 0 ≤ εmC * κC * |x * h| ∧ εmC * κC * |x * h| ≤ εmC * κC ^ 2 :=
      ⟨by rw [hε, hκ]; positivity, by rw [hε, hκ]; nlinarith [abs_nonneg (x * h)]⟩
    have h3 : 0 ≤ cχC * chiFun x h ∧ cχC * chiFun x h ≤ cχC * κC :=
      ⟨by rw [hcχ]; nlinarith, by rw [hcχ]; nlinarith⟩
    simp only [hκ, hε, hcχ] at hhS_lo hhS_hi h1 h2 h3 ⊢
    constructor <;> linarith
  · constructor <;> nlinarith

lemma RstarFun_bounds {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {x b : ℝ}
    (hb1 : (229 : ℝ) / 200 < b) (hb2 : b ≤ BC) (hx1 : loC ≤ x) (hx2 : b * x ≤ 1 / 2) :
    (0 : ℝ) ≤ RstarFun P b x ∧ RstarFun P b x ≤ 2 * lamC := by
  have hxLC : LC ≤ x := by unfold LC loC at *; linarith
  have hedge := edgesReal_bounds hb1 hb2 hxLC hx2
  dsimp only [edgesReal] at hedge
  set A := max (gC * x) (b * x - 1 / 2) + loC
  set bgx := (b - gC) * x
  set U := A + 1 + min 0 bgx
  set D := -2 * A
  set E := D - 2 * min (1 / 2) (max 0 bgx)
  have hPUA_lo : (3 : ℝ) / 20 * (U - A) ≤ P U - P A := by
    rw [← hW.integral_W A U hedge.1.le (le_trans hedge.2.1.le hedge.2.2.1.le)
      (le_trans hedge.1.le hedge.2.1.le) hedge.2.2.1.le]
    have hle : ∫ _s in A..U, ((3 : ℝ) / 20) ≤ ∫ s in A..U, W s := by
      apply intervalIntegral.integral_mono_on hedge.2.1.le continuousOn_const.intervalIntegrable
      · exact (hW.W_cont.mono (uIcc_subset_Icc ⟨hedge.1.le, le_trans hedge.2.1.le hedge.2.2.1.le⟩
          ⟨le_trans hedge.1.le hedge.2.1.le, hedge.2.2.1.le⟩)).intervalIntegrable
      · intro s hs; exact (hW.W_bounds s ⟨le_trans hedge.1.le hs.1, le_trans hs.2 hedge.2.2.1.le⟩).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hPUA_hi : P U - P A ≤ U - A := by
    rw [← hW.integral_W A U hedge.1.le (le_trans hedge.2.1.le hedge.2.2.1.le)
      (le_trans hedge.1.le hedge.2.1.le) hedge.2.2.1.le]
    have hle : ∫ s in A..U, W s ≤ ∫ _s in A..U, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on hedge.2.1.le
      · exact (hW.W_cont.mono (uIcc_subset_Icc ⟨hedge.1.le, le_trans hedge.2.1.le hedge.2.2.1.le⟩
          ⟨le_trans hedge.1.le hedge.2.1.le, hedge.2.2.1.le⟩)).intervalIntegrable
      · exact continuousOn_const.intervalIntegrable
      · intro s hs; exact (hW.W_bounds s ⟨le_trans hedge.1.le hs.1, le_trans hs.2 hedge.2.2.1.le⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hPDE_lo : 0 ≤ P D - P E := by
    rw [← hW.integral_W E D hedge.2.2.2.1.le (le_trans hedge.2.2.2.2.1 hedge.2.2.2.2.2.1.le)
      (le_trans hedge.2.2.2.1.le hedge.2.2.2.2.1) hedge.2.2.2.2.2.1.le]
    apply intervalIntegral.integral_nonneg hedge.2.2.2.2.1
    intro s hs; linarith [(hW.W_bounds s ⟨le_trans hedge.2.2.2.1.le hs.1, le_trans hs.2 hedge.2.2.2.2.2.1.le⟩).1]
  have hPDE_hi : P D - P E ≤ D - E := by
    rw [← hW.integral_W E D hedge.2.2.2.1.le (le_trans hedge.2.2.2.2.1 hedge.2.2.2.2.2.1.le)
      (le_trans hedge.2.2.2.1.le hedge.2.2.2.2.1) hedge.2.2.2.2.2.1.le]
    have hle : ∫ s in E..D, W s ≤ ∫ _s in E..D, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on hedge.2.2.2.2.1
      · exact (hW.W_cont.mono (uIcc_subset_Icc ⟨hedge.2.2.2.1.le, le_trans hedge.2.2.2.2.1 hedge.2.2.2.2.2.1.le⟩
          ⟨le_trans hedge.2.2.2.1.le hedge.2.2.2.2.1, hedge.2.2.2.2.2.1.le⟩)).intervalIntegrable
      · exact continuousOn_const.intervalIntegrable
      · intro s hs; exact (hW.W_bounds s ⟨le_trans hedge.2.2.2.1.le hs.1, le_trans hs.2 hedge.2.2.2.2.2.1.le⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hUA_ge : (1 : ℝ) / 2 < U - A := by
    dsimp only [U, bgx]
    have hB : BC < 6 / 5 := BC_bounds.2.2
    have hg := gC_bounds
    have hlo : loC = -1 / 3 := rfl
    have : -(1 / 2) < min 0 ((b - gC) * x) := lt_min (by norm_num) (by nlinarith)
    linarith
  have hUA_le : U - A ≤ 1 := by dsimp only [U]; linarith [min_le_left 0 bgx]
  have hDE_le : D - E ≤ 1 := by dsimp only [E]; linarith [min_le_left (1 / 2) (max 0 bgx)]
  have hbase_lo : (3 : ℝ) / 80 < baseOpFun P b x := by
    unfold baseOpFun; dsimp only [edgesReal]; linarith
  have hbase_hi : baseOpFun P b x ≤ 3 / 4 := by
    unfold baseOpFun; dsimp only [edgesReal]; linarith
  -- Bound |deltaOpFun P b x| ≤ 1/100 trivially
  have hx_abs : |x| ≤ 1 / 2 := by
    have hx_hi : x ≤ 1 / 2 := by nlinarith
    exact abs_le.mpr ⟨by unfold loC at hx1; linarith, hx_hi⟩
  have hF1 := abs_FFun_sub_le hW hedge.1.le (le_trans hedge.1.le hedge.2.1.le)
  have hF2 := abs_FFun_sub_le hW (u := min rC E) (v := rC)
    (le_min (by unfold LC rC; norm_num) hedge.2.2.2.1.le) (by unfold LC rC; norm_num)
  have hmin1 : |min U rC - min A rC| ≤ 1 := by
    have hA_le_r : A ≤ rC := by linarith [hedge.2.2.2.2.2.2.1, rC_bounds.1]
    have : min A rC ≤ min U rC := min_le_min hedge.2.1.le (le_refl _)
    rw [abs_of_nonneg (by linarith), min_eq_left hA_le_r]
    have : min U rC ≤ rC := min_le_right _ _
    have : LC ≤ A := hedge.1.le
    unfold LC at this; linarith [rC_bounds.2]
  have hmin2 : |min rC rC - min (min rC E) rC| ≤ 1 := by
    rw [min_self, min_eq_left (min_le_left _ _)]
    have : min rC E ≤ rC := min_le_left _ _
    rw [abs_of_nonneg (by linarith)]
    have : LC ≤ min rC E := le_min (by unfold LC rC; norm_num) hedge.2.2.2.1.le
    unfold LC at this; linarith [rC_bounds.2]
  have hjV_abs : |FFun P U - FFun P A - FFun P rC + FFun P (min rC E)| ≤ 1 := by
    have hsplit : FFun P U - FFun P A - FFun P rC + FFun P (min rC E) =
        (FFun P U - FFun P A) - (FFun P rC - FFun P (min rC E)) := by ring
    rw [hsplit]
    have habs := abs_sub (FFun P U - FFun P A) (FFun P rC - FFun P (min rC E))
    linarith only [habs, hF1, hF2, hmin1, hmin2]
  have hq_bd : ∀ u : ℝ, -(1 : ℝ) / 2 ≤ u → u ≤ rC → |quadIntReal u| ≤ 1 := by
    intro u hu1 hu2
    unfold quadIntReal
    have hg0 : (0 : ℝ) < γ0C ∧ γ0C < 1 / 2 := by unfold γ0C b0C b1C κC lamC; norm_num
    have hg1 : -(1 : ℝ) / 10 < γ1C ∧ γ1C < 0 := by unfold γ1C b1C gC lamC; norm_num
    have hr := rC_bounds
    have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu1, hu2, hr.2]
    have hru : 0 ≤ rC - u ∧ rC - u ≤ 1 := ⟨by linarith only [hu2], by linarith only [hu1, hr.2]⟩
    have hdiff : -(1 : ℝ) / 4 ≤ rC ^ 2 - u ^ 2 ∧ rC ^ 2 - u ^ 2 ≤ 1 / 4 :=
      ⟨by nlinarith only [hu2_le, hr.1], by nlinarith only [sq_nonneg u, hr.1, hr.2]⟩
    exact abs_le.mpr ⟨by nlinarith only [hg0.1, hg0.2, hg1.1, hg1.2, hru.1, hru.2, hdiff.1, hdiff.2],
                      by nlinarith only [hg0.1, hg0.2, hg1.1, hg1.2, hru.1, hru.2, hdiff.1, hdiff.2]⟩
  have hqA_bd : |quadIntReal A| ≤ 1 :=
    hq_bd A (by unfold LC at hedge; linarith only [hedge.1]) (by linarith only [hedge.2.2.2.2.2.2.1, rC_bounds.1])
  have hqE_bd : |quadIntReal (min rC E)| ≤ 1 :=
    hq_bd (min rC E) (le_min (by unfold rC; norm_num) (by unfold LC at hedge; linarith only [hedge.2.2.2.1])) (min_le_left _ _)
  have hdelta_abs : |deltaOpFun P b x| ≤ 1 / 100 := by
    unfold deltaOpFun; dsimp only [edgesReal]
    have hchi_bd : |if 0 < x then χPosC else χNegC| ≤ 1 / 5 := by
      split_ifs <;> norm_num [χPosC, χNegC]
    have hch_bd : |quadIntReal A / 2 + quadIntReal (min rC E) + (if 0 < x then χPosC else χNegC)| ≤ 2 := by
      have h1 := abs_add_le (quadIntReal A / 2 + quadIntReal (min rC E)) (if 0 < x then χPosC else χNegC)
      have h2 := abs_add_le (quadIntReal A / 2) (quadIntReal (min rC E))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith only [h1, h2, hqA_bd, hqE_bd, hchi_bd]
    have hκ : κC = 67 / 10000 := rfl
    have hm : mMixC = 301 / 1000000 := rfl
    have hx2_bd : x ^ 2 ≤ 1 / 4 := by
      have hxa := abs_le.mp hx_abs
      nlinarith only [hxa.1, hxa.2]
    have ht1 : |κC * x * (FFun P U - FFun P A - FFun P rC + FFun P (min rC E)) / 2| ≤ 1 / 200 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos κC_pos]
      rw [hκ]; nlinarith only [hx_abs, hjV_abs, abs_nonneg x]
    have ht2 : |κC ^ 2 * ((quadIntReal A / 2 + quadIntReal (min rC E) + (if 0 < x then χPosC else χNegC)) * x ^ 2 + mMixC * |x|)| ≤ 1 / 200 := by
      rw [abs_mul, abs_of_pos (pow_pos κC_pos 2)]
      have h_in := abs_add_le ((quadIntReal A / 2 + quadIntReal (min rC E) + (if 0 < x then χPosC else χNegC)) * x ^ 2) (mMixC * |x|)
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_mul, abs_of_pos (by unfold mMixC; norm_num : 0 < mMixC), abs_abs] at h_in
      have hsq_nn : 0 ≤ x ^ 2 := sq_nonneg x
      rw [hm] at h_in
      rw [hκ, hm]; nlinarith only [h_in, hch_bd, hx2_bd, hsq_nn, hx_abs, abs_nonneg x]
    exact (abs_sub _ _).trans (by linarith only [ht1, ht2])
  have hlamV : lamC = 116103669 / 200000000 := rfl
  unfold RstarFun
  have hd := abs_le.mp hdelta_abs
  constructor <;> linarith only [hbase_lo, hbase_hi, hd.1, hd.2, hlamV]

theorem subEigenNorm_bounds {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    (x t : ℝ) (σ : ℤ) (h : ℝ) (hv : validState x t σ h) :
    0 ≤ subEigenNorm W P x t h ∧ subEigenNorm W P x t h ≤ 1 := by
  unfold subEigenNorm subEigen
  rcases hv with ⟨_, ht0, ht1, (⟨rfl, hx1, hx2, hh⟩ | ⟨htpos, hx1, hx2, rfl⟩)⟩
  · rw [if_pos rfl]
    have hb := fhFun_bounds hW hx1 hx2 hh
    constructor <;> linarith
  · rw [if_neg htpos.ne', if_pos ⟨htpos, ht1⟩]
    split_ifs with hbx
    · have hbt := bFun_bounds ht0 ht1
      have hR := RstarFun_bounds hW hbt.1 hbt.2.1 hx1 hbx
      have hR0 := hR.1
      have hlp := lamC_pos
      constructor
      · positivity
      · rw [show (1 / 2 : ℝ) * (RstarFun P (bFun t) x / lamC) ≤ 1 ↔ RstarFun P (bFun t) x ≤ 2 * lamC by
          rw [div_eq_mul_inv]; constructor <;> intro h'
          · have := mul_le_mul_of_nonneg_right h' hlp.le
            field_simp [hlp.ne'] at this ⊢; linarith
          · field_simp [hlp.ne']; linarith]
        exact hR.2
    · have harg_lo : LC ≤ 1 / (2 * BC) + min TC (bFun t * x - 1 / 2) / BC := by
        have h1 : 0 ≤ min TC (bFun t * x - 1 / 2) := le_min TC_bounds.1.le (by linarith)
        have hB : 0 < BC := by unfold BC; norm_num
        have h2 : 0 ≤ min TC (bFun t * x - 1 / 2) / BC := div_nonneg h1 hB.le
        have : LC < 1 / (2 * BC) := by unfold LC BC; norm_num
        linarith
      have harg_hi : 1 / (2 * BC) + min TC (bFun t * x - 1 / 2) / BC ≤ RC := by
        have hB : 0 < BC := by unfold BC; norm_num
        have h1 : min TC (bFun t * x - 1 / 2) / BC ≤ TC / BC :=
          div_le_div_of_nonneg_right (min_le_left _ _) hB.le
        have : mCutC < RC := by unfold mCutC BC TC RC; norm_num
        unfold mCutC at this; linarith
      have hWb := hW.W_bounds _ ⟨harg_lo, harg_hi⟩
      unfold H_mark; constructor <;> linarith

theorem subEigenNorm_root_pos {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) :
    (3 : ℝ) / 40 ≤ subEigenNorm W P 0 0 0 := by
  unfold subEigenNorm subEigen
  rw [if_pos rfl, fhFun_at_h0]
  have h0 : (0 : ℝ) ∈ Icc LC RC := by unfold LC RC; constructor <;> norm_num
  linarith [(hW.W_bounds 0 h0).1]

/-- Continuity of `fhFun W · h'` on `Icc LC rC` and on `Icc rC RC`, hence `IntegrableOn` on `Icc LC RC`. -/
lemma integrableOn_fhFun {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) (h' : ℝ) :
    IntegrableOn (fun s => fhFun W s h') (Icc LC RC) volume := by
  have hr_in : LC ≤ rC ∧ rC ≤ RC := by unfold LC rC RC; constructor <;> norm_num
  have hS_cont : ContinuousOn (SFun W) (Icc LC rC) := by
    unfold SFun
    refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _
    · exact hW.W_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        (fun s hs => A_box_sub_Icc (gs_lo_in_A_box hs.1 hs.2))
    · exact ((continuous_const.mul continuous_id).mul
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hchi_l : ContinuousOn (fun s => chiFun s h') (Icc LC rC) := by
    have heq : EqOn (fun s => chiFun s h') (fun s => max 0 ((BC - gC) * (s - rC) - h')) (Icc LC rC) :=
      fun s hs => by dsimp only; unfold chiFun; rw [if_pos hs.2]
    exact (continuous_const.max (((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))).continuousOn.congr heq
  have hchi_r : ContinuousOn (fun s => chiFun s h') (Ioc rC RC) := by
    have heq : EqOn (fun s => chiFun s h') (fun s => max 0 (h' - (BC - gC) * (s - rC))) (Ioc rC RC) :=
      fun s hs => by dsimp only; unfold chiFun; rw [if_neg (not_le_of_gt hs.1)]
    exact (continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn.congr heq
  have hl : IntegrableOn (fun s => fhFun W s h') (Icc LC rC) volume := by
    have hc : ContinuousOn (fun s => fhFun W s h') (Icc LC rC) := by
      have heq : EqOn (fun s => fhFun W s h')
          (fun s => W s - (h' * SFun W s + (γ0C + γ1C * s) * h' ^ 2 + εmC * κC * |s * h'|) - cχC * chiFun s h')
          (Icc LC rC) := fun s hs => by dsimp only; unfold fhFun; rw [if_pos hs.2]
      refine (((hW.W_cont.mono (Icc_subset_Icc_right hr_in.2)).sub ?_).sub
        (continuousOn_const.mul hchi_l)).congr heq
      exact (((continuousOn_const.mul hS_cont).add
        (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul continuousOn_const))).add
        (continuousOn_const.mul (continuous_abs.comp (continuous_id.mul continuous_const)).continuousOn))
    exact hc.integrableOn_Icc
  have hr : IntegrableOn (fun s => fhFun W s h') (Ioc rC RC) volume := by
    have hcont_cc : ContinuousOn (fun s => W s - cχC * max 0 (h' - (BC - gC) * (s - rC))) (Icc rC RC) :=
      (hW.W_cont.mono (Icc_subset_Icc_left hr_in.1)).sub
        (continuousOn_const.mul (continuous_const.max
          (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
    have hint_oc := (hcont_cc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    refine hint_oc.congr_fun (fun s hs => ?_) measurableSet_Ioc
    unfold fhFun chiFun; rw [if_neg (not_le_of_gt hs.1), if_neg (not_le_of_gt hs.1)]; ring
  have hunion : Icc LC RC = Icc LC rC ∪ Ioc rC RC := (Icc_union_Ioc_eq_Icc hr_in.1 hr_in.2).symm
  rw [hunion]
  exact hl.union hr

lemma continuousOn_RstarFun {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ TC) :
    ContinuousOn (fun s => RstarFun P (bFun t) s) (Icc LC (1 / (2 * bFun t))) := by
  have hbt := bFun_bounds ht0 ht1
  set b := bFun t
  have hA_c : Continuous (fun s => max (gC * s) (b * s - 1 / 2) + loC) :=
    ((continuous_const.mul continuous_id).max ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
  have hbg_c : Continuous (fun s => (b - gC) * s) := continuous_const.mul continuous_id
  have hU_c : Continuous (fun s => (max (gC * s) (b * s - 1 / 2) + loC) + 1 + min 0 ((b - gC) * s)) :=
    (hA_c.add continuous_const).add (continuous_const.min hbg_c)
  have hD_c : Continuous (fun s => -2 * (max (gC * s) (b * s - 1 / 2) + loC)) := continuous_const.mul hA_c
  have hE_c : Continuous (fun s => -2 * (max (gC * s) (b * s - 1 / 2) + loC) -
      2 * min (1 / 2) (max 0 ((b - gC) * s))) :=
    hD_c.sub (continuous_const.mul (continuous_const.min (continuous_const.max hbg_c)))
  have hEd : ∀ s ∈ Icc LC (1 / (2 * b)),
      LC ≤ (edgesReal s b).1 ∧ (edgesReal s b).1 ≤ RC ∧
      LC ≤ (edgesReal s b).2.1 ∧ (edgesReal s b).2.1 ≤ RC ∧
      LC ≤ (edgesReal s b).2.2.1 ∧ (edgesReal s b).2.2.1 ≤ RC ∧
      LC ≤ (edgesReal s b).2.2.2 ∧ (edgesReal s b).2.2.2 ≤ RC := by
    intro s hs
    have hsb : b * s ≤ 1 / 2 := by
      have := (le_div_iff₀ (by linarith [hbt.1] : 0 < 2 * b)).mp hs.2
      linarith
    have he := edgesReal_bounds hbt.1 hbt.2.1 hs.1 hsb
    dsimp only [edgesReal] at he ⊢
    exact ⟨he.1.le, le_trans he.2.1.le he.2.2.1.le,
           le_trans he.1.le he.2.1.le, he.2.2.1.le,
           le_trans he.2.2.2.1.le he.2.2.2.2.1, he.2.2.2.2.2.1.le,
           he.2.2.2.1.le, le_trans he.2.2.2.2.1 he.2.2.2.2.2.1.le⟩
  have hF_c : ContinuousOn (FFun P) (Icc LC RC) := by
    unfold FFun
    refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _
    · refine ContinuousOn.div_const ?_ _
      refine hW.P_cont.comp (((continuous_const.mul (continuous_id.min continuous_const)).add continuous_const).continuousOn) ?_
      intro s hs
      have hmin1 : LC ≤ min s rC := le_min hs.1 (by unfold LC rC; norm_num)
      exact A_box_sub_Icc (gs_lo_in_A_box hmin1 (min_le_right _ _))
    · exact (continuous_const.mul (((continuous_const.mul ((continuous_id.min continuous_const).pow 2)).div_const _).add
        ((continuous_const.mul ((continuous_id.min continuous_const).pow 3)).div_const _))).continuousOn
  have hbase_c : ContinuousOn (baseOpFun P b) (Icc LC (1 / (2 * b))) := by
    unfold baseOpFun; dsimp only [edgesReal]
    refine ContinuousOn.div_const (ContinuousOn.add
      (continuousOn_const.mul ((hW.P_cont.comp hU_c.continuousOn fun s hs => ⟨(hEd s hs).2.2.1, (hEd s hs).2.2.2.1⟩).sub
        (hW.P_cont.comp hA_c.continuousOn fun s hs => ⟨(hEd s hs).1, (hEd s hs).2.1⟩)))
      ((hW.P_cont.comp hD_c.continuousOn fun s hs => ⟨(hEd s hs).2.2.2.2.1, (hEd s hs).2.2.2.2.2.1⟩).sub
        (hW.P_cont.comp hE_c.continuousOn fun s hs => ⟨(hEd s hs).2.2.2.2.2.2.1, (hEd s hs).2.2.2.2.2.2.2⟩))) _
  have hchi_sq_c : Continuous (fun s : ℝ => (if 0 < s then χPosC else χNegC) * s ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro s0
    by_cases h0 : s0 = 0
    · subst h0
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (Real.sqrt (ε / 2)), lt_min one_pos (Real.sqrt_pos.mpr (by linarith)), fun s hs => ?_⟩
      simp only [Real.dist_eq, sub_zero, sq, mul_zero, abs_mul] at hs ⊢
      have hch_le : |if 0 < s then χPosC else χNegC| ≤ 1 := by
        split_ifs <;> norm_num [χPosC, χNegC]
      have hs2 : |s| * |s| < ε / 2 := by
        rw [← sq]
        have hlt : |s| < Real.sqrt (ε / 2) := lt_of_lt_of_le hs (min_le_right _ _)
        have hsq : |s| ^ 2 < (Real.sqrt (ε / 2)) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg s]) hlt
        rwa [Real.sq_sqrt (by linarith)] at hsq
      calc |if 0 < s then χPosC else χNegC| * (|s| * |s|)
          ≤ 1 * (|s| * |s|) := mul_le_mul_of_nonneg_right hch_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ < ε := by linarith
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hEv : (fun s : ℝ => (if 0 < s then χPosC else χNegC) * s ^ 2) =ᶠ[nhds s0] fun s => χNegC * s ^ 2 := by
          filter_upwards [gt_mem_nhds hlt] with s hs
          rw [if_neg (not_lt.mpr hs.le)]
        exact (continuous_const.mul (continuous_pow 2)).continuousAt.congr hEv.symm
      · have hEv : (fun s : ℝ => (if 0 < s then χPosC else χNegC) * s ^ 2) =ᶠ[nhds s0] fun s => χPosC * s ^ 2 := by
          filter_upwards [lt_mem_nhds hgt] with s hs
          rw [if_pos hs]
        exact (continuous_const.mul (continuous_pow 2)).continuousAt.congr hEv.symm
  have hq_c : Continuous quadIntReal := by
    unfold quadIntReal
    exact (continuous_const.mul (continuous_const.sub continuous_id)).add
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).div_const _)
  have hdelta_c : ContinuousOn (deltaOpFun P b) (Icc LC (1 / (2 * b))) := by
    have heq : EqOn (deltaOpFun P b)
        (fun s =>
          let (A, U, _, E) := edgesReal s b
          let E0 := min rC E
          κC * s * (FFun P U - FFun P A - FFun P rC + FFun P E0) / 2 -
          κC ^ 2 * ((quadIntReal A / 2 + quadIntReal E0) * s ^ 2 +
            (if 0 < s then χPosC else χNegC) * s ^ 2 + mMixC * |s|))
        (Icc LC (1 / (2 * b))) := by
      intro s _; unfold deltaOpFun; dsimp only [edgesReal]; ring
    refine ContinuousOn.congr ?_ heq
    have hE0_c : Continuous (fun s => min rC (-2 * (max (gC * s) (b * s - 1 / 2) + loC) -
        2 * min (1 / 2) (max 0 ((b - gC) * s)))) := continuous_const.min hE_c
    have hE0_mem : ∀ s ∈ Icc LC (1 / (2 * b)), min rC (edgesReal s b).2.2.2 ∈ Icc LC RC := fun s hs =>
      ⟨le_min (by unfold LC rC; norm_num) (hEd s hs).2.2.2.2.2.2.1,
       le_trans (min_le_left _ _) (by unfold rC RC; norm_num)⟩
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div_const ((continuous_const.mul continuous_id).continuousOn.mul ?_) _
      exact (((hF_c.comp hU_c.continuousOn fun s hs => ⟨(hEd s hs).2.2.1, (hEd s hs).2.2.2.1⟩).sub
        (hF_c.comp hA_c.continuousOn fun s hs => ⟨(hEd s hs).1, (hEd s hs).2.1⟩)).sub continuousOn_const).add
        (hF_c.comp hE0_c.continuousOn hE0_mem)
    · exact continuousOn_const.mul (((((hq_c.comp hA_c).div_const _).add (hq_c.comp hE0_c)).mul (continuous_pow 2)).add
        hchi_sq_c |>.add (continuous_const.mul continuous_abs)).continuousOn
  exact hbase_c.add hdelta_c

theorem integrableOn_subEigenNorm {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J) :
    ∀ t' h', IntegrableOn (fun s => subEigenNorm W P s t' h') (Icc LC RC) volume := by
  intro t' h'
  unfold subEigenNorm
  apply Integrable.const_mul
  unfold subEigen
  by_cases ht0 : t' = 0
  · subst ht0; simp only [ite_true]; exact integrableOn_fhFun hW h'
  · simp only [ht0, if_false]
    by_cases htr : 0 < t' ∧ t' ≤ TC
    · simp only [htr, and_self, if_true]
      have hbt := bFun_bounds htr.1.le htr.2
      set b := bFun t'
      have hb_pos : 0 < b := by linarith [hbt.1]
      have hcut : LC ≤ 1 / (2 * b) ∧ 1 / (2 * b) ≤ RC := by
        constructor
        · unfold LC
          have : 0 < 1 / (2 * b) := by positivity
          linarith
        · unfold RC; rw [div_le_iff₀ (by linarith [hbt.1])]; linarith [hbt.1]
      have hl : IntegrableOn (fun s => if b * s ≤ 1 / 2 then RstarFun P b s / lamC
          else H_mark W (min TC (b * s - 1 / 2))) (Icc LC (1 / (2 * b))) volume := by
        have hc := ((continuousOn_RstarFun hW htr.1.le htr.2).div_const lamC).integrableOn_Icc (μ := volume)
        refine hc.congr_fun (fun s hs => ?_) measurableSet_Icc
        have hsb : b * s ≤ 1 / 2 := by
          have := (le_div_iff₀ (by linarith [hbt.1] : 0 < 2 * b)).mp hs.2; linarith
        rw [if_pos hsb]
      have hr : IntegrableOn (fun s => if b * s ≤ 1 / 2 then RstarFun P b s / lamC
          else H_mark W (min TC (b * s - 1 / 2))) (Ioc (1 / (2 * b)) RC) volume := by
        have hcont : ContinuousOn (fun s => H_mark W (min TC (b * s - 1 / 2))) (Icc (1 / (2 * b)) RC) := by
          unfold H_mark
          refine hW.W_cont.comp (continuous_const.add ((continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const)).div_const _)).continuousOn ?_
          intro s hs
          have hB : 0 < BC := by unfold BC; norm_num
          have hsb : 0 ≤ b * s - 1 / 2 := by
            have := (div_le_iff₀ (by linarith [hbt.1] : 0 < 2 * b)).mp hs.1; linarith
          constructor
          · have : 0 ≤ min TC (b * s - 1 / 2) / BC := div_nonneg (le_min TC_bounds.1.le hsb) hB.le
            have : LC < 1 / (2 * BC) := by unfold LC BC; norm_num
            linarith
          · have : min TC (b * s - 1 / 2) / BC ≤ TC / BC := div_le_div_of_nonneg_right (min_le_left _ _) hB.le
            have : mCutC < RC := by unfold mCutC BC TC RC; norm_num
            unfold mCutC at this; linarith
        refine ((hcont.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).congr_fun (fun s hs => ?_) measurableSet_Ioc
        have hsb : ¬ b * s ≤ 1 / 2 := by
          have := (div_lt_iff₀ (by linarith [hbt.1] : 0 < 2 * b)).mp hs.1; linarith
        rw [if_neg hsb]
      rw [← Icc_union_Ioc_eq_Icc hcut.1 hcut.2]
      exact hl.union hr
    · simp only [htr, if_false]; exact integrableOn_zero

/-! ### Exact Upper-Endpoint Cancellation & Proposition 2A -/

private lemma integral_sub_const_eq (a b c : ℝ) :
    ∫ s in a..b, (s - c) = ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
  have hi : IntervalIntegrable (fun s : ℝ => s) volume a b :=
    (by fun_prop : Continuous fun s : ℝ => s).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_Ioo_eq_intervalIntegral_max {f : ℝ → ℝ} (a b : ℝ) :
    ∫ s in Ioo a b, f s = ∫ s in a..(max a b), f s := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, intervalIntegral.integral_of_le h, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  · rw [max_eq_left (le_of_not_ge h), Ioo_eq_empty (fun hlt => h hlt.le), setIntegral_empty, intervalIntegral.integral_same]

private lemma pFun_eq_on_unmarked {x t h : ℝ} (hbx : bFun t * x ≤ 1 / 2) :
    pFun x t h = max (h / 2) (uFun x t - 1 / 4) := by
  have ht0 : tNext x t = 0 := tNext_eq_zero_iff.mpr hbx
  unfold pFun uFun; rw [ht0]
  congr 1
  apply min_eq_left
  linarith

private lemma xChildLow_eq_on_unmarked {x t h : ℝ} (hbx : bFun t * x ≤ 1 / 2) :
    xChildLow x t (pFun x t h) = max (gC * x + h) (bFun t * x - 1 / 2) + loC := by
  have ht0 : tNext x t = 0 := tNext_eq_zero_iff.mpr hbx
  rw [pFun_eq_on_unmarked hbx]
  unfold xChildLow uFun loC; rw [ht0]
  have h1 : gC * x + 2 * max (h / 2) ((bFun t - gC) / 2 * x - 1 / 4) - 1 / 3 =
      max (gC * x + 2 * (h / 2)) (gC * x + 2 * ((bFun t - gC) / 2 * x - 1 / 4)) - 1 / 3 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), add_max]
  have ha : gC * x + 2 * (h / 2) = gC * x + h := by ring
  have hb : gC * x + 2 * ((bFun t - gC) / 2 * x - 1 / 4) = bFun t * x - 1 / 2 := by ring
  rw [sub_zero, h1, ha, hb]
  ring

/-- Exact shift formula for `A_h - A_0` at `t = 0, BC * x ≤ 1/2`:
`A_h = A_0 + h + χ(x, h)` for `x ≤ rC`, and `A_h = A_0 + χ(x, h)` for `rC < x ≤ 1/(2 BC)`. -/
lemma Ah_eq_A0_shift {x h : ℝ} (hbx : BC * x ≤ 1 / 2) :
    xChildLow x 0 (pFun x 0 h) =
      xChildLow x 0 (pFun x 0 0) + (if x ≤ rC then h else 0) + chiFun x h := by
  have hb0 : bFun 0 = BC := by unfold bFun; ring
  have hbx' : bFun 0 * x ≤ 1 / 2 := by rw [hb0]; exact hbx
  rw [xChildLow_eq_on_unmarked hbx', xChildLow_eq_on_unmarked hbx', hb0]
  have hBr : (BC - gC) * rC = 1 / 2 := by
    rw [rC_eq]
    have hpos : BC - gC ≠ 0 := by unfold BC gC; norm_num
    field_simp [hpos]
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  unfold chiFun
  split_ifs with hxr
  · have hle : BC * x - 1 / 2 ≤ gC * x := by nlinarith
    rw [add_zero, max_eq_left hle]
    have hdiff : (BC - gC) * (x - rC) - h = (BC * x - 1 / 2) - (gC * x + h) := by linarith
    rw [hdiff]
    rcases le_total (gC * x + h) (BC * x - 1 / 2) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h1, max_eq_left (by linarith)]; ring
  · have hlt : gC * x < BC * x - 1 / 2 := by nlinarith
    simp only [add_zero]
    rw [max_eq_right hlt.le]
    have hdiff : h - (BC - gC) * (x - rC) = (gC * x + h) - (BC * x - 1 / 2) := by linarith
    rw [hdiff]
    rcases le_total (gC * x + h) (BC * x - 1 / 2) with h1 | h1
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring

/-- **Exact Upper-Endpoint Cancellation:**
For every `x ∈ [LC, 1/(2 BC)]` and `|h| ≤ κC`, the upper-endpoint shifts `(1/2)(U_h - U_0)`
and `(1/4)(max aH D_h - max aH D_0)` cancel identically on `[mCutC, RC]` where `f = 1`, leaving
`rowOp (subEigen W P) x 0 h - rowOp (subEigen W P) x 0 0 = -(1/2) * ∫ s in A_0..A_h, fhFun W s (-κC * x)`. -/
theorem rowOp_subEigen_shift_eq {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {x h : ℝ} (hx1 : LC ≤ x) (hbx : BC * x ≤ 1 / 2) (hh : |h| ≤ κC) :
    rowOp (subEigen W P) x 0 h - rowOp (subEigen W P) x 0 0 =
      -(1 / 2) * ∫ s in (xChildLow x 0 (pFun x 0 0))..(xChildLow x 0 (pFun x 0 h)),
        fhFun W s (-κC * x) := by
  have hb0 : bFun 0 = BC := by unfold bFun; ring
  have hbx' : bFun 0 * x ≤ 1 / 2 := by rw [hb0]; exact hbx
  have ht0 : tNext x 0 = 0 := tNext_eq_zero_iff.mpr hbx'
  have hh1 : hNext x 0 1 = -κC * x := by unfold hNext; rw [if_pos ht0]; push_cast; ring
  have hh2 : hNext x 0 (-2) = 2 * κC * x := by unfold hNext; rw [if_pos ht0]; push_cast; ring
  have hx_hi : x ≤ 1 / (2 * BC) := (le_div_iff₀ (by unfold BC; norm_num : (0 : ℝ) < 2 * BC)).mpr (by linarith)
  have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by unfold LC at hx1; linarith,
    le_trans hx_hi (by unfold BC; norm_num)⟩
  have hkx1 : |-κC * x| ≤ κC := by
    rw [abs_mul, abs_neg, abs_of_pos κC_pos]; nlinarith [κC_pos]
  have hkx2 : |2 * κC * x| ≤ κC := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos κC_pos]
    nlinarith [κC_pos]
  set p0 := pFun x 0 0
  set ph := pFun x 0 h
  set u := uFun x 0
  set A0 := xChildLow x 0 p0
  set Ah := xChildLow x 0 ph
  set U0 := xChildLow x 0 (min (1 / 2 + p0) (1 / 2 + u))
  set Uh := xChildLow x 0 (min (1 / 2 + ph) (1 / 2 + u))
  set aH := xChildHigh x 0 (1 / 2 + u)
  set D0 := xChildHigh x 0 (1 / 2 + p0)
  set Dh := xChildHigh x 0 (1 / 2 + ph)
  have hp0_ge : u - 1 / 4 ≤ p0 := by dsimp only [p0, u]; rw [pFun_eq_on_unmarked hbx']; exact le_max_right _ _
  have hph_ge : u - 1 / 4 ≤ ph := by dsimp only [ph, u]; rw [pFun_eq_on_unmarked hbx']; exact le_max_right _ _
  have hmH0 : min (3 / 4 + p0) (1 / 2 + u) = 1 / 2 + u := min_eq_right (by linarith)
  have hmHh : min (3 / 4 + ph) (1 / 2 + u) = 1 / 2 + u := min_eq_right (by linarith)
  have hsub0 : ∀ s, subEigen W P s 0 (-κC * x) = fhFun W s (-κC * x) := fun s => by
    unfold subEigen; rw [if_pos rfl]
  have hsub2 : ∀ s, subEigen W P s 0 (2 * κC * x) = fhFun W s (2 * κC * x) := fun s => by
    unfold subEigen; rw [if_pos rfl]
  -- Bounds on A0, Ah, U0, Uh, D0, Dh ∈ [LC, RC]
  have hg := gC_bounds
  have hB : (229 : ℝ) / 200 < BC ∧ BC < 6 / 5 := ⟨by unfold BC; norm_num, BC_bounds.2.2⟩
  have hA0_lo : -5 / 12 < A0 := by
    have hle : gC * x + loC ≤ A0 := by
      dsimp only [A0]; rw [xChildLow_eq_on_unmarked hbx']; simp
    have h1 := Ah_gt_neg_5_12
    have hlo : loC = -1 / 3 := rfl
    nlinarith only [hle, h1, hlo, κC_pos, hx_hi, hg.1, hg.2]
  have hAh_lo : -5 / 12 < Ah := by
    have hle : gC * x + h + loC ≤ Ah := by
      dsimp only [Ah]; rw [xChildLow_eq_on_unmarked hbx']; exact add_le_add (le_max_left _ _) (le_refl _)
    have h1 := Ah_gt_neg_5_12
    have hhlo := (abs_le.mp hh).1
    have hlo : loC = -1 / 3 := rfl
    nlinarith only [hle, h1, hhlo, hlo, κC_pos, hx_hi, hg.1, hg.2]
  have hA0_hi : A0 < -24 / 100 := by
    dsimp only [A0]; rw [xChildLow_eq_on_unmarked hbx', hb0]
    have hLC : LC = -1 / 2 := rfl
    have hlo : loC = -1 / 3 := rfl
    have h1 : gC * x + 0 + loC < -24 / 100 := by nlinarith only [hx1, hLC, hlo, hg.1, hg.2]
    have h2 : BC * x - 1 / 2 + loC ≤ -1 / 3 := by linarith only [hbx, hlo]
    rw [← max_add_add_right]; exact max_lt h1 (by linarith only [h2])
  have hAh_hi : Ah < -24 / 100 := by
    dsimp only [Ah]; rw [xChildLow_eq_on_unmarked hbx', hb0]
    have hhhi := (abs_le.mp hh).2
    have hκ : κC = 67 / 10000 := rfl
    have hLC : LC = -1 / 2 := rfl
    have hlo : loC = -1 / 3 := rfl
    have h1 : gC * x + h + loC < -24 / 100 := by nlinarith only [hx1, hLC, hlo, hg.1, hg.2, hhhi, hκ]
    have h2 : BC * x - 1 / 2 + loC ≤ -1 / 3 := by linarith only [hbx, hlo]
    rw [← max_add_add_right]; exact max_lt h1 (by linarith only [h2])
  have hD0_eq : D0 = -2 * A0 := by unfold D0 A0 xChildHigh xChildLow; rw [ht0]; ring
  have hDh_eq : Dh = -2 * Ah := by unfold Dh Ah xChildHigh xChildLow; rw [ht0]; ring
  have hU0_eq : U0 = gC * x + 2 / 3 + 2 * min p0 u := by
    unfold U0 xChildLow; rw [ht0, ← add_min]; ring
  have hUh_eq : Uh = gC * x + 2 / 3 + 2 * min ph u := by
    unfold Uh xChildLow; rw [ht0, ← add_min]; ring
  have haH_eq : aH = -2 * gC * x + 2 / 3 - 4 * u := by
    unfold aH xChildHigh; rw [ht0]; ring
  have hD0_u : D0 = aH + 4 * (u - p0) := by
    unfold D0 aH xChildHigh; rw [ht0]; ring
  have hDh_u : Dh = aH + 4 * (u - ph) := by
    unfold Dh aH xChildHigh; rw [ht0]; ring
  have hA0_le_U0 : A0 ≤ U0 := by
    have hmin : p0 ≤ min (1 / 2 + p0) (1 / 2 + u) := le_min (by linarith) (by
      have hp0_val : p0 = max 0 (u - 1 / 4) := by dsimp only [p0, u]; rw [pFun_eq_on_unmarked hbx']; simp
      have hLC : LC = -1 / 2 := rfl
      have hu_lo : -1 / 2 < u := by unfold u uFun; rw [hb0]; nlinarith only [hx1, hLC, hB.1, hB.2, hg.1, hg.2]
      rw [hp0_val]; exact max_le (by linarith only [hu_lo]) (by linarith))
    unfold A0 U0 xChildLow; rw [ht0]; linarith only [hmin]
  have hAh_le_Uh : Ah ≤ Uh := by
    have hmin : ph ≤ min (1 / 2 + ph) (1 / 2 + u) := le_min (by linarith) (by
      have hph_val : ph = max (h / 2) (u - 1 / 4) := by dsimp only [ph, u]; exact pFun_eq_on_unmarked hbx'
      have hLC : LC = -1 / 2 := rfl
      have hu_lo : -4 / 10 < u := by unfold u uFun; rw [hb0]; nlinarith only [hx1, hLC, hB.1, hB.2, hg.1, hg.2]
      have hκ : κC = 67 / 10000 := rfl
      have hhhi := (abs_le.mp hh).2
      rw [hph_val]; exact max_le (by linarith only [hu_lo, hhhi, hκ]) (by linarith))
    unfold Ah Uh xChildLow; rw [ht0]; linarith only [hmin]
  have hInt1 := integrableOn_fhFun hW (-κC * x)
  have hInt2 := integrableOn_fhFun hW (2 * κC * x)
  have hII1 : ∀ a b, LC ≤ a → a ≤ RC → LC ≤ b → b ≤ RC →
      IntervalIntegrable (fun s => fhFun W s (-κC * x)) volume a b := fun a b ha1 ha2 hb1 hb2 =>
    (hInt1.mono_set (uIcc_subset_Icc ⟨ha1, ha2⟩ ⟨hb1, hb2⟩)).intervalIntegrable
  have hII2 : ∀ a b, LC ≤ a → a ≤ RC → LC ≤ b → b ≤ RC →
      IntervalIntegrable (fun s => fhFun W s (2 * κC * x)) volume a b := fun a b ha1 ha2 hb1 hb2 =>
    (hInt2.mono_set (uIcc_subset_Icc ⟨ha1, ha2⟩ ⟨hb1, hb2⟩)).intervalIntegrable
  -- Rewrite rowOp in terms of A0, Ah, U0, Uh, aH, D0, Dh
  unfold rowOp; dsimp only
  simp only [ht0, hh1, hh2, hsub0, hsub2]
  rw [show min (3 / 4 + pFun x 0 h) (1 / 2 + uFun x 0) = 1 / 2 + u from hmHh,
      show min (3 / 4 + pFun x 0 0) (1 / 2 + uFun x 0) = 1 / 2 + u from hmH0]
  change (1 / 2 * ∫ s in Ioo Ah Uh, fhFun W s (-κC * x)) +
         (1 / 4 * ∫ s in Ioo aH Dh, fhFun W s (2 * κC * x)) -
        ((1 / 2 * ∫ s in Ioo A0 U0, fhFun W s (-κC * x)) +
         (1 / 4 * ∫ s in Ioo aH D0, fhFun W s (2 * κC * x))) =
      -(1 / 2) * ∫ s in A0..Ah, fhFun W s (-κC * x)
  rw [integral_Ioo_eq_intervalIntegral_max Ah Uh, max_eq_right hAh_le_Uh,
      integral_Ioo_eq_intervalIntegral_max A0 U0, max_eq_right hA0_le_U0,
      integral_Ioo_eq_intervalIntegral_max aH Dh,
      integral_Ioo_eq_intervalIntegral_max aH D0]
  have hA0_mem : LC ≤ A0 ∧ A0 ≤ RC := ⟨by unfold LC; linarith only [hA0_lo], by unfold RC; linarith only [hA0_hi]⟩
  have hAh_mem : LC ≤ Ah ∧ Ah ≤ RC := ⟨by unfold LC; linarith only [hAh_lo], by unfold RC; linarith only [hAh_hi]⟩
  have hU0_mem : LC ≤ U0 ∧ U0 ≤ RC := ⟨le_trans hA0_mem.1 hA0_le_U0, by
    rw [hU0_eq]; have hle : min p0 u ≤ p0 := min_le_left _ _
    have hA0_p : A0 = gC * x + 2 * p0 - 1 / 3 := by unfold A0 xChildLow; rw [ht0]; ring
    unfold RC; linarith only [hle, hA0_p, hA0_hi]⟩
  have hUh_mem : LC ≤ Uh ∧ Uh ≤ RC := ⟨le_trans hAh_mem.1 hAh_le_Uh, by
    rw [hUh_eq]; have hle : min ph u ≤ ph := min_le_left _ _
    have hAh_p : Ah = gC * x + 2 * ph - 1 / 3 := by unfold Ah xChildLow; rw [ht0]; ring
    unfold RC; linarith only [hle, hAh_p, hAh_hi]⟩
  have hlow_diff : (∫ s in Ah..Uh, fhFun W s (-κC * x)) - (∫ s in A0..U0, fhFun W s (-κC * x)) =
      (∫ s in U0..Uh, fhFun W s (-κC * x)) - (∫ s in A0..Ah, fhFun W s (-κC * x)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hII1 A0 Ah hA0_mem.1 hA0_mem.2 hAh_mem.1 hAh_mem.2)
      (hII1 Ah Uh hAh_mem.1 hAh_mem.2 hUh_mem.1 hUh_mem.2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hII1 A0 U0 hA0_mem.1 hA0_mem.2 hU0_mem.1 hU0_mem.2)
      (hII1 U0 Uh hU0_mem.1 hU0_mem.2 hUh_mem.1 hUh_mem.2)
    linarith only [h1, h2]
  by_cases hboth : u ≤ p0 ∧ u ≤ ph
  · -- Both high branches are empty (`max aH D0 = aH = max aH Dh`) and `U0 = Uh`!
    have hUeq : U0 = Uh := by rw [hU0_eq, hUh_eq, min_eq_right hboth.1, min_eq_right hboth.2]
    have hD0_le : D0 ≤ aH := by rw [hD0_u]; linarith only [hboth.1]
    have hDh_le : Dh ≤ aH := by rw [hDh_u]; linarith only [hboth.2]
    rw [max_eq_left hD0_le, max_eq_left hDh_le, intervalIntegral.integral_same]
    have hU0h : ∫ s in U0..Uh, fhFun W s (-κC * x) = 0 := by rw [hUeq, intervalIntegral.integral_same]
    linarith only [hlow_diff, hU0h]
  · -- At least one of `p0, ph` is `< u`, so `u > -κC/2`, whence `U0, Uh, max aH D0, max aH Dh ∈ [mCutC, RC]`!
    have hu_gt : -κC / 2 < u := by
      have hp0_nn : -κC / 2 ≤ p0 := by
        dsimp only [p0]; rw [pFun_eq_on_unmarked hbx']; exact le_trans (by linarith only [κC_pos]) (le_max_left _ _)
      have hph_nn : -κC / 2 ≤ ph := by
        dsimp only [ph]; rw [pFun_eq_on_unmarked hbx']; exact le_trans (by linarith only [(abs_le.mp hh).1]) (le_max_left _ _)
      push Not at hboth
      by_cases h1 : u ≤ p0
      · exact lt_of_le_of_lt hph_nn (hboth h1)
      · exact lt_of_le_of_lt hp0_nn (lt_of_not_ge h1)
    have hx_gt : -1 / 100 < x := by
      have hκ : κC = 67 / 10000 := rfl
      have hu_def : (BC - gC) / 2 * x = u := by unfold u uFun; rw [hb0]
      nlinarith only [hu_gt, hκ, hu_def, hB.1, hg.2]
    have hD0_in : mCutC ≤ D0 ∧ D0 ≤ RC := by
      rw [hD0_eq]; unfold RC; constructor <;> linarith only [hA0_lo, hA0_hi, mCutC_bounds.2.1]
    have hDh_in : mCutC ≤ Dh ∧ Dh ≤ RC := by
      rw [hDh_eq]; unfold RC; constructor <;> linarith only [hAh_lo, hAh_hi, mCutC_bounds.2.1]
    have haH_lt_RC : aH ≤ RC := by
      rw [haH_eq]; unfold u uFun; rw [hb0]; unfold RC; nlinarith only [hx_gt, hB.1, hB.2, hg.1, hg.2]
    have hmax0_in : mCutC ≤ max aH D0 ∧ max aH D0 ≤ RC :=
      ⟨le_trans hD0_in.1 (le_max_right _ _), max_le haH_lt_RC hD0_in.2⟩
    have hmaxh_in : mCutC ≤ max aH Dh ∧ max aH Dh ≤ RC :=
      ⟨le_trans hDh_in.1 (le_max_right _ _), max_le haH_lt_RC hDh_in.2⟩
    have hU0_ge : mCutC ≤ U0 := by
      rw [hU0_eq]
      have h1 : mCutC ≤ gC * x + 2 / 3 + 2 * p0 := by
        have hA0p : gC * x + 2 / 3 + 2 * p0 = A0 + 1 := by unfold A0 xChildLow; rw [ht0]; ring
        rw [hA0p]; linarith only [hA0_lo, mCutC_bounds.2.2]
      have h2 : mCutC ≤ gC * x + 2 / 3 + 2 * u := by
        have hBu : gC * x + 2 / 3 + 2 * u = BC * x + 2 / 3 := by unfold u uFun; rw [hb0]; ring
        rw [hBu]; nlinarith only [hx_gt, hB.1, hB.2, mCutC_bounds.2.1]
      rcases le_total p0 u with hpu | hpu
      · rwa [min_eq_left hpu]
      · rwa [min_eq_right hpu]
    have hUh_ge : mCutC ≤ Uh := by
      rw [hUh_eq]
      have h1 : mCutC ≤ gC * x + 2 / 3 + 2 * ph := by
        have hAhp : gC * x + 2 / 3 + 2 * ph = Ah + 1 := by unfold Ah xChildLow; rw [ht0]; ring
        rw [hAhp]; linarith only [hAh_lo, mCutC_bounds.2.2]
      have h2 : mCutC ≤ gC * x + 2 / 3 + 2 * u := by
        have hBu : gC * x + 2 / 3 + 2 * u = BC * x + 2 / 3 := by unfold u uFun; rw [hb0]; ring
        rw [hBu]; nlinarith only [hx_gt, hB.1, hB.2, mCutC_bounds.2.1]
      rcases le_total ph u with hpu | hpu
      · rwa [min_eq_left hpu]
      · rwa [min_eq_right hpu]
    -- On `[mCutC, RC]`, `fhFun W s h' = 1`, so both upper differences equal endpoint differences!
    have hIU : ∫ s in U0..Uh, fhFun W s (-κC * x) = Uh - U0 := by
      have hcongr : ∫ s in U0..Uh, fhFun W s (-κC * x) = ∫ _s in U0..Uh, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hlo : min U0 Uh ≤ s ∧ s ≤ max U0 Uh := by simpa [Set.uIcc] using hs
        exact fhFun_eq_one_on_plateau hW (le_trans (le_min hU0_ge hUh_ge) hlo.1)
          (le_trans hlo.2 (max_le hU0_mem.2 hUh_mem.2)) hkx1
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have haH_ge_LC : LC ≤ aH := by
      rw [haH_eq]; unfold u uFun; rw [hb0]; unfold LC; nlinarith only [hx_hi, hB.1, hB.2, hg.1, hg.2, hbx]
    have hID_split : (∫ s in aH..(max aH Dh), fhFun W s (2 * κC * x)) -
        (∫ s in aH..(max aH D0), fhFun W s (2 * κC * x)) =
        ∫ s in (max aH D0)..(max aH Dh), fhFun W s (2 * κC * x) := by
      have hLC_m : LC ≤ mCutC := by unfold LC mCutC BC TC; norm_num
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hII2 aH (max aH D0) haH_ge_LC haH_lt_RC (le_trans hLC_m hmax0_in.1) hmax0_in.2)
        (hII2 (max aH D0) (max aH Dh) (le_trans hLC_m hmax0_in.1) hmax0_in.2 (le_trans hLC_m hmaxh_in.1) hmaxh_in.2)
      linarith only [h1]
    have hID : ∫ s in (max aH D0)..(max aH Dh), fhFun W s (2 * κC * x) = max aH Dh - max aH D0 := by
      have hcongr : ∫ s in (max aH D0)..(max aH Dh), fhFun W s (2 * κC * x) =
          ∫ _s in (max aH D0)..(max aH Dh), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hlo : min (max aH D0) (max aH Dh) ≤ s ∧ s ≤ max (max aH D0) (max aH Dh) := by
          simpa [Set.uIcc] using hs
        exact fhFun_eq_one_on_plateau hW (le_trans (le_min hmax0_in.1 hmaxh_in.1) hlo.1)
          (le_trans hlo.2 (max_le hmax0_in.2 hmaxh_in.2)) hkx2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    -- Exact identity: (1/2) * (Uh - U0) + (1/4) * (max aH Dh - max aH D0) = 0!
    have hcancel : (1 / 2) * (Uh - U0) + (1 / 4) * (max aH Dh - max aH D0) = 0 := by
      have hmax_id : ∀ p : ℝ, min p u + max 0 (u - p) = u := fun p => by
        rcases le_total p u with hpu | hpu
        · rw [min_eq_left hpu, max_eq_right (by linarith only [hpu])]; ring
        · rw [min_eq_right hpu, max_eq_left (by linarith only [hpu])]; ring
      have hM0 : max aH D0 = aH + 4 * max 0 (u - p0) := by
        rw [hD0_u, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_zero, add_max, add_zero]
      have hMh : max aH Dh = aH + 4 * max 0 (u - ph) := by
        rw [hDh_u, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_zero, add_max, add_zero]
      rw [hUh_eq, hU0_eq, hMh, hM0]
      linarith only [hmax_id p0, hmax_id ph]
    linarith only [hlow_diff, hIU, hID_split, hID, hcancel]

/-- **Proposition 2A (Memory-Shift Sub-Eigenfunction Bound):**
For every `x ∈ [LC, 1/(2 BC)]` and `|h| ≤ κC`:
`lamC * (fhFun W x h - W x) ≤ rowOp (subEigen W P) x 0 h - rowOp (subEigen W P) x 0 0`. -/
theorem prop2A_shift_bound {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {x h : ℝ} (hx1 : LC ≤ x) (hbx : BC * x ≤ 1 / 2) (hh : |h| ≤ κC) :
    lamC * (fhFun W x h - W x) ≤ rowOp (subEigen W P) x 0 h - rowOp (subEigen W P) x 0 0 := by
  rw [rowOp_subEigen_shift_eq hW hx1 hbx hh]
  set A0 := xChildLow x 0 (pFun x 0 0)
  set Ah := xChildLow x 0 (pFun x 0 h)
  have hshift := Ah_eq_A0_shift (h := h) hbx
  have hb0 : bFun 0 = BC := by unfold bFun; ring
  have hbx' : bFun 0 * x ≤ 1 / 2 := by rw [hb0]; exact hbx
  have hA0_eq : A0 = max (gC * x) (BC * x - 1 / 2) + loC := by
    dsimp only [A0]; rw [xChildLow_eq_on_unmarked hbx', hb0]; simp
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  have hBr : (BC - gC) * rC = 1 / 2 := by rw [rC_eq]; field_simp [hBg.ne']
  have hInt1 := integrableOn_fhFun hW (-κC * x)
  have hII : ∀ a b, LC ≤ a → a ≤ RC → LC ≤ b → b ≤ RC →
      IntervalIntegrable (fun s => fhFun W s (-κC * x)) volume a b := fun a b ha1 ha2 hb1 hb2 =>
    (hInt1.mono_set (uIcc_subset_Icc ⟨ha1, ha2⟩ ⟨hb1, hb2⟩)).intervalIntegrable
  -- Helper: χ-shift upper bound `∫ s in u..(u + chiFun x h), fhFun W s (-κC * x) ≤ 2 * lamC * cχC * chiFun x h`
  have hchi_int : ∀ u : ℝ,
      (chiFun x h > 0 → A_loC ≤ u ∧ u + chiFun x h ≤ Ac_hiC ∧ 0 < x ∧ x ≤ 374 / 1000) →
      ∫ s in u..(u + chiFun x h), fhFun W s (-κC * x) ≤ 2 * lamC * cχC * chiFun x h := by
    intro u hdom
    have hchi_nn := chiFun_nonneg x h
    by_cases hcz : chiFun x h = 0
    · rw [hcz, add_zero, intervalIntegral.integral_same, mul_zero]
    · have hcp : 0 < chiFun x h := lt_of_le_of_ne hchi_nn (Ne.symm hcz)
      obtain ⟨hu1, hu2, hxpos, hx374⟩ := hdom hcp
      have hu_sub : Icc u (u + chiFun x h) ⊆ Icc LC RC := fun s hs =>
        A_box_sub_Icc ⟨le_trans hu1 hs.1, le_trans hs.2 (le_trans hu2 Ac_box_bounds.2.2.2.le)⟩
      have hle : ∫ s in u..(u + chiFun x h), fhFun W s (-κC * x) ≤
          ∫ _s in u..(u + chiFun x h), (2 * lamC * cχC) := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hII u (u + chiFun x h) (hu_sub ⟨le_refl _, by linarith⟩).1 (hu_sub ⟨le_refl _, by linarith⟩).2
            (hu_sub ⟨by linarith, le_refl _⟩).1 (hu_sub ⟨by linarith, le_refl _⟩).2)
          continuousOn_const.intervalIntegrable
        intro s hs
        have hs_Ac : s ∈ Icc Ac_loC Ac_hiC :=
          ⟨le_trans Ac_box_bounds.1.le (le_trans hu1 hs.1), le_trans hs.2 hu2⟩
        have hs_r : s ≤ rC := le_trans (le_trans hs.2 hu2)
          (le_trans Ac_box_bounds.2.2.2.le (by rw [A_hiC_eq]; unfold rC; norm_num))
        have hWs : W s ≤ 26 / 100 := hW.W_chi_le s hs_Ac
        have hSs : SFun W s ≤ 33 / 100 := SFun_le_33_on_chi hW (le_trans hu1 hs.1) (le_trans hs.2 hu2)
        have hSnn : 0 ≤ SFun W s := (SFun_bounds hW (hu_sub hs).1 hs_r).1
        have hgnn : 0 ≤ γ0C + γ1C * s := gamma_nonneg hs_r
        have hchinn : 0 ≤ chiFun s (-κC * x) := chiFun_nonneg _ _
        have hfh_le : fhFun W s (-κC * x) ≤ W s + κC * x * SFun W s := by
          unfold fhFun; rw [if_pos hs_r]
          have h1 : 0 ≤ (γ0C + γ1C * s) * (-κC * x) ^ 2 := mul_nonneg hgnn (sq_nonneg _)
          have h2 : 0 ≤ εmC * κC * |s * (-κC * x)| := by
            have : 0 ≤ εmC := by unfold εmC; norm_num
            have := κC_pos
            positivity
          have h3 : 0 ≤ cχC * chiFun s (-κC * x) := mul_nonneg (by unfold cχC; norm_num) hchinn
          linarith
        have hprod : κC * x * SFun W s ≤ κC * (374 / 1000) * (33 / 100) := by
          have h1 : κC * x ≤ κC * (374 / 1000) := mul_le_mul_of_nonneg_left hx374 κC_pos.le
          have hkx_nn : 0 ≤ κC * x := mul_nonneg κC_pos.le hxpos.le
          exact le_trans (mul_le_mul_of_nonneg_left hSs hkx_nn)
            (mul_le_mul_of_nonneg_right h1 (by norm_num))
        have hcm := c_chi_master_bound
        rw [div_le_iff₀ (by linarith [lamC_pos] : 0 < 2 * lamC)] at hcm
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  -- Split on `x ≤ rC` vs `rC < x`
  by_cases hxr : x ≤ rC
  · -- Case 1: `x ≤ rC`, so `A0 = gC * x + loC` and `Ah = A0 + h + chiFun x h`!
    have hA0_simp : A0 = gC * x + loC := by
      rw [hA0_eq]; congr 1; apply max_eq_left; nlinarith
    have hAh_eq : Ah = A0 + h + chiFun x h := by dsimp only [A0, Ah]; rw [hshift, if_pos hxr]
    have hA0_in : A_loC ≤ A0 ∧ A0 ≤ A_hiC := by
      rw [hA0_simp]; exact gs_lo_in_A_box hx1 hxr
    have hA0h_in : A_loC ≤ A0 + h ∧ A0 + h ≤ A_hiC := by
      rw [hA0_simp]; unfold A_loC A_hiC
      have hg : gC < 0 := gC_bounds.2.trans (by norm_num)
      have hha := abs_le.mp hh
      constructor <;> nlinarith
    have hAh_in : A_loC ≤ Ah ∧ Ah ≤ A_hiC := by
      rw [hAh_eq]
      have hchi_nn := chiFun_nonneg x h
      refine ⟨by linarith [hA0h_in.1], ?_⟩
      by_cases hcz : chiFun x h = 0
      · linarith [hA0h_in.2]
      · have hcp : 0 < chiFun x h := lt_of_le_of_ne hchi_nn (Ne.symm hcz)
        unfold chiFun at hcp ⊢; rw [if_pos hxr] at hcp ⊢
        have hpos : 0 < (BC - gC) * (x - rC) - h := by
          by_contra hle; push Not at hle; rw [max_eq_left hle] at hcp; linarith
        rw [max_eq_right hpos.le, hA0_simp]
        have hval : gC * x + loC + h + ((BC - gC) * (x - rC) - h) = BC * x - 1 / 2 + loC := by linarith
        rw [hval]
        have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
        have : BC * x - 1 / 2 + loC ≤ gC * rC + loC := by nlinarith only [hxr, hBr, hBpos]
        linarith [Ac_box_bounds.2.2.1, Ac_box_bounds.2.2.2, κC_pos]
    have hsplit : ∫ s in A0..Ah, fhFun W s (-κC * x) =
        (∫ s in A0..(A0 + h), fhFun W s (-κC * x)) +
        (∫ s in (A0 + h)..(A0 + h + chiFun x h), fhFun W s (-κC * x)) := by
      rw [hAh_eq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hII A0 (A0 + h) (A_box_sub_Icc hA0_in).1 (A_box_sub_Icc hA0_in).2
          (A_box_sub_Icc hA0h_in).1 (A_box_sub_Icc hA0h_in).2)
        (hII (A0 + h) (A0 + h + chiFun x h) (A_box_sub_Icc hA0h_in).1 (A_box_sub_Icc hA0h_in).2
          (A_box_sub_Icc (by rwa [← hAh_eq])).1 (A_box_sub_Icc (by rwa [← hAh_eq])).2)).symm
    -- Bound the `χ` piece
    have hchi_part : ∫ s in (A0 + h)..(A0 + h + chiFun x h), fhFun W s (-κC * x) ≤
        2 * lamC * cχC * chiFun x h := by
      apply hchi_int (A0 + h)
      intro hcp
      unfold chiFun at hcp; rw [if_pos hxr] at hcp
      have hpos : 0 < (BC - gC) * (x - rC) - h := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hcp; linarith
      have hx_lo : rC - κC / (BC - gC) < x := by
        have : (BC - gC) * (x - rC) > -κC := by linarith [(abs_le.mp hh).1]
        have : -(κC / (BC - gC)) < x - rC := by rw [← neg_div, div_lt_iff₀ hBg]; linarith
        linarith
      refine ⟨hA0h_in.1, ?_, ?_, le_trans hxr (by unfold rC; norm_num)⟩
      · have hval : A0 + h + chiFun x h = BC * x - 1 / 2 + loC := by
          unfold chiFun; rw [if_pos hxr, max_eq_right hpos.le, hA0_simp]; linarith
        rw [hval]
        have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
        have : BC * x - 1 / 2 + loC ≤ gC * rC + loC := by nlinarith only [hxr, hBr, hBpos]
        linarith [Ac_box_bounds.2.2.1, κC_pos]
      · have : 0 < rC - κC / (BC - gC) := by unfold rC κC BC gC; norm_num
        linarith
    -- Bound the main `A0..(A0 + h)` piece!
    have hmain_part : ∫ s in A0..(A0 + h), fhFun W s (-κC * x) ≤
        2 * lamC * (h * SFun W x + (γ0C + γ1C * x) * h ^ 2 + εmC * κC * |x * h|) := by
      have hkx_abs : |-κC * x| ≤ κC := by
        rw [abs_mul, abs_neg, abs_of_pos κC_pos]
        have hxabs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by unfold LC at hx1; linarith,
          le_trans hxr (by unfold rC; norm_num)⟩
        nlinarith [κC_pos]
      have hS_lin : 2 * lamC * h * SFun W x = h * W A0 + h * κC * x * (α0C + α1C * A0) := by
        unfold SFun p1C p2C; rw [hA0_simp]; unfold loC
        field_simp [lamC_pos.ne']; ring
      -- On `uIcc A0 (A0 + h) ⊆ [A_loC, A_hiC]`, `s ≤ rC` and `chiFun s (-κC * x) = 0`!
      have hs_in_box : ∀ s ∈ uIcc A0 (A0 + h), s ∈ Icc A_loC A_hiC := fun s hs =>
        ⟨le_trans (le_min hA0_in.1 hA0h_in.1) hs.1, le_trans hs.2 (max_le hA0_in.2 hA0h_in.2)⟩
      have hcongr_fh : ∫ s in A0..(A0 + h), fhFun W s (-κC * x) =
          ∫ s in A0..(A0 + h),
            (W s + κC * x * SFun W s - (γ0C + γ1C * s) * (κC * x) ^ 2 -
             εmC * κC * |s * (-κC * x)|) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hsb := hs_in_box s hs
        have hs_le_r : s ≤ rC := le_trans hsb.2 (by rw [A_hiC_eq]; unfold rC; norm_num)
        have hs_chi : chiFun s (-κC * x) = 0 :=
          chiFun_zero_of_lt (le_trans hsb.2 (by rw [A_hiC_eq]; unfold rC κC BC gC; norm_num)) hkx_abs
        dsimp only; unfold fhFun; rw [if_pos hs_le_r, hs_chi]; ring
      rw [hcongr_fh]
      -- Integrability of each piece on `A0..(A0 + h)`
      have hS_cont : ContinuousOn (SFun W) (uIcc A0 (A0 + h)) := by
        unfold SFun
        refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _
        · exact hW.W_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
            (fun s hs => A_box_sub_Icc (gs_lo_in_A_box (A_box_sub_Icc (hs_in_box s hs)).1
              (le_trans (hs_in_box s hs).2 (by rw [A_hiC_eq]; unfold rC; norm_num))))
        · exact ((continuous_const.mul continuous_id).mul
            (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      have hW_ii : IntervalIntegrable W volume A0 (A0 + h) :=
        (hW.W_cont.mono fun s hs => A_box_sub_Icc (hs_in_box s hs)).intervalIntegrable
      have hS_ii : IntervalIntegrable (fun s => κC * x * SFun W s) volume A0 (A0 + h) :=
        (continuousOn_const.mul hS_cont).intervalIntegrable
      have hg_ii : IntervalIntegrable (fun s => (γ0C + γ1C * s) * (κC * x) ^ 2) volume A0 (A0 + h) :=
        (((continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const)).intervalIntegrable _ _
      have he_ii : IntervalIntegrable (fun s => εmC * κC * |s * (-κC * x)|) volume A0 (A0 + h) :=
        (continuous_const.mul (continuous_abs.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
      -- Subtract `∫ (W A0 + κC * x * (α0C + α1C * A0)) = 2 * lamC * h * SFun W x`
      have hconst_int : ∫ _s in A0..(A0 + h), (W A0 + κC * x * (α0C + α1C * A0)) =
          2 * lamC * h * SFun W x := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, hS_lin]; ring
      -- 1. Affine slope bound: `∫ s in A0..(A0+h), (W s - W A0) ≤ 2 * lamC * (γ0C + γ1C * x) * h^2`
      have hterm1 : ∫ s in A0..(A0 + h), (W s - W A0) ≤ 2 * lamC * (γ0C + γ1C * x) * h ^ 2 := by
        have hslope_id : b0C + b1C * (A0 + κC) = 4 * lamC * (γ0C + γ1C * x) := by
          unfold γ0C γ1C; rw [hA0_simp]; unfold loC
          field_simp [lamC_pos.ne']; ring
        have hb1_pos : (0 : ℝ) < b1C := by unfold b1C; norm_num
        by_cases hh0 : 0 ≤ h
        · have hle : ∫ s in A0..(A0 + h), (W s - W A0) ≤
              ∫ s in A0..(A0 + h), (b0C + b1C * (A0 + κC)) * (s - A0) := by
            apply intervalIntegral.integral_mono_on (by linarith)
              (hW_ii.sub intervalIntegrable_const)
              ((by fun_prop : Continuous fun s : ℝ => (b0C + b1C * (A0 + κC)) * (s - A0)).intervalIntegrable _ _)
            intro s hs
            have hs_hi : s ≤ A0 + κC := by linarith only [hs.2, (abs_le.mp hh).2]
            have hws := hW.W_affine_slope A0 s hA0_in.1 hs.1 (le_trans hs.2 hA0h_in.2)
            have hsl : b0C + b1C * s ≤ b0C + b1C * (A0 + κC) := by nlinarith only [hb1_pos, hs_hi]
            nlinarith only [hws, hsl, hs.1]
          have heval : ∫ s in A0..(A0 + h), (b0C + b1C * (A0 + κC)) * (s - A0) =
              (b0C + b1C * (A0 + κC)) * (h ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul, integral_sub_const_eq]
            ring
          rw [heval, hslope_id] at hle; linarith
        · have hhneg : h ≤ 0 := le_of_not_ge hh0
          rw [intervalIntegral.integral_symm (A0 + h) A0]
          have hneg_eq : -(∫ s in (A0 + h)..A0, (W s - W A0)) = ∫ s in (A0 + h)..A0, (W A0 - W s) := by
            rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
          rw [hneg_eq]
          have hle : ∫ s in (A0 + h)..A0, (W A0 - W s) ≤
              ∫ s in (A0 + h)..A0, (b0C + b1C * (A0 + κC)) * (A0 - s) := by
            apply intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_const.sub hW_ii.symm)
              ((by fun_prop : Continuous fun s : ℝ => (b0C + b1C * (A0 + κC)) * (A0 - s)).intervalIntegrable _ _)
            intro s hs
            have hws := hW.W_affine_slope s A0 (le_trans hA0h_in.1 hs.1) hs.2 hA0_in.2
            have hsl : b0C + b1C * A0 ≤ b0C + b1C * (A0 + κC) := by nlinarith only [hb1_pos, κC_pos]
            nlinarith only [hws, hsl, hs.2]
          have heval : ∫ s in (A0 + h)..A0, (b0C + b1C * (A0 + κC)) * (A0 - s) =
              (b0C + b1C * (A0 + κC)) * (h ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul,
                show (fun s : ℝ => A0 - s) = fun s => -(s - A0) by ext s; ring,
                intervalIntegral.integral_neg, integral_sub_const_eq]
            ring
          rw [heval, hslope_id] at hle; linarith
      -- 2. S-proxy error bound: `|κC * x * ∫ (S(s) - (α0 + α1 * A0))| ≤ κC * |x * h| * (85/10^6 + |α1C| * κC / 2)`
      have hterm2 : |κC * x * ∫ s in A0..(A0 + h), (SFun W s - (α0C + α1C * A0))| ≤
          κC * |x * h| * ((85 : ℝ) / 1000000 + |α1C| * κC / 2) := by
        have hdecomp : ∀ s, SFun W s - (α0C + α1C * A0) =
            (SFun W s - (α0C + α1C * s)) + α1C * (s - A0) := fun s => by ring
        simp_rw [hdecomp]
        have hiS : IntervalIntegrable (fun s => SFun W s - (α0C + α1C * s)) volume A0 (A0 + h) :=
          (hS_cont.sub (by fun_prop : Continuous fun s : ℝ => α0C + α1C * s).continuousOn).intervalIntegrable
        have hiA : IntervalIntegrable (fun s => α1C * (s - A0)) volume A0 (A0 + h) :=
          (by fun_prop : Continuous fun s : ℝ => α1C * (s - A0)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hiS hiA]
        have hp1 : |∫ s in A0..(A0 + h), (SFun W s - (α0C + α1C * s))| ≤ (85 : ℝ) / 1000000 * |h| := by
          have hbd : ∀ s ∈ uIoc A0 (A0 + h), ‖SFun W s - (α0C + α1C * s)‖ ≤ (85 : ℝ) / 1000000 := fun s hs => by
            rw [Real.norm_eq_abs]; exact hW.S_proxy s (hs_in_box s ⟨le_of_lt hs.1, hs.2⟩)
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
          simpa [Real.norm_eq_abs, add_sub_cancel_left] using h1
        have hp2 : |∫ s in A0..(A0 + h), α1C * (s - A0)| ≤ |α1C| * κC / 2 * |h| := by
          have hev : ∫ s in A0..(A0 + h), α1C * (s - A0) = α1C * (h ^ 2 / 2) := by
            rw [intervalIntegral.integral_const_mul, integral_sub_const_eq]
            ring
          rw [hev, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg h), ← sq_abs h]
          have h1 : |h| ^ 2 ≤ κC * |h| := by nlinarith only [hh, abs_nonneg h]
          have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg α1C)
          linarith only [h2]
        have hsum := (abs_add_le _ _).trans (add_le_add hp1 hp2)
        rw [abs_mul, abs_mul, abs_of_pos κC_pos, abs_mul]
        have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg κC_pos.le (abs_nonneg x))
        linarith only [hmul]
      -- 3. Quadratic & mixed remainder bounds
      have hx_half : |x| ≤ 1 / 2 := abs_le.mpr ⟨by unfold LC at hx1; linarith only [hx1],
        le_trans hxr (by unfold rC; norm_num)⟩
      have hterm3 : |∫ s in A0..(A0 + h), (γ0C + γ1C * s) * (κC * x) ^ 2| ≤
          κC * |x * h| * (ch2MaxC * κC / 2) := by
        have hbd : ∀ s ∈ uIoc A0 (A0 + h), ‖(γ0C + γ1C * s) * (κC * x) ^ 2‖ ≤ ch2MaxC * (κC * x) ^ 2 := by
          intro s hs
          have hsb := hs_in_box s ⟨le_of_lt hs.1, hs.2⟩
          have hs_r : s ≤ rC := le_trans hsb.2 (by rw [A_hiC_eq]; unfold rC; norm_num)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gamma_nonneg hs_r) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (gamma_le_max (A_box_sub_Icc hsb).1) (sq_nonneg _)
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simp only [Real.norm_eq_abs, add_sub_cancel_left] at h1
        have hkx2 : (κC * x) ^ 2 * |h| ≤ κC * |x * h| * (κC / 2) := by
          rw [abs_mul, mul_pow, ← sq_abs x]
          have h2 : |x| ^ 2 ≤ |x| / 2 := by nlinarith only [hx_half, abs_nonneg x]
          have h3 : κC ^ 2 * |h| ≥ 0 := mul_nonneg (sq_nonneg κC) (abs_nonneg h)
          nlinarith only [h2, h3]
        have hc0 := ch2MaxC_bounds.1.le
        have hmul := mul_le_mul_of_nonneg_left hkx2 hc0
        linarith only [h1, hmul]
      have hterm4 : |∫ s in A0..(A0 + h), εmC * κC * (|s * (-κC * x)|)| ≤
          κC * |x * h| * (εmC * κC / 2) := by
        have hbd : ∀ s ∈ uIoc A0 (A0 + h), ‖εmC * κC * (|s * (-κC * x)|)‖ ≤ εmC * κC * (κC * |x| / 2) := by
          intro s hs
          have hsb := hs_in_box s ⟨le_of_lt hs.1, hs.2⟩
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by have hL := (A_box_sub_Icc hsb).1; unfold LC at hL; linarith only [hL],
            le_trans hsb.2 (by rw [A_hiC_eq]; norm_num)⟩
          have hε : (0 : ℝ) < εmC := by unfold εmC; norm_num
          have hκp := κC_pos
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_neg, abs_of_pos κC_pos]
          have h1 : |s| * (κC * |x|) ≤ (1 / 2) * (κC * |x|) :=
            mul_le_mul_of_nonneg_right hs_abs (mul_nonneg hκp.le (abs_nonneg x))
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε.le hκp.le)
          linarith only [h2]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simp only [Real.norm_eq_abs, add_sub_cancel_left] at h1
        rw [abs_mul]
        linarith only [h1]
      -- Assemble all 4 terms!
      have hsplit4 : (∫ s in A0..(A0 + h), (W s + κC * x * SFun W s -
            (γ0C + γ1C * s) * (κC * x) ^ 2 - εmC * κC * |s * (-κC * x)|)) -
          2 * lamC * h * SFun W x =
          (∫ s in A0..(A0 + h), (W s - W A0)) +
          κC * x * (∫ s in A0..(A0 + h), (SFun W s - (α0C + α1C * A0))) -
          (∫ s in A0..(A0 + h), (γ0C + γ1C * s) * (κC * x) ^ 2) -
          (∫ s in A0..(A0 + h), εmC * κC * |s * (-κC * x)|) := by
        rw [← hconst_int]
        rw [intervalIntegral.integral_sub ((hW_ii.add hS_ii).sub hg_ii) he_ii,
            intervalIntegral.integral_sub (hW_ii.add hS_ii) hg_ii,
            intervalIntegral.integral_add hW_ii hS_ii,
            intervalIntegral.integral_sub hW_ii intervalIntegrable_const,
            intervalIntegral.integral_sub hS_cont.intervalIntegrable intervalIntegrable_const,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_const,
            intervalIntegral.integral_const, intervalIntegral.integral_const,
            intervalIntegral.integral_const]
        simp only [smul_eq_mul]; ring
      have heps := eps_m_master_bound
      rw [div_le_iff₀ (by linarith only [lamC_pos] : 0 < 2 * lamC)] at heps
      have h2 := (abs_le.mp hterm2).2
      have h3 := (abs_le.mp hterm3).1
      have h4 := (abs_le.mp hterm4).1
      have hkx_nn : 0 ≤ κC * |x * h| := mul_nonneg κC_pos.le (abs_nonneg _)
      have hrem : κC * |x * h| * ((85 : ℝ) / 1000000 + |α1C| * κC / 2 + ch2MaxC * κC / 2 + εmC * κC / 2) ≤
          2 * lamC * (εmC * κC * |x * h|) := by
        have hmul := mul_le_mul_of_nonneg_left heps hkx_nn
        linarith only [hmul]
      linarith only [hsplit4, hterm1, h2, h3, h4, hrem]
    -- Combine main + chi parts!
    have hfh_eq : fhFun W x h = W x - (h * SFun W x + (γ0C + γ1C * x) * h ^ 2 + εmC * κC * |x * h|) - cχC * chiFun x h := by
      unfold fhFun; rw [if_pos hxr]
    rw [hfh_eq]
    linarith only [hsplit, hmain_part, hchi_part]
  · -- Case 2: `rC < x ≤ 1/(2 BC)`, so `Ah = A0 + chiFun x h`!
    have hxr' : rC < x := lt_of_not_ge hxr
    have hAh_eq : Ah = A0 + chiFun x h := by
      dsimp only [A0, Ah]; rw [hshift, if_neg hxr]; ring
    have hchi_part : ∫ s in A0..(A0 + chiFun x h), fhFun W s (-κC * x) ≤
        2 * lamC * cχC * chiFun x h := by
      apply hchi_int A0
      intro hcp
      unfold chiFun at hcp; rw [if_neg hxr] at hcp
      have hpos : 0 < h - (BC - gC) * (x - rC) := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hcp; linarith
      have hx_hi : x < rC + κC / (BC - gC) := by
        have : (BC - gC) * (x - rC) < κC := by linarith [(abs_le.mp hh).2]
        have : x - rC < κC / (BC - gC) := by rw [lt_div_iff₀ hBg]; linarith
        linarith
      have hA0_val : A0 = BC * x - 1 / 2 + loC := by
        rw [hA0_eq]; congr 1; apply max_eq_right; nlinarith
      have hAh_val : A0 + chiFun x h = gC * x + h + loC := by
        unfold chiFun; rw [if_neg hxr, max_eq_right hpos.le, hA0_val]; linarith
      refine ⟨?_, ?_, lt_trans (by unfold rC; norm_num) hxr', ?_⟩
      · rw [hA0_val]; have hBpos : (0 : ℝ) < BC := by unfold BC; norm_num
        have : gC * rC + loC < BC * x - 1 / 2 + loC := by nlinarith only [hxr', hBr, hBpos]
        linarith [Ac_box_bounds.2.1]
      · rw [hAh_val]
        have hg : gC < 0 := gC_bounds.2.trans (by norm_num)
        have : gC * x + h + loC ≤ gC * rC + loC + κC := by nlinarith [(abs_le.mp hh).2]
        linarith [Ac_box_bounds.2.2.1]
      · have : rC + κC / (BC - gC) < 374 / 1000 := by unfold rC κC BC gC; norm_num
        linarith
    rw [hAh_eq]
    have hfh_eq : fhFun W x h = W x - 0 - cχC * chiFun x h := by
      unfold fhFun; rw [if_neg hxr]
    rw [hfh_eq]
    linarith only [hchi_part]

/-! ### Proposition 2B: `RstarFun P (bFun t) x ≤ rowOp (subEigen W P) x t 0` -/

/-- Exact support-triangle upper bound: `∫ s in Ioo a b, chiFun s h' ≤ h'^2 / (2 * (BC - gC))`. -/
lemma integral_chiFun_Ioo_le (a b h' : ℝ) :
    ∫ s in Ioo a b, chiFun s h' ≤ h' ^ 2 / (2 * (BC - gC)) := by
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  by_cases hh0 : 0 ≤ h'
  · set c : ℝ := rC + h' / (BC - gC)
    have hrc : rC ≤ c := by dsimp only [c]; linarith [div_nonneg hh0 hBg.le]
    let g : ℝ → ℝ := fun s => h' - (BC - gC) * (s - rC)
    have hg_int : IntegrableOn g (Ioo rC c) volume :=
      ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    have hzero : ∀ s ∈ Ioo a b, s ∉ Ioo rC c → chiFun s h' = 0 := by
      intro s _ hs
      unfold chiFun
      by_cases hsr : s ≤ rC
      · rw [if_pos hsr]; exact max_eq_left (by nlinarith)
      · rw [if_neg hsr]
        have hsc : c ≤ s := by
          by_contra hlt; push Not at hlt; exact hs ⟨lt_of_not_ge hsr, hlt⟩
        apply max_eq_left
        have : h' / (BC - gC) ≤ s - rC := by dsimp only [c] at hsc; linarith
        have := (div_le_iff₀ hBg).mp this
        linarith
    have hchi_eq_g : ∀ s ∈ Ioo rC c, chiFun s h' = g s := by
      intro s hs
      unfold chiFun g
      rw [if_neg (not_le_of_gt hs.1)]
      apply max_eq_right
      have : s - rC ≤ h' / (BC - gC) := by dsimp only [c] at hs; linarith [hs.2]
      have := (le_div_iff₀ hBg).mp this
      linarith
    have hinter_eq : ∫ s in Ioo a b, chiFun s h' = ∫ s in (Ioo a b ∩ Ioo rC c), g s := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator (measurableSet_Ioo.inter measurableSet_Ioo)]
      congr 1; ext s
      by_cases h1 : s ∈ Ioo a b
      · by_cases h2 : s ∈ Ioo rC c
        · simp [Set.indicator_of_mem, h1, h2, hchi_eq_g s h2]
        · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem, h2, hzero s h1 h2]
      · simp [Set.indicator_of_notMem, h1]
    have hle_tri : ∫ s in (Ioo a b ∩ Ioo rC c), g s ≤ ∫ s in Ioo rC c, g s := by
      apply setIntegral_mono_set hg_int
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [← hchi_eq_g s hs]; exact chiFun_nonneg s h'
      · exact Filter.Eventually.of_forall (fun _ h => h.2)
    have heval : ∫ s in Ioo rC c, g s = h' ^ 2 / (2 * (BC - gC)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrc]
      have h1 : ∫ s in rC..c, g s = (∫ _s in rC..c, h') - (BC - gC) * ∫ s in rC..c, (s - rC) := by
        dsimp only [g]
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            ((by fun_prop : Continuous fun s : ℝ => (BC - gC) * (s - rC)).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul]
      rw [h1, intervalIntegral.integral_const, smul_eq_mul, integral_sub_const_eq]
      dsimp only [c]; field_simp [hBg.ne']; ring
    linarith
  · have hhneg : h' < 0 := lt_of_not_ge hh0
    set c : ℝ := rC + h' / (BC - gC)
    have hcr : c ≤ rC := by dsimp only [c]; linarith [div_nonpos_of_nonpos_of_nonneg hhneg.le hBg.le]
    let g : ℝ → ℝ := fun s => (BC - gC) * (s - rC) - h'
    have hg_int : IntegrableOn g (Ioo c rC) volume :=
      (((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
    have hchi_eq_g : ∀ s ∈ Ioo c rC, chiFun s h' = g s := by
      intro s hs
      unfold chiFun g
      rw [if_pos hs.2.le]
      apply max_eq_right
      have : h' / (BC - gC) ≤ s - rC := by dsimp only [c] at hs; linarith [hs.1]
      have := (div_le_iff₀ hBg).mp this
      linarith
    have hzero_ae : ∀ᵐ s ∂volume, s ∈ Ioo a b → s ∉ Ioo c rC → chiFun s h' = 0 := by
      have hne : ∀ᵐ s ∂volume, s ≠ rC := by
        rw [ae_iff]; simp
      filter_upwards [hne] with s hsr _ hs
      unfold chiFun
      by_cases hle : s ≤ rC
      · rw [if_pos hle]
        have hlt : s < rC := lt_of_le_of_ne hle hsr
        have hsc : s ≤ c := by
          by_contra hgt; push Not at hgt; exact hs ⟨hgt, hlt⟩
        apply max_eq_left
        have : s - rC ≤ h' / (BC - gC) := by dsimp only [c] at hsc; linarith
        have := (le_div_iff₀ hBg).mp this
        linarith
      · rw [if_neg hle]; exact max_eq_left (by nlinarith)
    have hinter_eq : ∫ s in Ioo a b, chiFun s h' = ∫ s in (Ioo a b ∩ Ioo c rC), g s := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator (measurableSet_Ioo.inter measurableSet_Ioo)]
      apply integral_congr_ae
      filter_upwards [hzero_ae] with s hs0
      by_cases h1 : s ∈ Ioo a b
      · by_cases h2 : s ∈ Ioo c rC
        · simp [Set.indicator_of_mem, h1, h2, hchi_eq_g s h2]
        · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem, h2, hs0 h1 h2]
      · simp [Set.indicator_of_notMem, h1]
    have hle_tri : ∫ s in (Ioo a b ∩ Ioo c rC), g s ≤ ∫ s in Ioo c rC, g s := by
      apply setIntegral_mono_set hg_int
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [← hchi_eq_g s hs]; exact chiFun_nonneg s h'
      · exact Filter.Eventually.of_forall (fun _ h => h.2)
    have heval : ∫ s in Ioo c rC, g s = h' ^ 2 / (2 * (BC - gC)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcr]
      have h1 : ∫ s in c..rC, g s = (BC - gC) * (∫ s in c..rC, (s - rC)) - ∫ _s in c..rC, h' := by
        dsimp only [g]
        rw [intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun s : ℝ => (BC - gC) * (s - rC)).intervalIntegrable _ _)
            intervalIntegrable_const,
            intervalIntegral.integral_const_mul]
      rw [h1, intervalIntegral.integral_const, smul_eq_mul, integral_sub_const_eq]
      dsimp only [c]; field_simp [hBg.ne']; ring
    linarith

/-- Exact integral of `|s|` on `[a, rC]` (`a ≤ 0 ≤ rC`): `a^2 / 2 + rC^2 / 2`. -/
private lemma integral_abs_Ioo_neg_pos {a : ℝ} (ha : a ≤ 0) :
    ∫ s in Ioo a rC, |s| = a ^ 2 / 2 + rC ^ 2 / 2 := by
  have hr : 0 ≤ rC := by unfold rC; norm_num
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_trans ha hr)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_abs.intervalIntegrable a 0) (continuous_abs.intervalIntegrable 0 rC)]
  have h1 : ∫ s in a..0, |s| = a ^ 2 / 2 := by
    have hcongr : ∫ s in a..0, |s| = ∫ s in a..0, (-s) := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le ha] at hs; exact abs_of_nonpos hs.2
    rw [hcongr, intervalIntegral.integral_neg, show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow]
    ring
  have h2 : ∫ s in (0 : ℝ)..rC, |s| = rC ^ 2 / 2 := by
    have hcongr : ∫ s in (0 : ℝ)..rC, |s| = ∫ s in (0 : ℝ)..rC, s := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [Set.uIcc_of_le hr] at hs; exact abs_of_nonneg hs.1
    rw [hcongr, show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow]
    ring
  rw [h1, h2]

/-- Integral lower bound for one branch `∫ s in Ioo u v, fhFun W s h'` when `LC ≤ u ≤ v ≤ RC`,
`lo ≤ u` (`lo ≤ 0`), `u ≤ rC` or `u > rC`. -/
private lemma integral_fhFun_Ioo_ge {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {u v h' lo : ℝ} (hLC : LC ≤ lo) (hlo0 : lo ≤ 0) (hlo_u : lo ≤ u) (huv : u ≤ v) (hvR : v ≤ RC) :
    (P v - P u) - h' * (FFun P v - FFun P u) -
      h' ^ 2 * quadIntReal (min u rC) -
      εmC * κC * |h'| * (lo ^ 2 / 2 + rC ^ 2 / 2) -
      cχC * (h' ^ 2 / (2 * (BC - gC))) ≤
    ∫ s in Ioo u v, fhFun W s h' := by
  have huL : LC ≤ u := le_trans hLC hlo_u
  have hrL : LC ≤ rC := by unfold LC rC; norm_num
  have hu0 : LC ≤ min u rC ∧ min u rC ≤ rC := ⟨le_min huL hrL, min_le_right _ _⟩
  have hv0 : LC ≤ min v rC ∧ min v rC ≤ rC := ⟨le_min (le_trans huL huv) hrL, min_le_right _ _⟩
  have hmin_le : min u rC ≤ min v rC := min_le_min huv (le_refl _)
  -- Split `fhFun W s h' = W s - T_r(s) - cχC * chiFun s h'`
  let T_r : ℝ → ℝ := fun s =>
    if s ≤ rC then h' * SFun W s + (γ0C + γ1C * s) * h' ^ 2 + εmC * κC * |s * h'| else 0
  have hW_int : IntegrableOn W (Ioo u v) volume :=
    ((hW.W_cont.mono (Icc_subset_Icc huL hvR)).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hchi_int : IntegrableOn (fun s => cχC * chiFun s h') (Ioo u v) volume := by
    have hr_in : LC ≤ rC ∧ rC ≤ RC := by unfold LC rC RC; constructor <;> norm_num
    have h1 : IntegrableOn (fun s => cχC * chiFun s h') (Icc LC rC) volume := by
      have hc : ContinuousOn (fun s => cχC * max 0 ((BC - gC) * (s - rC) - h')) (Icc LC rC) :=
        (continuous_const.mul (continuous_const.max
          ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))).continuousOn
      exact hc.integrableOn_Icc.congr_fun (fun s hs => by dsimp only; unfold chiFun; rw [if_pos hs.2]) measurableSet_Icc
    have h2 : IntegrableOn (fun s => cχC * chiFun s h') (Ioc rC RC) volume := by
      have hc : ContinuousOn (fun s => cχC * max 0 (h' - (BC - gC) * (s - rC))) (Icc rC RC) :=
        (continuous_const.mul (continuous_const.max
          (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn
      exact ((hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs => by dsimp only; unfold chiFun; rw [if_neg (not_le_of_gt hs.1)]) measurableSet_Ioc
    have hall : IntegrableOn (fun s => cχC * chiFun s h') (Icc LC RC) volume := by
      rw [← Icc_union_Ioc_eq_Icc hr_in.1 hr_in.2]; exact h1.union h2
    exact hall.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc huL hvR))
  have hTr_int : IntegrableOn T_r (Ioo u v) volume := by
    have hfh := (integrableOn_fhFun hW h').mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc huL hvR))
    have heq : EqOn T_r (fun s => W s - cχC * chiFun s h' - fhFun W s h') (Ioo u v) := by
      intro s _; unfold fhFun T_r; ring
    exact ((hW_int.sub hchi_int).sub hfh).congr_fun (fun s hs => (heq hs).symm) measurableSet_Ioo
  have hsplit_main : ∫ s in Ioo u v, fhFun W s h' =
      (∫ s in Ioo u v, W s) - (∫ s in Ioo u v, T_r s) - cχC * (∫ s in Ioo u v, chiFun s h') := by
    have h1 : (fun s => fhFun W s h') = fun s => W s - T_r s - cχC * chiFun s h' := by
      ext s; unfold fhFun T_r; rfl
    have hWT : IntegrableOn (fun s => W s - T_r s) (Ioo u v) volume := hW_int.sub hTr_int
    rw [h1, integral_sub hWT hchi_int, integral_sub hW_int hTr_int, integral_const_mul]
  -- 1. `∫_Ioo u v W = P v - P u`
  have hI_W : ∫ s in Ioo u v, W s = P v - P u := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
    exact hW.integral_W u v huL (le_trans huv hvR) (le_trans huL huv) hvR
  -- 2. `∫_Ioo u v T_r = ∫_Ioo (min u rC) (min v rC) (h'*S + (γ0+γ1*s)*h'^2 + εm*κ*|s*h'|)`
  have hI_Tr : ∫ s in Ioo u v, T_r s =
      ∫ s in Ioo (min u rC) (min v rC), (h' * SFun W s + (γ0C + γ1C * s) * h' ^ 2 + εmC * κC * |s * h'|) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    have hne : ∀ᵐ s ∂volume, s ≠ rC := by rw [ae_iff]; simp
    filter_upwards [hne] with s hsr
    by_cases h1 : s ∈ Ioo u v
    · by_cases hle : s ≤ rC
      · have hlt : s < rC := lt_of_le_of_ne hle hsr
        have h2 : s ∈ Ioo (min u rC) (min v rC) := ⟨lt_of_le_of_lt (min_le_left _ _) h1.1, lt_min h1.2 hlt⟩
        simp [Set.indicator_of_mem, h1, h2, T_r, hle]
      · have h2 : s ∉ Ioo (min u rC) (min v rC) := fun hc => hle (le_trans hc.2.le (min_le_right _ _))
        simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, T_r, hle]
    · have h2 : s ∉ Ioo (min u rC) (min v rC) := by
        intro hc
        have hlt_r : s < rC := lt_of_lt_of_le hc.2 (min_le_right _ _)
        have hlt_v : s < v := lt_of_lt_of_le hc.2 (min_le_left _ _)
        have hgt_u : u < s := by
          rcases le_total u rC with hur | hur
          · rw [min_eq_left hur] at hc; exact hc.1
          · rw [min_eq_right hur] at hc; exact absurd hc.1 (not_lt.mpr hlt_r.le)
        exact h1 ⟨hgt_u, hlt_v⟩
      simp [Set.indicator_of_notMem, h1, h2]
  -- Split the 3 terms of `hI_Tr`
  have hS_cont : ContinuousOn (SFun W) (Icc (min u rC) (min v rC)) := by
    unfold SFun
    refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _
    · exact hW.W_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        (fun s hs => A_box_sub_Icc (gs_lo_in_A_box (le_trans hu0.1 hs.1) (le_trans hs.2 hv0.2)))
    · exact ((continuous_const.mul continuous_id).mul
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hS_i : IntegrableOn (fun s => h' * SFun W s) (Ioo (min u rC) (min v rC)) volume :=
    ((continuousOn_const.mul hS_cont).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hg_i : IntegrableOn (fun s => (γ0C + γ1C * s) * h' ^ 2) (Ioo (min u rC) (min v rC)) volume :=
    (((continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have he_i : IntegrableOn (fun s => εmC * κC * |s * h'|) (Ioo (min u rC) (min v rC)) volume :=
    ((continuous_const.mul (continuous_abs.comp (continuous_id.mul continuous_const))).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hTr_3 : ∫ s in Ioo u v, T_r s =
      h' * (FFun P v - FFun P u) +
      h' ^ 2 * (∫ s in Ioo (min u rC) (min v rC), (γ0C + γ1C * s)) +
      εmC * κC * |h'| * (∫ s in Ioo (min u rC) (min v rC), |s|) := by
    have hSg : IntegrableOn (fun s => h' * SFun W s + (γ0C + γ1C * s) * h' ^ 2) (Ioo (min u rC) (min v rC)) volume :=
      hS_i.add hg_i
    rw [hI_Tr, integral_add hSg he_i, integral_add hS_i hg_i, integral_const_mul]
    have hS_val : ∫ s in Ioo (min u rC) (min v rC), SFun W s = FFun P v - FFun P u := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hmin_le,
          integral_SFun_eq hW hu0.1 hu0.2 hv0.1 hv0.2]
      unfold FFun; simp [min_eq_left (min_le_right _ _)]
    have hg_val : ∫ s in Ioo (min u rC) (min v rC), (γ0C + γ1C * s) * h' ^ 2 =
        h' ^ 2 * ∫ s in Ioo (min u rC) (min v rC), (γ0C + γ1C * s) := by
      rw [← integral_const_mul]; congr 1; ext s; ring
    have he_val : ∫ s in Ioo (min u rC) (min v rC), εmC * κC * |s * h'| =
        εmC * κC * |h'| * ∫ s in Ioo (min u rC) (min v rC), |s| := by
      rw [← integral_const_mul]; congr 1; ext s; rw [abs_mul]; ring
    rw [hS_val, hg_val, he_val]
  -- Bound `∫_Ioo (min u rC) (min v rC) (γ0C + γ1C * s) ≤ quadIntReal (min u rC)`
  have hquad_le : ∫ s in Ioo (min u rC) (min v rC), (γ0C + γ1C * s) ≤ quadIntReal (min u rC) := by
    have hmono : ∫ s in Ioo (min u rC) (min v rC), (γ0C + γ1C * s) ≤ ∫ s in Ioo (min u rC) rC, (γ0C + γ1C * s) := by
      apply setIntegral_mono_set
        (((continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact gamma_nonneg hs.2.le
      · exact Filter.Eventually.of_forall (fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
    have heval : ∫ s in Ioo (min u rC) rC, (γ0C + γ1C * s) = quadIntReal (min u rC) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0.2,
          intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun s : ℝ => γ1C * s).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
          show (fun s : ℝ => s) = fun s => s ^ 1 by ext; simp, integral_pow]
      unfold quadIntReal; ring
    linarith
  -- Bound `∫_Ioo (min u rC) (min v rC) |s| ≤ lo^2 / 2 + rC^2 / 2`
  have habs_le_lo : ∫ s in Ioo (min u rC) (min v rC), |s| ≤ lo ^ 2 / 2 + rC ^ 2 / 2 := by
    have hmono : ∫ s in Ioo (min u rC) (min v rC), |s| ≤ ∫ s in Ioo lo rC, |s| := by
      apply setIntegral_mono_set ((continuous_abs.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      · filter_upwards with s; exact abs_nonneg s
      · exact Filter.Eventually.of_forall (fun s hs =>
          ⟨lt_of_le_of_lt (le_min hlo_u (le_trans hlo0 (by unfold rC; norm_num))) hs.1,
           lt_of_lt_of_le hs.2 (min_le_right _ _)⟩)
    rw [integral_abs_Ioo_neg_pos hlo0] at hmono
    exact hmono
  have hchi_le := integral_chiFun_Ioo_le u v h'
  have hcχ_nn : (0 : ℝ) ≤ cχC := by unfold cχC; norm_num
  have hε_nn : (0 : ℝ) ≤ εmC := by unfold εmC; norm_num
  have h1 : h' ^ 2 * (∫ s in Ioo (min u rC) (min v rC), (γ0C + γ1C * s)) ≤ h' ^ 2 * quadIntReal (min u rC) :=
    mul_le_mul_of_nonneg_left hquad_le (sq_nonneg h')
  have h2 : εmC * κC * |h'| * (∫ s in Ioo (min u rC) (min v rC), |s|) ≤
      εmC * κC * |h'| * (lo ^ 2 / 2 + rC ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left habs_le_lo (mul_nonneg (mul_nonneg hε_nn κC_pos.le) (abs_nonneg h'))
  have h3 : cχC * (∫ s in Ioo u v, chiFun s h') ≤ cχC * (h' ^ 2 / (2 * (BC - gC))) :=
    mul_le_mul_of_nonneg_left hchi_le hcχ_nn
  linarith

/-- **Proposition 2B (`h = 0` Lower Operator Bound):**
For every valid state `(x, t, σ, 0)` with `b(t) * x ≤ 1/2`:
`RstarFun P (bFun t) x ≤ rowOp (subEigen W P) x t 0`. -/
theorem prop2B_zero_h_bound {W P H J : ℝ → ℝ} (hW : WitnessHyp W P H J)
    {x t : ℝ} {σ : ℤ} (hv : validState x t σ 0) (hbx : bFun t * x ≤ 1 / 2) :
    RstarFun P (bFun t) x ≤ rowOp (subEigen W P) x t 0 := by
  have hbt := bFun_bounds hv.2.1 hv.2.2.1
  have hxb := validState_x_bounds hv
  set b := bFun t
  have ht0 : tNext x t = 0 := tNext_eq_zero_iff.mpr hbx
  have hh1 : hNext x t 1 = -κC * x := by unfold hNext; rw [if_pos ht0]; push_cast; ring
  have hh2 : hNext x t (-2) = 2 * κC * x := by unfold hNext; rw [if_pos ht0]; push_cast; ring
  have hsub1 : ∀ s, subEigen W P s 0 (-κC * x) = fhFun W s (-κC * x) := fun s => by
    unfold subEigen; rw [if_pos rfl]
  have hsub2 : ∀ s, subEigen W P s 0 (2 * κC * x) = fhFun W s (2 * κC * x) := fun s => by
    unfold subEigen; rw [if_pos rfl]
  have hedge := edgesReal_bounds hbt.1 hbt.2.1 hxb.1 hbx
  dsimp only [edgesReal] at hedge
  set A := max (gC * x) (b * x - 1 / 2) + loC
  set bgx := (b - gC) * x
  set U := A + 1 + min 0 bgx
  set D := -2 * A
  set E := D - 2 * min (1 / 2) (max 0 bgx)
  -- Match rowOp endpoints with `(A, U, D, E)`!
  have hp0 : pFun x t 0 = max 0 (uFun x t - 1 / 4) := by rw [pFun_eq_on_unmarked hbx]; simp
  have haL : xChildLow x t (pFun x t 0) = A := by
    rw [xChildLow_eq_on_unmarked hbx]; dsimp only [A, b]; simp
  have hbL : xChildLow x t (min (1 / 2 + pFun x t 0) (1 / 2 + uFun x t)) = U := by
    have hbg : 0 < b - gC := by linarith [hbt.1, gC_bounds.2]
    have hA_p : A = gC * x + 2 * pFun x t 0 - 1 / 3 := by rw [← haL]; unfold xChildLow; rw [ht0]; ring
    have hu_eq : 2 * uFun x t = bgx := by unfold uFun; dsimp only [bgx, b]; ring
    unfold xChildLow; rw [ht0]; dsimp only [U]
    by_cases hx0 : 0 ≤ x
    · have hbg_nn : 0 ≤ bgx := mul_nonneg hbg.le hx0
      have hp_le_u : pFun x t 0 ≤ uFun x t := by rw [hp0]; exact max_le (by linarith) (by linarith)
      rw [min_eq_left (by linarith), min_eq_left hbg_nn]; linarith
    · have hbg_np : bgx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbg.le (le_of_not_ge hx0)
      have hp_zero : pFun x t 0 = 0 := by rw [hp0]; exact max_eq_left (by linarith)
      rw [min_eq_right (by linarith), min_eq_right hbg_np]; linarith
  have hbH : xChildHigh x t (1 / 2 + pFun x t 0) = D := by
    have hA_p : A = gC * x + 2 * pFun x t 0 - 1 / 3 := by rw [← haL]; unfold xChildLow; rw [ht0]; ring
    unfold xChildHigh; rw [ht0]; dsimp only [D]; linarith
  have haH_eq_Ioo : Ioo (xChildHigh x t (min (3 / 4 + pFun x t 0) (1 / 2 + uFun x t))) D = Ioo E D := by
    have hbg : 0 < b - gC := by linarith [hbt.1, gC_bounds.2]
    have hp_ge : uFun x t - 1 / 4 ≤ pFun x t 0 := by rw [hp0]; exact le_max_right _ _
    have hmH : min (3 / 4 + pFun x t 0) (1 / 2 + uFun x t) = 1 / 2 + uFun x t := min_eq_right (by linarith)
    rw [hmH]
    have hD_u : D - xChildHigh x t (1 / 2 + uFun x t) = 4 * (uFun x t - pFun x t 0) := by
      rw [← hbH]; unfold xChildHigh; rw [ht0]; ring
    have hu_eq : 2 * uFun x t = bgx := by unfold uFun; dsimp only [bgx, b]; ring
    by_cases hx0 : 0 ≤ x
    · have hbg_nn : 0 ≤ bgx := mul_nonneg hbg.le hx0
      have hdiff : D - E = 4 * (uFun x t - pFun x t 0) := by
        dsimp only [E]; rw [max_eq_right hbg_nn]
        rcases le_total (uFun x t - 1 / 4) 0 with hu14 | hu14
        · rw [hp0, max_eq_left hu14, min_eq_right (by linarith)]; linarith
        · rw [hp0, max_eq_right hu14, min_eq_left (by linarith)]; ring
      have heq : xChildHigh x t (1 / 2 + uFun x t) = E := by linarith
      rw [heq]
    · have hle0 : x ≤ 0 := le_of_not_ge hx0
      have hED := hedge.2.2.2.2.2.2.2.2.1 hle0
      have hbg_np : bgx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbg.le hle0
      have hp_zero : pFun x t 0 = 0 := by rw [hp0]; exact max_eq_left (by linarith)
      have hgeD : D ≤ xChildHigh x t (1 / 2 + uFun x t) := by linarith
      rw [hED, Ioo_eq_empty (not_lt.mpr hgeD), Ioo_eq_empty (lt_irrefl D)]
  unfold rowOp; dsimp only
  rw [ht0, hh1, hh2, haL, hbL, hbH, haH_eq_Ioo]
  simp only [hsub1, hsub2]
  -- Apply `integral_fhFun_Ioo_ge` on Low branch `(A, U)` with `lo = LC`, `h' = -κC * x`
  have hLow := integral_fhFun_Ioo_ge hW (le_refl LC) (by unfold LC; norm_num)
    hedge.1.le hedge.2.1.le hedge.2.2.1.le (h' := -κC * x)
  have hAmin : min A rC = A := min_eq_left (by linarith [hedge.2.2.2.2.2.2.1, rC_bounds.1])
  rw [hAmin] at hLow
  have hBg : 0 < BC - gC := by unfold BC gC; norm_num
  have hLC2 : LC ^ 2 / 2 = 1 / 8 := by unfold LC; norm_num
  have hlo2 : loC ^ 2 / 2 = 1 / 18 := by unfold loC; norm_num
  have hε_nn : (0 : ℝ) ≤ εmC := by unfold εmC; norm_num
  have hkx_abs : |-κC * x| = κC * |x| := by rw [abs_mul, abs_neg, abs_of_pos κC_pos]
  have hkx_sq : (-κC * x) ^ 2 = κC ^ 2 * x ^ 2 := by ring
  rw [hLC2, hkx_abs, hkx_sq] at hLow
  -- Split on `0 < x` vs `x ≤ 0`!
  unfold RstarFun baseOpFun deltaOpFun; dsimp only [edgesReal]
  change (2 * (P U - P A) + (P D - P E)) / 4 +
      (κC * x * (FFun P U - FFun P A - FFun P rC + FFun P (min rC E)) / 2 -
        κC ^ 2 * ((quadIntReal A / 2 + quadIntReal (min rC E) + (if 0 < x then χPosC else χNegC)) * x ^ 2 + mMixC * |x|)) ≤ _
  by_cases hxpos : 0 < x
  · rw [if_pos hxpos]
    have hE_lo : loC ≤ E := hedge.2.2.2.2.2.2.2.2.2 hxpos.le
    have hHigh := integral_fhFun_Ioo_ge hW (by unfold LC loC; norm_num) (by unfold loC; norm_num)
      hE_lo hedge.2.2.2.2.1 hedge.2.2.2.2.2.1.le (h' := 2 * κC * x)
    have hD_r : rC ≤ D := by linarith [hedge.2.2.2.2.2.2.2.1, rC_bounds.2]
    have hFD : FFun P D = FFun P rC := by unfold FFun; rw [min_eq_right hD_r, min_self]
    have hEmin : min E rC = min rC E := min_comm E rC
    have h2kx_abs : |2 * κC * x| = 2 * κC * |x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos κC_pos]
    have h2kx_sq : (2 * κC * x) ^ 2 = 4 * κC ^ 2 * x ^ 2 := by ring
    rw [hFD, hEmin, hlo2, h2kx_abs, h2kx_sq] at hHigh
    have hchi_b := χPosC_bound
    have hmix_b := mMixC_bound
    have hchi_mul : (3 * cχC / (4 * (BC - gC))) * (κC ^ 2 * x ^ 2) ≤ χPosC * (κC ^ 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_right hchi_b (by positivity)
    have hmix_mul : εmC * ((13 : ℝ) / 144 + rC * rC / 2) * (κC ^ 2 * |x|) ≤ mMixC * (κC ^ 2 * |x|) :=
      mul_le_mul_of_nonneg_right hmix_b (by positivity)
    have halg_chi : (1 / 2) * (cχC * (κC ^ 2 * x ^ 2 / (2 * (BC - gC)))) +
        (1 / 4) * (cχC * (4 * κC ^ 2 * x ^ 2 / (2 * (BC - gC)))) =
        (3 * cχC / (4 * (BC - gC))) * (κC ^ 2 * x ^ 2) := by field_simp [hBg.ne']; ring
    have halg_mix : (1 / 2) * (εmC * κC * (κC * |x|) * (1 / 8 + rC ^ 2 / 2)) +
        (1 / 4) * (εmC * κC * (2 * κC * |x|) * (1 / 18 + rC ^ 2 / 2)) =
        εmC * ((13 : ℝ) / 144 + rC * rC / 2) * (κC ^ 2 * |x|) := by ring
    have hFE_eq : FFun P (min rC E) = FFun P E := by
      unfold FFun; rw [min_comm rC E, min_eq_left (min_le_right E rC)]
    rw [hFE_eq]
    linarith
  · rw [if_neg hxpos]
    have hxle : x ≤ 0 := le_of_not_gt hxpos
    have hED : E = D := hedge.2.2.2.2.2.2.2.2.1 hxle
    have hD_r : rC ≤ D := by linarith [hedge.2.2.2.2.2.2.2.1, rC_bounds.2]
    have hE0 : min rC E = rC := by rw [hED]; exact min_eq_left hD_r
    have hqE0 : quadIntReal (min rC E) = 0 := by rw [hE0]; unfold quadIntReal; ring
    rw [hED, Ioo_self, setIntegral_empty, mul_zero, add_zero, sub_self, add_zero, min_eq_left hD_r]
    rw [hE0] at hqE0
    rw [hqE0, add_zero]
    have hchi_b := χNegC_bound
    have hmix_b := mMixC_bound
    have hchi_mul : (cχC / (4 * (BC - gC))) * (κC ^ 2 * x ^ 2) ≤ χNegC * (κC ^ 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_right hchi_b (by positivity)
    have hmix_le : (1 / 2) * (1 / 8 + rC ^ 2 / 2) ≤ (13 : ℝ) / 144 + rC * rC / 2 := by
      have : 0 ≤ rC ^ 2 := sq_nonneg rC
      nlinarith
    have hmix_mul : (1 / 2) * (εmC * κC * (κC * |x|) * (1 / 8 + rC ^ 2 / 2)) ≤ mMixC * (κC ^ 2 * |x|) := by
      have h1 : εmC * ((1 / 2) * (1 / 8 + rC ^ 2 / 2)) ≤ mMixC :=
        le_trans (mul_le_mul_of_nonneg_left hmix_le hε_nn) hmix_b
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ κC ^ 2 * |x| by positivity)
      linarith
    have halg_chi : (1 / 2) * (cχC * (κC ^ 2 * x ^ 2 / (2 * (BC - gC)))) =
        (cχC / (4 * (BC - gC))) * (κC ^ 2 * x ^ 2) := by field_simp [hBg.ne']; ring
    linarith

end RowMemoryBehrend

