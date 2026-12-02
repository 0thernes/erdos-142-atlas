/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 5.15: Integer Rounding in the Leading Behrend Objective

If the objective is `a * d + b / d` and `b = a * t²`, then at `d = t` its value is `2 * a * t`.
In Proposition 5.15, `a = log 2`, `b = 2 * log N`, and `t = d*(N) = sqrt(2 * log N / log 2)`.
This file proves:
1. The exact real identity `rounding_loss`, half-step bound `nearest_loss_le`, and uniform
   epsilon estimate `nearest_loss_small` (general `a ≥ 0`, `t > 1/2`);
2. The explicit Behrend substitution `a = Real.log 2`, `t = behrendMin N`, proving
   `behrend_rounding_loss`, `behrend_nearest_tendsto_zero` (rounding penalty tends to `0`),
   `behrend_exp_factor_tendsto_one` (multiplicative factor tends to `1`), and the verified
   rational enclosure `0.1020148 < (log 2)^(3/2) / (4 * sqrt 2) < 0.1020149`.
-/

namespace BehrendRounding

open Filter Topology

noncomputable def objective (a t d : ℝ) : ℝ := a * d + a * t ^ 2 / d

theorem rounding_loss (a t δ : ℝ) (h : t + δ ≠ 0) :
    objective a t (t + δ) - 2 * a * t = a * δ ^ 2 / (t + δ) := by
  unfold objective
  field_simp
  ring

/-- A nearest integer differs by at most one half. This uniform upper bound
therefore applies to either choice at a tie. -/
theorem nearest_loss_le (a t δ : ℝ) (ha : 0 ≤ a) (ht : 1 / 2 < t)
    (hδ : |δ| ≤ 1 / 2) :
    objective a t (t + δ) - 2 * a * t ≤ (a / 4) / (t - 1 / 2) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hδ
  have hpos : 0 < t + δ := by linarith
  have hden : 0 < t - 1 / 2 := by linarith
  have hsq : δ ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 + δ) (by linarith : 0 ≤ 1 / 2 - δ)]
  rw [rounding_loss a t δ hpos.ne']
  apply (div_le_div_iff₀ hpos hden).2
  calc
    a * δ ^ 2 * (t - 1 / 2) ≤ (a / 4) * (t - 1 / 2) := by
      apply mul_le_mul_of_nonneg_right _ hden.le
      linarith [mul_le_mul_of_nonneg_left hsq ha]
    _ ≤ (a / 4) * (t + δ) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- Explicit uniform epsilon estimate as the continuous minimizer tends to infinity. -/
theorem nearest_loss_small (a t δ ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε)
    (ht : 1 / 2 + (a / 4) / ε < t) (hδ : |δ| ≤ 1 / 2) :
    0 ≤ objective a t (t + δ) - 2 * a * t ∧
      objective a t (t + δ) - 2 * a * t < ε := by
  have hq : 0 ≤ (a / 4) / ε := div_nonneg (by linarith) hε.le
  have hbase : 1 / 2 < t := by linarith
  have hpos : 0 < t + δ := by linarith [(abs_le.mp hδ).1]
  constructor
  · rw [rounding_loss a t δ hpos.ne']
    exact div_nonneg (mul_nonneg ha (sq_nonneg _)) hpos.le
  · apply (nearest_loss_le a t δ ha hbase hδ).trans_lt
    apply (div_lt_iff₀ (by linarith : 0 < t - 1 / 2)).2
    have h := (div_lt_iff₀ hε).1 (show (a / 4) / ε < t - 1 / 2 by linarith)
    simpa [mul_comm] using h

/-! ### Explicit Substitution of the Behrend Minimizer (`a = log 2`, `b = 2 log N`) -/

noncomputable def behrendObjective (N : ℕ) (d : ℝ) : ℝ :=
  d * Real.log 2 + 2 * Real.log (N : ℝ) / d

noncomputable def behrendMin (N : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)

theorem behrendMin_pos {N : ℕ} (hN : 2 ≤ N) : 0 < behrendMin N := by
  have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact Real.sqrt_pos.mpr (div_pos (by positivity) hlog2)

theorem behrendObjective_eq_objective {N : ℕ} (hN : 2 ≤ N) (d : ℝ) :
    behrendObjective N d = objective (Real.log 2) (behrendMin N) d := by
  have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := (Real.log_pos h1).le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold behrendObjective objective behrendMin
  rw [Real.sq_sqrt (div_nonneg (by positivity) hlog2.le)]
  field_simp [hlog2.ne']

theorem behrendMin_val {N : ℕ} (hN : 2 ≤ N) :
    behrendObjective N (behrendMin N) = 2 * Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ)) := by
  have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < behrendMin N := behrendMin_pos hN
  rw [behrendObjective_eq_objective hN]
  have h0 := rounding_loss (Real.log 2) (behrendMin N) 0 (by simpa using hpos.ne')
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
             zero_div, sub_eq_zero] at h0
  rw [h0]
  unfold behrendMin
  have hsq : Real.log 2 * Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) =
      Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ)) := by
    calc Real.log 2 * Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)
        = Real.sqrt ((Real.log 2) ^ 2) * Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) := by
            rw [Real.sqrt_sq hlog2.le]
      _ = Real.sqrt ((Real.log 2) ^ 2 * (2 * Real.log (N : ℝ) / Real.log 2)) := by
            rw [← Real.sqrt_mul (sq_nonneg (Real.log 2))]
      _ = Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ)) := by
            congr 1; field_simp [hlog2.ne']
  linarith

theorem behrend_rounding_loss {N : ℕ} (hN : 2 ≤ N) (δ : ℝ)
    (hpos : behrendMin N + δ ≠ 0) :
    behrendObjective N (behrendMin N + δ) - behrendObjective N (behrendMin N) =
      Real.log 2 * δ ^ 2 / (behrendMin N + δ) := by
  have ht : 0 < behrendMin N := behrendMin_pos hN
  rw [behrendObjective_eq_objective hN, behrendObjective_eq_objective hN]
  have h0 := rounding_loss (Real.log 2) (behrendMin N) 0 (by simpa using ht.ne')
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
             zero_div, sub_eq_zero] at h0
  rw [h0]
  exact rounding_loss (Real.log 2) (behrendMin N) δ hpos

theorem tendsto_behrendMin_atTop : Tendsto behrendMin atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun N : ℕ => (2 / Real.log 2) * Real.log (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos (by norm_num) hlog2) hlogN
  have harg : (fun N : ℕ => Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)) =
      (fun N : ℕ => Real.sqrt ((2 / Real.log 2) * Real.log (N : ℝ))) := by
    funext N; congr 1; ring
  change Tendsto (fun N : ℕ => Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)) atTop atTop
  rw [harg]
  exact Filter.tendsto_atTop_atTop.mpr fun b => by
    have hbig := (Filter.tendsto_atTop_atTop.mp hscaled) (max b 0 ^ 2)
    obtain ⟨N0, hN0⟩ := hbig
    refine ⟨N0, fun N hN => ?_⟩
    have h1 := hN0 N hN
    have h2 : max b 0 ≤ Real.sqrt ((2 / Real.log 2) * Real.log (N : ℝ)) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt h1
    exact le_trans (le_max_left b 0) h2

/-- **Proposition 5.15 Asymptotic Limit:** For any sequence of rounded dimensions `d N` within `1/2`
of the continuous minimizer `d*(N) = sqrt(2 log N / log 2)`, the rounding penalty in the leading
Behrend objective tends to `0`. -/
theorem behrend_nearest_tendsto_zero (d : ℕ → ℝ)
    (hnear : ∀ᶠ N in atTop, |d N - behrendMin N| ≤ 1 / 2) :
    Tendsto (fun N => behrendObjective N (d N) - behrendObjective N (behrendMin N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hbig : ∀ᶠ N in atTop, 1 / 2 + (Real.log 2 / 4) / ε < behrendMin N :=
    tendsto_behrendMin_atTop.eventually_gt_atTop _
  have hev : ∀ᶠ N in atTop,
      2 ≤ N ∧ |d N - behrendMin N| ≤ 1 / 2 ∧
        1 / 2 + (Real.log 2 / 4) / ε < behrendMin N := by
    filter_upwards [eventually_ge_atTop 2, hnear, hbig] with N h2 hn hb
    exact ⟨h2, hn, hb⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h2, hδ, ht⟩ := hN0 N hN
  have hsmall := nearest_loss_small (Real.log 2) (behrendMin N) (d N - behrendMin N) ε hlog2 hε ht hδ
  have hsum : behrendMin N + (d N - behrendMin N) = d N := by ring
  rw [hsum] at hsmall
  have hval : behrendObjective N (behrendMin N) = 2 * Real.log 2 * behrendMin N := by
    rw [behrendObjective_eq_objective h2]
    have htpos : 0 < behrendMin N := behrendMin_pos h2
    have h0 := rounding_loss (Real.log 2) (behrendMin N) 0 (by simpa using htpos.ne')
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
               zero_div, sub_eq_zero] at h0
    exact h0
  rw [behrendObjective_eq_objective h2, hval]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsmall.1]
  exact hsmall.2

/-- The multiplicative factor `exp(g(d_N) - g(d*_N))` tends to `1`. -/
theorem behrend_exp_factor_tendsto_one (d : ℕ → ℝ)
    (hnear : ∀ᶠ N in atTop, |d N - behrendMin N| ≤ 1 / 2) :
    Tendsto (fun N => Real.exp (behrendObjective N (d N) - behrendObjective N (behrendMin N)))
      atTop (𝓝 1) := by
  have hcomp := (Real.continuous_exp.tendsto 0).comp (behrend_nearest_tendsto_zero d hnear)
  simpa only [Function.comp_def, Real.exp_zero] using hcomp

/-- Certified numerical enclosure of the leading rounding-loss coefficient
`c = (log 2)^(3/2) / (4 * sqrt 2) ≈ 0.102014805`: strictly inside `(0.1020148, 0.1020149)`. -/
theorem behrend_rounding_coeff_bounds :
    (1020148 / 10000000 : ℝ) < (Real.log 2 * Real.sqrt (Real.log 2)) / (4 * Real.sqrt 2) ∧
    (Real.log 2 * Real.sqrt (Real.log 2)) / (4 * Real.sqrt 2) < (1020149 / 10000000 : ℝ) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have hden : 0 < 4 * Real.sqrt 2 := by positivity
  have hnum_pos : 0 < Real.log 2 * Real.sqrt (Real.log 2) := by positivity
  have hsq_eq : ((Real.log 2 * Real.sqrt (Real.log 2)) / (4 * Real.sqrt 2)) ^ 2 =
      (Real.log 2) ^ 3 / 32 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hlog2.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  constructor
  · have h1 : ((1020148 / 10000000 : ℝ)) ^ 2 < (Real.log 2) ^ 3 / 32 := by
      have hcube : (0.6931471803 : ℝ) ^ 3 < (Real.log 2) ^ 3 :=
        pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
      linarith [show ((1020148 / 10000000 : ℝ)) ^ 2 < (0.6931471803 : ℝ) ^ 3 / 32 by norm_num]
    rw [← hsq_eq] at h1
    nlinarith [div_pos hnum_pos hden]
  · have h2 : (Real.log 2) ^ 3 / 32 < ((1020149 / 10000000 : ℝ)) ^ 2 := by
      have hcube : (Real.log 2) ^ 3 < (0.6931471808 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hhi hlog2.le (by norm_num)
      linarith [show (0.6931471808 : ℝ) ^ 3 / 32 < ((1020149 / 10000000 : ℝ)) ^ 2 by norm_num]
    rw [← hsq_eq] at h2
    nlinarith [div_pos hnum_pos hden]

end BehrendRounding

#print axioms BehrendRounding.rounding_loss
#print axioms BehrendRounding.nearest_loss_le
#print axioms BehrendRounding.nearest_loss_small
#print axioms BehrendRounding.behrend_rounding_loss
#print axioms BehrendRounding.behrend_nearest_tendsto_zero
#print axioms BehrendRounding.behrend_exp_factor_tendsto_one
#print axioms BehrendRounding.behrend_rounding_coeff_bounds
