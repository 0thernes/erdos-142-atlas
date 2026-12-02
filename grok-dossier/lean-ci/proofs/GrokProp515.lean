/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokProp515.lean : Complete Mathlib proof of P1 Proposition 5.15 (integer rounding in the
leading Behrend objective `g(d) = d * log 2 + 2 * log N / d` around `d*(N) = sqrt(2 log N / log 2)`):
* `behrendObj_eq_objective`, `behrendObj_at_dStar`: exact substitution `a = log 2`, `t = d*(N)`
  into `BehrendRounding.objective`, with `g(d*(N)) = 2 * sqrt(2 * log 2 * log N)`.
* `prop5_15_identity`: exact rounding penalty `g(d* + δ) - g(d*) = log 2 * δ^2 / (d* + δ)`.
* `prop5_15_nearest_bound`: uniform nearest-integer bound (`|δ| ≤ 1/2`) for every `N ≥ 2`:
  `0 ≤ g(d* + δ) - g(d*) ≤ log 2 / (4 * (d* - 1/2))`.
* `prop5_15_asymptotic_ratio`, `prop5_15_bound_tendsto_zero`, `prop5_15_exp_tendsto_one`:
  asymptotic equivalence to `(log 2)^(3/2) / (4 * sqrt(2 * log N))`, convergence to `0`, and
  multiplicative factor `exp(g(d* + δ(N)) - g(d*)) → 1`.
* `prop5_15_coeff_bracket`: rigorous decimal bracket
  `0.102014 < (log 2)^(3/2) / (4 * sqrt 2) < 0.102015`.

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import BehrendRounding
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Topology

namespace GrokProp515

/-- Leading log-loss of Behrend's construction as a function of dimension `d`. -/
noncomputable def behrendObj (N : ℕ) (d : ℝ) : ℝ :=
  d * Real.log 2 + 2 * Real.log (N : ℝ) / d

/-- Continuous minimizer `d*(N) = sqrt(2 * log N / log 2)` of `behrendObj N`. -/
noncomputable def dStar (N : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

private lemma log_nat_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < N by omega))

theorem dStar_sq {N : ℕ} (hN : 2 ≤ N) :
    (dStar N) ^ 2 = 2 * Real.log (N : ℝ) / Real.log 2 := by
  unfold dStar
  exact Real.sq_sqrt (div_nonneg (by linarith [log_nat_pos hN]) log_two_pos.le)

theorem dStar_pos {N : ℕ} (hN : 2 ≤ N) : 0 < dStar N := by
  unfold dStar
  exact Real.sqrt_pos.mpr (div_pos (by linarith [log_nat_pos hN]) log_two_pos)

/-- For every `N ≥ 2`, `2 * log N / log 2 ≥ 2 > 1/4`, hence `1/2 < d*(N)`. -/
theorem dStar_gt_half {N : ℕ} (hN : 2 ≤ N) : (1 / 2 : ℝ) < dStar N := by
  have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hratio : (2 : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    linarith
  have hlt : ((1 / 2 : ℝ)) ^ 2 < 2 * Real.log (N : ℝ) / Real.log 2 := by linarith
  exact Real.lt_sqrt_of_sq_lt hlt

/-- Substitution `a = log 2`, `t = d*(N)` identifies `behrendObj N d` with
`BehrendRounding.objective (Real.log 2) (dStar N) d`. -/
theorem behrendObj_eq_objective {N : ℕ} (hN : 2 ≤ N) (d : ℝ) :
    behrendObj N d = BehrendRounding.objective (Real.log 2) (dStar N) d := by
  unfold behrendObj BehrendRounding.objective
  rw [dStar_sq hN]
  have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  have hmul : Real.log 2 * (2 * Real.log (N : ℝ) / Real.log 2) = 2 * Real.log (N : ℝ) := by
    field_simp [hlog2]
  rw [hmul, mul_comm d (Real.log 2)]

/-- Value at the continuous minimizer in `2 * log 2 * d*(N)` form. -/
theorem behrendObj_at_dStar_eq_two_mul {N : ℕ} (hN : 2 ≤ N) :
    behrendObj N (dStar N) = 2 * Real.log 2 * dStar N := by
  rw [behrendObj_eq_objective hN (dStar N)]
  unfold BehrendRounding.objective
  have hd : dStar N ≠ 0 := (dStar_pos hN).ne'
  field_simp [hd]
  ring

/-- Value at the continuous minimizer: `g(d*(N)) = 2 * sqrt(2 * log 2 * log N)`. -/
theorem behrendObj_at_dStar {N : ℕ} (hN : 2 ≤ N) :
    behrendObj N (dStar N) = 2 * Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ)) := by
  rw [behrendObj_at_dStar_eq_two_mul hN]
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hlogN : 0 < Real.log (N : ℝ) := log_nat_pos hN
  have hsq : (Real.log 2 * dStar N) ^ 2 = (Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ))) ^ 2 := by
    rw [mul_pow, dStar_sq hN, Real.sq_sqrt (by positivity)]
    field_simp [hlog2.ne']
  have hnonneg1 : 0 ≤ Real.log 2 * dStar N := mul_nonneg hlog2.le (dStar_pos hN).le
  have hnonneg2 : 0 ≤ Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ)) := Real.sqrt_nonneg _
  have heq : Real.log 2 * dStar N = Real.sqrt (2 * Real.log 2 * Real.log (N : ℝ)) :=
    (sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq
  linarith

/-- **P1 Proposition 5.15 (exact rounding identity):** for `N ≥ 2` and `d*(N) + δ > 0`,
`g(d*(N) + δ) - g(d*(N)) = log 2 * δ^2 / (d*(N) + δ)`. -/
theorem prop5_15_identity {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hpos : 0 < dStar N + δ) :
    behrendObj N (dStar N + δ) - behrendObj N (dStar N) =
      Real.log 2 * δ ^ 2 / (dStar N + δ) := by
  rw [behrendObj_eq_objective hN (dStar N + δ), behrendObj_at_dStar_eq_two_mul hN]
  exact BehrendRounding.rounding_loss (Real.log 2) (dStar N) δ hpos.ne'

/-- **P1 Proposition 5.15 (nearest-integer bound):** for every `N ≥ 2` and every `|δ| ≤ 1/2`,
`0 ≤ g(d*(N) + δ) - g(d*(N)) ≤ log 2 / (4 * (d*(N) - 1/2))`. -/
theorem prop5_15_nearest_bound {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    0 ≤ behrendObj N (dStar N + δ) - behrendObj N (dStar N) ∧
      behrendObj N (dStar N + δ) - behrendObj N (dStar N) ≤
        Real.log 2 / (4 * (dStar N - 1 / 2)) := by
  have ht : (1 / 2 : ℝ) < dStar N := dStar_gt_half hN
  have hpos : 0 < dStar N + δ := by linarith [(abs_le.mp hδ).1]
  constructor
  · rw [prop5_15_identity hN hpos]
    exact div_nonneg (mul_nonneg log_two_pos.le (sq_nonneg δ)) hpos.le
  · rw [behrendObj_eq_objective hN (dStar N + δ), behrendObj_at_dStar_eq_two_mul hN]
    have hle := BehrendRounding.nearest_loss_le (Real.log 2) (dStar N) δ log_two_pos.le ht hδ
    simpa [div_div] using hle

/-- `d*(N) → +∞` as `N → ∞`. -/
theorem tendsto_dStar_atTop : Tendsto dStar atTop atTop := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ => (2 / Real.log 2) * Real.log (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos (by norm_num) log_two_pos) hL
  have hinner : Tendsto (fun N : ℕ => 2 * Real.log (N : ℝ) / Real.log 2) atTop atTop := by
    refine hmul.congr fun N => ?_
    ring
  exact Real.tendsto_sqrt_atTop.comp hinner

private lemma log_two_rpow_three_halves :
    (Real.log 2) ^ (3 / 2 : ℝ) = Real.log 2 * Real.sqrt (Real.log 2) := by
  have hpos : 0 < Real.log 2 := log_two_pos
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- **P1 Proposition 5.15 (asymptotic ratio):** as `N → ∞`, the nearest-integer upper bound
`log 2 / (4 * (d*(N) - 1/2))` is asymptotic to `(log 2)^(3/2) / (4 * sqrt(2 * log N))`. -/
theorem prop5_15_asymptotic_ratio :
    Tendsto (fun N : ℕ =>
      (Real.log 2 / (4 * (dStar N - 1 / 2))) /
        ((Real.log 2) ^ (3 / 2 : ℝ) / (4 * Real.sqrt (2 * Real.log (N : ℝ)))))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (dStar N)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_dStar_atTop).const_mul (1 / 2 : ℝ)
  have hden : Tendsto (fun N : ℕ => 1 - (1 / 2 : ℝ) * (dStar N)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have htarget : Tendsto (fun N : ℕ => (1 - (1 / 2 : ℝ) * (dStar N)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  refine htarget.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hlogN : 0 < Real.log (N : ℝ) := log_nat_pos hN
  have hd : 0 < dStar N := dStar_pos hN
  have hdh : 0 < dStar N - 1 / 2 := by linarith [dStar_gt_half hN]
  have hsq2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hsqN : 0 < Real.sqrt (2 * Real.log (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hd_mul : dStar N * Real.sqrt (Real.log 2) = Real.sqrt (2 * Real.log (N : ℝ)) := by
    unfold dStar
    rw [Real.sqrt_div (by linarith), div_mul_cancel₀ _ hsq2.ne']
  rw [log_two_rpow_three_halves, ← hd_mul]
  have h1 : (1 - (1 / 2 : ℝ) * (dStar N)⁻¹) ≠ 0 := by
    have : 1 - (1 / 2 : ℝ) * (dStar N)⁻¹ = (dStar N - 1 / 2) / dStar N := by
      field_simp [hd.ne']
    rw [this]
    exact div_ne_zero hdh.ne' hd.ne'
  field_simp [hlog2.ne', hsq2.ne', hd.ne', hdh.ne', h1]

/-- **P1 Proposition 5.15 (vanishing penalty):** the uniform nearest-integer rounding bound
tends to `0` as `N → ∞`. -/
theorem prop5_15_bound_tendsto_zero :
    Tendsto (fun N : ℕ => Real.log 2 / (4 * (dStar N - 1 / 2))) atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ => dStar N - 1 / 2) atTop atTop :=
    tendsto_dStar_atTop.atTop_add tendsto_const_nhds
  have h4 : Tendsto (fun N : ℕ => 4 * (dStar N - 1 / 2)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hsub
  have hinv : Tendsto (fun N : ℕ => (4 * (dStar N - 1 / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h4
  have hmul : Tendsto (fun N : ℕ => Real.log 2 * (4 * (dStar N - 1 / 2))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (Real.log 2)
  exact hmul.congr fun N => by ring

/-- **P1 Proposition 5.15 (multiplicative factor tends to 1):** for any rounding sequence `δ`
with eventually `|δ(N)| ≤ 1/2`, `exp(g(d*(N) + δ(N)) - g(d*(N))) → 1` as `N → ∞`. -/
theorem prop5_15_exp_tendsto_one (δ : ℕ → ℝ) (hδ : ∀ᶠ N : ℕ in atTop, |δ N| ≤ 1 / 2) :
    Tendsto (fun N : ℕ => Real.exp (behrendObj N (dStar N + δ N) - behrendObj N (dStar N)))
      atTop (𝓝 1) := by
  have hzero :
      Tendsto (fun N : ℕ => behrendObj N (dStar N + δ N) - behrendObj N (dStar N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds prop5_15_bound_tendsto_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hδ] with N hN hδN
      exact (prop5_15_nearest_bound hN hδN).1
    · filter_upwards [eventually_ge_atTop 2, hδ] with N hN hδN
      exact (prop5_15_nearest_bound hN hδN).2
  have hexp :
      Tendsto (fun N : ℕ => Real.exp (behrendObj N (dStar N + δ N) - behrendObj N (dStar N)))
        atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hzero
  simpa only [Real.exp_zero] using hexp

/-- **P1 Proposition 5.15 (numerical coefficient bracket):**
`0.102014 < (log 2)^(3/2) / (4 * sqrt 2) < 0.102015`. -/
theorem prop5_15_coeff_bracket :
    (0.102014 : ℝ) < (Real.log 2) ^ (3 / 2 : ℝ) / (4 * Real.sqrt 2) ∧
      (Real.log 2) ^ (3 / 2 : ℝ) / (4 * Real.sqrt 2) < 0.102015 := by
  set c : ℝ := (Real.log 2) ^ (3 / 2 : ℝ) / (4 * Real.sqrt 2)
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [log_two_rpow_three_halves]
    positivity
  have hcsq : c ^ 2 = (Real.log 2) ^ 3 / 32 := by
    dsimp only [c]
    rw [log_two_rpow_three_halves, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hlog2.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hcub_lo : (0.6931471803 : ℝ) ^ 3 < (Real.log 2) ^ 3 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have hcub_hi : (Real.log 2) ^ 3 < (0.6931471808 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hhi hlog2.le (by norm_num)
  have hsq_lo : (0.102014 : ℝ) ^ 2 < c ^ 2 := by
    rw [hcsq]
    have hnum : (0.102014 : ℝ) ^ 2 * 32 < (0.6931471803 : ℝ) ^ 3 := by norm_num
    linarith
  have hsq_hi : c ^ 2 < (0.102015 : ℝ) ^ 2 := by
    rw [hcsq]
    have hnum : (0.6931471808 : ℝ) ^ 3 < (0.102015 : ℝ) ^ 2 * 32 := by norm_num
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

end GrokProp515

#print axioms GrokProp515.behrendObj_eq_objective
#print axioms GrokProp515.behrendObj_at_dStar
#print axioms GrokProp515.prop5_15_identity
#print axioms GrokProp515.prop5_15_nearest_bound
#print axioms GrokProp515.prop5_15_asymptotic_ratio
#print axioms GrokProp515.prop5_15_bound_tendsto_zero
#print axioms GrokProp515.prop5_15_exp_tendsto_one
#print axioms GrokProp515.prop5_15_coeff_bracket
