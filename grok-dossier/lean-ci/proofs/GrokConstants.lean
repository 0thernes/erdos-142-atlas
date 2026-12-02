/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokConstants.lean : Rigorous kernel-checked proof of P1 Table B lower-bound constant conversions,
strict ordering chain, and Erratum E10 separation:
* `base2_nat_conversion`: exact base-2 to natural-log identity and decimal bracket
  `1.2011 < 1 / sqrt(log 2) < 1.2012`.
* `cElsholtzRothFromBase2_lt_bound`: Elsholtz–Roth base-2 bound `2.60685 * sqrt(log 2) < 2.17035`.
* `strict_constant_chain`:
  `cElsholtzRothBound < c555teryNat < cStrjkerNat < cEHPSNat < cBehrendNat`.
* `erratum_E10_separation`: proves `2.2190 < c555teryNat < 2.2191` and `2.2200 < cEHPSNat < 2.2201`,
  rigorously separating 555tery (`≈ 2.219010`) from EHPS (`≈ 2.220039`) and closing Erratum E10.
* `cBehrendNat_bracket` and `cBehrendBase2_bracket`: `2.3548 < cBehrendNat < 2.3549` and
  `2.8284 < cBehrendBase2 < 2.8285`.

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import Mathlib.Analysis.Complex.ExponentialBounds

namespace GrokConstants

/-- Classical Behrend (1946) natural-log constant `2 * sqrt(2 * log 2) ≈ 2.354820`. -/
noncomputable def cBehrendNat : ℝ := 2 * Real.sqrt (2 * Real.log 2)

/-- Classical Behrend (1946) base-2 constant `2 * sqrt 2 ≈ 2.828427`. -/
noncomputable def cBehrendBase2 : ℝ := 2 * Real.sqrt 2

/-- EHPS (2024) natural-log constant `2 * sqrt(log(24/7)) ≈ 2.220039`. -/
noncomputable def cEHPSNat : ℝ := 2 * Real.sqrt (Real.log (24 / 7))

/-- EHPS (2024) base-2 constant `2 * sqrt(log(24/7) / log 2) ≈ 2.666539`. -/
noncomputable def cEHPSBase2 : ℝ := 2 * Real.sqrt (Real.log (24 / 7) / Real.log 2)

/-- Strjker (2026) exact rational volume parameter `μ`. -/
noncomputable def muStrjker : ℝ :=
  44111015246018168349116613089 / 518400000000000000000000000000

/-- Strjker (2026) natural-log constant `sqrt(2 * log(1 / μ)) ≈ 2.219927`. -/
noncomputable def cStrjkerNat : ℝ := Real.sqrt (2 * Real.log (1 / muStrjker))

/-- 555tery (2026) natural-log constant `2 * sqrt(log(250/73)) ≈ 2.219010`. -/
noncomputable def c555teryNat : ℝ := 2 * Real.sqrt (Real.log (250 / 73))

/-- 555tery (2026) base-2 constant `2 * sqrt(log(250/73) / log 2) ≈ 2.665303`. -/
noncomputable def c555teryBase2 : ℝ := 2 * Real.sqrt (Real.log (250 / 73) / Real.log 2)

/-- Printed Elsholtz–Roth (2026) natural-log upper bound `2.17035`. -/
noncomputable def cElsholtzRothBound : ℝ := 217035 / 100000

/-- Elsholtz–Roth (2026) natural-log bound converted from base-2 bound `2.60685`. -/
noncomputable def cElsholtzRothFromBase2 : ℝ := (260685 / 100000) * Real.sqrt (Real.log 2)

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

/-- **Base-2 to natural-log conversion identity and numerical factor bracket:**
for every `x ≥ 1`, `2 * sqrt(log x / log 2) = (1 / sqrt(log 2)) * (2 * sqrt(log x))`,
and `1.2011 < 1 / sqrt(log 2) < 1.2012`. -/
theorem base2_nat_conversion :
    (∀ x : ℝ, 1 ≤ x →
      2 * Real.sqrt (Real.log x / Real.log 2) =
        (1 / Real.sqrt (Real.log 2)) * (2 * Real.sqrt (Real.log x))) ∧
    ((1.2011 : ℝ) < 1 / Real.sqrt (Real.log 2) ∧ 1 / Real.sqrt (Real.log 2) < 1.2012) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hsq2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Real.sqrt_div (Real.log_nonneg hx)]
    ring
  · have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    rw [lt_div_iff₀ hsq2]
    have hsq : ((1.2011 : ℝ) * Real.sqrt (Real.log 2)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog2.le]
      nlinarith
    nlinarith
  · have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [div_lt_iff₀ hsq2]
    have hsq : (1 : ℝ) ^ 2 < ((1.2012 : ℝ) * Real.sqrt (Real.log 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog2.le]
      nlinarith
    nlinarith

/-- Elsholtz–Roth base-2 bound converts strictly below the printed natural-log bound `2.17035`. -/
theorem cElsholtzRothFromBase2_lt_bound : cElsholtzRothFromBase2 < cElsholtzRothBound := by
  unfold cElsholtzRothFromBase2 cElsholtzRothBound
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpos : 0 ≤ (260685 / 100000 : ℝ) * Real.sqrt (Real.log 2) := by positivity
  have hsq : ((260685 / 100000 : ℝ) * Real.sqrt (Real.log 2)) ^ 2 < (217035 / 100000 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog2.le]
    nlinarith
  nlinarith

/-- Rigorous bracket for `log(250/73)` via `250/73 = 4 * (1 - 21/146)` and the degree-6 log series. -/
theorem log_250_div_73_bracket :
    (1.23099025 : ℝ) < Real.log (250 / 73) ∧ Real.log (250 / 73) < 1.2311012025 := by
  have hdecomp : Real.log (250 / 73 : ℝ) = 2 * Real.log 2 + Real.log (1 - (21 / 146 : ℝ)) := by
    have heq : (250 / 73 : ℝ) = 4 * (1 - 21 / 146) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq]
  have hser := Real.abs_log_sub_add_sum_range_le (x := (21 / 146 : ℝ)) (by norm_num) 6
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 21 / 146)] at hser
  have hsum_val :
      (∑ i ∈ Finset.range 6, (21 / 146 : ℝ) ^ (i + 1) / (i + 1)) =
        (21 / 146 : ℝ) + (21 / 146) ^ 2 / 2 + (21 / 146) ^ 3 / 3 +
        (21 / 146) ^ 4 / 4 + (21 / 146) ^ 5 / 5 + (21 / 146) ^ 6 / 6 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum_val] at hser
  have hbounds := abs_le.mp hser
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hnum_lo :
      (1.23099025 : ℝ) < 2 * 0.6931471803 -
        ((21 / 146 : ℝ) + (21 / 146) ^ 2 / 2 + (21 / 146) ^ 3 / 3 +
         (21 / 146) ^ 4 / 4 + (21 / 146) ^ 5 / 5 + (21 / 146) ^ 6 / 6) -
        (21 / 146 : ℝ) ^ 7 / (1 - 21 / 146) := by norm_num
  have hnum_hi :
      2 * (0.6931471808 : ℝ) -
        ((21 / 146 : ℝ) + (21 / 146) ^ 2 / 2 + (21 / 146) ^ 3 / 3 +
         (21 / 146) ^ 4 / 4 + (21 / 146) ^ 5 / 5 + (21 / 146) ^ 6 / 6) +
        (21 / 146 : ℝ) ^ 7 / (1 - 21 / 146) < 1.2311012025 := by norm_num
  rw [hdecomp]
  exact ⟨by linarith, by linarith⟩

/-- Rigorous bracket for `log(24/7)` via `24/7 = 4 * (1 - 1/7)` and the degree-6 log series. -/
theorem log_24_div_7_bracket :
    (1.23210000 : ℝ) < Real.log (24 / 7) ∧ Real.log (24 / 7) < 1.2322110025 := by
  have hdecomp : Real.log (24 / 7 : ℝ) = 2 * Real.log 2 + Real.log (1 - (1 / 7 : ℝ)) := by
    have heq : (24 / 7 : ℝ) = 4 * (1 - 1 / 7) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq]
  have hser := Real.abs_log_sub_add_sum_range_le (x := (1 / 7 : ℝ)) (by norm_num) 6
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 7)] at hser
  have hsum_val :
      (∑ i ∈ Finset.range 6, (1 / 7 : ℝ) ^ (i + 1) / (i + 1)) =
        (1 / 7 : ℝ) + (1 / 7) ^ 2 / 2 + (1 / 7) ^ 3 / 3 +
        (1 / 7) ^ 4 / 4 + (1 / 7) ^ 5 / 5 + (1 / 7) ^ 6 / 6 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum_val] at hser
  have hbounds := abs_le.mp hser
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hnum_lo :
      (1.23210000 : ℝ) < 2 * 0.6931471803 -
        ((1 / 7 : ℝ) + (1 / 7) ^ 2 / 2 + (1 / 7) ^ 3 / 3 +
         (1 / 7) ^ 4 / 4 + (1 / 7) ^ 5 / 5 + (1 / 7) ^ 6 / 6) -
        (1 / 7 : ℝ) ^ 7 / (1 - 1 / 7) := by norm_num
  have hnum_hi :
      2 * (0.6931471808 : ℝ) -
        ((1 / 7 : ℝ) + (1 / 7) ^ 2 / 2 + (1 / 7) ^ 3 / 3 +
         (1 / 7) ^ 4 / 4 + (1 / 7) ^ 5 / 5 + (1 / 7) ^ 6 / 6) +
        (1 / 7 : ℝ) ^ 7 / (1 - 1 / 7) < 1.2322110025 := by norm_num
  rw [hdecomp]
  exact ⟨by linarith, by linarith⟩

/-- **Erratum E10 separation:**
`2.2190 < c555teryNat < 2.2191` and `2.2200 < cEHPSNat < 2.2201`,
so the misattribution `"EHPS 2.219"` is rigorously refuted (`cEHPSNat > 2.2200 > 2.2191 > c555teryNat`). -/
theorem erratum_E10_separation :
    (2.2190 : ℝ) < c555teryNat ∧ c555teryNat < 2.2191 ∧
      (2.2200 : ℝ) < cEHPSNat ∧ cEHPSNat < 2.2201 := by
  obtain ⟨h5_lo, h5_hi⟩ := log_250_div_73_bracket
  obtain ⟨he_lo, he_hi⟩ := log_24_div_7_bracket
  have h5_pos : 0 ≤ Real.log (250 / 73) := by linarith
  have he_pos : 0 ≤ Real.log (24 / 7) := by linarith
  have hc5_nonneg : 0 ≤ c555teryNat := by unfold c555teryNat; positivity
  have hce_nonneg : 0 ≤ cEHPSNat := by unfold cEHPSNat; positivity
  have hc5_sq : c555teryNat ^ 2 = 4 * Real.log (250 / 73) := by
    unfold c555teryNat; rw [mul_pow, Real.sq_sqrt h5_pos]; ring
  have hce_sq : cEHPSNat ^ 2 = 4 * Real.log (24 / 7) := by
    unfold cEHPSNat; rw [mul_pow, Real.sq_sqrt he_pos]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hc5_sq, h5_lo]
  · nlinarith [hc5_sq, h5_hi]
  · nlinarith [hce_sq, he_lo]
  · nlinarith [hce_sq, he_hi]

/-- Decimal bracket for the classical Behrend natural-log constant (`≈ 2.354820`). -/
theorem cBehrendNat_bracket : (2.3548 : ℝ) < cBehrendNat ∧ cBehrendNat < 2.3549 := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hnonneg : 0 ≤ cBehrendNat := by unfold cBehrendNat; positivity
  have hsq : cBehrendNat ^ 2 = 8 * Real.log 2 := by
    unfold cBehrendNat; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  exact ⟨by nlinarith, by nlinarith⟩

/-- Decimal bracket for the classical Behrend base-2 constant (`≈ 2.828427`). -/
theorem cBehrendBase2_bracket : (2.8284 : ℝ) < cBehrendBase2 ∧ cBehrendBase2 < 2.8285 := by
  have hnonneg : 0 ≤ cBehrendBase2 := by unfold cBehrendBase2; positivity
  have hsq : cBehrendBase2 ^ 2 = 8 := by
    unfold cBehrendBase2; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Strict ordering chain of Table B natural-log lower-bound constants:**
`cElsholtzRothBound < c555teryNat < cStrjkerNat < cEHPSNat < cBehrendNat`. -/
theorem strict_constant_chain :
    cElsholtzRothBound < c555teryNat ∧
      c555teryNat < cStrjkerNat ∧
      cStrjkerNat < cEHPSNat ∧
      cEHPSNat < cBehrendNat := by
  have hE10 := erratum_E10_separation
  have h1 : cElsholtzRothBound < c555teryNat := by
    unfold cElsholtzRothBound
    linarith [hE10.1]
  have hmu_pos : 0 < muStrjker := by unfold muStrjker; norm_num
  have h_inv_lo : ((250 / 73 : ℝ) ^ 2) < 1 / muStrjker := by
    unfold muStrjker; norm_num
  have h_inv_hi : 1 / muStrjker < ((24 / 7 : ℝ) ^ 2) := by
    unfold muStrjker; norm_num
  have hlog_555_str : 2 * Real.log (250 / 73) < Real.log (1 / muStrjker) := by
    have hsq : Real.log ((250 / 73 : ℝ) ^ 2) = 2 * Real.log (250 / 73) := by
      rw [Real.log_pow]; norm_num
    rw [← hsq]
    exact Real.log_lt_log (by norm_num) h_inv_lo
  have hlog_str_ehps : Real.log (1 / muStrjker) < 2 * Real.log (24 / 7) := by
    have hsq : Real.log ((24 / 7 : ℝ) ^ 2) = 2 * Real.log (24 / 7) := by
      rw [Real.log_pow]; norm_num
    rw [← hsq]
    exact Real.log_lt_log (by positivity) h_inv_hi
  have hlog_ehps_beh : Real.log (24 / 7) < 2 * Real.log 2 := by
    rw [← Real.log_four_eq]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : c555teryNat < cStrjkerNat := by
    have hnn1 : 0 ≤ c555teryNat := by unfold c555teryNat; positivity
    have hnn2 : 0 ≤ cStrjkerNat := by unfold cStrjkerNat; positivity
    have hsq1 : c555teryNat ^ 2 = 4 * Real.log (250 / 73) := by
      unfold c555teryNat
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by norm_num))]; ring
    have hsq2 : cStrjkerNat ^ 2 = 2 * Real.log (1 / muStrjker) := by
      unfold cStrjkerNat
      rw [Real.sq_sqrt (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 250 / 73 by norm_num)])]
    nlinarith
  have h3 : cStrjkerNat < cEHPSNat := by
    have hnn1 : 0 ≤ cStrjkerNat := by unfold cStrjkerNat; positivity
    have hnn2 : 0 ≤ cEHPSNat := by unfold cEHPSNat; positivity
    have hsq1 : cStrjkerNat ^ 2 = 2 * Real.log (1 / muStrjker) := by
      unfold cStrjkerNat
      rw [Real.sq_sqrt (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 250 / 73 by norm_num)])]
    have hsq2 : cEHPSNat ^ 2 = 4 * Real.log (24 / 7) := by
      unfold cEHPSNat
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by norm_num))]; ring
    nlinarith
  have h4 : cEHPSNat < cBehrendNat := by
    unfold cEHPSNat cBehrendNat
    have := Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) hlog_ehps_beh
    linarith
  exact ⟨h1, h2, h3, h4⟩

end GrokConstants

#print axioms GrokConstants.base2_nat_conversion
#print axioms GrokConstants.cElsholtzRothFromBase2_lt_bound
#print axioms GrokConstants.log_250_div_73_bracket
#print axioms GrokConstants.log_24_div_7_bracket
#print axioms GrokConstants.erratum_E10_separation
#print axioms GrokConstants.cBehrendNat_bracket
#print axioms GrokConstants.cBehrendBase2_bracket
#print axioms GrokConstants.strict_constant_chain
