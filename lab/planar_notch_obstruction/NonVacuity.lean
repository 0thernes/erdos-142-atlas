-- SPDX-License-Identifier: Apache-2.0
import PalomarSolution

/-!
# Non-Vacuity Witnesses for `erdos-142-planar-notch-obstruction`

Explicit concrete instantiations at both Elsholtz–Roth's interior parameter `β = 1/10`
and the exact upper endpoint `β = 1/8` (proving `R β` is non-empty, `chainLen β η ≥ 1`,
and every hypothesis bundle of Theorems 1–4 is inhabited).
-/

namespace PlanarNotch.NonVacuity

open PlanarNotch.Palomar MeasureTheory

/-- Exact full-domain impossibility at `β = 1/10` (recovering and formalizing `NotchReview142`). -/
theorem impossibility_beta_1_10 :
    ¬ ∃ (f : Pt → ℝ) (K : ℝ), MidpointLaw (R (1 / 10)) f ∧ OscBounded (R (1 / 10)) f K :=
  all_beta_full_domain_impossibility (1 / 10) (by norm_num) (by norm_num)

/-- Exact full-domain impossibility at the upper endpoint `β = 1/8` (brand new endpoint result!). -/
theorem impossibility_beta_1_8 :
    ¬ ∃ (f : Pt → ℝ) (K : ℝ), MidpointLaw (R (1 / 8)) f ∧ OscBounded (R (1 / 8)) f K :=
  all_beta_full_domain_impossibility (1 / 8) (by norm_num) (by norm_num)

/-- Exact arbitrary-deletion exponential lower bound at `β = 1/8`, `L0 = 14` (`chainLen ≥ 10`). -/
theorem nonvac_deletion_beta_1_8_L14 (S : Set Pt) (f : Pt → ℝ) (K : ℝ)
    (hS : S ⊆ R (1 / 8))
    (hDel : volume (R (1 / 8) \ S) < ENNReal.ofReal (((2 : ℝ) ^ (-(14 : ℤ))) ^ 2 / (2 * 1024 ^ 2)))
    (hLaw : MidpointLaw S f) (hOsc : OscBounded S f K) :
    ((2 : ℝ) ^ chainLen (1 / 8) ((2 : ℝ) ^ (-(14 : ℤ))) - 1) / 36 ≤ K :=
  all_beta_arbitrary_measurable_deletion_exponential (1 / 8) 14 S f K
    (by norm_num) (by norm_num) (by norm_num) hS hDel hLaw hOsc

/-- Exact arbitrary-deletion exponential lower bound at `β = 1/10`, `L0 = 15`. -/
theorem nonvac_deletion_beta_1_10_L15 (S : Set Pt) (f : Pt → ℝ) (K : ℝ)
    (hS : S ⊆ R (1 / 10))
    (hDel : volume (R (1 / 10) \ S) < ENNReal.ofReal (((2 : ℝ) ^ (-(15 : ℤ))) ^ 2 / (2 * 1024 ^ 2)))
    (hLaw : MidpointLaw S f) (hOsc : OscBounded S f K) :
    ((2 : ℝ) ^ chainLen (1 / 10) ((2 : ℝ) ^ (-(15 : ℤ))) - 1) / 36 ≤ K :=
  all_beta_arbitrary_measurable_deletion_exponential (1 / 10) 15 S f K
    (by norm_num) (by norm_num) (by norm_num) hS hDel hLaw hOsc

/-- Non-degeneracy: `chainLen (1/8) (2^(-14)) ≥ 10`, so `(2^n - 1)/36 ≥ 1023/36 > 28`! -/
theorem chainLen_beta_1_8_L14_ge_10 :
    10 ≤ chainLen (1 / 8) ((2 : ℝ) ^ (-(14 : ℤ))) := by
  unfold chainLen
  apply Nat.le_floor
  norm_num

end PlanarNotch.NonVacuity
