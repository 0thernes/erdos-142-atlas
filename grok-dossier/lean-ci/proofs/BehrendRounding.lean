/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading Behrend objective at its continuous minimizer.
If the objective is a d + b/d and b = a t², then at d = t its value is 2 a t.
In Proposition 5.15, a = log 2 and b = 2 log N. -/

namespace BehrendRounding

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

end BehrendRounding

#print axioms BehrendRounding.rounding_loss
#print axioms BehrendRounding.nearest_loss_le
#print axioms BehrendRounding.nearest_loss_small
