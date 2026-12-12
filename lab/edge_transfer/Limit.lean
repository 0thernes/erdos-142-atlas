/-
Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
namespace EdgeTransfer

/-- Clearing the integer quotient loses at most a factor of two once n ≥ 2k. -/
private theorem clear_cutoff (k n b t : ℕ) (hn : 2 * k ≤ n)
    (h : b ≤ t + 2 * (b * b * k) / (n - k + 1) + 3 * k) :
    b * n ≤ t * n + 4 * k * b * b + 3 * k * n := by
  have hd : n ≤ 2 * (n - k + 1) := by omega
  have hq : 2 * (b * b * k) / (n - k + 1) * n ≤ 4 * k * b * b := by
    calc
      _ ≤ 2 * (b * b * k) / (n - k + 1) * (2 * (n - k + 1)) :=
        Nat.mul_le_mul_left _ hd
      _ = 2 * (2 * (b * b * k) / (n - k + 1) * (n - k + 1)) := by ring
      _ ≤ 2 * (2 * (b * b * k)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have hmul := Nat.mul_le_mul_right n h
  rw [Nat.add_mul, Nat.add_mul] at hmul
  omega

/-- The finite lower estimate and sublinear growth force the ratio to tend to one.
The hypotheses use natural-number division, while the limit uses real ratios. -/
theorem threshold_ratio (b T : ℕ → ℕ) (k : ℕ)
    (hg : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hu : ∀ n, T n ≤ b n)
    (hl : ∀ n, k ≤ n → b n ≤ T n + 2 * (b n * b n * k) / (n - k + 1) + 3 * k) :
    Tendsto (fun n => (T n : ℝ) / b n) atTop (𝓝 1) := by
  have hc : Tendsto (fun n => (b n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hi : Tendsto (fun n => (b n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc
  have hleft : Tendsto (fun n => 1 - (4 * (k : ℝ) * ((b n : ℝ) / n) +
      3 * (k : ℝ) * (b n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hs.const_mul (4 * (k : ℝ))).add (hi.const_mul (3 * (k : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * k + 1), hg.eventually (eventually_gt_atTop 0)]
      with n hn hb
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb' : 0 < (b n : ℝ) := by exact_mod_cast hb
    have hreal : (b n : ℝ) * n ≤ (T n : ℝ) * n + 4 * (k : ℝ) * b n * b n + 3 * (k : ℝ) * n := by
      exact_mod_cast clear_cutoff k n (b n) (T n) (by omega) (hl n (by omega))
    field_simp
    linarith only [hreal]
  · filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hb
    have hb' : 0 < (b n : ℝ) := by exact_mod_cast hb
    exact (div_le_one hb').2 (by exact_mod_cast hu n)

#print axioms threshold_ratio
end EdgeTransfer
