/-
Copyright (c) 2026 Alexander Stephen Donahue and contributors.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
namespace EdgeTransfer

/-- A finite bound on the loss in reciprocal density. The input quotient
uses natural-number division. All three ratios in the upper bound are real. -/
theorem inverse_density (b T n k : ℕ) (hb : b ≤ n) (ht : 0 < T) (hu : T ≤ b)
    (hk : k ≤ n) (hl : b ≤ T + 2 * (b * b * k) / (n - k + 1) + 3 * k) :
    0 ≤ (n : ℝ) / T - (n : ℝ) / b ∧
    (n : ℝ) / T - (n : ℝ) / b ≤ (b : ℝ) / T *
      (2 * (k : ℝ) * n / ((n : ℝ) - k + 1) + 3 * (k : ℝ) * n / (b : ℝ)^2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hd' : 0 < (n : ℝ) - k + 1 := by linarith
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_left hn'.le ht' (by exact_mod_cast hu))
  · have hmul : b * (n - k + 1) ≤ T * (n - k + 1) + 2 * (b * b * k) + 3 * k * (n - k + 1) := by
      have hh := Nat.mul_le_mul_right (n - k + 1) hl
      rw [Nat.add_mul, Nat.add_mul] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.div_mul_le_self _ _) _) _)
    have hreal : (b : ℝ) * ((n : ℝ) - k + 1) ≤
        T * ((n : ℝ) - k + 1) + 2 * ((b : ℝ) * b * k) + 3 * (k : ℝ) * ((n : ℝ) - k + 1) := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast hmul
    field_simp
    linarith only [hreal]

/-- At fixed k the ratio n / (n - k + 1) tends to one. -/
private theorem fixed_shift (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - k + 1)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => 1 - k * (n : ℝ)⁻¹ + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul (k : ℝ))).add hi
  have hh := hd.inv₀ one_ne_zero
  rw [inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  change (1 - k * (n : ℝ)⁻¹ + (n : ℝ)⁻¹)⁻¹ = _
  rw [← inv_div]
  congr 1
  field_simp

/-- An additive limsup estimate for the reciprocal densities.
The two limits encode relative convergence and growth faster than the square root. -/
theorem inverse_density_limsup (b T : ℕ → ℕ) (k : ℕ)
    (hb : ∀ n, b n ≤ n)
    (hu : ∀ n, T n ≤ b n)
    (hl : ∀ n, k ≤ n → b n ≤ T n + 2 * (b n * b n * k) / (n - k + 1) + 3 * k)
    (hr : Tendsto (fun n => (T n : ℝ) / b n) atTop (𝓝 1))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) / (b n : ℝ)^2) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (n : ℝ) / T n - (n : ℝ) / b n) atTop ≤ 2 * (k : ℝ) := by
  have hi : Tendsto (fun n => (b n : ℝ) / T n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hr.inv₀ one_ne_zero
  have hmaj : Tendsto (fun n => (b n : ℝ) / T n *
      (2 * (k : ℝ) * n / ((n : ℝ) - k + 1) + 3 * (k : ℝ) * n / (b n : ℝ)^2))
      atTop (𝓝 (2 * (k : ℝ))) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero, add_zero, one_mul] using
      hi.mul (((fixed_shift k).const_mul (2 * (k : ℝ))).add (hs.const_mul (3 * (k : ℝ))))
  have ht : ∀ᶠ n in atTop, 0 < T n := by
    filter_upwards [hr.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    by_contra h0
    have hz : T n = 0 := by omega
    simp [hz] at hn
  have hfinite := (ht.and (eventually_ge_atTop k)).mono fun n h =>
    inverse_density (b n) (T n) n k (hb n) h.1 (hu n) h.2 (hl n h.2)
  exact (limsup_le_limsup (hfinite.mono fun _ h => h.2)
    (isCoboundedUnder_le_of_eventually_le _ (hfinite.mono fun _ h => h.1))
    hmaj.isBoundedUnder_le).trans hmaj.limsup_eq.le

#print axioms inverse_density
#print axioms inverse_density_limsup
end EdgeTransfer
