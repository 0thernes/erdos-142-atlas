/-
SPDX-License-Identifier: Apache-2.0
Grok seat, round 5, 30 Nov 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.
P1 Theorem 5.5 (no power law for beta_3): log beta_3(D) / log D -> 0. Lower bound from the Thm 5.3 lower half at n = D and Behrend's bound (Mathlib Behrend.roth_lower_bound); upper bound beta_3(D) <= 1.
Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import GrokSandwichLower
import GrokFV142Variants

open Filter Topology

namespace GrokStmt
open FV142B

theorem beta_three_le_one (D : ℕ) : beta 3 D ≤ 1 := by
  have h := beta_le_div 3 D (n := 1) one_ne_zero
  have h1 : (f 3 D 1 : ℝ) ≤ 1 := by exact_mod_cast f_le 3 D 1
  simpa using h.trans (by simpa using h1)

theorem beta_three_lower {D : ℕ} (hD : 1 ≤ D) :
    Real.exp (-4 * √(Real.log D)) / 2 ≤ beta 3 D := by
  have hs := sandwich_lower hD D
  have hb := GrokFV.behrend_maxCard_three D
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  calc Real.exp (-4 * √(Real.log D)) / 2
      = (D * Real.exp (-4 * √(Real.log D))) / (D + D) := by field_simp; ring
    _ ≤ (maxCard 3 D : ℝ) / (D + D) := by gcongr
    _ ≤ beta 3 D := hs

theorem thm5_5 : Stmt_Thm5_5 := by
  unfold Stmt_Thm5_5
  have hL : Tendsto (fun D : ℕ => Real.log D) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun D : ℕ => √(Real.log D)) atTop atTop := by
    exact (Real.tendsto_sqrt_atTop).comp hL
  have hg : Tendsto (fun D : ℕ => -4 * (√(Real.log D))⁻¹ - Real.log 2 * (Real.log D)⁻¹) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hsq).const_mul (-4)
    have h2 := (tendsto_inv_atTop_zero.comp hL).const_mul (Real.log 2)
    simpa using h1.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with D hD
    have hD1 : 1 ≤ D := by omega
    have hLpos : 0 < Real.log D := Real.log_pos (by exact_mod_cast hD)
    have hlow := beta_three_lower hD1
    have hpos : 0 < Real.exp (-4 * √(Real.log D)) / 2 := by positivity
    have hlog := Real.log_le_log hpos hlow
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    have hsqpos : 0 < √(Real.log D) := Real.sqrt_pos.mpr hLpos
    have hsq2 : √(Real.log D) * √(Real.log D) = Real.log D := Real.mul_self_sqrt hLpos.le
    rw [le_div_iff₀ hLpos]
    have : (-4 * (√(Real.log D))⁻¹ - Real.log 2 * (Real.log D)⁻¹) * Real.log D
        = -4 * √(Real.log D) - Real.log 2 := by
      field_simp
      nlinarith [hsq2]
    rw [this]; linarith
  · filter_upwards [eventually_ge_atTop 2] with D hD
    have hLpos : 0 < Real.log D := Real.log_pos (by exact_mod_cast hD)
    have hpos : 0 < beta 3 D := lt_of_lt_of_le (by positivity) (beta_three_lower (by omega : 1 ≤ D))
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le (beta_three_le_one D)) hLpos.le

end GrokStmt
