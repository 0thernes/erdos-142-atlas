-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The mixed notch/high inequality in the active-apex case.
Use height v = τ − (β + sω − 1/4) and ν = 1 − 8ω.
All assumptions are pointwise, with no differential or geometric axioms.
-/
namespace Behrend.Height

open Real
noncomputable section

def height (β s t w : ℝ) := t - (β + s*w - 1/4)
def weight (a v ν : ℝ) := if 0 < ν then ν * exp (-a * (v/ν)) else 0

theorem gate {v ν : ℝ} (hn : 0 < ν) (hu : ν ≤ 1) :
    v < ν / (4*(2-ν)) ↔ v/ν < (v+1/4)/2 := by
  rw [lt_div_iff₀ (by linarith : 0 < 4*(2-ν)), div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem high_forces_height {β s tx ty tz wx wy wz : ℝ}
    (hw : wz = 2*wy - wx + 1/2) (ht : tz = 2*ty - tx)
    (hz : β + s*(wz - 1/2) ≤ tz) :
    (height β s tx wx + 1/4)/2 ≤ height β s ty wy := by
  rw [hw, ht] at hz
  unfold height
  linarith

theorem mixed_gap {vx vy nx ny ρ : ℝ}
    (nxpos : 0 < nx) (nypos : 0 < ny) (ny1 : ny ≤ 1)
    (h : 0 ≤ vx) (hρ : 0 ≤ ρ)
    (cut : vx/nx + ρ ≤ (vx+1/4)/2)
    (high : (vx+1/4)/2 ≤ vy) :
    vx/nx + ρ ≤ vy/ny := by
  apply (le_div_iff₀ nypos).2
  have h0 := add_nonneg (div_nonneg h nxpos.le) hρ
  exact (mul_le_of_le_one_right h0 ny1).trans (cut.trans high)

theorem mixed_weight {vx vy nx ny ε ρ a : ℝ}
    (he : 0 < ε) (hx : ε ≤ nx) (hy : ny ≤ 1)
    (hv : 0 ≤ vx) (hr : 0 ≤ ρ) (ha : 0 ≤ a)
    (choice : 3 ≤ ε * exp (a*ρ))
    (cut : vx/nx + ρ ≤ (vx+1/4)/2)
    (high : (vx+1/4)/2 ≤ vy) :
    3 * weight a vy ny ≤ weight a vx nx := by
  have hp : 0 < nx := he.trans_le hx
  unfold weight
  rw [ite_eq_left hp]
  split
  next hny =>
    have gap := mixed_gap hp hny hy hv hr cut high
    have hs : -a * (vy/ny) + a*ρ ≤ -a * (vx/nx) := by
      nlinarith [mul_le_mul_of_nonneg_left gap ha]
    have h1 : 3 * ny ≤ nx * exp (a*ρ) := by
      exact (show 3 * ny ≤ 3 by linarith).trans
        (choice.trans (mul_le_mul_of_nonneg_right hx (exp_pos _).le))
    calc
      3 * (ny * exp (-a * (vy/ny))) = 3 * ny * exp (-a * (vy/ny)) := by ring
      _ ≤ nx * exp (a*ρ) * exp (-a * (vy/ny)) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = nx * exp (-a * (vy/ny) + a*ρ) := by rw [exp_add]; ring
      _ ≤ nx * exp (-a * (vx/nx)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) hp.le
  next => simpa using mul_nonneg hp.le (exp_pos (-a * (vx/nx))).le

#print axioms gate
#print axioms high_forces_height
#print axioms mixed_gap
#print axioms mixed_weight
end
end Behrend.Height
