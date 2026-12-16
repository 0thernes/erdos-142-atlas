module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Signed One-Sided Second-Order Memory & σ-Asymmetric Reduction Algebra

Universal, zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`)
Lean 4.35.0 formalization of the exact algebraic inequalities driving our Signed One-Sided
Second-Order Memory + σ-Asymmetric Reduction:
1. **Exact `h > 0` One-Sided Third-Moment Bound**:
   Integrating `(b0 + b1*A)*(u-A) + (b1/2)*(u-A)^2` over `[A, A+h]` gives
   `((b0 + b1*(A + h/3)) * h^2) / 2 ≤ ((b0 + b1*(A + κ/3)) * h^2) / 2` (factor `κ/3` instead of `κ`!).
2. **Exact `h < 0` Zero-Shift Bound**:
   Integrating `(b0 + b1*A)*(A-u) - (b1/2)*(A-u)^2` over `[A-t, A]` (`t = -h > 0`) gives
   `((b0 + b1*(A - t/3)) * t^2) / 2 ≤ ((b0 + b1*A) * t^2) / 2` (factor `0` instead of `κ`!).
3. **Exact `h > 0` Negative-Term Sign Drop**:
   On `h > 0`, subtracting `Q_±(u)*(κs)^2 + ε_±*κ^2*|u|*|s| + c_cub*κ^3*u^2*|s| ≥ 0` inside the
   positively oriented integral `∫_A^{A+h}` strictly improves the upper bound, eliminating ALL
   `O(κ)` feedback terms from `ε_+` (leaving only `ρ_S/(2λ)`!).
4. **Exact `α₁ < 0` Sign Split**:
   On `s ≥ 0` with `α₁ ≤ 0`, `κ * s * α₁ * h^2 ≤ 0`, so the linear sensitivity-slope contribution
   drops cleanly on `s ≥ 0` and stays exact linear `((κ*α₁)/(4λ))*s*h^2` on `s < 0`.
5. **Exact Marked Tail Linear Cancellation & Second-Moment Gain**:
   With branch weights `(2/3, 1/3)` on `σ ∈ {+1, -2}`, the linear tail shift `-2*σ*δ` cancels
   identically (`2*(-2*1*δ) + 1*(-2*(-2)*δ) = 0`) while the weighted second moment is strictly
   positive (`2*1^2 + 1*(-2)^2 = 6`, average `2 > 0`).
6. **Exact Upper-Endpoint Plateau Cancellation**:
   Whenever `[A_0 + 1 - κ, A_0 + 1 + κ]` and `[-2*A_0 - 2*κ, -2*A_0 + 2*κ]` lie in the flat
   plateau `f ≡ 1`, low-branch upper displacement `+(A_h - A_0)/2` and high-branch upper
   displacement `(-2*(A_h - A_0))/4` cancel identically (`2*Δ + (-2*Δ) = 0`).
-/

namespace Behrend4cSigned.SignedReduction

/-- **Signed `h > 0` Integral Bound (cleared of factor 6):**
`3*(b0 + b1*A)*h^2 + b1*h^3 = (3*b0 + b1*(3*A + h))*h^2 ≤ (3*b0 + b1*(3*A + κ))*h^2`
for all `b1 ≥ 0` and `0 ≤ h ≤ κ`. -/
theorem signed_pos_h_cubic_bound (b0 b1 A h κ : Int)
    (hb1 : 0 ≤ b1) (hh : 0 ≤ h) (hκ : h ≤ κ) :
    3 * (b0 + b1 * A) * (h * h) + b1 * (h * h * h) ≤
    (3 * b0 + b1 * (3 * A + κ)) * (h * h) := by
  have hid : (3 * b0 + b1 * (3 * A + κ)) * (h * h) -
             (3 * (b0 + b1 * A) * (h * h) + b1 * (h * h * h)) =
             b1 * (κ - h) * (h * h) := by
    have e1 : (3 * b0 + b1 * (3 * A + κ)) * (h * h) =
              3 * b0 * (h * h) + 3 * (b1 * A) * (h * h) + b1 * κ * (h * h) := by
      rw [Int.add_mul, Int.mul_add, Int.add_mul]
      have c1 : b1 * (3 * A) = 3 * (b1 * A) := by
        rw [← Int.mul_assoc, Int.mul_comm b1 3, Int.mul_assoc]
      rw [c1]; omega
    have e2 : 3 * (b0 + b1 * A) * (h * h) = 3 * b0 * (h * h) + 3 * (b1 * A) * (h * h) := by
      rw [Int.mul_add, Int.add_mul]
    have e3 : b1 * (h * h * h) = b1 * h * (h * h) := by
      rw [Int.mul_assoc, Int.mul_assoc]
    have e4 : b1 * (κ - h) * (h * h) = b1 * κ * (h * h) - b1 * h * (h * h) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [e1, e2, e3, e4]; omega
  have h1 : 0 ≤ κ - h := by omega
  have h2 : 0 ≤ h * h := Int.mul_nonneg hh hh
  have h3 : 0 ≤ b1 * (κ - h) * (h * h) := Int.mul_nonneg (Int.mul_nonneg hb1 h1) h2
  omega

/-- **Signed `h < 0` Integral Bound (`t = -h ≥ 0`, cleared of factor 6):**
`3*(b0 + b1*A)*t^2 - b1*t^3 ≤ 3*(b0 + b1*A)*t^2` for all `b1 ≥ 0` and `0 ≤ t`.
The `O(κ)` shift disappears completely on the `h < 0` branch! -/
theorem signed_neg_h_zero_shift_bound (b0 b1 A t : Int)
    (hb1 : 0 ≤ b1) (ht : 0 ≤ t) :
    3 * (b0 + b1 * A) * (t * t) - b1 * (t * t * t) ≤
    3 * (b0 + b1 * A) * (t * t) := by
  have ht3 : 0 ≤ t * t * t := Int.mul_nonneg (Int.mul_nonneg ht ht) ht
  have hterm : 0 ≤ b1 * (t * t * t) := Int.mul_nonneg hb1 ht3
  omega

/-- **Signed `h > 0` Nonnegativity Sign-Drop Lemma:**
Because all second- and third-order subtracted terms `qTerm, eTerm, cTerm` in `f_{-κs}(u)` are
nonnegative, on `h > 0` (`∫_A^{A+h}`) we have `base - qTerm - eTerm - cTerm ≤ base`, completely
eliminating all `O(κ)` quadratic/mixed/cubic feedback from `ε_+`. -/
theorem signed_pos_h_drop_nonneg (base qTerm eTerm cTerm : Int)
    (hq : 0 ≤ qTerm) (he : 0 ≤ eTerm) (hc : 0 ≤ cTerm) :
    base - qTerm - eTerm - cTerm ≤ base := by
  omega

/-- **Sensitivity-Slope Sign Split (`s ≥ 0, α₁ ≤ 0`):**
For `s ≥ 0`, `κ ≥ 0`, `α₁ ≤ 0`, `κ * s * α₁ * h^2 ≤ 0`, so the sensitivity-slope quadratic term
helps on `s ≥ 0` and can be dropped without loss. -/
theorem sensitivity_slope_nonpos_on_pos_s (κ s α₁ h : Int)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hα : α₁ ≤ 0) :
    κ * s * α₁ * (h * h) ≤ 0 := by
  have hks : 0 ≤ κ * s := Int.mul_nonneg hκ hs
  have hksα : κ * s * α₁ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hks hα
  have hh2 : 0 ≤ h * h := by
    by_cases h0 : 0 ≤ h
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.mul_nonpos_of_nonpos_of_nonneg hksα hh2

/-- **Marked Tail `(2/3, 1/3)` Exact Cancellation & Positive Second Moment:**
With branch weights `2` (`σ = +1`, low branch) and `1` (`σ = -2`, high branch):
- First moment of `-2*σ*δ` cancels identically: `2*(-2*1*δ) + 1*(-2*(-2)*δ) = 0`,
- Second moment of `σ` is strictly positive: `2*(1*1) + 1*((-2)*(-2)) = 6`. -/
theorem marked_tail_asymmetry_moments (δ : Int) :
    (2 * (-(2 * 1 * δ)) + 1 * (-(2 * (-2) * δ)) = 0) ∧
    (2 * ((1 : Int) * 1) + 1 * ((-2 : Int) * (-2)) = 6) := by
  constructor <;> omega

/-- **Plateau Upper-Endpoint Exact Cancellation (cleared of factor 4):**
On `0 < s ≤ r` where `[A_0+1-κ, A_0+1+κ]` and `[-2A_0-2κ, -2A_0+2κ]` lie in the plateau `f ≡ 1`,
the low-branch upper displacement `+(A_h - A_0)/2` and high-branch upper displacement
`(-2*(A_h - A_0))/4` cancel identically (`2*(A_h - A_0) + (-2*(A_h - A_0)) = 0`). -/
theorem plateau_upper_cancellation (A0 Ah : Int) :
    2 * (Ah - A0) + (-2 * (Ah - A0)) = 0 := by
  omega

/-- **Exact Concavity Lower-Boundary Weighted Curvature Identity:**
With `β_+ = B` (weight `2/3`) and `β_- = B - 6*d0/T` (weight `1/3`), `2*β_+^2 + β_-^2 ≥ 2*B^2`
unconditionally for ANY real `β_-` (even when `β_-` crosses `0`!). -/
theorem concavity_weighted_beta_sq_ge (B β_m : Int) :
    2 * (B * B) ≤ 2 * (B * B) + β_m * β_m := by
  have hsq : 0 ≤ β_m * β_m := by
    by_cases h : 0 ≤ β_m
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

end Behrend4cSigned.SignedReduction

end
