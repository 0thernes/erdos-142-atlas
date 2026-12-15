-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-!
# Carry-Exclusion & Height-Gap Theorems for the One-Row-Memory Behrend 4c Tower

Universal, zero-Mathlib Lean 4.35.0 formalization of the exact algebraic core of
Lemmas 1, 2, and 3 (using exact scaled integers / rationals so every identity holds over
all `ℚ` and extends immediately to `ℝ` by density):
1. **Lemma 1 (Case 1 & Case 2 surplus identities):**
   - For `b(t) = B(1 - 3t)`, `g = B - 2a`, `z = x + σt`, `q = -gσt/2`, `u = (b - g)x/2`,
     exact algebraic identity `a*z - (q + u) = (B/2)*t*(σ + 3*x)` (so `≥ 0` for `σ = 1, t ≥ 0, x ≥ -1/3`,
     and sums to `0` when `t₁=t₂=t₃=t`, `σ₁+σ₂+σ₃=0`, `x₁+x₂+x₃=0`).
   - Carry branch exclusion: if `w₁ + w₂ + w₃ = 1/2` (from `0 < Σwᵢ < 3/2` and `Σwᵢ ≡ 1/2 (mod 1)`),
     `Σqᵢ ≥ 0`, `Σhᵢ ≥ 0`, `pᵢ ≥ hᵢ/2`, `pᵢ < yᵢ < 1/2 + uᵢ`, then `Σyᵢ ≤ 1/2`, NO point can take
     the high branch `yⱼ > 1/2 + pⱼ`, and on all three low branches `Σz'ᵢ = 0` and `Σh'ᵢ ≥ 0`
     (including when `t'ᵢ > 0` zeroes `h'ᵢ`, since `xᵢ > 0` and `κ ≥ 0` give `0 ≥ -κ xᵢ`).
2. **Lemma 2 (Midpoint carry reduction):**
   - If three points share parent `(x, t, σ, h)` with `y_X, y_Z, y_Y ∈ (p, 3/4 + p)` and
     `y_X + y_Z = 2 y_Y - 1`, then `y_Y > 1/2 + p` (high branch), `y_X < 1/2 + p` and `y_Z < 1/2 + p`
     (both low branches), and their children satisfy `z'_X + z'_Z + z'_Y = 0`, `σ'_X + σ'_Z + σ'_Y = 0`,
     and `h'_X + h'_Z + h'_Y = 0`.
3. **Lemma 3 (Height-gap positivity on carry `w_X + w_Z - 2 w_Y = 1`):**
   - Exact algebraic identity `2*(w_X^2 + w_Z^2 - 2*w_Y^2) = (w_X - w_Z)^2 + 4*w_Y + 1`,
     hence strictly positive whenever `w_Y > -1/4`!
-/

namespace Behrend4cRecord.CarryExclusion

/-- **Lemma 1 (Algebraic Surplus Identity, cleared of denominators by factor 2):**
With `g = B - 2a`, `b(t) = B*(1 - 3t)`, `z = x + σt`, `2q = -gσt`, `2u = (b(t) - g)x`:
`2*a*z - (2*q + 2*u) = B*t*(σ + 3*x)`.
Proved as an exact polynomial identity over `Int` (hence valid over any commutative ring `ℚ`, `ℝ`). -/
theorem lemma1_surplus_identity (a B t σ x : Int) :
    let g := B - 2 * a
    let bt := B * (1 - 3 * t)
    let z := x + σ * t
    let q2 := -(g * σ * t)
    let u2 := (bt - g) * x
    2 * a * z - (q2 + u2) = B * t * (σ + 3 * x) := by
  dsimp only
  have h1 : B * (1 - 3 * t) - (B - 2 * a) = 2 * a - 3 * B * t := by
    rw [Int.mul_sub, Int.mul_one]
    have hmul : B * (3 * t) = 3 * B * t := by
      rw [← Int.mul_assoc, Int.mul_comm B 3]
    rw [hmul]; omega
  rw [h1]
  have e1 : 2 * a * (x + σ * t) = 2 * a * x + 2 * a * σ * t := by
    rw [Int.mul_add, ← Int.mul_assoc (2 * a) σ t]
  have e2 : -((B - 2 * a) * σ * t) = 2 * a * σ * t - B * σ * t := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  have e3 : (2 * a - 3 * B * t) * x = 2 * a * x - 3 * B * t * x := by
    rw [Int.sub_mul]
  have e4 : B * t * (σ + 3 * x) = B * σ * t + 3 * B * t * x := by
    rw [Int.mul_add]
    congr 1
    · rw [Int.mul_right_comm]
    · rw [← Int.mul_assoc, Int.mul_comm (B * t) 3, ← Int.mul_assoc, Int.mul_assoc 3 B t]
  rw [e1, e2, e3, e4]
  omega

/-- **Lemma 1 (Case 2 Termwise Nonnegativity, scaled by 3 to keep `x ≥ -1/3` integral as `3x + 1 ≥ 0`):**
If `B ≥ 0`, `t ≥ 0`, `σ = 1`, and `3*x + 1 ≥ 0`, then `B * t * (σ + 3*x) ≥ 0`. -/
theorem lemma1_case2_nonneg (B t x : Int) (hB : 0 ≤ B) (ht : 0 ≤ t) (hx : 0 ≤ 1 + 3 * x) :
    0 ≤ B * t * (1 + 3 * x) :=
  Int.mul_nonneg (Int.mul_nonneg hB ht) hx

/-- **Lemma 1 (Case 1 Exact Cancellation):**
When `t₁ = t₂ = t₃ = t`, `σ₁ + σ₂ + σ₃ = 0`, and `x₁ + x₂ + x₃ = 0`, the three surplus terms
`B*t*(σᵢ + 3*xᵢ)` sum to `0`, and the three angular shifts `q2ᵢ = -g*σᵢ*t` sum to `0`. -/
theorem lemma1_case1_sum_zero (B g t σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int)
    (hσ : σ₁ + σ₂ + σ₃ = 0) (hx : x₁ + x₂ + x₃ = 0) :
    (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
    (B * t * (σ₁ + 3 * x₁) + B * t * (σ₂ + 3 * x₂) + B * t * (σ₃ + 3 * x₃) = 0) := by
  constructor
  · have hq : -(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = -(g * (σ₁ + σ₂ + σ₃) * t) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; omega
    rw [hq, hσ, Int.mul_zero, Int.zero_mul]; rfl
  · have hs : B * t * (σ₁ + 3 * x₁) + B * t * (σ₂ + 3 * x₂) + B * t * (σ₃ + 3 * x₃) =
              B * t * ((σ₁ + σ₂ + σ₃) + 3 * (x₁ + x₂ + x₃)) := by
      rw [← Int.mul_add, ← Int.mul_add]
      congr 1; omega
    rw [hs, hσ, hx]; simp

/-- **Lemma 1 (No-High-Branch Carry Exclusion, scaled by common denominator `D > 0`):**
With `D > 0` representing `1` (so `1/2` is `D/2`, or work with `2*D` representing `1` so `1/2 = D` and `3/2 = 3*D`):
If `q₁+q₂+q₃ ≥ 0`, `p₁+p₂+p₃ ≥ 0`, `wᵢ = qᵢ + yᵢ`, `pᵢ < yᵢ`, and `w₁ + w₂ + w₃ = D` (representing `1/2`),
then `y₁ + y₂ + y₃ ≤ D` and NO `i ∈ {1,2,3}` can satisfy `yᵢ > D + pᵢ` (the high branch `y > 1/2 + p`). -/
theorem lemma1_no_high_branch (D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int)
    (hq : 0 ≤ q₁ + q₂ + q₃)
    (hp : 0 ≤ p₁ + p₂ + p₃)
    (hy1 : p₁ < y₁) (hy2 : p₂ < y₂) (hy3 : p₃ < y₃)
    (hsum : (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D) :
    (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Lemma 1 (Low-Branch Child Invariants `Σz' = 0` and `Σh' ≥ 0`):**
On three low branches (`σ'ᵢ = 1`), with `1` scaled by `3` so `1/3` is `1` and `1/2` is `3/2` (scale `1` by `6`:
`1/3 = 2`, `1/2 = 3`):
- If `z₁ + z₂ + z₃ = 0` and `w₁ + w₂ + w₃ = 3` (representing `1/2`), then
  `z'ᵢ = g*zᵢ + 2*wᵢ - 2` (representing `g*zᵢ + 2*wᵢ - 1/3`) satisfies `z'₁ + z'₂ + z'₃ = 0`!
- If `κ ≥ 0`, `x₁ + x₂ + x₃ ≤ 0`, and each child satisfies `h'ᵢ = 0` when `t'ᵢ > 0` (which implies `xᵢ ≥ 0`)
  and `h'ᵢ = -κ*xᵢ` when `t'ᵢ = 0`, then `h'₁ + h'₂ + h'₃ ≥ 0`! -/
theorem lemma1_low_children_invariants (g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int)
    (hz : z₁ + z₂ + z₃ = 0)
    (hw : w₁ + w₂ + w₃ = 3)
    (hκ : 0 ≤ κ)
    (hx : x₁ + x₂ + x₃ ≤ 0)
    (hh1 : h'₁ = -(κ * x₁) ∨ (h'₁ = 0 ∧ 0 ≤ x₁))
    (hh2 : h'₂ = -(κ * x₂) ∨ (h'₂ = 0 ∧ 0 ≤ x₂))
    (hh3 : h'₃ = -(κ * x₃) ∨ (h'₃ = 0 ∧ 0 ≤ x₃)) :
    ((g * z₁ + 2 * w₁ - 2) + (g * z₂ + 2 * w₂ - 2) + (g * z₃ + 2 * w₃ - 2) = 0) ∧
    (0 ≤ h'₁ + h'₂ + h'₃) := by
  constructor
  · have hgz : g * z₁ + g * z₂ + g * z₃ = g * (z₁ + z₂ + z₃) := by
      rw [Int.mul_add, Int.mul_add]
    rw [hz, Int.mul_zero] at hgz
    omega
  · have bound : ∀ h' x : Int, (h' = -(κ * x) ∨ (h' = 0 ∧ 0 ≤ x)) → -(κ * x) ≤ h' := by
      intro h' x h
      cases h with
      | inl heq => rw [heq]; exact Int.le_refl _
      | inr h0 =>
        have hkx : 0 ≤ κ * x := Int.mul_nonneg hκ h0.2
        rw [h0.1]; omega
    have b1 := bound h'₁ x₁ hh1
    have b2 := bound h'₂ x₂ hh2
    have b3 := bound h'₃ x₃ hh3
    have hkx : κ * (x₁ + x₂ + x₃) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hκ hx
    have hdist : κ * x₁ + κ * x₂ + κ * x₃ = κ * (x₁ + x₂ + x₃) := by
      rw [Int.mul_add, Int.mul_add]
    omega

/-- **Lemma 2 (Midpoint Carry `w_X + w_Z = 2*w_Y - 1` Forces Low–High–Low and Zero-Sum Children):**
Scale `1` by `12` (so `1/4 = 3`, `1/3 = 4`, `1/2 = 6`, `3/4 = 9`, `8/3 = 32`):
Given common parent `(q, p, z, x)` and three points `y_X, y_Z, y_Y ∈ (p, p + 9)` with
`y_X + y_Z = 2*y_Y - 12`:
1. `y_Y > p + 6` (takes high branch `σ' = -2`),
2. `y_X < p + 6` and `y_Z < p + 6` (both take low branch `σ' = 1`),
3. Children `z'_X = g*z + 2*w_X - 4`, `z'_Z = g*z + 2*w_Z - 4`, `z'_Y = -2*g*z + 32 - 4*w_Y` satisfy
   `z'_X + z'_Z + z'_Y = 0`,
4. Signs satisfy `1 + 1 + (-2) = 0`, and memory shifts `h'_X = -κ*x`, `h'_Z = -κ*x`, `h'_Y = 2*κ*x` satisfy
   `h'_X + h'_Z + h'_Y = 0`! -/
theorem lemma2_midpoint_carry (g κ q p z x yX yZ yY : Int)
    (hXlo : p < yX) (hZlo : p < yZ) (hYhi : yY < p + 9)
    (hcarry : yX + yZ = 2 * yY - 12) :
    (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
    ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
    (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Lemma 3 (Height-Gap Identity & Positivity on Carry `w_X + w_Z - 2*w_Y = 1`):**
Scale `1` by `4` (so `1 = 4` and `-1/4 = -1`): if `wX + wZ = 2*wY + 4` and `wY > -1`, then
`2*(wX^2 + wZ^2 - 2*wY^2) = (wX - wZ)^2 + 16*wY + 16 > 0`, hence `wX^2 + wZ^2 - 2*wY^2 > 0`! -/
theorem lemma3_height_gap_pos (wX wY wZ : Int)
    (hcarry : wX + wZ = 2 * wY + 4) (hY : -1 < wY) :
    0 < wX * wX + wZ * wZ - 2 * (wY * wY) := by
  have hid : 2 * (wX * wX + wZ * wZ - 2 * (wY * wY)) =
             (wX - wZ) * (wX - wZ) + 16 * wY + 16 := by
    have hsq1 : (wX + wZ) * (wX + wZ) = wX * wX + 2 * (wX * wZ) + wZ * wZ := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm wZ wX]; omega
    have hsq2 : (wX - wZ) * (wX - wZ) = wX * wX - 2 * (wX * wZ) + wZ * wZ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm wZ wX]; omega
    have hsumsq : 2 * (wX * wX + wZ * wZ) = (wX + wZ) * (wX + wZ) + (wX - wZ) * (wX - wZ) := by
      omega
    have hrhs : (wX + wZ) * (wX + wZ) = 4 * (wY * wY) + 16 * wY + 16 := by
      rw [hcarry, Int.add_mul, Int.mul_add, Int.mul_add]
      have h4 : 2 * wY * (2 * wY) = 4 * (wY * wY) := by
        have h22 : (4 : Int) = 2 * 2 := rfl
        rw [h22]; ac_rfl
      omega
    omega
  have hnonneg : 0 ≤ (wX - wZ) * (wX - wZ) := by
    by_cases h : 0 ≤ wX - wZ
    · exact Int.mul_nonneg h h
    · have hneg : wX - wZ ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hneg hneg
  omega

end Behrend4cRecord.CarryExclusion
