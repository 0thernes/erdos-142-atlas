module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Generalized σ-Asymmetric Carry-Exclusion & Height-Gap Theorems

Universal, zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`)
Lean 4.35.0 formalization of the exact algebraic carry-exclusion core for the σ-asymmetric
marked Behrend 4c tower (`u_σ(x,t) = (b(t)-g)x/2 - σδ(t)`, `b(t) = B(1 - 3t) - 6δ(t)`):
1. **Generalized Lemma 1 Surplus Identity**:
   `2*a*z - (2*q + 2*u_σ) = (B*t + 2*δ)*(σ + 3*x)` identically over `Int` (hence over `ℚ`, `ℝ`).
2. **Case 1 Cancellation**: for shared `t` and `δ = δ(t)`, `Σσᵢ = 0 ∧ Σxᵢ = 0` forces
   `Σqᵢ = 0` and `Σ(B*t + 2*δ)*(σᵢ + 3*xᵢ) = 0`.
3. **Case 2 Termwise Nonnegativity**: for `σ = 1`, `B ≥ 0`, `t ≥ 0`, `δ ≥ 0`, `1 + 3*x ≥ 0`,
   `(B*t + 2*δ)*(1 + 3*x) ≥ 0`.
4. **Marked Child Zeroing Sign Safety**: for BOTH `σ = 1` and `σ = -2`, if `b > 0`, `0 ≤ δ`,
   `4*δ < D` (where `D` represents `1/2`), and `b*x - 2*σ*δ > D`, then `x > 0` (ensuring
   `h' = 0 ≥ -κ*x` when `t' > 0` zeroes the memory state!).
5. **No-High-Branch Exclusion, Low-Branch Child Invariants, Lemma 2 Midpoint Carry, and
   Lemma 3 Height-Gap Positivity**.
-/

namespace Behrend4cSigned.CarryExclusion

/-- **Generalized Lemma 1 (σ-Asymmetric Surplus Identity, cleared of factor 2):**
With `g = B - 2a`, `b(t) = B*(1 - 3t) - 6δ`, `z = x + σt`, `2q = -gσt`,
`2u_σ = (b(t) - g)x - 2σδ`:
`2*a*z - (2*q + 2*u_σ) = (B*t + 2*δ)*(σ + 3*x)`. -/
theorem lemma1_asymmetric_surplus_identity (a B t δ σ x : Int) :
    let g := B - 2 * a
    let bt := B * (1 - 3 * t) - 6 * δ
    let z := x + σ * t
    let q2 := -(g * σ * t)
    let u2 := (bt - g) * x - 2 * σ * δ
    2 * a * z - (q2 + u2) = (B * t + 2 * δ) * (σ + 3 * x) := by
  dsimp only
  have h1 : B * (1 - 3 * t) - 6 * δ - (B - 2 * a) = 2 * a - 3 * B * t - 6 * δ := by
    rw [Int.mul_sub, Int.mul_one]
    have hmul : B * (3 * t) = 3 * B * t := by
      rw [← Int.mul_assoc, Int.mul_comm B 3]
    rw [hmul]; omega
  rw [h1]
  have e1 : 2 * a * (x + σ * t) = 2 * a * x + 2 * a * σ * t := by
    rw [Int.mul_add, ← Int.mul_assoc (2 * a) σ t]
  have e2 : -((B - 2 * a) * σ * t) = 2 * a * σ * t - B * σ * t := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  have e3 : (2 * a - 3 * B * t - 6 * δ) * x = 2 * a * x - 3 * B * t * x - 6 * δ * x := by
    rw [Int.sub_mul, Int.sub_mul]
  have e4 : (B * t + 2 * δ) * (σ + 3 * x) = B * σ * t + 3 * B * t * x + 2 * σ * δ + 6 * δ * x := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : B * t * σ = B * σ * t := Int.mul_right_comm B t σ
    have c2 : B * t * (3 * x) = 3 * B * t * x := by
      rw [← Int.mul_assoc, Int.mul_comm (B * t) 3, ← Int.mul_assoc, Int.mul_assoc 3 B t]
    have c3 : 2 * δ * σ = 2 * σ * δ := Int.mul_right_comm 2 δ σ
    have c4 : 2 * δ * (3 * x) = 6 * δ * x := by
      have h6 : (6 : Int) = 2 * 3 := rfl
      rw [h6]; ac_rfl
    rw [c1, c2, c3, c4]; omega
  rw [e1, e2, e3, e4]
  omega

/-- **Generalized Lemma 1 (Case 2 Termwise Nonnegativity with σ = 1, δ ≥ 0):**
If `B ≥ 0`, `t ≥ 0`, `δ ≥ 0`, and `1 + 3*x ≥ 0` (i.e. `x ≥ -1/3`), then
`(B * t + 2 * δ) * (1 + 3 * x) ≥ 0`. -/
theorem lemma1_asymmetric_case2_nonneg (B t δ x : Int)
    (hB : 0 ≤ B) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hx : 0 ≤ 1 + 3 * x) :
    0 ≤ (B * t + 2 * δ) * (1 + 3 * x) := by
  have hbt : 0 ≤ B * t := Int.mul_nonneg hB ht
  have hfac : 0 ≤ B * t + 2 * δ := by omega
  exact Int.mul_nonneg hfac hx

/-- **Generalized Lemma 1 (Case 1 Exact Cancellation for Shared `t, δ`):**
When `σ₁ + σ₂ + σ₃ = 0` and `x₁ + x₂ + x₃ = 0`, both the angular shifts `q2ᵢ = -g*σᵢ*t`
and the σ-asymmetric surplus terms `(B*t + 2*δ)*(σᵢ + 3*xᵢ)` sum identically to `0`. -/
theorem lemma1_asymmetric_case1_sum_zero (B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int)
    (hσ : σ₁ + σ₂ + σ₃ = 0) (hx : x₁ + x₂ + x₃ = 0) :
    (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
    ((B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
     (B * t + 2 * δ) * (σ₃ + 3 * x₃) = 0) := by
  constructor
  · have hq : -(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = -(g * (σ₁ + σ₂ + σ₃) * t) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; omega
    rw [hq, hσ, Int.mul_zero, Int.zero_mul]; rfl
  · have hs : (B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
              (B * t + 2 * δ) * (σ₃ + 3 * x₃) =
              (B * t + 2 * δ) * ((σ₁ + σ₂ + σ₃) + 3 * (x₁ + x₂ + x₃)) := by
      rw [← Int.mul_add, ← Int.mul_add]
      congr 1; omega
    rw [hs, hσ, hx]; simp

/-- **Marked Memory-Zeroing Sign Safety (`t' > 0 → x > 0`) for BOTH `σ = 1` and `σ = -2`:**
Scaled so `D > 0` represents `1/2`. If `b > 0`, `0 ≤ δ`, `4*δ < D` (i.e. `δ < 1/8`),
`σ ∈ {1, -2}`, and `b*x - 2*σ*δ > D`, then `x > 0` (so zeroing `h' = 0` preserves `h' ≥ -κ*x`). -/
theorem lemma1_marked_zeroing_pos_x (D b δ σ x : Int)
    (hb : 0 < b) (hδ : 0 ≤ δ) (hδ_small : 4 * δ < D)
    (hσ : σ = 1 ∨ σ = -2) (hmark : D < b * x - 2 * σ * δ) :
    0 < x := by
  have hbx : 0 < b * x := by
    cases hσ with
    | inl h1 => rw [h1] at hmark; omega
    | inr h2 => rw [h2] at hmark; omega
  by_cases hx : 0 < x
  · exact hx
  · have hxle : x ≤ 0 := by omega
    have hble : 0 ≤ b := by omega
    have hprod : b * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hble hxle
    omega

/-- **Lemma 1 (No-High-Branch Carry Exclusion):**
Scaled so `D` represents `1/2`: if `Σqᵢ ≥ 0`, `Σpᵢ ≥ 0`, `pᵢ < yᵢ`, and `Σ(qᵢ + yᵢ) = D`,
then `Σyᵢ ≤ D` and NO `i ∈ {1,2,3}` can satisfy the high-branch condition `yᵢ > D + pᵢ`. -/
theorem lemma1_no_high_branch (D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int)
    (hq : 0 ≤ q₁ + q₂ + q₃) (hp : 0 ≤ p₁ + p₂ + p₃)
    (hy1 : p₁ < y₁) (hy2 : p₂ < y₂) (hy3 : p₃ < y₃)
    (hsum : (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D) :
    (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Lemma 1 (Low-Branch Child Invariants `Σz' = 0` and `Σh' ≥ 0`):**
Scaled by 6 (`1/3 = 2`, `1/2 = 3`): on three low branches (`σ'ᵢ = 1`), `Σzᵢ = 0` and `Σwᵢ = 3`
force `Σ(g*zᵢ + 2*wᵢ - 2) = 0`, and `κ ≥ 0`, `Σxᵢ ≤ 0`, `h'ᵢ = -κxᵢ ∨ (h'ᵢ = 0 ∧ 0 ≤ xᵢ)`
force `Σh'ᵢ ≥ 0`. -/
theorem lemma1_low_children_invariants (g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int)
    (hz : z₁ + z₂ + z₃ = 0) (hw : w₁ + w₂ + w₃ = 3)
    (hκ : 0 ≤ κ) (hx : x₁ + x₂ + x₃ ≤ 0)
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

/-- **Lemma 2 (Midpoint Carry `w_X + w_Z = 2*w_Y - 1` Forces Low–High–Low & Zero-Sum Children):**
Scaled by 12 (`1/3 = 4`, `1/2 = 6`, `3/4 = 9`, `8/3 = 32`). -/
theorem lemma2_midpoint_carry (g κ q p z x yX yZ yY : Int)
    (hXlo : p < yX) (hZlo : p < yZ) (hYhi : yY < p + 9)
    (hcarry : yX + yZ = 2 * yY - 12) :
    (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
    ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
    (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Lemma 3 (Height-Gap Identity & Positivity on Carry `w_X + w_Z - 2*w_Y = 1`):**
Scaled by 4 (`1 = 4`, `-1/4 = -1`). -/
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

end Behrend4cSigned.CarryExclusion

end
