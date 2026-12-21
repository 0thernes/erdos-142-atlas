module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cSigned.RatMath
public import Behrend4cSigned.CertParams

/-!
# Palomar v0.4 Challenge Interface (`Challenge.lean`)

CHALLENGE PLACEHOLDER. The `sorry` proofs in this file are intentional statement
placeholders, not certified theorems and not a solution of Erdős #142.
-/

@[expose] public section

namespace Challenge

open Behrend4cSigned.Q
open Behrend4cSigned.CertParams

theorem t1_asymmetric_lemma1_surplus :
    ∀ a B t δ σ x : Int,
      let g := B - 2 * a
      let bt := B * (1 - 3 * t) - 6 * δ
      let z := x + σ * t
      let q2 := -(g * σ * t)
      let u2 := (bt - g) * x - 2 * σ * δ
      2 * a * z - (q2 + u2) = (B * t + 2 * δ) * (σ + 3 * x) := by
  sorry

theorem t2_asymmetric_case1_case2_zeroing :
    (∀ B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int,
      σ₁ + σ₂ + σ₃ = 0 → x₁ + x₂ + x₃ = 0 →
      (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
      ((B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
       (B * t + 2 * δ) * (σ₃ + 3 * x₃) = 0)) ∧
    (∀ B t δ x : Int, 0 ≤ B → 0 ≤ t → 0 ≤ δ → 0 ≤ 1 + 3 * x →
      0 ≤ (B * t + 2 * δ) * (1 + 3 * x)) ∧
    (∀ D b δ σ x : Int, 0 < b → 0 ≤ δ → 4 * δ < D → (σ = 1 ∨ σ = -2) →
      D < b * x - 2 * σ * δ → 0 < x) := by
  sorry

theorem t3_carry_exclusion_and_height_gap :
    (∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
      0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
      p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
      (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
      (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃)) ∧
    (∀ g κ q p z x yX yZ yY : Int,
      p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
      (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
      ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
      (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0)) ∧
    (∀ wX wY wZ : Int, wX + wZ = 2 * wY + 4 → -1 < wY →
      0 < wX * wX + wZ * wZ - 2 * (wY * wY)) := by
  sorry

theorem t4_signed_memory_reduction_algebra :
    (∀ b0 b1 A h κ : Int, 0 ≤ b1 → 0 ≤ h → h ≤ κ →
      3 * (b0 + b1 * A) * (h * h) + b1 * (h * h * h) ≤ (3 * b0 + b1 * (3 * A + κ)) * (h * h)) ∧
    (∀ b0 b1 A t : Int, 0 ≤ b1 → 0 ≤ t →
      3 * (b0 + b1 * A) * (t * t) - b1 * (t * t * t) ≤ 3 * (b0 + b1 * A) * (t * t)) ∧
    (∀ base qTerm eTerm cTerm : Int, 0 ≤ qTerm → 0 ≤ eTerm → 0 ≤ cTerm →
      base - qTerm - eTerm - cTerm ≤ base) ∧
    (∀ κ s α₁ h : Int, 0 ≤ κ → 0 ≤ s → α₁ ≤ 0 → κ * s * α₁ * (h * h) ≤ 0) ∧
    (∀ δ : Int, (2 * (-(2 * 1 * δ)) + 1 * (-(2 * (-2) * δ)) = 0) ∧
      (2 * ((1 : Int) * 1) + 1 * ((-2 : Int) * (-2)) = 6)) := by
  sorry

theorem t5_world_record_beats_all_and_conversion :
    (qKawLam <q qLam) ∧ (qKawGhat <q qLam) ∧
    (qTargetC4c <q qKawC4c) ∧ (qTargetC4c <q qDonP17C4c) ∧ (qTargetC4c <q qGuC4c) ∧
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) := by
  sorry

theorem t6_geometry_plateau_chord_and_concavity :
    (qB * qInvB ≈ ofNat 1) ∧ ((qB - qG) * qInvBmG ≈ ofNat 1) ∧
    (qT * qInvT ≈ ofNat 1) ∧ (qBtT * qInvBtT ≈ ofNat 1) ∧ ((qBtT - qG) * qInvBtTmG ≈ ofNat 1) ∧
    (qB * qDeltaHMax * mkQ 1 2 <q mkQ 3 100000) ∧
    (mkQ 475 (100 * 8 * 49152 * 49152) + mkQ 3 (100000 * 4 * 49152) ≤q mkQ 3 20 * (qAux - qLam)) ∧
    (mkQ 475 (100 * 8 * 49152 * 49152) + mkQ 9 (40000 * 4 * 49152) ≤q mkQ 7 20 * (qAux - qLam)) ∧
    (qPosCurvUB <q qNegCurvLB) := by
  sorry

end Challenge

end
