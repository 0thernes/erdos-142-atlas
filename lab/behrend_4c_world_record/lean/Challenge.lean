-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Behrend4cRecord.RatMath
import Behrend4cRecord.CarryExclusion
import Behrend4cRecord.CertParams

/-!
# Palomar v0.4 Statement-Only Contract (`Challenge.lean`)
-/

namespace Challenge

open Behrend4cRecord.Q
open Behrend4cRecord.CarryExclusion
open Behrend4cRecord.CertParams

def T1_Lemma1SurplusStmt : Prop :=
  ∀ a B t σ x : Int,
    let g := B - 2 * a
    let bt := B * (1 - 3 * t)
    let z := x + σ * t
    let q2 := -(g * σ * t)
    let u2 := (bt - g) * x
    2 * a * z - (q2 + u2) = B * t * (σ + 3 * x)

def T2_Lemma1NoHighBranchStmt : Prop :=
  ∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
    0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
    p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
    (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
    (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃)

def T3_Lemma1ChildrenStmt : Prop :=
  ∀ g κ z₁ z₂ z₃ w₁ w₂ w₃ x₁ x₂ x₃ h'₁ h'₂ h'₃ : Int,
    z₁ + z₂ + z₃ = 0 → w₁ + w₂ + w₃ = 3 → 0 ≤ κ → x₁ + x₂ + x₃ ≤ 0 →
    (h'₁ = -(κ * x₁) ∨ (h'₁ = 0 ∧ 0 ≤ x₁)) →
    (h'₂ = -(κ * x₂) ∨ (h'₂ = 0 ∧ 0 ≤ x₂)) →
    (h'₃ = -(κ * x₃) ∨ (h'₃ = 0 ∧ 0 ≤ x₃)) →
    ((g * z₁ + 2 * w₁ - 2) + (g * z₂ + 2 * w₂ - 2) + (g * z₃ + 2 * w₃ - 2) = 0) ∧
    (0 ≤ h'₁ + h'₂ + h'₃)

def T4_Lemma2MidpointCarryStmt : Prop :=
  ∀ g κ q p z x yX yZ yY : Int,
    p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
    (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
    ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
    (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0)

def T5_Lemma3HeightGapStmt : Prop :=
  ∀ wX wY wZ : Int,
    wX + wZ = 2 * wY + 4 → -1 < wY →
    0 < wX * wX + wZ * wZ - 2 * (wY * wY)

def T6_WorldRecordConversionStmt : Prop :=
  (qGuLam <q qLam) ∧ (qTargetC4c <q qGuC4c) ∧
  (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
  (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat)

def T7_GeometryAndConcavityStmt : Prop :=
  (mkQ 2 3 <q qA) ∧ (qA <q mkQ 7 10) ∧
  (mkQ (-17) 100 <q qG) ∧ (qG <q mkQ (-4) 25) ∧
  (ofNat 0 <q qT) ∧ (qT <q mkQ 11 1000) ∧
  (mkQ 229 200 <q (qB * (ofNat 1 - ofNat 3 * qT)).reduce) ∧
  (qB <q mkQ 6 5) ∧
  (qR * (ofNat 2 * (qB - qG)) ≈ ofNat 1) ∧
  (qCChi ≤q qChiNeg * (ofNat 4 * (qB - qG))) ∧
  (ofNat 3 * qCChi ≤q qChiPos * (ofNat 4 * (qB - qG))) ∧
  (qEpsM * (mkQ 13 144 + qR * qR * mkQ 1 2) ≤q qMixedCoeff) ∧
  (mkQ 108 100 * ofNat 3 * qB * qB + mkQ 18 100 ≤q mkQ 475 100) ∧
  (qKappa * (mkQ 2 3 - qR) * mkQ 1 4 * mkQ 1 2 <q mkQ 1 4000) ∧
  (mkQ 475 (100 * 8 * 49152 * 49152) + mkQ 1 (4000 * 4 * 49152) ≤q mkQ 3 20 * (qAux - qLam)) ∧
  (mkQ (-4) 5 * mkQ 1 18 + mkQ 17 100 * (mkQ 2 5 ^ 3) <q mkQ (-1) 32) ∧
  (mkQ 6 16 * qLam * qLam * qB <q mkQ 27 4 * qB * qB * (mkQ 1 32 - mkQ 1 200))

end Challenge
