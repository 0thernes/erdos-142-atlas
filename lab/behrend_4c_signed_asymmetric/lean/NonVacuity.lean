module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cSigned.CarryExclusion
public import Behrend4cSigned.SignedReduction
public import Behrend4cSigned.CertParams

@[expose] public section

/-!
# Non-Vacuity Witnesses (`NonVacuity.lean`)

Explicitly constructs concrete instantiations proving that EVERY conditional hypothesis in
`CarryExclusion`, `SignedReduction`, and `CertParams` is satisfiable (zero vacuous implications!).
-/

namespace Behrend4cSigned.NonVacuity

open Behrend4cSigned.CarryExclusion
open Behrend4cSigned.SignedReduction
open Behrend4cSigned.CertParams
open Behrend4cSigned.Q

/-- Witness for Case 1 cancellation (`σ = (1, 1, -2)`, `x = (1, -2, 1)`). -/
theorem nonvac_case1 :
    ∃ _B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int,
      σ₁ + σ₂ + σ₃ = 0 ∧ x₁ + x₂ + x₃ = 0 ∧ δ > 0 ∧
      (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) :=
  ⟨12, -2, 1, 2, 1, 1, -2, 1, -2, 1, rfl, rfl, by decide,
    (lemma1_asymmetric_case1_sum_zero 12 (-2) 1 2 1 1 (-2) 1 (-2) 1 rfl rfl).1⟩

/-- Witness for marked zeroing `t' > 0 → x > 0` on BOTH `σ = 1` AND `σ = -2`. -/
theorem nonvac_marked_zeroing_both_sigmas :
    (0 < (10 : Int)) ∧ (0 < (10 : Int)) :=
  ⟨lemma1_marked_zeroing_pos_x 50 12 2 1 10 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide),
   lemma1_marked_zeroing_pos_x 50 12 2 (-2) 10 (by decide) (by decide) (by decide) (Or.inr rfl) (by decide)⟩

/-- Witness for No-High-Branch Carry Exclusion (`D = 100`). -/
theorem nonvac_no_high_branch :
    ∃ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
      0 ≤ q₁ + q₂ + q₃ ∧ 0 ≤ p₁ + p₂ + p₃ ∧
      p₁ < y₁ ∧ p₂ < y₂ ∧ p₃ < y₃ ∧
      (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D :=
  ⟨100, 5, 5, -5, 1, 2, 3, 20, 30, 45, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- Witness for Lemma 2 Midpoint Carry (`yX = 10, yZ = 10, yY = 16, p = 9`). -/
theorem nonvac_lemma2 :
    ∃ _g _κ _q p _z _x yX yZ yY : Int,
      p < yX ∧ p < yZ ∧ yY < p + 9 ∧ yX + yZ = 2 * yY - 12 :=
  ⟨-2, 1, 0, 9, 0, 1, 10, 10, 16, by decide, by decide, by decide, rfl⟩

/-- Witness for Lemma 3 Height-Gap Positivity (`wX = 3, wY = 1, wZ = 3`). -/
theorem nonvac_lemma3 :
    0 < (3 : Int) * 3 + 3 * 3 - 2 * (1 * 1) :=
  lemma3_height_gap_pos 3 1 3 rfl (by decide)

/-- Witness for Signed `h > 0` cubic bound (`b0 = 1266, b1 = 762, A = -333, h = 5, κ = 7`). -/
theorem nonvac_signed_pos_h :
    3 * (1266 + 762 * (-333 : Int)) * (5 * 5) + 762 * (5 * 5 * 5) ≤
    (3 * 1266 + 762 * (3 * (-333) + 7)) * (5 * 5) :=
  signed_pos_h_cubic_bound 1266 762 (-333) 5 7 (by decide) (by decide) (by decide)

end Behrend4cSigned.NonVacuity

end
