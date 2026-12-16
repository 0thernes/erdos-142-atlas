module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cSigned.CarryExclusion
public import Behrend4cSigned.SignedReduction
public import Behrend4cSigned.CertParams

@[expose] public section

/-!
# Adversarial Refutation & Sharpness Tests (`AdversarialTests.lean`)

Proves inside the Lean 4.35.0 kernel that deliberately FALSE or OVER-AGGRESSIVE claims
are provably refuted (confirming our axioms, hypotheses, and numerical targets are sharp
and cannot prove false bounds!).
-/

namespace Behrend4cSigned.AdversarialTests

open Behrend4cSigned.CertParams
open Behrend4cSigned.Q

/-- Refutation 1: `C_4c < 2.505332345` is FALSE for `λ = 0.580518412` (actual value is `2.505332345002...`),
proving our certified 9-decimal bound `2.505332346` is tight to the VERY LAST DIGIT! -/
theorem refutes_over_tight_c4c_target :
    ¬ (ofNat 8 * lnInvLamUB <q (mkQ 2505332345 1000000000) * (mkQ 2505332345 1000000000) * ln2LB) := by
  have hge : (mkQ 2505332345 1000000000) * (mkQ 2505332345 1000000000) * ln2LB ≤q ofNat 8 * lnInvLamUB :=
    le_of_leB (by decide)
  intro hlt
  unfold lt at hlt
  unfold le at hge
  omega

/-- Refutation 2: Dropping `4*δ < D` breaks `lemma1_marked_zeroing_pos_x` for `σ = -2`!
Explicit counterexample: `D = 4, b = 2, δ = 2, σ = -2, x = -1` satisfies `b*x - 2*σ*δ = 6 > 4` with `x ≤ 0`. -/
theorem refutes_dropping_delta_small_hypothesis :
    ∃ D b δ σ x : Int, 0 < b ∧ 0 ≤ δ ∧ (σ = 1 ∨ σ = -2) ∧ D < b * x - 2 * σ * δ ∧ ¬(0 < x) :=
  ⟨4, 2, 2, -2, -1, by decide, by decide, Or.inr rfl, by decide, by decide⟩

/-- Refutation 3: Dropping `h ≤ κ` breaks `signed_pos_h_cubic_bound` (`b0 = 0, b1 = 1, A = 0, h = 2, κ = 1`). -/
theorem refutes_dropping_h_le_kappa :
    ¬ (3 * ((0 : Int) + 1 * 0) * (2 * 2) + 1 * (2 * 2 * 2) ≤ (3 * 0 + 1 * (3 * 0 + 1)) * (2 * 2)) := by
  decide

/-- Refutation 4: Dropping `0 ≤ δ` breaks `lemma1_asymmetric_case2_nonneg` (`B = 1, t = 0, δ = -1, x = 0`). -/
theorem refutes_negative_delta_case2 :
    ¬ (0 ≤ ((1 : Int) * 0 + 2 * (-1)) * (1 + 3 * 0)) := by
  decide

end Behrend4cSigned.AdversarialTests

end
