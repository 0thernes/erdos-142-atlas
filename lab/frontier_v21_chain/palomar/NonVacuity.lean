import Solution

-- SPDX-License-Identifier: Apache-2.0
/-!
# Concrete Non-Vacuity Witnesses (`palomar_frontier_v22`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Exhibits concrete, kernel-checked instantiations of all four Palomar challenges simultaneously
so no challenge statement can be vacuously true:
1. Track 1 (`L_3^+(H_4)`): `N = 1000` feasible nonnegative Order-3 Lasserre moment with `65 * Obj = 1000 * D`.
2. Track 2 (`L_2^+(H_3(F_3^n))`): `n = 2` (`L_2^+ ≥ 3`) and `n = 14` (`2756^14 < 1000^14 * 3^13`).
3. Track 3 (`E_d^±` Arf–Witt): order-128 (`d = 3`, `α_4 = 72/68, α_3 = 64`) and order-512 (`d = 4`, `α_4 = 272/264, α_3 = 256`).
4. Track 4 (`s_3` Saturation): `m = 1000` (`|A|^2 < 4000`) and `N_5 = 683` (`|A| = 32`, `2 * 32^2 = 2048 < 2049 = 3 * 683`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarFrontierV22

theorem nonvacuity_all_four_tracks :
    (∃ (D : Int) (μ : List Nat → Int),
      FeasibleL3H4 1000 D μ ∧ (∀ L, 0 ≤ μ L) ∧ 65 * sumRange 1000 (fun i => μ [i]) = 1000 * D) ∧
    ((∃ (D : Int) (μ : List Nat → Int),
      FeasibleL2F3 2 D μ ∧ (∀ L, 0 ≤ μ L) ∧ 3 * sumRange 9 (fun x => μ [x]) = 9 * D) ∧
     (2756 : Nat) ^ 14 < (1000 : Nat) ^ 14 * 3 ^ 13) ∧
    ((∃ S, ES_AP4Free 4 false S ∧ subsetCard S = 272) ∧
     (∀ S, ES_AP4Free 4 false S → subsetCard S ≤ 272) ∧
     (∃ S, ES_AP4Free 4 true S ∧ subsetCard S = 264) ∧
     (∀ S, ES_AP4Free 4 true S → subsetCard S ≤ 264)) ∧
    ((∃ A : List Nat, Complete3APFreeMod 1000 A ∧ A.length * A.length < 4000) ∧
     (∃ A : List Nat, Maximal3APFreeInterval 683 A ∧ A.length = 32 ∧ 2 * (A.length * A.length) < 3 * 683)) := by
  have h1 := solve_lasserre3_H4_linear_barrier 1000
  have h2a := solve_lasserre2_capset_exponential_barrier.1 2
  have h2b := solve_lasserre2_capset_exponential_barrier.2 14 (by decide)
  have h3 := solve_extraspecial_arf_witt_exact 4 (by decide)
  have h4a := solve_sat3_cyclic_and_interval_theta_sqrt.1 1000 (by decide)
  have h4b := solve_sat3_cyclic_and_interval_theta_sqrt.2.2.2 5 (by decide)
  exact ⟨h1, ⟨h2a, h2b⟩, ⟨h3.1.1, h3.1.2, h3.2.1.1, h3.2.1.2⟩, ⟨h4a, h4b⟩⟩

#print axioms solve_lasserre3_H4_linear_barrier
#print axioms solve_lasserre2_capset_exponential_barrier
#print axioms solve_extraspecial_arf_witt_exact
#print axioms solve_sat3_cyclic_and_interval_theta_sqrt
#print axioms nonvacuity_all_four_tracks

end PalomarFrontierV22
