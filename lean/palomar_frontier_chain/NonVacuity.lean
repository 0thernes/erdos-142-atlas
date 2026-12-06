import Solution

-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Concrete Non-Vacuity Witnesses (`palomar_frontier_chain`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Instantiates concrete non-vacuous witnesses across all 4 links of the interlocked frontier chain.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarFrontierChain

open LasserreAllLevelBarrier (FeasibleLt sumObj)
open Lasserre2Cert (FeasibleL2)
open Lasserre2Sharp10 (mu10)
open Z4RankObstruction (Z4Pow)
open SabatiniNilpotentBridge (ExactMaxK Heis3 F3Cube)
open CyclicSaturationSqrt (IsComplete3APFreeMod)

theorem nonvacuity_all_four_links :
    (FeasibleL2 1000 60000 mu10 ∧ Lasserre2Cert.sumObj 1000 mu10 = 6000000) ∧
    (∃ μ, FeasibleLt 4 2 100 2401 μ ∧ 7 * sumObj 100 μ = 200 * 2401) ∧
    ((Z4Pow 4).LowerBound 128 ∧ (Z4Pow 4).UpperBound 133) ∧
    (ExactMaxK Heis3 3 9 ∧ ExactMaxK F3Cube 3 9) ∧
    (∃ A : List Nat, IsComplete3APFreeMod 100 A ∧ A.length * A.length < 400) := by
  refine ⟨Lasserre2Sharp10.lasserre2_sharp_10_nonvacuity, ?_, solve_z4pow4_record_bracket,
          solve_heis3_exact_nine, ?_⟩
  · obtain ⟨μ, hf, _, hobj⟩ := LasserreAllLevelBarrier.lasserre2_H4_two_sevenths 100
    exact ⟨μ, hf, by omega⟩
  · obtain ⟨A, hA, hsz⟩ := solve_csajbok_nagy_dichotomy.1 100 (by decide)
    exact ⟨A, hA, by omega⟩

end PalomarFrontierChain
