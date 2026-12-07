-- SPDX-License-Identifier: Apache-2.0
import Challenge
import Solution

/-!
# Palomar Adversarial Boundary & Sharpness Tests (`lean/palomar_capset_degree6/AdversarialTests.lean`)

Confirms boundary sharpness and rejects over-claimed variants:
  1. At `n = 3` (`3^3 = 27`), the dual upper bound `(26 * t1Dual + (-t2Dual)) / (-t2Dual) > 9`,
     so strict sub-`3^{n-1}` separation starts sharply at `n = 4` (NOT `n = 3`, where `α_3(F_3^3) = 9 = 3^2`!).
  2. The period-84 `(7, 8)` witness fails at `D = 9` (`HasBoundedAP 7 9`), confirming the exact
     staircase drop `31/42 → 36/49` at `D = 9`.
  3. The period-63 `(9, 9)` witness fails at `D = 10` (`HasBoundedAP 9 10`).
  4. Adding `2` to `[0, 1, 3, 4]` creates a line in `F_3^2` (`hasLine3 [0, 1, 2, 3, 4] = true`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetDegree6

theorem adversarial_checks :
    -- 1. Sharp dimension threshold: n = 3 does NOT beat 3^2 = 9, whereas n = 4 strictly beats 3^3 = 27!
    (9 * (-t2Dual) < 26 * t1Dual + (-t2Dual)) ∧
    (80 * t1Dual + (-t2Dual) < 27 * (-t2Dual)) ∧
    -- 2. Adding a 5th point to the 4-cap {0,1,3,4} creates a line!
    hasLine3 [0, 1, 2, 3, 4] = true ∧
    -- 3. witnessK7D8 repeated twice contains a step-9 7-AP (starts at index 8: 8,17,26,35,44,53,62)!
    HasBoundedAP 7 9 (witnessK7D8 ++ witnessK7D8) ∧
    -- 4. witnessK9D9 repeated twice contains a step-10 9-AP (starts at index 6: 6,16,26,36,46,56,66,76,86)!
    HasBoundedAP 9 10 (witnessK9D9 ++ witnessK9D9) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨8, 9, by decide, by decide, fun j hj => ?_⟩
    have h : (List.range 7).all (fun i => (witnessK7D8 ++ witnessK7D8)[8 + i * 9]? == some true) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  · refine ⟨6, 10, by decide, by decide, fun j hj => ?_⟩
    have h : (List.range 9).all (fun i => (witnessK9D9 ++ witnessK9D9)[6 + i * 10]? == some true) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))

end PalomarCapSetDegree6
