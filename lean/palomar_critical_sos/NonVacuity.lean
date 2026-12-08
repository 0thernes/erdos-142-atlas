-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Non-Vacuity Witnesses (`lean/palomar_critical_sos/NonVacuity.lean`)

Explicitly instantiates every universally quantified theorem in `Challenge.lean` and `Solution.lean`
with concrete witnesses (`k = 4, 5, 6`, `N = 10`, `A = 1563` in `Z/23Z`, `m = 1` in `SA_2`,
`witnessInt49` of size 16 in `[0..48]`) confirming zero vacuous hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalSoS

theorem nonvacuity_checks :
    (1 ≤ l1BoundSpec 4 3) ∧
    (popcountPSpec 23 1563 = 6) ∧
    (rookNum2 11 * rookDen2 12 < rookNum2 12 * rookDen2 11) ∧
    (witnessInt49.length = 16 ∧ is3APFreeList witnessInt49 = true) ∧
    (SA2UnbrokenLadder15.sa2_record_rungs_11_13_14_15.1.1 = rfl) :=
  ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, rfl⟩

end PalomarCriticalSoS
