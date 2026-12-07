-- SPDX-License-Identifier: Apache-2.0

import Solution

/-!
# Palomar Non-Vacuity Witnesses (`lean/palomar_ag27_spectral_sos/NonVacuity.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG27SpectralSoS

/-- Concrete non-vacuity checks confirming every target theorem is inhabited and non-degenerate:
    1. `witness428` has exact cardinality `428` (`> 386`) and is 4-AP-free in `(ℤ/4ℤ)^5`.
    2. `foldedCube7Witness22` (`W_0 ∪ W_2 ∪ W_5`) has exact cardinality `22` in `□_7`.
    3. `ceilKthRoot 3 27 = 3`, `ceilKthRoot 3 28 = 4`, `ceilKthRoot 4 81 = 3`, `ceilKthRoot 4 82 = 4`.
    4. Exact boundary 3-AP twin `[0, 2] ∈ kapTwin3 1 4` (`v = 4 u`: `[0,1,2]` and `[0,2,4]` are both 3-APs!). -/
theorem nonvacuity_witnesses :
    (is4APFreeZ4Pow5 witness428 ∧ cardFin witness428 = 428) ∧
    (cardFin foldedCube7Witness22 = 22) ∧
    (ceilKthRoot 3 27 = 3 ∧ ceilKthRoot 3 28 = 4 ∧ ceilKthRoot 4 81 = 3 ∧ ceilKthRoot 4 82 = 4) ∧
    ([0, 2] ∈ kapTwin3 1 4) := by
  refine ⟨solve_Target_Z4Pow5_428_Witness_And_Projective.1, by decide, by decide, by decide⟩

end PalomarAG27SpectralSoS
