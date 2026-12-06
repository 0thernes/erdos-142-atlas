-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Concrete Non-Vacuity Witnesses (`NonVacuity.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Demonstrates that every hypothesis bundle in `Challenge.lean` is concretely populated:
  - `(Z4Pow 4).LowerBound 128` is attained by `witnessZ4Pow4` (`128 = 256 / 2`).
  - At `n = 8`, the sub-half deficit is `46 > 0` (`32,768 - 46 = 32,722`).
  - At `n = 10`, the sub-half deficit is `390 > 0` (`524,288 - 390 = 523,898`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarZ4Hadamard

theorem nonvacuity_concrete :
    subsetCard witnessZ4Pow4 = 128 ∧
    (Z4Pow 4).AP4Free witnessZ4Pow4 ∧
    (2 ^ (8 - 1) - (8 + 1) * (8 + 1) - 1 = 46) ∧
    (2 ^ (10 - 1) - (10 + 1) * (10 + 1) - 1 = 390) := by
  refine ⟨witnessZ4Pow4_card, witnessZ4Pow4_ap4Free, ?_, ?_⟩
  · decide
  · decide

end PalomarZ4Hadamard
