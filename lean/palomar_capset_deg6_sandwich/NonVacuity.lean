-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Non-Vacuity & Statement-Fidelity Witnesses (`lean/palomar_capset_deg6_sandwich/NonVacuity.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetDeg6Sandwich

/-- Concrete inhabited witnesses proving every target proposition is non-vacuous:
    1. Exponential crossover at `n = 22` (`6 * 2756^22 < 3000^22`).
    2. Concrete `cap9_F33` (9 points, line-free) and `cap20_F34` (20 points, line-free).
    3. Concrete odd unit-determinant rungs `k = 5, 7, 11, 13, 17` (`5/7 vs 52/73`,
       `13/16 vs 186/229`, `41/46 vs 910/1021`, `61/67 vs 1596/1753`, `113/121 vs 3856/4129`).
    4. Concrete `yModK3 17` evaluations (`y0Mod 17 = 3630`, `y1Mod 17 = 3390`, `y1/y0 = 113/121`). -/
theorem nonvacuity_checks :
    (6 * (2756 : Nat) ^ 22 < (3000 : Nat) ^ 22) ∧
    (HasAffineLine 3 cap9_F33 = false ∧ HasAffineLine 4 cap20_F34 = false) ∧
    (5 * 73 - 7 * 52 = 1 ∧ 13 * 229 - 16 * 186 = 1 ∧ 41 * 1021 - 46 * 910 = 1 ∧
     61 * 1753 - 67 * 1596 = 1 ∧ 113 * 4129 - 121 * 3856 = 1) ∧
    (y0Mod 17 = 3630 ∧ y1Mod 17 = 3390 ∧ 121 * y1Mod 17 = 113 * y0Mod 17) := by
  decide

end PalomarCapSetDeg6Sandwich
