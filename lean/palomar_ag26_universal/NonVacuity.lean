-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Non-Vacuity Witnesses (`lean/palomar_ag26_universal/NonVacuity.lean`)

Demonstrates non-vacuity of every predicate and parameter regime in `Challenge.lean` and `Solution.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG26Universal

theorem nonvac_F5_sq_lasserre :
    ∃ μ : Lasserre2Cert.Supp4 → Int,
      Lasserre2AllOddAbelian.FeasibleL2Fp 5 2 60000 μ ∧
      Lasserre2Cert.sumObj 25 μ = 150000 :=
  Lasserre2AllOddAbelian.nonvacuity_F5_sq

theorem nonvac_F7_sq_lasserre :
    ∃ μ : Lasserre2Cert.Supp4 → Int,
      Lasserre2AllOddAbelian.FeasibleL2Fp 7 2 60000 μ ∧
      Lasserre2Cert.sumObj 49 μ = 294000 :=
  Lasserre2AllOddAbelian.nonvacuity_F7_sq

theorem nonvac_k10_period23_density :
    countRange (periodicSet 23 7331775) 23 = 20 ∧
    avoidsKAPModP 10 23 7331775 3 = true := by
  exact ⟨by decide, by decide⟩

theorem nonvac_k10_period30_density :
    countRange (periodicSet 30 535820799) 30 = 26 ∧
    avoidsKAPModP 10 30 535820799 4 = true := by
  exact ⟨by decide, by decide⟩

end PalomarAG26Universal
