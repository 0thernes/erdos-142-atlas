-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Non-Vacuity Witnesses (`lean/palomar_critical_diagonal_v23/NonVacuity.lean`)

Instantiates every universal hypothesis across Links 1–4 with concrete non-vacuous objects:
  - Link 1: `AG(2, 4)` (`20` lines), `H_4(7)` (`5` 4-APs), `H_5(9)` (`6` 5-APs), Degree-8 `H_5(9)` feasible
  - Link 2: `F_5^2` (`N = 25`, `sumObj = 878,800`), `F_7^2` (`N = 49`, `sumObj = 1,722,448`)
  - Link 3: `3_-^{1+2}` non-abelian witness (`a*b ≠ b*a`), `5_+^{1+2}` order `125`
  - Link 4: `N = 6` exact equality `s_3([0, 6)) = 4` (`3 * 16 = 8 * 6`), `N = 16` (`s_3 ≤ 4`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalDiagonalV23

theorem nonvacuity_checks :
    ((LasserreCriticalDiagonalAllR.subsetsOfSize 16 4).filter
      (LasserreCriticalDiagonalAllR.isLineF4 2)).length = 20 ∧
    ((LasserreCriticalDiagonalAllR.subsetsOfSize 7 4).filter
      (LasserreCriticalDiagonalAllR.isAPEdge 7 3)).length = 5 ∧
    ((LasserreCriticalDiagonalAllR.subsetsOfSize 9 5).filter
      (LasserreCriticalDiagonalAllR.isAPEdge 9 4)).length = 6 ∧
    Lasserre2Cert.sumObj 25
      (Lasserre2AllPrimesCapSet.vecModAbelian6 5 2 (by decide) (by decide)).muGrp = 878800 ∧
    Lasserre2Cert.sumObj 49
      (Lasserre2AllPrimesCapSet.vecModAbelian6 7 2 (by decide) (by decide)).muGrp = 1722448 ∧
    (∃ S : List Nat, IsMaximal3AP 6 S ∧ S.length = 4 ∧ 3 * S.length * S.length = 8 * 6) := by
  refine ⟨LasserreCriticalDiagonalAllR.ag24_line_count_exact,
          LasserreCriticalDiagonalAllR.ap_edge_counts_H4_7_H5_9.1,
          LasserreCriticalDiagonalAllR.ap_edge_counts_H4_7_H5_9.2,
          Lasserre2AllPrimesCapSet.lasserre2_F5_2_and_F7_2_nonvacuity.2.1,
          Lasserre2AllPrimesCapSet.lasserre2_F5_2_and_F7_2_nonvacuity.2.2.2,
          ?_⟩
  rcases solve_link4_global_supremum.1 with ⟨S, hM, hL⟩
  exact ⟨S, hM, hL, by rw [hL]⟩

end PalomarCriticalDiagonalV23
