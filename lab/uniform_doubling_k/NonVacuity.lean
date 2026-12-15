-- SPDX-License-Identifier: Apache-2.0
import PalomarSolution

/-!
# Non-Vacuity Witnesses for `erdos-142-uniform-doubling-k`

Explicit witnesses showing every hypothesis bundle in Theorems 1–6 is inhabited and
non-degenerate (e.g., `r 4 2 = 2`, `r 4 4 ≤ 3`, `r 6 5 = 5`, `r 6 6 ≤ 5`, and concrete
instantiations of every headline theorem).
-/

namespace UniformDoublingK.NonVacuity

open UniformDoublingK.Palomar
open UniformDoublingK.Core

theorem witness_r4_2 : r 4 2 = 2 := r_eq_self_of_lt (by decide)
theorem witness_r4_4_le_3 : r 4 4 ≤ 3 := r_lt_self_of_ge (by decide) (by decide)
theorem witness_r6_5 : r 6 5 = 5 := r_eq_self_of_lt (by decide)
theorem witness_r6_6_le_5 : r 6 6 ≤ 5 := r_lt_self_of_ge (by decide) (by decide)

theorem nonvac_thm1_k16 : 11 * r 16 10 ≤ 6 * r 16 20 :=
  all_k_cantor_doubling 16 3 5 10 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nonvac_thm2_M3_k16 : 10 * r 16 7 ≤ 4 * r 16 21 :=
  all_k_general_multiplier_cantor 3 16 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nonvac_thm3_ceiling_k6 : 1 ≤ 3 ∧ 3 * r 6 6 ≤ 5 * r 6 3 :=
  universal_ceiling_all_M 2 6 (by decide) (by decide)

theorem nonvac_thm4_first_order_k16 :
    let d := bitLen 16
    let m := ((16 - 3) * (16 - 1 - d)) / (2 * (16 - 1))
    1 ≤ m ∧ (2 * m + 1) * r 16 10 ≤ (m + 1) * r 16 20 :=
  all_k_exact_first_order_rate 16 10 (by decide) (by decide)

theorem nonvac_thm5_q10 :
    ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → ∀ N : Nat, 1 ≤ N → 19 * r k N ≤ 10 * r k (2 * N) :=
  inf_doubling_tends_to_two 10 (by decide)

end UniformDoublingK.NonVacuity
