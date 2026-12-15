-- SPDX-License-Identifier: Apache-2.0
import PalomarSolution

-- NEGATIVE CONTROL: β = 1/12 violates the strict lower endpoint 1/12 < β (since 12β - 1 = 0).
-- Must FAIL Lean 4 elaboration!
theorem bad_beta_at_twelfth :
    ¬ ∃ (f : PlanarNotch.Palomar.Pt → ℝ) (K : ℝ),
      PlanarNotch.Palomar.MidpointLaw (PlanarNotch.Palomar.R (1 / 12)) f ∧
      PlanarNotch.Palomar.OscBounded (PlanarNotch.Palomar.R (1 / 12)) f K :=
  PlanarNotch.Palomar.all_beta_full_domain_impossibility (1 / 12) (by norm_num) (by norm_num)
