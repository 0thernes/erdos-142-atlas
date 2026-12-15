-- SPDX-License-Identifier: Apache-2.0
import PalomarSolution

-- NEGATIVE CONTROL: β = 13/100 violates the upper endpoint β ≤ 1/8.
-- Must FAIL Lean 4 elaboration!
theorem bad_beta_above_eighth :
    ¬ ∃ (f : PlanarNotch.Palomar.Pt → ℝ) (K : ℝ),
      PlanarNotch.Palomar.MidpointLaw (PlanarNotch.Palomar.R (13 / 100)) f ∧
      PlanarNotch.Palomar.OscBounded (PlanarNotch.Palomar.R (13 / 100)) f K :=
  PlanarNotch.Palomar.all_beta_full_domain_impossibility (13 / 100) (by norm_num) (by norm_num)
