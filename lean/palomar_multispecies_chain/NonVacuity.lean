-- SPDX-License-Identifier: Apache-2.0
import Challenge
import Solution

/-!
# Palomar Non-Vacuity Verification (`lean/palomar_multispecies_chain/NonVacuity.lean`)

Confirms that all definitions and targets in `Challenge.lean` are mathematically non-vacuous:
explicit positive witness densities, genuine AP-free indicator feasibility, and non-triviality
of the 146-state Bellman-Ford potential `cert146K9D3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarMultiSpeciesChain

theorem nonvac_subkrawtchouk_cap_h3 :
    (SubKrawtchoukCapAndH3Loc.FeasibleL2LocF3 2 162 (Lasserre2CapSetBarrier.muCap 2) ∧
      Lasserre2Cert.sumObj 9 (Lasserre2CapSetBarrier.muCap 2) = 486) ∧
    (SubKrawtchoukCapAndH3Loc.FeasibleL2LocH3 10 60000 Lasserre2Sharp10.mu10 ∧
      Lasserre2Cert.sumObj 10 Lasserre2Sharp10.mu10 = 60000) :=
  SubKrawtchoukCapAndH3Loc.subkrawtchouk_cap_h3_nonvacuity

theorem nonvac_k9_period27_density :
    FrontierV023Cert.popcountModP 27 FrontierV023Cert.mask27_k9_D78 = 22 ∧
    FrontierV023Cert.hasKAPAt 9 27 FrontierV023Cert.mask27_k9_D78 0 9 = true :=
  ⟨by decide, FrontierV023Cert.k9_D7_D8_witness_22_27.2.2⟩

theorem nonvac_k8_d10_density :
    FrontierV023Cert.popcountModP 56 FrontierV023Cert.mask56_k8_D10 = 43 ∧
    FrontierV023Cert.hasKAPAt 8 56 FrontierV023Cert.mask56_k8_D10 27 11 = true :=
  ⟨by decide, FrontierV023Cert.k8_D10_witness_43_56.2.2⟩

set_option maxRecDepth 4096 in
theorem nonvac_cert146_active :
    FrontierV023Cert.cert146K9D3.size = 146 ∧
    1 ≤ FrontierV023Cert.phi146 1 :=
  ⟨by decide, FrontierV023Cert.phi146_one_ge_1⟩

end PalomarMultiSpeciesChain
