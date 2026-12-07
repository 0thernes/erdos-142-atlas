-- SPDX-License-Identifier: Apache-2.0

import Z4WalshHoffmanCollapse
import LasserreLocalizingCriticalAllR
import LasserreSuperCriticalAllK
import Lasserre2DPhaseDiagramMaster

/-!
# Standard-Axiom Audit for the `AG27` / Paper 19 Four-Link Frontier Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Audits `#print axioms` on EVERY headline theorem across all four modules:
1. `Z4WalshHoffmanCollapse` (Link 1: Walsh–Hoffman `Ω(4^n/n)` collapse, `428 ≤ α_4(Z_4^5) ≤ 488`, folded 7-cube `22 ≤ α(□_7) ≤ 26`)
2. `LasserreLocalizingCriticalAllR` (Link 2: All-order critical-diagonal full-localizing Lasserre barrier, `∀ r ≥ 3`)
3. `LasserreSuperCriticalAllK` (Link 3: Universal super-critical full-localizing Lasserre barrier `Ω_k(N^{1 - 1/k})`, `∀ k ≥ 3`)
4. `Lasserre2DPhaseDiagramMaster` (Link 4: Complete 2D full-localizing Lasserre phase diagram `∀ 2 ≤ r ≤ k, k ≥ 3` + 4-link master theorem)

Every single theorem must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms!
-/

-- Link 1: Walsh-Hoffman Z_4^n Macroscopic Collapse & Folded 7-Cube
#print axioms Z4WalshHoffmanCollapse.walsh_hoffman_folded_cube
#print axioms Z4WalshHoffmanCollapse.nonHyperplane_odd_cycle_spectral_bound
#print axioms Z4WalshHoffmanCollapse.z4Pow_walsh_hoffman_all_n
#print axioms Z4WalshHoffmanCollapse.z4Pow_macroscopic_collapse_all_ge_6
#print axioms Z4WalshHoffmanCollapse.heavy_hyperplane_f2_5_le_22
#print axioms Z4WalshHoffmanCollapse.z4Pow5_heavy_card_le_474
#print axioms Z4WalshHoffmanCollapse.upper_Z4Pow5_488
#print axioms Z4WalshHoffmanCollapse.lower_Z4Pow5_428
#print axioms Z4WalshHoffmanCollapse.upper_Z4Pow6_1958
#print axioms Z4WalshHoffmanCollapse.upper_Z4Pow7_7488
#print axioms Z4WalshHoffmanCollapse.upper_Z4Pow10_477332
#print axioms Z4WalshHoffmanCollapse.foldedCube7_bounds

-- Link 2: All-Order Critical-Diagonal Full-Localizing Lasserre (r >= 3)
#print axioms LasserreLocalizingCriticalAllR.quadShift_muBern_mobius
#print axioms LasserreLocalizingCriticalAllR.bernoulli_loc_quarter_slack
#print axioms LasserreLocalizingCriticalAllR.critMoment_loc_psd
#print axioms LasserreLocalizingCriticalAllR.critical_diagonal_full_loc_barrier
#print axioms LasserreLocalizingCriticalAllR.lasserre_critical_diagonal_full_loc_all_r
#print axioms LasserreLocalizingCriticalAllR.lasserre4_H5_full_loc_all_N
#print axioms LasserreLocalizingCriticalAllR.lasserre5_H6_full_loc_all_N
#print axioms LasserreLocalizingCriticalAllR.lasserre6_H7_full_loc_all_N

-- Link 3: Universal Super-Critical Full-Localizing Lasserre (r = k >= 3, Omega_k(N^{1 - 1/k}))
#print axioms LasserreSuperCriticalAllK.ceilKthRoot_spec
#print axioms LasserreSuperCriticalAllK.abs_deltaInt_le_inter
#print axioms LasserreSuperCriticalAllK.abs_deltaShiftInt_le_inter
#print axioms LasserreSuperCriticalAllK.asymmetric_amgm_dom
#print axioms LasserreSuperCriticalAllK.kapTwinAllK_complete
#print axioms LasserreSuperCriticalAllK.deltaInt_supercritical_support
#print axioms LasserreSuperCriticalAllK.deltaShiftInt_supercritical_support
#print axioms LasserreSuperCriticalAllK.supercritical_moment_psd
#print axioms LasserreSuperCriticalAllK.loc_zero_row_of_subset_edge
#print axioms LasserreSuperCriticalAllK.supercritical_loc_psd
#print axioms LasserreSuperCriticalAllK.lasserre_supercritical_full_loc_all_k
#print axioms LasserreSuperCriticalAllK.lasserre3_H3_full_loc_N23
#print axioms LasserreSuperCriticalAllK.lasserre4_H4_full_loc_N34
#print axioms LasserreSuperCriticalAllK.lasserre5_H5_full_loc_N45
#print axioms LasserreSuperCriticalAllK.lasserre6_H6_full_loc_N56

-- Link 4: Complete 2D Full-Localizing Lasserre Phase Diagram & Unified 4-Link Master
#print axioms Lasserre2DPhaseDiagramMaster.lasserre2_H3_full_loc_unified
#print axioms Lasserre2DPhaseDiagramMaster.lasserre_complete_2d_full_loc_phase_diagram
#print axioms Lasserre2DPhaseDiagramMaster.ag27_unified_four_link_master
