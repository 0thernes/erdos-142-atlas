-- SPDX-License-Identifier: Apache-2.0

import UniversalRookDualityAllR
import Lasserre2LocalizingCapSet
import Lasserre2LocalizingH3
import Lasserre3LocalizingH4
import Q8ExactThresholdCert

/-!
# Umbrella Axiom Audit — Exact Hierarchy Boundaries 4-Link Breakthrough Chain (Paper 13)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib Lean 4.35.0; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`);
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.

Audits every headline theorem across all 5 modules of the 4-Link Chain:
- **Link 1 (`UniversalRookDualityAllR`):** universal all-order Sherali–Adams Rook-Duality
  (`∀ r ≥ 0, ∀ k ≥ r + 2`), zero-gap falling-factorial Rook primal complementary slackness,
  and exact non-symmetric cyclic `SA_1(H_k(ℤ/pℤ))/p = (k-1)^2 / (k^2 - k + 1)` (`∀ k ≥ 3, p > k`).
- **Link 2A (`Lasserre2LocalizingCapSet`):** full hyperedge-localizing Order-2 nonnegative
  Lasserre cap-set barrier `L_2^{loc+}(H_3(𝔽_3^n)) ≥ 3^{n-1}` (`∀ n ≥ 1`, `k = 3 < 2t = 4`).
- **Link 2B (`Lasserre2LocalizingH3`):** full hyperedge-localizing Order-2 nonnegative
  Lasserre interval barrier `L_2^{loc+}(H_3(N)) ≥ N / 10` (`∀ N : Nat`, `k = 3 < 2t = 4`).
- **Link 3 (`Lasserre3LocalizingH4`):** full hyperedge-localizing Order-3 (Degree-6 SoS)
  interval barrier `L_3^{loc+}(H_4(N)) ≥ N / 17` (`∀ N : Nat`, improving on `k ≥ 2t = 6` by 2 steps!).
- **Link 4 (`Q8ExactThresholdCert`):** exact zero-float closure of Open Question Q8 on ALL
  intervals `1 ≤ N ≤ 50`, pinning down the exact first Order-2 floor-failure threshold `N_0 = 50`
  simultaneously for `L_2` and `L_2^+`, plus exact integer Gershgorin PD, congruence lifting,
  and `ℤ_2`-involution block-diagonalization soundness theorems.
-/

-- Link 1: Universal all-r Sherali-Adams Rook-Duality & all-k all-prime non-symmetric cyclic SA_1
#print axioms UniversalRookDualityAllR.universal_rook_duality_identity
#print axioms UniversalRookDualityAllR.universal_rook_duality_all_r_all_k
#print axioms UniversalRookDualityAllR.rook_primal_complementary_slackness_all_r_all_k
#print axioms UniversalRookDualityAllR.rook_exact_frontier_values
#print axioms UniversalRookDualityAllR.cyclic_sa1_upper_all_k_all_primes
#print axioms UniversalRookDualityAllR.cyclic_sa1_primal_attains_all_k_all_primes
#print axioms UniversalRookDualityAllR.cyclic_sa1_phase_transition_p_eq_k

-- Link 2A: Full hyperedge-localizing Order-2 Lasserre cap-set barrier on F_3^n (k = 3 < 2t = 4)
#print axioms Lasserre2LocalizingCapSet.indicator_loc1F3_nonneg
#print axioms Lasserre2LocalizingCapSet.quadLoc1CapSOS_nonneg
#print axioms Lasserre2LocalizingCapSet.quadLoc1_muCap_eq_quadLoc1CapSOS
#print axioms Lasserre2LocalizingCapSet.muCap_loc1_psd_all_n
#print axioms Lasserre2LocalizingCapSet.lasserre2_localizing_capset_all_n
#print axioms Lasserre2LocalizingCapSet.lasserre2_localizing_capset_nonvacuity

-- Link 2B: Full hyperedge-localizing Order-2 Lasserre interval barrier on H_3(N) (k = 3 < 2t = 4)
#print axioms Lasserre2LocalizingH3.indicator_loc1H3_nonneg
#print axioms Lasserre2LocalizingH3.quadBern10_exact_sos
#print axioms Lasserre2LocalizingH3.mu10_loc1_psd_all_N
#print axioms Lasserre2LocalizingH3.lasserre2_localizing_H3_all_N
#print axioms Lasserre2LocalizingH3.lasserre2_localizing_H3_nonvacuity

-- Link 3: Full hyperedge-localizing Order-3 (Degree-6 SoS) barrier on H_4(N) (k = 4 < 2t = 6)
#print axioms Lasserre3LocalizingH4.indicator_loc2H4_nonneg
#print axioms Lasserre3LocalizingH4.quadLoc2H4_muL3H4_eq_centered
#print axioms Lasserre3LocalizingH4.quadLoc2H4_muL3H4_nonneg
#print axioms Lasserre3LocalizingH4.muL3H4_feasibleL3LocH4
#print axioms Lasserre3LocalizingH4.lasserre3_localizing_H4_all_N
#print axioms Lasserre3LocalizingH4.lasserre3_localizing_H4_nonvacuity

-- Link 4: Exact zero-float Q8 threshold N_0 = 50, Gershgorin PD, Congruence, and Z_2 block theorems
#print axioms Q8ExactThresholdCert.r3_table_0_to_49
#print axioms Q8ExactThresholdCert.r3_50_ge_16
#print axioms Q8ExactThresholdCert.a003002_49_plateaus
#print axioms Q8ExactThresholdCert.q8_unconditional_small_intervals
#print axioms Q8ExactThresholdCert.gershgorin_symm_quad_ge_margin
#print axioms Q8ExactThresholdCert.gershgorin_symm_quad_nonneg
#print axioms Q8ExactThresholdCert.gershgorin_symm_quad_pos
#print axioms Q8ExactThresholdCert.quadMat_congruence
#print axioms Q8ExactThresholdCert.congruence_psd_of_scaled_surj
#print axioms Q8ExactThresholdCert.z2_involution_quad_split
#print axioms Q8ExactThresholdCert.z2_involution_psd_of_blocks
#print axioms Q8ExactThresholdCert.q8_certificate_margins_exact
#print axioms Q8ExactThresholdCert.q8_exact_floor_threshold_50
#print axioms Q8ExactThresholdCert.tamper_non_gershgorin_negative
#print axioms Q8ExactThresholdCert.tamper_prior_n49_fails_lt_17
#print axioms Q8ExactThresholdCert.tamper_n49_below_cert_false
