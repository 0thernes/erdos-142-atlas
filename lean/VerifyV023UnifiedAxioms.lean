import MultiSpeciesReducibleTower
import SubKrawtchoukCapAndH3Loc
import SubKrawtchoukUniversalLoc
import SubKrawtchoukH4Loc
import FrontierV023Cert

/-!
# VerifyV023UnifiedAxioms.lean — Standard-Axiom Audit for Erdős #142 Atlas v0.23.0 Five-Link Unified Chain

Audits ALL 53 headline theorems across the five brand-new `v0.23.0` formalization tracks:
  - Link 1 (`MultiSpeciesReducibleTower`): 15 theorems (world-record 3-species decoupled tilted tower
    `0.559472 ≤ r_∞ ≤ 0.559714`, beating Elsholtz-Roth `≤ 0.55515` AND v0.22.0 `≤ 0.559431`,
    Behrend `C < 2.58900`, `C' < 2.15549`, plus sharpness negative controls `0.559500`, `0.560000`).
  - Link 2A (`SubKrawtchoukCapAndH3Loc`): 7 theorems (`L_2^{loc+}(Cap(F_3^n)) ≥ 3^{n-1}` and
    `L_2^{loc+}(H_3(N)) ≥ N / 10` for all `n, N`, plus non-vacuity).
  - Link 2B (`SubKrawtchoukUniversalLoc`): 13 theorems (universal all-order sub-Krawtchouk
    localizing barrier for ALL `t ≥ 2, k ≥ t + 2, Δ_2, N`, specializing to `L_3^{loc+}(H_5)`,
    `L_4^{loc+}(H_6)`, `L_5^{loc+}(H_7)`, plus non-vacuity).
  - Link 2C (`SubKrawtchoukH4Loc`): 7 theorems (critical-diagonal degree-6 `L_3^{loc+}(H_4(N)) ≥ N / 17`
    for ALL `N : Nat`, reusing `Lasserre3H4Final.muL3H4` with zero loss, plus non-vacuity).
  - Link 4 (`FrontierV023Cert`): 11 theorems (universal prime-square collapse law, unconditional
    `β_9(1..2) = 8/9`, unconditional `β_9(3..6) = 6/7` via 146-state Lean Bellman-Ford potential
    `cert146K9D3`, refutation of period-8 `7/8`, period-27 `β_9(7..8) = 22/27` witness, `D = 9..12`
    witnesses, composite `β_8(10) = 43/56` exact closure witness, and 5 negative tamper controls).

Every audited theorem MUST depend ONLY on `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

-- Link 1: World-Record 3-Species Decoupled Slope-Tilted Reducible Tower (15 theorems)
#print axioms MultiSpeciesReducibleTower.msParams_valid
#print axioms MultiSpeciesReducibleTower.multispecies_all_floors_are_blocks
#print axioms MultiSpeciesReducibleTower.multispecies_potential_step
#print axioms MultiSpeciesReducibleTower.checkCoupledLoSubcell_sound
#print axioms MultiSpeciesReducibleTower.checkCoupledHiSubcell_sound
#print axioms MultiSpeciesReducibleTower.checkCoupledOp_sound
#print axioms MultiSpeciesReducibleTower.specMS_B_cert_ok
#print axioms MultiSpeciesReducibleTower.specMS_G_cert_ok
#print axioms MultiSpeciesReducibleTower.specMS_F_cert_ok
#print axioms MultiSpeciesReducibleTower.specMS_vol_ok
#print axioms MultiSpeciesReducibleTower.multispecies_spectral_enclosure_continuous
#print axioms MultiSpeciesReducibleTower.multispecies_strictly_beats_single_species_v022
#print axioms MultiSpeciesReducibleTower.multispecies_behrend_nat_lt_2_15549
#print axioms MultiSpeciesReducibleTower.multispecies_behrend_base2_lt_2_58900
#print axioms MultiSpeciesReducibleTower.multispecies_sharpness_fails_560000

-- Link 2A: Sub-Krawtchouk Order-2 Cap(F_3^n) & H_3(N) Localizing Lasserre (7 theorems)
#print axioms SubKrawtchoukCapAndH3Loc.quadLoc1_indMu_nonneg
#print axioms SubKrawtchoukCapAndH3Loc.quadLoc1_muCap_eq_sos
#print axioms SubKrawtchoukCapAndH3Loc.quadLoc1_muCap_nonneg
#print axioms SubKrawtchoukCapAndH3Loc.lasserre2_capset_loc_barrier_all_n
#print axioms SubKrawtchoukCapAndH3Loc.quadLoc1_mu10_nonneg
#print axioms SubKrawtchoukCapAndH3Loc.lasserre2_H3_loc_barrier_tenth_all_N
#print axioms SubKrawtchoukCapAndH3Loc.subkrawtchouk_cap_h3_nonvacuity

-- Link 2B: Universal All-Order Sub-Krawtchouk Localizing Barrier k >= t + 2 (12 theorems)
#print axioms SubKrawtchoukUniversalLoc.krawtchouk_shift_localizing_slack
#print axioms SubKrawtchoukUniversalLoc.quad_bad_shift_eq_sum_deltaShiftInt
#print axioms SubKrawtchoukUniversalLoc.deltaShiftInt_eq_zero_of_unhit
#print axioms SubKrawtchoukUniversalLoc.deltaShiftInt_nonzero_subset_neighborPool
#print axioms SubKrawtchoukUniversalLoc.deltaShiftInt_row_support_le
#print axioms SubKrawtchoukUniversalLoc.bounded_codegree_moment_psd_of_ge
#print axioms SubKrawtchoukUniversalLoc.bounded_codegree_loc_psd_of_ge
#print axioms SubKrawtchoukUniversalLoc.hypergraph_subkrawtchouk_loc_barrier
#print axioms SubKrawtchoukUniversalLoc.lasserre_loc_linear_blindness_all_k_ge_t_plus_2
#print axioms SubKrawtchoukUniversalLoc.lasserre3_H5_loc_barrier_all_N
#print axioms SubKrawtchoukUniversalLoc.lasserre4_H6_loc_barrier_all_N
#print axioms SubKrawtchoukUniversalLoc.lasserre5_H7_loc_barrier_all_N

-- Link 2C: Critical-Diagonal Degree-6 L_3^{loc+}(H_4(N)) >= N/17 (8 theorems)
#print axioms SubKrawtchoukH4Loc.indicator_feasibleL3LocH4
#print axioms SubKrawtchoukH4Loc.sumRows3_sub_chi_eq
#print axioms SubKrawtchoukH4Loc.quad2_centered_eq
#print axioms SubKrawtchoukH4Loc.quad2_gPos_nonneg
#print axioms SubKrawtchoukH4Loc.quadLoc2H4_muL3H4_nonneg
#print axioms SubKrawtchoukH4Loc.lasserre3_H4_loc_barrier_seventeenth_all_N
#print axioms SubKrawtchoukH4Loc.subkrawtchouk_h4_loc_nonvacuity
#print axioms SubKrawtchoukUniversalLoc.subkrawtchouk_universal_nonvacuity_k5_t3

-- Link 4: Prime-Square k = 9 Cutoff Ladder & Composite k = 8, D = 10 Exact Closure (10 theorems)
#print axioms FrontierV023Cert.prime_square_period_fails_at_p
#print axioms FrontierV023Cert.k9_D1_upper_unconditional
#print axioms FrontierV023Cert.k9_D1_D2_lower_witness
#print axioms FrontierV023Cert.cert146_closed
#print axioms FrontierV023Cert.k9_D3_upper_unconditional
#print axioms FrontierV023Cert.k9_D3_to_D6_lower_witness
#print axioms FrontierV023Cert.k9_D3_refutes_period8_7_8
#print axioms FrontierV023Cert.k9_D7_D8_witness_22_27
#print axioms FrontierV023Cert.k9_D9_to_D12_lower_witnesses
#print axioms FrontierV023Cert.k8_D10_witness_43_56
#print axioms FrontierV023Cert.v023_witness_tamper_controls
