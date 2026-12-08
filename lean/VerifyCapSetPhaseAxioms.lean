-- SPDX-License-Identifier: Apache-2.0
import Lasserre2LocSubBoundary
import Lasserre3LocH4
import Lasserre3CapSetData
import Lasserre3CapSetPhase
import CompositeCutoffLaws

/-!
# Axiom Audit for the Degree-6 Cap-Set Phase Transition, Sub-Boundary Localizing Lasserre, and Composite Cutoff Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Every `#print axioms` below must stay strictly within `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- Link 1: Sub-Boundary Full-Localizing Lasserre Barriers (Order 2 on F_3^n & H_3(N), Order 3 on H_4(N))
#print axioms Lasserre2LocSubBoundary.indicator_feasibleL2LocF3
#print axioms Lasserre2LocSubBoundary.quadLoc1F3_muCap_exact_sos
#print axioms Lasserre2LocSubBoundary.lasserre2_loc_capset_all_n
#print axioms Lasserre2LocSubBoundary.lasserre2_loc_capset_exp_gap_all_ge_14
#print axioms Lasserre2LocSubBoundary.indicator_feasibleL2LocH3
#print axioms Lasserre2LocSubBoundary.lasserre2_loc_interval_all_N
#print axioms Lasserre2LocSubBoundary.lasserre2_loc_subboundary_nonvacuity
#print axioms Lasserre2LocSubBoundary.loc1_sharpness_violated_above_two_thirds

#print axioms Lasserre3LocH4.indicator_feasibleL3LocH4
#print axioms Lasserre3LocH4.quadLoc2H4_muL3H4_nonneg
#print axioms Lasserre3LocH4.muL3H4_feasibleL3LocH4
#print axioms Lasserre3LocH4.lasserre3_loc_H4_all_N
#print axioms Lasserre3LocH4.lasserre3_loc_H4_nonvacuity
#print axioms Lasserre3LocH4.loc2_sharpness_violated_above_three_quarters

-- Link 2: Exact F_3^3 Shifted-Cholesky Dual Data & Unconditional Non-Symmetric Degree-6 Cap-Set Phase Transition
#print axioms Lasserre3CapSetData.f3_2_every_5_has_line
#print axioms Lasserre3CapSetData.sq7_weights_nonneg
#print axioms Lasserre3CapSetData.sqF_weights_nonneg
#print axioms Lasserre3CapSetData.sq7_eq_Y7
#print axioms Lasserre3CapSetData.sqF_eq_YF
#print axioms Lasserre3CapSetData.dualTrace_exact
#print axioms Lasserre3CapSetData.dual_ratio_le_13_40
#print axioms Lasserre3CapSetData.BF3Table_verified
#print axioms Lasserre3CapSetData.B7Table_66_verified

#print axioms Lasserre3CapSetPhase.indicator_feasibleL3F3
#print axioms Lasserre3CapSetPhase.feasibleL3F3_cauchy_schwarz
#print axioms Lasserre3CapSetPhase.lasserre3_F3_2_upper_4
#print axioms Lasserre3CapSetPhase.lasserre3_F3_2_exact_4
#print axioms Lasserre3CapSetPhase.μBar_eq_orbitVal
#print axioms Lasserre3CapSetPhase.MF_eq_BF3
#print axioms Lasserre3CapSetPhase.M7_eq_B7
#print axioms Lasserre3CapSetPhase.μBar_dual_ineq
#print axioms Lasserre3CapSetPhase.lasserre3_capset_exact_bound_all_n
#print axioms Lasserre3CapSetPhase.lasserre3_capset_upper_all_n
#print axioms Lasserre3CapSetPhase.capset_degree4_vs_degree6_phase_transition
#print axioms Lasserre3CapSetPhase.lasserre3_F3_3_paraboloid_9

-- Link 3: Universal Composite & Even-k Bounded-Difference Cutoff Laws + Certified Periodic Closures
#print axioms CompositeCutoffLaws.beta_k_exact_below_lpf
#print axioms CompositeCutoffLaws.even_step2_parity_block_upper
#print axioms CompositeCutoffLaws.beta_even_half_split_exact
#print axioms CompositeCutoffLaws.beta_prime_plus_one_exact
#print axioms CompositeCutoffLaws.beta_8_exact_D2_to_6
#print axioms CompositeCutoffLaws.beta_12_exact_D2_to_10
#print axioms CompositeCutoffLaws.beta_20_exact_D2_to_18
#print axioms CompositeCutoffLaws.beta_49_exact_1_to_6
#print axioms CompositeCutoffLaws.beta_9_lower_3_to_6
#print axioms CompositeCutoffLaws.periodicBlock_lower_bound
#print axioms CompositeCutoffLaws.beta_7_lower_D8_31_42
#print axioms CompositeCutoffLaws.beta_9_lower_D9_50_63
