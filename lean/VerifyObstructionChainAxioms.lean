-- SPDX-License-Identifier: Apache-2.0
import LasserreHigherKBarrier
import Lasserre2SharpN10
import SliceRankObstruction
import Z4ExponentialDrop
import SabatiniEvenBaerTransfer
import CsajbokNagyAllMSat
import AvoiderEnforcerK4N16Uncond

/-!
# Verbatim Axiom Audit for the 6-Link Algebraic & Polynomial Obstruction Chain (48 Headline Theorems)

Audits `#print axioms` on EVERY headline theorem, non-vacuity check, and negative tamper
control across all 7 modules of the Edition 9.0 (`v0.21.0`) Obstruction Chain.
Every single theorem MUST depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms!
-/

-- Link 1A: All-Order Lasserre H_{2r} Linear Barriers
#print axioms LasserreHigherKBarrier.lasserre_all_order_2r_linear_barrier
#print axioms LasserreHigherKBarrier.lasserre2_H4_ge_two_sevenths
#print axioms LasserreHigherKBarrier.lasserre3_H6_ge_one_third
#print axioms LasserreHigherKBarrier.lasserre_all_order_2r_ge_one_third_ge_7
#print axioms LasserreHigherKBarrier.lasserre2_H4_nonvacuity_N7
#print axioms LasserreHigherKBarrier.tamper_4ap_vanishes
#print axioms LasserreHigherKBarrier.tamper_6ap_vanishes
#print axioms LasserreHigherKBarrier.tamper_H4_partner_count_N7

-- Link 1B: Sharp Order-2 Lasserre H_3 Barrier N/10 (+60% over N/16)
#print axioms Lasserre2SharpN10.lasserre2_sharp_tenth_all_N
#print axioms Lasserre2SharpN10.lasserre2_sharp_tenth_nonvacuity
#print axioms Lasserre2SharpN10.tamper_mu10_ap3_rejected

-- Link 2: Karingula-Lovett (2026) Maximal Slice Rank Obstruction for All k >= 4 & Every Field
#print axioms SliceRankObstruction.karingula_lovett_slice_rank_maximal
#print axioms SliceRankObstruction.karingula_lovett_nontrivial_kap_ge_sub_one
#print axioms SliceRankObstruction.nonvacuity_Z5_GF2_4ap_slice_rank_ge_5
#print axioms SliceRankObstruction.nonvacuity_Z4_GF3_4ap_slice_rank_ge_4
#print axioms SliceRankObstruction.tamper_k3_not_injective_on_Z4

-- Link 3: Exponential Rank-Defect Collapse on Z_4^n (All n >= 4)
#print axioms Z4ExponentialDrop.subspace_closure_three_fourths
#print axioms Z4ExponentialDrop.subspace_four_cosets
#print axioms Z4ExponentialDrop.hyperplane_of_gt_three_eighths
#print axioms Z4ExponentialDrop.hyperplane_rank_defect_bound
#print axioms Z4ExponentialDrop.z4Pow_exponential_drop_exact
#print axioms Z4ExponentialDrop.z4Pow_upper_half_plus_linear
#print axioms Z4ExponentialDrop.upper_Z4Pow4_133
#print axioms Z4ExponentialDrop.upper_Z4Pow5_519
#print axioms Z4ExponentialDrop.upper_Z4Pow10_524300
#print axioms Z4ExponentialDrop.tamper_n3_threshold_sharp

-- Link 4: Sabatini (2026) Even-Order Class-2 Nilpotent Baer Transfer
#print axioms SabatiniEvenBaerTransfer.subgroup_density_transfer
#print axioms SabatiniEvenBaerTransfer.subgroup_upper_bound_transfer
#print axioms SabatiniEvenBaerTransfer.sabatini_baer_hasKAP_iff
#print axioms SabatiniEvenBaerTransfer.sabatini_class2_abelian_density_transfer
#print axioms SabatiniEvenBaerTransfer.sabatiniBaerAbelian_isAbelian
#print axioms SabatiniEvenBaerTransfer.odd_class2_full_baer_exactMax_iff
#print axioms SabatiniEvenBaerTransfer.H3_baer_exactMax_iff
#print axioms SabatiniEvenBaerTransfer.H4_sabatini_card_eq_16
#print axioms SabatiniEvenBaerTransfer.H4_sabatini_abelian_transfer
#print axioms SabatiniEvenBaerTransfer.tamper_S3_not_class2

-- Link 5: Csajbok-Nagy (2026) All-m Cyclic 3-AP Saturation (< 2*sqrt(m))
#print axioms CsajbokNagyAllMSat.mixedSet_complete_3ap_free_mod
#print axioms CsajbokNagyAllMSat.all_m_ge_257_covered
#print axioms CsajbokNagyAllMSat.csajbok_nagy_all_m_lt_two_sqrt
#print axioms CsajbokNagyAllMSat.cyclic_pow4_exact_sqrt_saturation
#print axioms CsajbokNagyAllMSat.nonvacuity_m1000
#print axioms CsajbokNagyAllMSat.tamper_non_3ap_free_rejected
#print axioms CsajbokNagyAllMSat.tamper_incomplete_rejected

-- Link 6: Unconditional Complete All-N Strict Avoider-Enforcer k = 4 Classification
#print axioms AvoiderEnforcer.k4_N16_AF_enforcer
#print axioms AvoiderEnforcer.k4_N17_EF_enforcer
#print axioms AvoiderEnforcer.ae_k4_complete_unconditional
#print axioms AvoiderEnforcer.tamper_ae16_cycle_rejected
#print axioms AvoiderEnforcer.tamper_ae16_corrupted_leaf_rejected
