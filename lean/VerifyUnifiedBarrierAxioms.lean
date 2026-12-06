import LasserreAllOrderBarrier
import Lasserre2SharpTenth
import Z4Pow4ExactAndHadamard
import Z4PowZeroGapPhaseTransition
import SosDegree6AdditiveEnergy

/-!
# Axiom Audit for the 4-Link Unified Barrier & Zero-Gap Phase-Transition Chain

Verifies that EVERY headline theorem across all 5 zero-Mathlib modules depends strictly on
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms!
-/

-- Link 1A: All-Order Lasserre Linear Blindness & Sharp Constants (LasserreAllOrderBarrier)
#print axioms LasserreAllOrderBarrier.lasserre_all_order_linear_blindness
#print axioms LasserreAllOrderBarrier.lasserre_Lt_H2t_two_sevenths_all_N
#print axioms LasserreAllOrderBarrier.lasserre2_H4_two_sevenths_all_N
#print axioms LasserreAllOrderBarrier.lasserre3_H6_one_third_all_N
#print axioms LasserreAllOrderBarrier.lasserre3_H5_linear_all_N

-- Link 1B: Sharp Order-2 Lasserre Linear Barrier on 3-APs (Lasserre2SharpTenth)
#print axioms Lasserre2SharpTenth.muTen_feasible
#print axioms Lasserre2SharpTenth.lasserre2_sharp_tenth_all_N
#print axioms Lasserre2SharpTenth.lasserre2_sharp_tenth_nonvacuity

-- Link 2: Exact α_4((Z/4Z)^4) = 128, Clebsch Dichotomy, Balanced Rigidity, & Hadamard Rank (Z4Pow4ExactAndHadamard)
#print axioms Z4Pow4ExactAndHadamard.walsh_character_hyperplane
#print axioms Z4Pow4ExactAndHadamard.halfCube_hyperplane_dominated
#print axioms Z4Pow4ExactAndHadamard.clebsch_dichotomy_f2_4
#print axioms Z4Pow4ExactAndHadamard.hadamard_bound_general
#print axioms Z4Pow4ExactAndHadamard.hadamard_bound_heavy
#print axioms Z4Pow4ExactAndHadamard.check_lrat_orbitA
#print axioms Z4Pow4ExactAndHadamard.check_lrat_orbitB
#print axioms Z4Pow4ExactAndHadamard.heavy_hyperplane_f2_4_le_11
#print axioms Z4Pow4ExactAndHadamard.z4Pow4_heavy_card_le_124
#print axioms Z4Pow4ExactAndHadamard.exact_Z4Pow4_128
#print axioms Z4Pow4ExactAndHadamard.z4Pow4_extremal_balanced
#print axioms Z4Pow4ExactAndHadamard.z4Pow_exponential_subhalf_ge_7

-- Link 3: Complete Zero-Gap All-n Phase Transition of (Z/4Z)^n (Z4PowZeroGapPhaseTransition)
#print axioms Z4PowZeroGapPhaseTransition.walsh_parseval
#print axioms Z4PowZeroGapPhaseTransition.nearHalfCube_hyperplane_dominated
#print axioms Z4PowZeroGapPhaseTransition.z4Pow_exponential_subhalf_ge_6
#print axioms Z4PowZeroGapPhaseTransition.upper_Z4Pow6_2026
#print axioms Z4PowZeroGapPhaseTransition.upper_Z4Pow7_8100
#print axioms Z4PowZeroGapPhaseTransition.upper_Z4Pow10_522954
#print axioms Z4PowZeroGapPhaseTransition.clebsch_dichotomy_f2_5
#print axioms Z4PowZeroGapPhaseTransition.upper_Z4Pow5_492
#print axioms Z4PowZeroGapPhaseTransition.z4Pow_complete_zero_gap_phase_transition

-- Link 4: Universal Degree-6 SoS Additive-Energy Identity & Cap-Set Product Lifting (SosDegree6AdditiveEnergy)
#print axioms SosDegree6AdditiveEnergy.sos6_additive_energy_exact_identity
#print axioms SosDegree6AdditiveEnergy.lasserre3_pseudoexp_energy_bound
#print axioms SosDegree6AdditiveEnergy.capProd_isCapSet
#print axioms SosDegree6AdditiveEnergy.capSet_milestone_exact_integer_cert
