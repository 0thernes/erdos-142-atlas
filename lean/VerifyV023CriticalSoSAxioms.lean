-- SPDX-License-Identifier: Apache-2.0
import LasserreKMinus1Barrier
import Lasserre3CyclicPhaseTransition
import SA2UnbrokenLadder15

/-!
# Standard-Axiom Audit for v0.23.0 Critical SoS & Exact Frontiers Chain (`VerifyV023CriticalSoSAxioms.lean`)

Verifies via `#print axioms` that EVERY headline theorem across Links 1, 2, and 3
depends strictly on Lean 4's standard axioms `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

-- Link 1: Universal all-k >= 4 critical-diagonal L_{k-1}^+(H_k(N)) linear barrier
#print axioms LasserreKMinus1Barrier.lasserre_k_minus_1_linear_blindness
#print axioms LasserreKMinus1Barrier.lasserre4_H5_linear_all_N
#print axioms LasserreKMinus1Barrier.lasserre5_H6_linear_all_N
#print axioms LasserreKMinus1Barrier.lasserre3_H4_from_universal
#print axioms LasserreKMinus1Barrier.lasserre_critical_diagonal_all_k_ge_4

-- Link 2: Exact unconstrained Degree-6 cyclic L_3 phase transition (p = 5..23)
#print axioms Lasserre3CyclicPhase.checkDualCertUnconstrained_sound
#print axioms Lasserre3CyclicPhase.checkDualCertUnconstrained_of_split
#print axioms Lasserre3CyclicPhase.l3_unconstrained_upper_Z5
#print axioms Lasserre3CyclicPhase.l3_unconstrained_upper_Z7
#print axioms Lasserre3CyclicPhase.l3_unconstrained_upper_Z11
#print axioms Lasserre3CyclicPhase.l3_unconstrained_upper_Z13
#print axioms Lasserre3CyclicPhase.l3_unconstrained_upper_Z17
#print axioms Lasserre3CyclicPhase.l3_unconstrained_upper_Z19
#print axioms Lasserre3CyclicPhase.l3_exact_r3_Z5
#print axioms Lasserre3CyclicPhase.l3_exact_r3_Z7
#print axioms Lasserre3CyclicPhase.l3_exact_r3_Z11
#print axioms Lasserre3CyclicPhase.l3_exact_r3_Z13
#print axioms Lasserre3CyclicPhase.l3_exact_r3_Z17
#print axioms Lasserre3CyclicPhase.l3_exact_r3_Z19
#print axioms Lasserre3CyclicPhase.exact_r3_Z23_eq_6
#print axioms Lasserre3CyclicPhase.p23_B0_psd_and_strict_gap
#print axioms Lasserre3CyclicPhase.l3_exact_floor_all_six_primes_5_to_19
#print axioms Lasserre3CyclicPhase.cyclic_l3_phase_transition_anchor_5_to_23
#print axioms Lasserre3CyclicPhase.tamper_Z13_below_r3_rejected
#print axioms Lasserre3CyclicPhase.tamper_Z13_dropped_square_rejected
#print axioms Lasserre3CyclicPhase.tamper_p23_negated_B0_rejected

-- Link 3: Unbroken 13-rung exact Round-2 Sherali-Adams ladder (k = 11, 13, 14, 15)
#print axioms RookFolnerFast.certified_folner_upper_limit_fast
#print axioms SA2UnbrokenLadder15.sa2_H11_exact_limit_910_over_1021
#print axioms SA2UnbrokenLadder15.sa2_H13_exact_limit_1596_over_1753
#print axioms SA2UnbrokenLadder15.sa2_H14_exact_limit_2041_over_2224
#print axioms SA2UnbrokenLadder15.sa2_H15_exact_limit_2562_over_2773
#print axioms SA2UnbrokenLadder15.sa2_record_rungs_11_13_14_15
#print axioms SA2UnbrokenLadder15.tamper_H11_tighter_rejected
#print axioms SA2UnbrokenLadder15.tamper_H15_dropped_tpl_rejected
