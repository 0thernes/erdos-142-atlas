import CriticalLasserreLinearBarrier
import Order64Exponent4Classification
import RookFolnerExactExt
import AvoiderEnforcerK4Unconditional

/-!
# Strict Axiom Audit for the Complete v0.22.0 4-Link Frontier Chain

Audits EVERY headline theorem across Links 1–4 confirming ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, and ZERO custom axioms — strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

-- Link 1 (Q7): Critical-Diagonal Degree-2r Lasserre Linear Blindness & Complete Half-Plane Closure
#print axioms CriticalLasserreLinearBarrier.critical_boundary_lasserre_linear_barrier
#print axioms CriticalLasserreLinearBarrier.lasserre_critical_diagonal_all_r_ge_3
#print axioms CriticalLasserreLinearBarrier.lasserre3_H4_linear_barrier_all_N
#print axioms CriticalLasserreLinearBarrier.lasserre4_H5_linear_barrier_all_N
#print axioms CriticalLasserreLinearBarrier.lasserre5_H6_linear_barrier_all_N
#print axioms CriticalLasserreLinearBarrier.lasserre_halfplane_linear_blindness
#print axioms CriticalLasserreLinearBarrier.subdiagonal_pair_unbounded_degree

-- Link 2 (Q13): Complete 16-Orbit Classification of ALL 102,942 Order-64 Exponent-4 Groups + 35-Gap Impossibility
#print axioms Order64Exponent4Classification.centralN8_no_35_gap
#print axioms Order64Exponent4Classification.all_valid_centralN8_in_16_orbits
#print axioms Order64Exponent4Classification.all_102942_centralN8_complete_classification
#print axioms Order64Exponent4Classification.commutator_rank_nonmonotonicity_paradox
#print axioms Order64Exponent4Classification.twist2_exact_34_pure_algebraic
#print axioms Order64Exponent4Classification.orbits16_invariants_distinct
#print axioms Order64Exponent4Classification.orbit7_exact_34
#print axioms Order64Exponent4Classification.orbit11_exact_34
#print axioms Order64Exponent4Classification.orbit13_exact_36
#print axioms Order64Exponent4Classification.orbit16_exact_36

-- Link 3 (Q6): Exact Higher-k Rook-Folner Limits, Sharpened SA_3(H_3), & Exact Cyclic Closures
#print axioms RookFolnerExactExt.sa2_H6_exact_limit_105_over_136
#print axioms RookFolnerExactExt.sa2_H8_exact_limit_301_over_358
#print axioms RookFolnerExactExt.sa3_H3_upper_46_over_117
#print axioms RookFolnerExactExt.sa3_H3_upper_848_over_2177
#print axioms RookFolnerExactExt.sa2_H7_window_186_229_to_13_16
#print axioms RookFolnerExactExt.sa2_and_sa3_strict_rational_orderings
#print axioms RookFolnerExactExt.sa3_cyclic_Z11_exact_8_21
#print axioms RookFolnerExactExt.sa3_cyclic_Z13_exact_8_21
#print axioms RookFolnerExactExt.sa2_cyclic_Z11_k7_exact_186_229

-- Link 4 (Q14): Unconditional All-N k=4 Strict Avoider-Enforcer Classification (Zero Hypotheses!)
#print axioms AvoiderEnforcer.k4_N16_AF_enforcer
#print axioms AvoiderEnforcer.ae_k4_allN_unconditional
#print axioms AvoiderEnforcer.k4_N17_EF_enforcer_unconditional
#print axioms AvoiderEnforcer.ae_k4_allN_avoider_unconditional
