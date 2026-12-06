import LasserreUniversalBarrier
import LasserreKMinus2Barrier
import Lasserre3BarrierH3
import Lasserre2LinearBarrier10
import SAFrontierExact
import SA2ExactH8

/-!
# Axiom Audit for the `v0.21.0` Lasserre-3 `H_3(N)`, Universal `(k - 2)`-Order, `L_2^+(H_3) ≥ N/10`, and `SAFrontierExact`/`SA2ExactH8` Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Every audited theorem below MUST depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- 1. LasserreUniversalBarrier
#print axioms LasserreUniversalBarrier.integral_feasible
#print axioms LasserreUniversalBarrier.bern_walsh_diag
#print axioms LasserreUniversalBarrier.lasserre_even_half_degree_all_r_N
#print axioms LasserreUniversalBarrier.lasserre_even_one_third_all_r_ge_4
#print axioms LasserreUniversalBarrier.lasserre_even_half_density_asymptotic

-- 2. LasserreKMinus2Barrier
#print axioms LasserreUniversalBarrier.lasserre_k_minus_2_linear_blindness
#print axioms LasserreUniversalBarrier.lasserre3_H6_sharp_all_N
#print axioms LasserreUniversalBarrier.lasserre3_H6_eleven_thirtyfirsts_all_N
#print axioms LasserreUniversalBarrier.lasserre3_H6_one_third_all_N
#print axioms LasserreUniversalBarrier.lasserre_even_one_third_all_r_ge_3
#print axioms LasserreUniversalBarrier.lasserre3_H5_one_fifth_all_N
#print axioms LasserreUniversalBarrier.nonvacuity_k4_N4
#print axioms LasserreUniversalBarrier.nonvacuity_k5_N5
#print axioms LasserreUniversalBarrier.nonvacuity_k6_N31

-- 3. Lasserre3BarrierH3 (World-First Order-3 / Degree-6 SoS Barrier on H_3(N): Omega(N^{2/3}))
#print axioms Lasserre3BarrierH3.lasserre3_H3_two_thirds_all_N
#print axioms Lasserre3BarrierH3.lasserre3_H3_omega_N_two_thirds
#print axioms Lasserre3BarrierH3.nonvacuity_L3_H3_N8

-- 4. Lasserre2LinearBarrier10 (Sharp L_2^+(H_3(N)) >= N / 10)
#print axioms Lasserre2LinearBarrier10.muLin10_feasible
#print axioms Lasserre2LinearBarrier10.lasserre2_linear_barrier_10_all_N
#print axioms Lasserre2LinearBarrier10.lasserre2_linear_barrier_10_nonvacuity

-- 5. SAFrontierExact + SA2ExactH8 (Zero-Gap SA_2(H_7/H_8/H_9/H_10) + Strict SA_3(H_5) & SA_3(H_6) Separation)
#print axioms SAFrontierExact.sa2_H7_exact_limit_186_over_229
#print axioms SA2ExactH8.sa2_H8_exact_limit_301_over_358
#print axioms SAFrontierExact.sa2_H9_exact_limit_456_over_529
#print axioms SAFrontierExact.sa2_H10_exact_limit_657_over_748
#print axioms SAFrontierExact.sa3_H5_upper_7_over_10
#print axioms SAFrontierExact.sa3_H6_upper_3_over_4
#print axioms SAFrontierExact.sa3_H5_strict_separation_from_sa2
#print axioms SAFrontierExact.sa3_H6_strict_separation_from_sa2
