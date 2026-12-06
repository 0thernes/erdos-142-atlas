import HigherOrderLasserreBarrier
import HigherKSaturation
import CutoffFrontierV021

/-!
# Axiom Audit for v0.21.0 Higher-Order Lasserre, Prime-k Saturation, and Cutoff Frontier Chain
Audits all 34 headline theorems across:
- `HigherOrderLasserreBarrier` (13 theorems: soundness, Mobius decomposition, universal 2/7 barrier,
  abstract bounded-pair-codegree linear barrier, Degree-6/8 SoS on H_5/H_6, sharpness at k = r + 1)
- `HigherKSaturation` (13 theorems: prime_k_saturation s_p(p^t) <= (p-1)^t for p = 7,11,13,17,19,23,
  prime_or_succ_prime_saturation, composite base-8/9/10 negative controls, s_5(42) <= 18, s_6(35) <= 20)
- `CutoffFrontierV021` (8 theorems, strictly standard axioms `[propext, Classical.choice, Quot.sound]`,
  with the 3 boundary negative controls strictly `[propext, Quot.sound]`: `periodic_cutoff_lower`,
  k3 D=85..90 >= 17/91, k4 D=35..54 >= 21/55, k5 D=25..26 >= 5/9, 3 boundary negative controls,
  and `strict_prefix_upper_sound`)

All 34 theorems use strictly standard Lean 4.35.0 axioms (`[propext, Classical.choice, Quot.sound]`),
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- HigherOrderLasserreBarrier (13 theorems)
#print axioms HigherOrderLasserreBarrier.indicator_feasible
#print axioms HigherOrderLasserreBarrier.quad_bernoulli_mobius_decomp
#print axioms HigherOrderLasserreBarrier.deltaInt_eq_zero_of_unhit
#print axioms HigherOrderLasserreBarrier.lasserre_critical_two_sevenths_all_r_k
#print axioms HigherOrderLasserreBarrier.lasserre2_H4_two_sevenths
#print axioms HigherOrderLasserreBarrier.lasserre3_H6_two_sevenths
#print axioms HigherOrderLasserreBarrier.lasserre_exact_full_blindness_lt
#print axioms HigherOrderLasserreBarrier.bounded_codegree_lasserre_linear_barrier
#print axioms HigherOrderLasserreBarrier.lasserre_linear_blindness_all_k_ge_r_plus_2
#print axioms HigherOrderLasserreBarrier.lasserre3_H5_linear_barrier_all_N
#print axioms HigherOrderLasserreBarrier.lasserre4_H6_linear_barrier_all_N
#print axioms HigherOrderLasserreBarrier.pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1
#print axioms HigherOrderLasserreBarrier.higher_lasserre_nonvacuity

-- HigherKSaturation (13 theorems)
#print axioms HigherKSaturation.prime_k_saturation
#print axioms HigherKSaturation.k7_base7_saturation
#print axioms HigherKSaturation.k11_base11_saturation
#print axioms HigherKSaturation.k13_base13_saturation
#print axioms HigherKSaturation.k17_base17_saturation
#print axioms HigherKSaturation.k19_base19_saturation
#print axioms HigherKSaturation.k23_base23_saturation
#print axioms HigherKSaturation.prime_or_succ_prime_saturation
#print axioms HigherKSaturation.neg_control_base8_k7_fails
#print axioms HigherKSaturation.neg_control_base9_k8_fails
#print axioms HigherKSaturation.neg_control_base10_k9_fails
#print axioms HigherKSaturation.s5_42_upper_18
#print axioms HigherKSaturation.s6_35_upper_20

-- CutoffFrontierV021 (8 theorems; negative controls strictly [propext, Quot.sound])
#print axioms CutoffFrontierV021.periodic_cutoff_lower
#print axioms CutoffFrontierV021.k3_D85_to_90_lower_17_91
#print axioms CutoffFrontierV021.k4_D35_to_54_lower_21_55
#print axioms CutoffFrontierV021.k5_D25_to_26_lower_5_9
#print axioms CutoffFrontierV021.neg_ctrl_W91_fails_D91
#print axioms CutoffFrontierV021.neg_ctrl_W55_fails_D55
#print axioms CutoffFrontierV021.neg_ctrl_W27_fails_D27
#print axioms CutoffFrontierV021.strict_prefix_upper_sound
