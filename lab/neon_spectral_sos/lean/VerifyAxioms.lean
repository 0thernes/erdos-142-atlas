/-
  VerifyAxioms.lean — Exhaustive `#print axioms` audit for every headline theorem
  in the NeonSpectralSos Lean 4.35.0 formalization.
  Every theorem must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`,
  with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

import NeonSpectralSos

-- Link 1A: Exact AGL(1, Z_p) Order-2 Lasserre SoS Upper Bounds & Witnesses (all 11 primes p = 5..41)
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p5
#print axioms NeonSpectralSos.cap3_cyclic_exact_p5
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p7
#print axioms NeonSpectralSos.cap3_cyclic_exact_p7
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p11
#print axioms NeonSpectralSos.cap3_cyclic_exact_p11
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p13
#print axioms NeonSpectralSos.cap3_cyclic_exact_p13
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p17
#print axioms NeonSpectralSos.cap3_cyclic_exact_p17
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p19
#print axioms NeonSpectralSos.cap3_cyclic_exact_p19
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p23
#print axioms NeonSpectralSos.cap3_cyclic_exact_p23
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p29
#print axioms NeonSpectralSos.cap3_cyclic_exact_p29
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p31
#print axioms NeonSpectralSos.cap3_cyclic_exact_p31
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p37
#print axioms NeonSpectralSos.cap3_cyclic_exact_p37
#print axioms NeonSpectralSos.lasserre2_cyclic_ub_p41
#print axioms NeonSpectralSos.cap3_cyclic_ub_p41
#print axioms NeonSpectralSos.cap3_cyclic_lb_p41

-- Link 1C: Unconditional All-N Biased-Fourier Order-2 Lasserre Omega(N^(2/3)) Barrier
#print axioms NeonSpectralSos.integral_L2Interval_feasible
#print axioms NeonSpectralSos.biased_fourier_quad_id
#print axioms NeonSpectralSos.lasserre2_bernoulli_feasible
#print axioms NeonSpectralSos.lasserre2_interval_cubic_barrier
#print axioms NeonSpectralSos.lasserre2_interval_all_N

-- Link 2 & 4: Unique Double-Palindromic Crystal A104* & Non-Abelian Order-64 Heisenberg H_4
#print axioms NeonSpectralSos.Order64AndN104.A104_length
#print axioms NeonSpectralSos.Order64AndN104.A104_palindromic
#print axioms NeonSpectralSos.Order64AndN104.L14_palindromic
#print axioms NeonSpectralSos.Order64AndN104.A104_no_3ap
#print axioms NeonSpectralSos.Order64AndN104.n104_tail_logconcavity_failure
#print axioms NeonSpectralSos.Order64AndN104.n105_tail_logconcavity_restored
#print axioms NeonSpectralSos.Order64AndN104.h4_assoc
#print axioms NeonSpectralSos.Order64AndN104.h4_nonabelian
#print axioms NeonSpectralSos.Order64AndN104.h4_exponent_gt_4
#print axioms NeonSpectralSos.Order64AndN104.h4_exponent_dvd_8
#print axioms NeonSpectralSos.Order64AndN104.witnessH4_32_valid
#print axioms NeonSpectralSos.Order64AndN104.witnessZ4_3_36_valid
#print axioms NeonSpectralSos.Order64AndN104.witnessZ2Z4Z8_32_valid

-- Link 3: Positional Games on Interval APs (Avoider-Enforcer Non-Monotonicity Paradox & 4-AP Maker-Breaker)
#print axioms NeonSpectralSos.ae3_nonmonotonic_paradox_avoider_first
#print axioms NeonSpectralSos.ae3_nonmonotonic_paradox_enforcer_first
#print axioms NeonSpectralSos.mb3_maker_first_threshold
#print axioms NeonSpectralSos.mb3_breaker_first_threshold
#print axioms NeonSpectralSos.mb4_maker_first_threshold
