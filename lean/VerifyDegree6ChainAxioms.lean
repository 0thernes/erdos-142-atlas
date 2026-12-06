/-
  VerifyDegree6ChainAxioms.lean — Complete Standard-Axiom Audit for the
  4-Link Degree-6 SoS & Duality Chain (v0.21.0)

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; strictly [propext, Classical.choice, Quot.sound].
  Zero sorryAx, zero Lean.ofReduceBool (native_decide), zero custom axioms.
-/

import Lasserre3H4Final
import RookFolnerSAExt
import Round3SATowerSharp
import CyclicSA3H4Transition
import SA2ExactLadderExt

set_option autoImplicit false

-- Link 1: Order-3 Lasserre (Degree-6 SoS) Critical-Diagonal Linear Blindness L_3^+(H_4(N)) >= N / 17
#print axioms Lasserre3H4.indicator_feasibleL3H4
#print axioms Lasserre3H4.lasserre3_H4_linear_barrier_all_N
#print axioms Lasserre3H4.lasserre3_H4_nonvacuity

-- Link 2: Exact SA_2(H_6), Record SA_3(H_3) <= 192/497, Universal r=1,2 Rook-Duality, Cyclic SA_3(Z_p) = 8/21
#print axioms RookFolnerSAExt.sa2_H6_exact_limit_105_over_136
#print axioms RookFolnerSAExt.sa3_H3_sharp_folner_upper_192_over_497
#print axioms RookFolnerSAExt.subdiagonal_rook_duality_r1_all_k
#print axioms RookFolnerSAExt.subdiagonal_rook_duality_r2_all_k
#print axioms RookFolnerSAExt.cyclic_indicator_feasible
#print axioms RookFolnerSAExt.cyclic_rook3_feasible
#print axioms RookFolnerSAExt.cyclic_sa3_exact_8_over_21_primes

-- Link 3A: Record SA_3(H_5), Record SA_3(H_4), Record SA_4(H_3) < 3/8, Universal Cubic r=3 Rook-Duality
#print axioms Round3SATowerSharp.sa3_H5_sharp_30071800_over_45541347
#print axioms Round3SATowerSharp.sa3_H4_sharp_12672_over_23197
#print axioms Round3SATowerSharp.sa4_H3_sharp_220840_over_600631
#print axioms Round3SATowerSharp.rookBoard_closed_r3
#print axioms Round3SATowerSharp.subdiagonal_rook_duality_r3_all_k

-- Link 3B: Exact Non-Symmetric Cyclic H_4(Z/pZ) Integrality-to-Rook Phase Transition at p = 13
#print axioms CyclicSA3H4Transition.cyclic_h4_indicator_feasible
#print axioms CyclicSA3H4Transition.cyclic_h4_rook3_feasible
#print axioms CyclicSA3H4Transition.cyclic_sa3_H4_integrality_to_rook_transition

-- Link 4: Exact SA_2(H_8) = 301/358, Tight SA_2(H_11) <= 41/46, Exact SA_2(H_12) = 1221/1354, Sharp SA_3(H_6) < 3/4
#print axioms SA2ExactLadderExt.sa2_H8_exact_limit_301_over_358
#print axioms SA2ExactLadderExt.sa2_H11_tight_window_41_over_46
#print axioms SA2ExactLadderExt.sa2_H12_exact_limit_1221_over_1354
#print axioms SA2ExactLadderExt.sa3_H6_sharp_9061210_over_12349019
