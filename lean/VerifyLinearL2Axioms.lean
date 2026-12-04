import Lasserre2LinearBarrier

/-!
# Axiom Audit for `Lasserre2LinearBarrier` (`Q7` SDP Half: `L_2^+(H_3(N)) ≥ N / 16`)
Verifies zero `sorryAx`, zero custom axioms, and strictly standard Lean 4.35.0 axioms
(`[propext, Classical.choice, Quot.sound]`, with `muLin_nonneg`, `muLin_sumObj`, and
`quadSOS_eq_bilinear` strictly `[propext, Quot.sound]`).
-/

#print axioms Lasserre2LinearBarrier.muLin_nonneg
#print axioms Lasserre2LinearBarrier.muLin_ap_zero
#print axioms Lasserre2LinearBarrier.muLin_sumObj
#print axioms Lasserre2LinearBarrier.quadSOS_nonneg
#print axioms Lasserre2LinearBarrier.quadSOS_eq_bilinear
#print axioms Lasserre2LinearBarrier.rPair_off_diag_row_sum_le
#print axioms Lasserre2LinearBarrier.quadResidual_nonneg
#print axioms Lasserre2LinearBarrier.muLin_feasible
#print axioms Lasserre2LinearBarrier.lasserre2_linear_barrier_all_N
#print axioms Lasserre2LinearBarrier.lasserre2_linear_barrier_nonvacuity
