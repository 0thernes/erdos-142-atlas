import LasserreSzemerediBarrier
import Lasserre2SharpTenth
import RookFolnerSA4Tower
import CsajbokNagyCyclicSat
import SabatiniBaerTransfer
import KaringulaLovettSliceRank
import CutoffK7ExactLadder

/-!
# Strict Axiom Audit for the Seven-Link v0.22.0 Zero-Mathlib Frontier Chain

Audits `#print axioms` across all 41 headline theorems in the seven new zero-Mathlib
Lean 4.35.0 modules (`LasserreSzemerediBarrier`, `Lasserre2SharpTenth`, `RookFolnerSA4Tower`,
`CsajbokNagyCyclicSat`, `SabatiniBaerTransfer`, `KaringulaLovettSliceRank`, `CutoffK7ExactLadder`).
Every theorem must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- Link 1: Universal All-Order Lasserre / SoS Szemerédi Degree Barrier
#print axioms LasserreSzemerediBarrier.lasserre_szemeredi_degree_barrier
#print axioms LasserreSzemerediBarrier.indicator_feasible
#print axioms LasserreSzemerediBarrier.lasserre2_H4_ge_quarter
#print axioms LasserreSzemerediBarrier.lasserre3_H6_ge_quarter
#print axioms LasserreSzemerediBarrier.lasserre4_H8_ge_quarter
#print axioms LasserreSzemerediBarrier.naive_bernoulli_fails_k2_r2_N5

-- Link 2: Sharpest Integer Diagonal-Dominance Order-2 Lasserre Barrier (N/10)
#print axioms Lasserre2SharpTenth.lasserre2_sharp_tenth_all_N
#print axioms Lasserre2SharpTenth.lasserre2_sharp_tenth_nonvacuity
#print axioms Lasserre2SharpTenth.muTen_feasible
#print axioms Lasserre2SharpTenth.rPair10_off_diag_row_sum_le
#print axioms Lasserre2SharpTenth.rPair10_eq_rPair10Int

-- Link 3: Extended Rook-Følner Sherali-Adams Exact Limits & Strict 4-Level Tower
#print axioms RookFolnerSA4Tower.sa2_H6_exact_limit_105_over_136
#print axioms RookFolnerSA4Tower.sa2_H8_exact_limit_301_over_358
#print axioms RookFolnerSA4Tower.sa3_H3_sharpened_192_over_497
#print axioms RookFolnerSA4Tower.sa4_H3_strict_below_sa3
#print axioms RookFolnerSA4Tower.sa4_H3_strict_four_level_tower
#print axioms RookFolnerSA4Tower.sa3_H4_strict_separation_from_sa2

-- Link 4: Csajbók-Nagy 2026 Cyclic 3-AP Saturation (All m >= 1) + Matching Lower Bounds
#print axioms CsajbokNagyCyclicSat.csajbok_nagy_all_m
#print axioms CsajbokNagyCyclicSat.cyclic_3ap_sat_lower_bound_all_m
#print axioms CsajbokNagyCyclicSat.cyclic_3ap_sat_lower_bound_odd_m
#print axioms CsajbokNagyCyclicSat.csajbok_nagy_tight_odd_m

-- Link 5: Sabatini 2026 Non-Abelian Baer Transfer & Order-64 Twist2 Sharpness Obstruction
#print axioms SabatiniBaerTransfer.subgroup_density_transfer_distinct
#print axioms SabatiniBaerTransfer.subgroup_density_transfer_nontriv
#print axioms SabatiniBaerTransfer.baer_even_order_ap_transfer
#print axioms SabatiniBaerTransfer.sabatini_baer_sharpness_obstruction

-- Link 6: Karingula-Lovett 2026 All-k>=4 All-Field Maximal Slice-Rank Barrier + F_3^2 Contrast
#print axioms KaringulaLovettSliceRank.exists_ker_large_supp
#print axioms KaringulaLovettSliceRank.psi3412_phi1234
#print axioms KaringulaLovettSliceRank.diagonal_submatrix_bound
#print axioms KaringulaLovettSliceRank.karingula_lovett_general_barrier
#print axioms KaringulaLovettSliceRank.karingula_lovett_maximal_slice_rank
#print axioms KaringulaLovettSliceRank.karingula_lovett_distinct_barrier
#print axioms KaringulaLovettSliceRank.f3_sq_k3_vs_k4_sharp_contrast

-- Link 7: Universal Prime-Step Theorems & World-First k=7 Bounded-Difference Ladder (beta_7(1..48))
#print axioms CutoffK7ExactLadder.beta_p_exact_all_primes
#print axioms CutoffK7ExactLadder.beta_7_exact_1_to_6
#print axioms CutoffK7ExactLadder.prime_sq_cantor_lower_all_primes
#print axioms CutoffK7ExactLadder.cantor2_has_step_p_sq_ap
#print axioms CutoffK7ExactLadder.k7_D7_witness_37_49_free
#print axioms CutoffK7ExactLadder.k7_D7_roth_escape_step8
#print axioms CutoffK7ExactLadder.k7_D7_tamper_rejected
#print axioms CutoffK7ExactLadder.k7_D7_exact_37_49_transfer
#print axioms CutoffK7ExactLadder.k7_D9_to_D48_exact_36_49_transfer
