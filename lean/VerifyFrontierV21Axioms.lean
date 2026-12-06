import Lasserre3H4LinearBarrier
import Lasserre2CapSetBarrier
import ExtraspecialExactArfWitt
import SabatiniBaerTransfer
import CsajbokNagySaturation

/-!
# Multi-Kernel Axiom Audit for the 5-Link Erdős #142 Frontier Chain (`VerifyFrontierV21Axioms.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Audits `#print axioms` across every headline theorem of the 5-link frontier chain:
  - Link 1 (`Lasserre3H4LinearBarrier`): Order-3 Lasserre / deg-6 SoS barrier `L_3^+(H_4(N)) ≥ N/65`
  - Link 2 (`Lasserre2CapSetBarrier`):   Order-2 Lasserre / deg-4 SoS cap-set barrier `L_2^+(H_3(F_3^n)) ≥ 3^(n-1)`
  - Link 3 (`ExtraspecialExactArfWitt`):  Exact all-`d` Arf–Witt laws `α_4(E_d^+) = 2^(2d)+2^d`, `α_4(E_d^-) = 2^(2d)+2^(d-1)`, `α_3(E_d^±) = 2^(2d)`
  - Link 4 (`SabatiniBaerTransfer`):      Subgroup density transfer, even-order Baer `k`-AP transfer, sharpness obstruction
  - Link 5 (`CsajbokNagySaturation`):     All-`m` Csajbók–Nagy `s_3(Z/mZ) < 2√m`, all-`N` interval `Θ(√N)` saturation

Every theorem must depend strictly on standard Lean axioms (`propext`, `Quot.sound`, and at most
`Classical.choice`) with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and
ZERO custom axioms.
-/

-- Link 1: Order-3 Lasserre / Degree-6 SoS Barrier on H_4(N)
#print axioms Lasserre3H4LinearBarrier.muH4_feasible
#print axioms Lasserre3H4LinearBarrier.res33_diag_ge
#print axioms Lasserre3H4LinearBarrier.res33_off_diag_row_sum_le
#print axioms Lasserre3H4LinearBarrier.quadResidual_nonneg
#print axioms Lasserre3H4LinearBarrier.quadL3_muH4_eq_sos_plus_res
#print axioms Lasserre3H4LinearBarrier.lasserre3_H4_linear_barrier_all_N
#print axioms Lasserre3H4LinearBarrier.lasserre3_H4_nonvacuity

-- Link 2: Order-2 Lasserre / Degree-4 SoS Cap-Set Exponential Barrier on F_3^n
#print axioms Lasserre2CapSetBarrier.qCapMat_eq_muCap
#print axioms Lasserre2CapSetBarrier.quadL2_muCap_eq_quadCapSOS
#print axioms Lasserre2CapSetBarrier.muCap_feasible
#print axioms Lasserre2CapSetBarrier.lasserre2_capset_barrier_all_n
#print axioms Lasserre2CapSetBarrier.capset_exponential_gap_exceeds_at_14
#print axioms Lasserre2CapSetBarrier.capset_exponential_gap_all_ge_14
#print axioms Lasserre2CapSetBarrier.lasserre2_capset_nonvacuity

-- Link 3: Exact All-d Arf-Witt Extraspecial 2-Groups E_d^+- = 2^{1+2d}_+-
#print axioms ExtraspecialExactArfWitt.gaussSum_esQ
#print axioms ExtraspecialExactArfWitt.singular_clique_bound
#print axioms ExtraspecialExactArfWitt.extraspecialPlus_ap4_exact
#print axioms ExtraspecialExactArfWitt.extraspecialMinus_ap4_exact
#print axioms ExtraspecialExactArfWitt.extraspecial_arf_witt_splitting
#print axioms ExtraspecialExactArfWitt.extraspecial_ap3_exact
#print axioms ExtraspecialExactArfWitt.extraspecial_ap3_transversal_stability
#print axioms ExtraspecialExactArfWitt.d8_non_transversal_max3
#print axioms ExtraspecialExactArfWitt.extraspecialPlus_doubled_core_real_commuting
#print axioms ExtraspecialExactArfWitt.exact_E3Plus_order128_ap4
#print axioms ExtraspecialExactArfWitt.exact_E3Minus_order128_ap4
#print axioms ExtraspecialExactArfWitt.exact_E4Plus_order512_ap4
#print axioms ExtraspecialExactArfWitt.exact_E4Minus_order512_ap4

-- Link 4: Sabatini Generalized Even-Order Baer Transfer & Sharpness Obstruction
#print axioms SabatiniBaerTransfer.subgroup_density_transfer_distinct
#print axioms SabatiniBaerTransfer.subgroup_density_transfer_nontriv
#print axioms SabatiniBaerTransfer.baer_progression_identity
#print axioms SabatiniBaerTransfer.baer_progression_converse
#print axioms SabatiniBaerTransfer.baer_even_order_ap_transfer
#print axioms SabatiniBaerTransfer.sabatini_baer_sharpness_obstruction

-- Link 5: Csajbok-Nagy All-m Cyclic & All-N Interval Theta(sqrt(N)) 3-AP Saturation
#print axioms CsajbokNagySaturation.rComplete_double
#print axioms CsajbokNagySaturation.rComplete_level_range
#print axioms CsajbokNagySaturation.csajbok_nagy_cyclic_all_m
#print axioms CsajbokNagySaturation.interval_sat3_universal_all_N
#print axioms CsajbokNagySaturation.interval_sat3_sharp_infinitely_often
#print axioms CsajbokNagySaturation.interval_sat3_universal_lower
