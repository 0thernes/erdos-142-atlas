import LasserreAllLevelBarrier
import Lasserre2Sharp10
import RookFolnerTower
import Z4SurplusCollapse
import SabatiniNilpotentBridge
import CyclicSaturationSqrt

/-!
# Strict Axiom Audit for the v0.21.0 Interlocked Frontier Chain (`VerifyV021Axioms.lean`)

Audits every headline theorem across all 6 new zero-Mathlib Lean 4.35.0 modules:
1. `LasserreAllLevelBarrier` (`L_t^+(H_k(N)) >= N/5` all `t >= 2, k >= 2t` + localized `L_2^{loc+}(H_4(N)) >= 2N/7`)
2. `Lasserre2Sharp10` (`L_2^+(H_3(N)) >= N/10`, +60% sharpening of `N/16`)
3. `RookFolnerTower` (`lim SA_2(H_6) = 105/136`, `SA_2(H_7) in [186/229, 13/16]`, `SA_3(H_3) in [8/21, 24/61]`, 5-tier strict tower)
4. `Z4SurplusCollapse` (`alpha_4((Z/4Z)^n) <= 2^(2n-1) + n + 1` all `n >= 2` + record `128 <= alpha_4((Z/4Z)^4) <= 133`)
5. `SabatiniNilpotentBridge` (Sabatini Lemma 2.1, general Lagrange, Baer abelianization, odd-order Lemma 3.2, exact `alpha_3(Heis(3)) = alpha_3(F_3^3) = 9`, `Twist2` & `E_d^+-` `H_0` obstruction)
6. `CyclicSaturationSqrt` (Csajbok-Nagy 2026 Theorem 1.2 for ALL `m >= 1` + Unified `k = 3` vs `k >= 4` Saturation Dichotomy)

All audited theorems must depend ONLY on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`),
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- Link 1A: All-level & inequality-localized Lasserre barriers
#print axioms LasserreAllLevelBarrier.lasserre_binomial_barrier
#print axioms LasserreAllLevelBarrier.lasserre_all_level_linear_barrier
#print axioms LasserreAllLevelBarrier.lasserre2_H4_two_sevenths
#print axioms LasserreAllLevelBarrier.lasserre3_H6_four_fifteenths
#print axioms LasserreAllLevelBarrier.lasserre4_H8_quarter
#print axioms LasserreAllLevelBarrier.lasserre2_H4_localized_psd
#print axioms LasserreAllLevelBarrier.integral_Lt_feasible
#print axioms LasserreAllLevelBarrier.tamper_k_ap_rejected

-- Link 1B: Sharp Order-2 Lasserre N/10 barrier on H_3(N)
#print axioms Lasserre2Sharp10.mu10_feasible
#print axioms Lasserre2Sharp10.lasserre2_sharp_10_all_N
#print axioms Lasserre2Sharp10.lasserre2_sharp_10_nonvacuity

-- Link 2: Exact SA_2(H_6), tight SA_2(H_7) & SA_3(H_3), and 5-tier strict tower
#print axioms RookFolnerTower.sa2_H6_exact_limit_105_over_136
#print axioms RookFolnerTower.sa2_H7_tight_window
#print axioms RookFolnerTower.sa3_H3_tightened_24_over_61
#print axioms RookFolnerTower.sa_five_tier_strict_tower_H3

-- Link 3A: Exponential (Z/4Z)^n surplus collapse & record order-256 lower witness 128
#print axioms Z4SurplusCollapse.non_hyperplane_avoids_le_quarter
#print axioms Z4SurplusCollapse.skew_tournament_card_le
#print axioms Z4SurplusCollapse.z4Pow_exponential_surplus_collapse
#print axioms Z4SurplusCollapse.upper_Z4Pow4_133
#print axioms Z4SurplusCollapse.upper_Z4Pow5_518
#print axioms Z4SurplusCollapse.upper_Z4Pow10_524299
#print axioms Z4SurplusCollapse.z4Pow3_sharp_boundary
#print axioms Z4SurplusCollapse.lower_Z4Pow4_128
#print axioms Z4SurplusCollapse.z4Pow4_bracket_128_133

-- Link 3B: Sabatini nilpotent bridge, exact Heis(3) = F_3^3 = 9, and exponent-4 H_0 obstruction
#print axioms SabatiniNilpotentBridge.subgroup_density_transfer
#print axioms SabatiniNilpotentBridge.lagrange_pow_eq_one
#print axioms SabatiniNilpotentBridge.baer_abelianization_ap_equiv
#print axioms SabatiniNilpotentBridge.odd_class2_baer_abelianization
#print axioms SabatiniNilpotentBridge.heis3_apKFree_iff_F3Cube
#print axioms SabatiniNilpotentBridge.upper_F3Cube_ap3_9
#print axioms SabatiniNilpotentBridge.heis3_exact_ap3_nine
#print axioms SabatiniNilpotentBridge.sabatini_exp2_H0_trivial
#print axioms SabatiniNilpotentBridge.twist2_sabatini_H0_obstruction
#print axioms SabatiniNilpotentBridge.extraspecial_sabatini_H0_obstruction

-- Link 4: Csajbok-Nagy all m >= 1 & unified k=3 vs k>=4 saturation dichotomy
#print axioms CyclicSaturationSqrt.subsetSums_isComplete3APFreeMod
#print axioms CyclicSaturationSqrt.exists_valid_weights
#print axioms CyclicSaturationSqrt.cyclic_complete_3ap_free_ge_81
#print axioms CyclicSaturationSqrt.csajbok_nagy_all_m
#print axioms CyclicSaturationSqrt.saturation_k3_vs_k_ge_4_dichotomy
#print axioms CyclicSaturationSqrt.neg_control_incomplete_rejected
