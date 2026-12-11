"""Permanent regression tests guarding all seven single-topic journal-submission
manuscripts under papers/journal/ against Playbook v1.3 Gold Standard integrity,
bibliography accuracy, AMS-LaTeX hygiene, legal hygiene, clean-room arXiv bundles,
SHA-256 manifest parity, pure-math scope isolation, and live Lean symbol parity."""

from __future__ import annotations

import hashlib
from pathlib import Path
import re
import tarfile
import unittest

ROOT = Path(__file__).resolve().parents[2]

JOURNAL_PAPERS = [
    ("papers/journal/paper1-rook-folner-sa", "Donahue_2026_rook_folner_sa.pdf", True),
    ("papers/journal/paper2a-ag35-cap42", "Donahue_2026_ag35_cap42.pdf", True),
    ("papers/journal/paper2b-finite-group-ap4", "Donahue_2026_finite_group_ap4.pdf", True),
    ("papers/journal/paper3-lasserre-sos-barriers", "Donahue_2026_lasserre_sos_barriers.pdf", True),
    ("papers/journal/paper4-ap-saturation", "Donahue_2026_ap_saturation.pdf", True),
    ("papers/journal/paper5-bounded-difference-cutoffs", "Donahue_2026_bounded_difference_cutoffs.pdf", True),
    ("papers/journal/paper6-lean-multiagent-verification", "Donahue_2026_lean_multiagent_verification.pdf", False),
    ("papers/journal/paper7-algebraic-polynomial-obstructions", "Donahue_2026_algebraic_polynomial_obstructions.pdf", True),
    ("papers/journal/paper8-degree6-sos-and-duality", "Donahue_2026_degree6_sos_and_duality.pdf", True),
    ("papers/journal/paper9-capset-sos-and-h4-barrier", "Donahue_2026_capset_sos_and_h4_barrier.pdf", True),
    ("papers/journal/paper10-arf-witt-sabatini-saturation", "Donahue_2026_arf_witt_sabatini_saturation.pdf", True),
    ("papers/journal/paper11-z4-zero-gap-and-all-order-lasserre", "Donahue_2026_z4_zero_gap_and_all_order_lasserre.pdf", True),
    ("papers/journal/paper12-tilted-towers-and-unified-frontiers", "Donahue_2026_tilted_towers_and_unified_frontiers.pdf", True),
    ("papers/journal/paper13-critical-lasserre-and-universal-rook-duality", "Donahue_2026_critical_lasserre_and_universal_rook_duality.pdf", True),
    ("papers/journal/paper14-exact-hierarchy-boundaries", "Donahue_2026_exact_hierarchy_boundaries.pdf", True),
    ("papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos", "Donahue_2026_multispecies_towers_and_subkrawtchouk_sos.pdf", True),
    ("papers/journal/paper16-critical-diagonal-sos-and-saturation", "Donahue_2026_critical_diagonal_sos_and_saturation.pdf", True),
    ("papers/journal/paper17-critical-sos-and-exact-frontiers", "Donahue_2026_critical_sos_and_exact_frontiers.pdf", True),
    ("papers/journal/paper18-allk-towers-abelian-sos-sa-cutoffs", "Donahue_2026_allk_towers_abelian_sos_sa_cutoffs.pdf", True),
    ("papers/journal/paper19-walsh-hoffman-and-supercritical-sos", "Donahue_2026_walsh_hoffman_and_supercritical_sos.pdf", True),
    ("papers/journal/paper20-degree6-capset-phase-and-exact-frontiers", "Donahue_2026_degree6_capset_phase_and_exact_frontiers.pdf", True),
    ("papers/journal/paper21-capset-deg6-sandwich-and-prime-resonance", "Donahue_2026_capset_deg6_sandwich_and_prime_resonance.pdf", True),
    ("papers/journal/paper22-universal-battle-template", "Donahue_2026_universal_battle_template.pdf", True),
]

FORBIDDEN_BIB_PATTERNS = [
    (r"Anirudh\s+Raghavan|Raghavan,\s*Anirudh|S\.~?Raghavan", "Wrong Raghavan first name/initial"),
    (r"Florian\s+Roth|Roth,\s*Florian|[MS]\.~?Roth", "Wrong Roth first name/initial"),
    (r"A381964", "Unverified OEIS ID A381964"),
    (r"163--181", "Wrong Edel-Landjev 2010 page range (Crossref: 163--175)"),
    (r"containing \$k\$ elements in arithmetic progression", "Missing 'no' in Szemeredi (1975) title"),
    (r"Sparse sequences avoiding arithmetic progressions of bounded difference", "Paraphrased Raff-Zeilberger title"),
    (r"On the maximal size of a cap in", "Paraphrased Edel-Landjev title"),
    (r"On the saturation number of \$k\$-term", "Paraphrased Csajbok-Nagy title"),
]

# Key Module.theorem pairs cited in Papers 1-6 that MUST exist verbatim in lean/*.lean
CITED_LEAN_SYMBOLS = [
    ("lean/SheraliAdamsUniversal.lean", "sa_universal_blindness"),
    ("lean/SAHierarchyExact.lean", "sa1_exact_limit_all_k"),
    ("lean/SA2ExactLimit.lean", "sa2Full_exact_limit_6_over_13"),
    ("lean/SA2ExactSixThirteenths.lean", "sa2Full_exact_limit_six_thirteenths"),
    ("lean/RookFolnerSA.lean", "rookBoard_symm"),
    ("lean/RookFolnerSA.lean", "rook_sa_lower_all_k_r"),
    ("lean/RookFolnerSA.lean", "sa2_H4_exact_limit_21_over_34"),
    ("lean/RookFolnerSA.lean", "sa2_H5_exact_limit_52_over_73"),
    ("lean/RookFolnerSA.lean", "sa3_H3_strict_separation_from_sa2"),
    ("lean/SA2FullCerts.lean", "thm_5_13_unconditional"),
    ("lean/HeisenbergH5.lean", "h5_iff_ag35"),
    ("lean/H5AffineCap.lean", "h5_ap4Free_iff_ag35_isCap3"),
    ("lean/H5AffineCap.lean", "witness42H5_valid"),
    ("lean/H5AffineCap.lean", "subset_ge_42_has_plane_ge_10"),
    ("lean/H5AffineCap.lean", "h5_exact_42_of_pencil_refutation"),
    ("lean/Exponent4GroupBound.lean", "exponent4_abelian_upper"),
    ("lean/Z4RankObstruction.lean", "z4Pow_sharp_dichotomy"),
    ("lean/Order64AbelianComplete.lean", "all_eleven_order64_abelian_exact"),
    ("lean/Order64AbelianComplete.lean", "z2x16_no_7_7"),
    ("lean/Order64_Z8xZ8_LRAT.lean", "exact_Z8xZ8_lrat"),
    ("lean/Order64CommutatorStaircase.lean", "identical_spectrum_pure_commutator_drop"),
    ("lean/NonAbelianInfiniteAP4.lean", "dihedral_ap4_exact_all_n"),
    ("lean/NonAbelianInfiniteAP4.lean", "quaternion_ap4_exact_all_n"),
    ("lean/NonAbelianOrder16Atlas.lean", "pauli_isospectral_4ap_drop"),
    ("lean/NonAbelianOrder32Splitting.lean", "nonabelian_Q32_beats_all7_abelian32_on_3ap"),
    ("lean/Lasserre2LinearBarrier.lean", "lasserre2_linear_barrier_all_N"),
    ("lean/Lasserre2LinearBarrier.lean", "muLin_feasible"),
    ("lean/Lasserre2LinearBarrier.lean", "rPair_off_diag_row_sum_le"),
    ("lean/HigherOrderLasserreBarrier.lean", "indicator_feasible"),
    ("lean/HigherOrderLasserreBarrier.lean", "quad_bernoulli_mobius_decomp"),
    ("lean/HigherOrderLasserreBarrier.lean", "deltaInt_eq_zero_of_unhit"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre_critical_two_sevenths_all_r_k"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre2_H4_two_sevenths"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre3_H6_two_sevenths"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre_exact_full_blindness_lt"),
    ("lean/HigherOrderLasserreBarrier.lean", "bounded_codegree_lasserre_linear_barrier"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre_linear_blindness_all_k_ge_r_plus_2"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre3_H5_linear_barrier_all_N"),
    ("lean/HigherOrderLasserreBarrier.lean", "lasserre4_H6_linear_barrier_all_N"),
    ("lean/HigherOrderLasserreBarrier.lean", "pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1"),
    ("lean/Lasserre2Cert.lean", "lasserre2_limiting_density_23"),
    ("lean/Lasserre3CyclicSOS.lean", "strict_L3_lt_L2_separation_Z13"),
    ("lean/SaturationEnergyGap.lean", "super_sqrt_saturation_all_k_ge_4"),
    ("lean/PrimeBaseSaturation.lean", "k_ge_4_uniform_energy_lower"),
    ("lean/PrimeBaseSaturation.lean", "k5_base43_sub_four_fifths"),
    ("lean/HigherKSaturation.lean", "prime_k_saturation"),
    ("lean/HigherKSaturation.lean", "k7_base7_saturation"),
    ("lean/HigherKSaturation.lean", "prime_or_succ_prime_saturation"),
    ("lean/HigherKSaturation.lean", "neg_control_base8_k7_fails"),
    ("lean/HigherKSaturation.lean", "neg_control_base9_k8_fails"),
    ("lean/HigherKSaturation.lean", "neg_control_base10_k9_fails"),
    ("lean/HigherKSaturation.lean", "s5_42_upper_18"),
    ("lean/HigherKSaturation.lean", "s6_35_upper_20"),
    ("lean/SaturationK4Exact.lean", "palindromic_maximal_s4_33"),
    ("lean/GeneralCompression.lean", "compressed_potential_sound_all_k"),
    ("lean/CutoffFrontierV021.lean", "periodic_cutoff_lower"),
    ("lean/CutoffFrontierV021.lean", "k3_D85_to_90_lower_17_91"),
    ("lean/CutoffFrontierV021.lean", "k4_D35_to_54_lower_21_55"),
    ("lean/CutoffFrontierV021.lean", "k5_D25_to_26_lower_5_9"),
    ("lean/CutoffFrontierV021.lean", "strict_prefix_upper_sound"),
    ("lean/RothEscapeCascade.lean", "cyclic6_ceiling_all_ge_8"),
    ("lean/Lasserre2SharpN10.lean", "lasserre2_sharp_tenth_all_N"),
    ("lean/Lasserre2SharpN10.lean", "tamper_mu10_ap3_rejected"),
    ("lean/LasserreHigherKBarrier.lean", "lasserre_all_order_2r_linear_barrier"),
    ("lean/LasserreHigherKBarrier.lean", "lasserre2_H4_ge_two_sevenths"),
    ("lean/LasserreHigherKBarrier.lean", "lasserre3_H6_ge_one_third"),
    ("lean/LasserreHigherKBarrier.lean", "lasserre_all_order_2r_ge_one_third_ge_7"),
    ("lean/SliceRankObstruction.lean", "karingula_lovett_slice_rank_maximal"),
    ("lean/SliceRankObstruction.lean", "karingula_lovett_nontrivial_kap_ge_sub_one"),
    ("lean/SliceRankObstruction.lean", "tamper_k3_not_injective_on_Z4"),
    ("lean/Z4ExponentialDrop.lean", "z4Pow_upper_half_plus_linear"),
    ("lean/Z4ExponentialDrop.lean", "upper_Z4Pow4_133"),
    ("lean/Z4ExponentialDrop.lean", "upper_Z4Pow5_519"),
    ("lean/Z4ExponentialDrop.lean", "upper_Z4Pow10_524300"),
    ("lean/SabatiniEvenBaerTransfer.lean", "sabatini_baer_hasKAP_iff"),
    ("lean/SabatiniEvenBaerTransfer.lean", "sabatini_class2_abelian_density_transfer"),
    ("lean/SabatiniEvenBaerTransfer.lean", "odd_class2_full_baer_exactMax_iff"),
    ("lean/SabatiniEvenBaerTransfer.lean", "H3_baer_exactMax_iff"),
    ("lean/SabatiniEvenBaerTransfer.lean", "H4_sabatini_card_eq_16"),
    ("lean/CsajbokNagyAllMSat.lean", "mixedSet_complete_3ap_free_mod"),
    ("lean/CsajbokNagyAllMSat.lean", "csajbok_nagy_all_m_lt_two_sqrt"),
    ("lean/CsajbokNagyAllMSat.lean", "cyclic_pow4_exact_sqrt_saturation"),
    ("lean/AvoiderEnforcerK4N16Uncond.lean", "k4_N16_AF_enforcer"),
    ("lean/AvoiderEnforcerK4N16Uncond.lean", "k4_N17_EF_enforcer"),
    ("lean/AvoiderEnforcerK4N16Uncond.lean", "ae_k4_complete_unconditional"),
    ("lean/LasserreSzemerediBarrier.lean", "lasserre_szemeredi_degree_barrier"),
    ("lean/LasserreSzemerediBarrier.lean", "naive_bernoulli_fails_k2_r2_N5"),
    ("lean/Lasserre2SharpTenth.lean", "lasserre2_sharp_tenth_all_N"),
    ("lean/RookFolnerSA4Tower.lean", "sa3_H4_strict_separation_from_sa2"),
    ("lean/CsajbokNagyCyclicSat.lean", "csajbok_nagy_all_m"),
    ("lean/SabatiniBaerTransfer.lean", "sabatini_baer_sharpness_obstruction"),
    ("lean/KaringulaLovettSliceRank.lean", "f3_sq_k3_vs_k4_sharp_contrast"),
    ("lean/CutoffK7ExactLadder.lean", "beta_p_exact_all_primes"),
    ("lean/CutoffK7ExactLadder.lean", "prime_sq_cantor_lower_all_primes"),
    ("lean/CutoffK7ExactLadder.lean", "cantor2_has_step_p_sq_ap"),
    ("lean/CutoffK7ExactLadder.lean", "k7_D7_roth_escape_step8"),
    ("lean/CutoffK7ExactLadder.lean", "k7_D9_to_D48_exact_36_49_transfer"),
    ("lean/Lasserre3H4Basis.lean", "indicator_feasibleL3H4"),
    ("lean/Lasserre3H4Basis.lean", "quadL3_muL3H4_eq_centered"),
    ("lean/Lasserre3LinearBarrierH4.lean", "quadL3_muL3H4_eq_Q1_split"),
    ("lean/Lasserre3H4BarrierMain.lean", "deltaW_len6_no4ap_eq_c6"),
    ("lean/Lasserre3H4RowSums.lean", "rowSum_22_le_48"),
    ("lean/Lasserre3H4RowSums.lean", "rowSum_23_le_1520"),
    ("lean/Lasserre3H4RowSums.lean", "rowSum_32_le_800"),
    ("lean/Lasserre3H4RowSums.lean", "rowSum_33_le_21908"),
    ("lean/Lasserre3H4Final.lean", "lasserre3_H4_linear_barrier_all_N"),
    ("lean/Lasserre3H4Final.lean", "lasserre3_H4_nonvacuity"),
    ("lean/RookFolnerSAExt.lean", "sa2_H6_exact_limit_105_over_136"),
    ("lean/RookFolnerSAExt.lean", "sa3_H3_sharp_folner_upper_192_over_497"),
    ("lean/RookFolnerSAExt.lean", "subdiagonal_rook_duality_r1_all_k"),
    ("lean/RookFolnerSAExt.lean", "subdiagonal_rook_duality_r2_all_k"),
    ("lean/RookFolnerSAExt.lean", "cyclic_indicator_feasible"),
    ("lean/RookFolnerSAExt.lean", "cyclic_rook3_feasible"),
    ("lean/RookFolnerSAExt.lean", "cyclic_sa3_exact_8_over_21_primes"),
    ("lean/Round3SATowerSharp.lean", "sa3_H5_sharp_30071800_over_45541347"),
    ("lean/Round3SATowerSharp.lean", "sa3_H4_sharp_12672_over_23197"),
    ("lean/Round3SATowerSharp.lean", "sa4_H3_sharp_220840_over_600631"),
    ("lean/Round3SATowerSharp.lean", "rookBoard_closed_r3"),
    ("lean/Round3SATowerSharp.lean", "subdiagonal_rook_duality_r3_all_k"),
    ("lean/CyclicSA3H4Transition.lean", "cyclic_h4_indicator_feasible"),
    ("lean/CyclicSA3H4Transition.lean", "cyclic_h4_rook3_feasible"),
    ("lean/CyclicSA3H4Transition.lean", "cyclic_sa3_H4_integrality_to_rook_transition"),
    ("lean/SA2ExactLadderExt.lean", "sa2_H8_exact_limit_301_over_358"),
    ("lean/SA2ExactLadderExt.lean", "sa2_H11_tight_window_41_over_46"),
    ("lean/SA2ExactLadderExt.lean", "sa2_H12_exact_limit_1221_over_1354"),
    ("lean/SA2ExactLadderExt.lean", "sa3_H6_sharp_9061210_over_12349019"),
    ("lean/LasserreAllOrderBarrier.lean", "lasserre_all_order_linear_blindness"),
    ("lean/LasserreAllOrderBarrier.lean", "lasserre_Lt_H2t_two_sevenths_all_N"),
    ("lean/LasserreAllOrderBarrier.lean", "lasserre3_H6_one_third_all_N"),
    ("lean/Lasserre2SharpTenth.lean", "muTen_feasible"),
    ("lean/Lasserre2SharpTenth.lean", "lasserre2_sharp_tenth_all_N"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "halfCube_hyperplane_dominated"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "walsh_character_hyperplane"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "walsh_shifted_parseval"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "tensor_orthogonality_rank_bound"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "hadamard_bound_general"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "hadamard_bound_heavy"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "clebsch_indep_le_5"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "clebsch_dichotomy_f2_4"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "heavy_hyperplane_f2_4_le_11"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "z4Pow4_heavy_card_le_124"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "exact_Z4Pow4_128"),
    ("lean/Z4Pow4ExactAndHadamard.lean", "z4Pow4_extremal_balanced"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "nearHalfCube_hyperplane_dominated"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "z4Pow_exponential_subhalf_ge_6"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "upper_Z4Pow6_2026"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "upper_Z4Pow7_8100"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "upper_Z4Pow10_522954"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "clebsch_dichotomy_f2_5"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "upper_Z4Pow5_492"),
    ("lean/Z4PowZeroGapPhaseTransition.lean", "z4Pow_complete_zero_gap_phase_transition"),
    ("lean/SosDegree6AdditiveEnergy.lean", "sos6_additive_energy_exact_identity"),
    ("lean/SosDegree6AdditiveEnergy.lean", "lasserre3_pseudoexp_energy_bound"),
    ("lean/SosDegree6AdditiveEnergy.lean", "capProd_isCapSet"),
    ("lean/SosDegree6AdditiveEnergy.lean", "capSet_milestone_exact_integer_cert"),
    # Papers 9 & 10 (Frontier v0.22 five-link chain)
    ("lean/Lasserre2CapSetBarrier.lean", "qCapMat_eq_muCap"),
    ("lean/Lasserre2CapSetBarrier.lean", "quadL2_muCap_eq_quadCapSOS"),
    ("lean/Lasserre2CapSetBarrier.lean", "muCap_feasible"),
    ("lean/Lasserre2CapSetBarrier.lean", "lasserre2_capset_barrier_all_n"),
    ("lean/Lasserre2CapSetBarrier.lean", "capset_exponential_gap_exceeds_at_14"),
    ("lean/Lasserre2CapSetBarrier.lean", "capset_exponential_gap_all_ge_14"),
    ("lean/Lasserre2CapSetBarrier.lean", "lasserre2_capset_nonvacuity"),
    ("lean/Lasserre3H4LinearBarrier.lean", "integral_feasible_L3H4"),
    ("lean/Lasserre3H4LinearBarrier.lean", "five_set_core_identity"),
    ("lean/Lasserre3H4LinearBarrier.lean", "quadSOS_nonneg"),
    ("lean/Lasserre3H4LinearBarrier.lean", "quadL3_muH4_eq_sos_plus_res"),
    ("lean/Lasserre3H4LinearBarrier.lean", "res33_diag_ge"),
    ("lean/Lasserre3H4LinearBarrier.lean", "res33_ov2_bound_and_cover"),
    ("lean/Lasserre3H4LinearBarrier.lean", "res33_ov1_bound_and_cover"),
    ("lean/Lasserre3H4LinearBarrier.lean", "res33_ov0_bound_and_cover"),
    ("lean/Lasserre3H4LinearBarrier.lean", "res33_off_diag_row_sum_le"),
    ("lean/Lasserre3H4LinearBarrier.lean", "quadResidual_nonneg"),
    ("lean/Lasserre3H4LinearBarrier.lean", "muH4_feasible"),
    ("lean/Lasserre3H4LinearBarrier.lean", "lasserre3_H4_linear_barrier_all_N"),
    ("lean/Lasserre3H4LinearBarrier.lean", "lasserre3_H4_nonvacuity"),
    ("lean/ExtraspecialExactArfWitt.lean", "gaussSum_esQ"),
    ("lean/ExtraspecialExactArfWitt.lean", "singular_clique_bound"),
    ("lean/ExtraspecialExactArfWitt.lean", "extraspecialPlus_ap4_exact"),
    ("lean/ExtraspecialExactArfWitt.lean", "extraspecialMinus_ap4_exact"),
    ("lean/ExtraspecialExactArfWitt.lean", "extraspecial_arf_witt_splitting"),
    ("lean/ExtraspecialExactArfWitt.lean", "extraspecial_ap3_exact"),
    ("lean/ExtraspecialExactArfWitt.lean", "extraspecial_ap3_transversal_stability"),
    ("lean/ExtraspecialExactArfWitt.lean", "d8_non_transversal_max3"),
    ("lean/ExtraspecialExactArfWitt.lean", "extraspecialPlus_doubled_core_real_commuting"),
    ("lean/ExtraspecialExactArfWitt.lean", "exact_E3Plus_order128_ap4"),
    ("lean/ExtraspecialExactArfWitt.lean", "exact_E3Minus_order128_ap4"),
    ("lean/ExtraspecialExactArfWitt.lean", "exact_E4Plus_order512_ap4"),
    ("lean/ExtraspecialExactArfWitt.lean", "exact_E4Minus_order512_ap4"),
    ("lean/SabatiniBaerTransfer.lean", "subgroup_density_transfer_distinct"),
    ("lean/SabatiniBaerTransfer.lean", "subgroup_density_transfer_nontriv"),
    ("lean/SabatiniBaerTransfer.lean", "baer_progression_identity"),
    ("lean/SabatiniBaerTransfer.lean", "baer_progression_converse"),
    ("lean/SabatiniBaerTransfer.lean", "baer_even_order_ap_transfer"),
    ("lean/CsajbokNagySaturation.lean", "rComplete_double"),
    ("lean/CsajbokNagySaturation.lean", "rComplete_level_range"),
    ("lean/CsajbokNagySaturation.lean", "csajbok_nagy_cyclic_all_m"),
    ("lean/CsajbokNagySaturation.lean", "interval_sat3_universal_all_N"),
    ("lean/CsajbokNagySaturation.lean", "interval_sat3_sharp_infinitely_often"),
    ("lean/CsajbokNagySaturation.lean", "interval_sat3_universal_lower"),
    # Paper 12 (Tilted Reducible Towers, Localizing Hypergraph Steiner Barriers, ZeHua Lu & k=8 Frontier)
    ("lean/LasserreLocalizingExact.lean", "bernoulli_moment_top_slack"),
    ("lean/LasserreLocalizingExact.lean", "localizing_bernoulli_psd_all_N"),
    ("lean/LasserreLocalizingExact.lean", "krawtchouk_jacobi_neg"),
    ("lean/LasserreLocalizingExact.lean", "lasserre_critical_2t_barrier_all_t"),
    ("lean/LasserreLocalizingExact.lean", "lasserre_k4_t2_sharp_2_over_7"),
    ("lean/KrawtchoukLocalizingHypergraphs.lean", "hypergraph_supercritical_loc_barrier"),
    ("lean/KrawtchoukLocalizingHypergraphs.lean", "hypergraph_critical_2t_loc_barrier"),
    ("lean/KrawtchoukLocalizingHypergraphs.lean", "steiner_linear_critical_sharp_half"),
    ("lean/KrawtchoukLocalizingHypergraphs.lean", "affine_lines_F4_exact_half_loc_barrier"),
    ("lean/KrawtchoukLocalizingHypergraphs.lean", "ag24_exact_half_loc_barrier"),
    ("lean/TiltedTowerTheory.lean", "lemma27_tilted"),
    ("lean/TiltedTowerTheory.lean", "tilted_block_induction"),
    ("lean/TiltedTowerTheory.lean", "tilted_potential_preservation"),
    ("lean/TiltedTowerTheory.lean", "checkFullSpec_sound"),
    ("lean/TiltedReducibleTower.lean", "tilted_spectral_enclosure_continuous"),
    ("lean/TiltedReducibleTower.lean", "er_spectral_upper_continuous"),
    ("lean/TiltedReducibleTower.lean", "tilted_strictly_beats_elsholtz_roth_2026"),
    ("lean/TiltedTowerTheory.lean", "behrend_constant_base2_lt_2_58960"),
    ("lean/TiltedReducibleTower.lean", "behrend_constant_nat_lt_2_15598"),
    ("lean/TiltedReducibleTower.lean", "tilted_sharpness_control_fails_560000"),
    ("lean/ZeHuaLuCapSetCert.lean", "lemma22_color_disjointness_and_uniqueness"),
    ("lean/ZeHuaLuCapSetCert.lean", "prop32_synchronization_W"),
    ("lean/ZeHuaLuCapSetCert.lean", "paraboloid_9_is_cap_set"),
    ("lean/ZeHuaLuCapSetCert.lean", "alphabet_7d_axiom1_color_exclusion"),
    ("lean/ZeHuaLuCapSetCert.lean", "alphabet_7d_internal_geometry"),
    ("lean/ZeHuaLuCapSetCert.lean", "round9_perron_floors_and_tail_dominance"),
    ("lean/ZeHuaLuCapSetCert.lean", "round9_lambda_exact_1000th_power_bracket"),
    ("lean/ZeHuaLuCapSetCert.lean", "sharpness_control_U_contains_collinear_triple"),
    ("lean/FrontierV022Cert.lean", "k8_D1_upper_unconditional"),
    ("lean/FrontierV022Cert.lean", "k8_D2_upper_unconditional"),
    ("lean/FrontierV022Cert.lean", "k8_D2_refutes_naive_13_15"),
    ("lean/FrontierV022Cert.lean", "k8_period56_staircase_certified"),
    ("lean/FrontierV022Cert.lean", "k8_period56_tamper_controls"),
    ("lean/FrontierV022Cert.lean", "q9_jump_points_exact_ratios"),
    ("lean/UniversalCriticalLasserre.lean", "Q1Sum_expand"),
    ("lean/UniversalCriticalLasserre.lean", "lift2r_nonneg"),
    ("lean/UniversalCriticalLasserre.lean", "quad_critMoment_split"),
    ("lean/UniversalCriticalLasserre.lean", "critPool_length_le"),
    ("lean/UniversalCriticalLasserre.lean", "crit_row_count_le"),
    ("lean/UniversalCriticalLasserre.lean", "critical_diagonal_lasserre_linear_barrier"),
    ("lean/UniversalCriticalLasserre.lean", "ap_insert_head_rigid"),
    ("lean/UniversalCriticalLasserre.lean", "lasserre_critical_diagonal_all_r_all_N"),
    ("lean/UniversalCriticalLasserre.lean", "lasserre3_H4_from_universal"),
    ("lean/UniversalCriticalLasserre.lean", "lasserre4_H5_linear_barrier_all_N"),
    ("lean/UniversalCriticalLasserre.lean", "lasserre5_H6_linear_barrier_all_N"),
    ("lean/UniversalCriticalLasserre.lean", "lasserre6_H7_linear_barrier_all_N"),
    ("lean/UniversalRookDuality.lean", "rookZ_three_term"),
    ("lean/UniversalRookDuality.lean", "universal_rook_identity_le"),
    ("lean/UniversalRookDuality.lean", "universal_rook_identity_all_r_k"),
    ("lean/UniversalRookDuality.lean", "universal_card_sym_sa_rook_exact"),
    ("lean/SA2PrimeResonanceClosure.lean", "equianharmonic_mod7_sa2_obstruction"),
    ("lean/SA2PrimeResonanceClosure.lean", "sa2_H7_exact_limit_186_over_229"),
    ("lean/SA2PrimeResonanceClosure.lean", "sa5_H3_upper_9_over_25"),
    # Paper 14 (Exact Hierarchy Boundaries: Universal All-r Rook-Duality, Sub-Critical Localizing Lasserre, Q8 N_0 = 50)
    ("lean/UniversalRookDualityAllR.lean", "universal_rook_duality_identity"),
    ("lean/UniversalRookDualityAllR.lean", "universal_rook_duality_all_r_all_k"),
    ("lean/UniversalRookDualityAllR.lean", "rook_primal_complementary_slackness_all_r_all_k"),
    ("lean/UniversalRookDualityAllR.lean", "rook_exact_frontier_values"),
    ("lean/UniversalRookDualityAllR.lean", "cyclic_sa1_upper_all_k_all_primes"),
    ("lean/UniversalRookDualityAllR.lean", "cyclic_sa1_primal_attains_all_k_all_primes"),
    ("lean/UniversalRookDualityAllR.lean", "cyclic_sa1_phase_transition_p_eq_k"),
    ("lean/Lasserre2LocalizingCapSet.lean", "indicator_loc1F3_nonneg"),
    ("lean/Lasserre2LocalizingCapSet.lean", "quadLoc1CapSOS_nonneg"),
    ("lean/Lasserre2LocalizingCapSet.lean", "quadLoc1_muCap_eq_quadLoc1CapSOS"),
    ("lean/Lasserre2LocalizingCapSet.lean", "muCap_loc1_psd_all_n"),
    ("lean/Lasserre2LocalizingCapSet.lean", "lasserre2_localizing_capset_all_n"),
    ("lean/Lasserre2LocalizingCapSet.lean", "lasserre2_localizing_capset_nonvacuity"),
    ("lean/Lasserre2LocalizingH3.lean", "indicator_loc1H3_nonneg"),
    ("lean/Lasserre2LocalizingH3.lean", "quadBern10_exact_sos"),
    ("lean/Lasserre2LocalizingH3.lean", "mu10_loc1_psd_all_N"),
    ("lean/Lasserre2LocalizingH3.lean", "lasserre2_localizing_H3_all_N"),
    ("lean/Lasserre2LocalizingH3.lean", "lasserre2_localizing_H3_nonvacuity"),
    ("lean/Lasserre3LocalizingH4.lean", "indicator_loc2H4_nonneg"),
    ("lean/Lasserre3LocalizingH4.lean", "quadLoc2H4_muL3H4_eq_centered"),
    ("lean/Lasserre3LocalizingH4.lean", "quadLoc2H4_muL3H4_nonneg"),
    ("lean/Lasserre3LocalizingH4.lean", "muL3H4_feasibleL3LocH4"),
    ("lean/Lasserre3LocalizingH4.lean", "lasserre3_localizing_H4_all_N"),
    ("lean/Lasserre3LocalizingH4.lean", "lasserre3_localizing_H4_nonvacuity"),
    ("lean/Q8ExactThresholdCert.lean", "r3_table_0_to_49"),
    ("lean/Q8ExactThresholdCert.lean", "r3_50_ge_16"),
    ("lean/Q8ExactThresholdCert.lean", "a003002_49_plateaus"),
    ("lean/Q8ExactThresholdCert.lean", "q8_unconditional_small_intervals"),
    ("lean/Q8ExactThresholdCert.lean", "gershgorin_symm_quad_pos"),
    ("lean/Q8ExactThresholdCert.lean", "congruence_psd_of_scaled_surj"),
    ("lean/Q8ExactThresholdCert.lean", "z2_involution_quad_split"),
    ("lean/Q8ExactThresholdCert.lean", "z2_involution_psd_of_blocks"),
    ("lean/Q8ExactThresholdCert.lean", "q8_certificate_margins_exact"),
    ("lean/Q8ExactThresholdCert.lean", "q8_exact_floor_threshold_50"),
    # Paper 15 (3-Species Tilted Towers, Sub-Krawtchouk Full-Localizing Lasserre Chain, k=9 & beta_8(10))
    ("lean/MultiSpeciesTheory.lean", "msParams_valid"),
    ("lean/MultiSpeciesTheory.lean", "multispecies_all_floors_are_blocks"),
    ("lean/MultiSpeciesTheory.lean", "multispecies_potential_step"),
    ("lean/MultiSpeciesReducibleTower.lean", "multispecies_spectral_enclosure_continuous"),
    ("lean/MultiSpeciesReducibleTower.lean", "multispecies_strictly_beats_single_species_v022"),
    ("lean/MultiSpeciesReducibleTower.lean", "multispecies_behrend_nat_lt_2_15549"),
    ("lean/MultiSpeciesReducibleTower.lean", "multispecies_behrend_base2_lt_2_58900"),
    ("lean/MultiSpeciesReducibleTower.lean", "multispecies_sharpness_fails_559500"),
    ("lean/MultiSpeciesReducibleTower.lean", "multispecies_sharpness_fails_560000"),
    ("lean/SubKrawtchoukCapAndH3Loc.lean", "quadLoc1_muCap_eq_sos"),
    ("lean/SubKrawtchoukCapAndH3Loc.lean", "lasserre2_capset_loc_barrier_all_n"),
    ("lean/SubKrawtchoukCapAndH3Loc.lean", "quadLoc1_mu10_nonneg"),
    ("lean/SubKrawtchoukCapAndH3Loc.lean", "lasserre2_H3_loc_barrier_tenth_all_N"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "krawtchouk_shift_localizing_slack"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "hypergraph_subkrawtchouk_loc_barrier"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "lasserre_loc_linear_blindness_all_k_ge_t_plus_2"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "lasserre3_H5_loc_barrier_all_N"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "lasserre4_H6_loc_barrier_all_N"),
    ("lean/SubKrawtchoukUniversalLoc.lean", "lasserre5_H7_loc_barrier_all_N"),
    ("lean/SubKrawtchoukH4Loc.lean", "indicator_feasibleL3LocH4"),
    ("lean/SubKrawtchoukH4Loc.lean", "quadLoc2H4_muL3H4_nonneg"),
    ("lean/SubKrawtchoukH4Loc.lean", "lasserre3_H4_loc_barrier_seventeenth_all_N"),
    ("lean/SubKrawtchoukH4Loc.lean", "subkrawtchouk_h4_loc_nonvacuity"),
    ("lean/FrontierV023Cert.lean", "prime_square_period_fails_at_p"),
    ("lean/FrontierV023Cert.lean", "k9_D1_upper_unconditional"),
    ("lean/FrontierV023Cert.lean", "k9_D3_upper_unconditional"),
    ("lean/FrontierV023Cert.lean", "k9_D3_refutes_period8_7_8"),
    ("lean/FrontierV023Cert.lean", "k9_D7_D8_witness_22_27"),
    ("lean/FrontierV023Cert.lean", "k9_D9_to_D12_lower_witnesses"),
    ("lean/FrontierV023Cert.lean", "k8_D10_witness_43_56"),
    ("lean/FrontierV023Cert.lean", "v023_witness_tamper_controls"),
    # v0.22.0 Four-Link Critical-Diagonal & 16-Orbit Chain (Papers 1, 2b, 3, 6)
    ("lean/CriticalLasserreLinearBarrier.lean", "critical_boundary_lasserre_linear_barrier"),
    ("lean/CriticalLasserreLinearBarrier.lean", "lasserre_critical_diagonal_all_r_ge_3"),
    ("lean/CriticalLasserreLinearBarrier.lean", "lasserre_halfplane_linear_blindness"),
    ("lean/CriticalLasserreLinearBarrier.lean", "subdiagonal_pair_unbounded_degree"),
    ("lean/Order64Exponent4Classification.lean", "centralN8_no_35_gap"),
    ("lean/Order64Exponent4Classification.lean", "all_valid_centralN8_in_16_orbits"),
    ("lean/Order64Exponent4Classification.lean", "all_102942_centralN8_complete_classification"),
    ("lean/Order64Exponent4Classification.lean", "commutator_rank_nonmonotonicity_paradox"),
    ("lean/Order64Exponent4Classification.lean", "twist2_exact_34_pure_algebraic"),
    ("lean/Order64Exponent4Classification.lean", "orbits16_invariants_distinct"),
    ("lean/Order64Exponent4Classification.lean", "orbit7_exact_34"),
    ("lean/Order64Exponent4Classification.lean", "orbit11_exact_34"),
    ("lean/Order64Exponent4Classification.lean", "orbit13_exact_36"),
    ("lean/Order64Exponent4Classification.lean", "orbit16_exact_36"),
    ("lean/RookFolnerExactExt.lean", "sa2_H6_exact_limit_105_over_136"),
    ("lean/RookFolnerExactExt.lean", "sa2_H8_exact_limit_301_over_358"),
    ("lean/RookFolnerExactExt.lean", "sa3_H3_upper_848_over_2177"),
    ("lean/RookFolnerExactExt.lean", "sa3_cyclic_Z11_exact_8_21"),
    ("lean/RookFolnerExactExt.lean", "sa3_cyclic_Z13_exact_8_21"),
    ("lean/RookFolnerExactExt.lean", "sa2_cyclic_Z11_k7_exact_186_229"),
    ("lean/AvoiderEnforcerK4Unconditional.lean", "ae_k4_allN_unconditional"),
    # v0.23.0 Two-Link Chain (Degree-6 SoS Cap-Set Barrier & Universal/Exact SA_2 Suite — Papers 1, 3, 6, 9)
    ("lean/Lasserre3CapSetAff.lean", "affMap5_RU_eq"),
    ("lean/Lasserre3CapSetBarrier.lean", "RU_low_zero"),
    ("lean/Lasserre3CapSetBarrier.lean", "RU_23_support_and_bound"),
    ("lean/Lasserre3CapSetBarrier.lean", "RU_33_diag_ge"),
    ("lean/Lasserre3CapSetBarrier.lean", "RU_33_offdiag_classify"),
    ("lean/Lasserre3CapSetBarrier.lean", "quadLasserre_muCap3_nonneg"),
    ("lean/Lasserre3CapSetBarrier.lean", "lasserre3_capset_integral_soundness"),
    ("lean/Lasserre3CapSetBarrier.lean", "lasserre3_capset_barrier_param"),
    ("lean/Lasserre3CapSetBarrier.lean", "lasserre3_capset_three_fourths_all_n"),
    ("lean/Lasserre3CapSetBarrier.lean", "lasserre3_capset_strictly_beats_two_thirds"),
    ("lean/Lasserre3CapSetBarrier.lean", "lasserre3_capset_nonvacuity"),
    ("lean/SA2UniversalAndK11Exact.lean", "sa2_H11_exact_limit_910_over_1021"),
    ("lean/SA2UniversalAndK11Exact.lean", "sa2_H14_exact_limit_2041_over_2224"),
    ("lean/SA2UniversalAndK11Exact.lean", "indicator_SA2HyperFeasible"),
    ("lean/SA2UniversalAndK11Exact.lean", "rook_SA2HyperFeasible"),
    ("lean/SA2UniversalAndK11Exact.lean", "sa2_complete_hypergraph_exact_all_k"),
    ("lean/SA2UniversalAndK11Exact.lean", "complete_eq_cyclic_of_prime"),
    ("lean/SA2UniversalAndK11Exact.lean", "sa2_cyclic_prime_k_plus_2_exact_all_k"),
    ("lean/SA2UniversalAndK11Exact.lean", "sa2_cyclic_prime_infinite_family"),
    # Paper 16 (CD26: Critical-Diagonal All-r Lasserre, All-Primes p>=5 Cap-Set SoS, 0-Axiom Odd Baer, Sharp Interval Saturation)
    ("lean/LasserreCriticalDiagonalAllR.lean", "independent_set_feasible_all_r"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "quadLr_eq_centered"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "delta0_eq_zero_of_isolated"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "R0_singleton_all"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "mem_candRows_of_R0_ne_zero"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "quadR0_nonneg"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "lasserre_critical_diagonal_all_r"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "lasserre_steiner_critical_diagonal_all_r"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "lasserre_linesF4_all_n"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "ag24_line_count_exact"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "lasserre_Hkp1_critical_diagonal_all_r"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "lasserre_degree8_H5_all_N"),
    ("lean/LasserreCriticalDiagonalAllR.lean", "ap_edge_counts_H4_7_H5_9"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "integral_L2Group_feasible"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "quadL2_muGrp_eq_sos_plus_res"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "rPair_off_diag_row_sum_le"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "quadResidualGrp_nonneg"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "muGrp_feasible"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "lasserre2_all_abelian6_uniform5"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "lasserre2_capset_all_primes_ge_5"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "lasserre2_cyclic_all_coprime30"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "exp_separation_39_8924_all_ge_33"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "capset_all_primes_ge_5_exponential_gap"),
    ("lean/Lasserre2AllPrimesCapSet.lean", "lasserre2_F5_2_and_F7_2_nonvacuity"),
    ("lean/BaerNilpotentAndArfProduct.lean", "baer_hasKAP_iff_all_k"),
    ("lean/BaerNilpotentAndArfProduct.lean", "baer_ap3_iff"),
    ("lean/BaerNilpotentAndArfProduct.lean", "baer_ap4_iff"),
    ("lean/BaerNilpotentAndArfProduct.lean", "oddHeis_isClass2"),
    ("lean/BaerNilpotentAndArfProduct.lean", "oddHeis_exponent_p"),
    ("lean/BaerNilpotentAndArfProduct.lean", "oddHeis_hasKAP_iff_vec"),
    ("lean/BaerNilpotentAndArfProduct.lean", "extraspecial3Minus_nonabelian"),
    ("lean/BaerNilpotentAndArfProduct.lean", "extraspecial3Minus_hasKAP_iff_Z9xZ3"),
    ("lean/BaerNilpotentAndArfProduct.lean", "extraspecialPlus_z2r_ap4_exact"),
    ("lean/BaerNilpotentAndArfProduct.lean", "extraspecialMinus_z2r_ap4_exact"),
    ("lean/BaerNilpotentAndArfProduct.lean", "extraspecial_z2r_arf_witt_splitting"),
    ("lean/BaerNilpotentAndArfProduct.lean", "extraspecial_z2Prod_cross_slice_singular"),
    ("lean/SharpIntervalSaturation.lean", "interval_sat3_pow4_exact_sqrt"),
    ("lean/SharpIntervalSaturation.lean", "cyclic_sat3_pow4_exact_sqrt"),
    ("lean/SharpIntervalSaturation.lean", "rComplete_shift_product_interval"),
    ("lean/SharpIntervalSaturation.lean", "genS5_valid"),
    ("lean/SharpIntervalSaturation.lean", "genS6_valid"),
    ("lean/SharpIntervalSaturation.lean", "genS7_valid"),
    ("lean/SharpIntervalSaturation.lean", "interval_sat3_sharp_17_36_all_ge_8"),
    ("lean/SharpIntervalSaturation.lean", "interval_sat3_N6_exact"),
    ("lean/SharpIntervalSaturation.lean", "interval_sat3_global_supremum_exact"),
    ("lean/SharpIntervalSaturation.lean", "rComplete_end_rigidity"),
    ("lean/SharpIntervalSaturation.lean", "rComplete_no_card_3_5_6_7"),
    ("lean/VerifyCriticalDiagV23Axioms.lean", "oddHeis_baer_lasserre2_crosslink"),
    # Paper 17 (CS26: Critical-Diagonal All-k>=4 SoS, Exact Pure L_3 Cyclic Phase Transition at p=23, Unbroken SA_2 Ladder k=3..15, Q8 N_0=50)
    ("lean/LasserreKMinus1Barrier.lean", "two_kaps_sharing_k_sub_1"),
    ("lean/LasserreKMinus1Barrier.lean", "non1r_walsh_mem_tuplesLe"),
    ("lean/LasserreKMinus1Barrier.lean", "row_count_le_M_crit"),
    ("lean/LasserreKMinus1Barrier.lean", "compCountPair_le_L1"),
    ("lean/LasserreKMinus1Barrier.lean", "crossC2r_le_bound"),
    ("lean/LasserreKMinus1Barrier.lean", "lasserre_k_minus_1_linear_blindness"),
    ("lean/LasserreKMinus1Barrier.lean", "lasserre3_H4_from_universal"),
    ("lean/LasserreKMinus1Barrier.lean", "lasserre4_H5_linear_all_N"),
    ("lean/LasserreKMinus1Barrier.lean", "lasserre5_H6_linear_all_N"),
    ("lean/LasserreKMinus1Barrier.lean", "lasserre_critical_diagonal_all_k_ge_4"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "CyclicLasserre.bounds_le_r"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "CyclicLasserre.bounds_abs_2r"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "aglAvg_feasible_unconstrained"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "checkDualCertUnconstrained_sound"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "exact_r3_Z23_eq_6"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "checkSymmMatPSD_sound"),
    ("lean/Lasserre3CyclicPhaseTheory.lean", "symm_congruence_sdd_sound"),
    ("lean/Lasserre3CyclicFastCheck.lean", "checkDualCertUnconstrained_of_split"),
    ("lean/Lasserre3CyclicP23B0.lean", "p23_B0_psd_and_strict_gap"),
    ("lean/Lasserre3CyclicPhaseTransition.lean", "l3_exact_floor_all_six_primes_5_to_19"),
    ("lean/Lasserre3CyclicPhaseTransition.lean", "cyclic_l3_phase_transition_anchor_5_to_23"),
    ("lean/RookFolnerFast.lean", "certified_folner_upper_limit_fast"),
    ("lean/SA2UnbrokenLadder15.lean", "sa2_H11_exact_limit_910_over_1021"),
    ("lean/SA2UnbrokenLadder15.lean", "sa2_H13_exact_limit_1596_over_1753"),
    ("lean/SA2UnbrokenLadder15.lean", "sa2_H14_exact_limit_2041_over_2224"),
    ("lean/SA2UnbrokenLadder15.lean", "sa2_H15_exact_limit_2562_over_2773"),
    ("lean/SA2UnbrokenLadder15.lean", "sa2_record_rungs_11_13_14_15"),
    # Paper 18 (AG26: All-k Reducible Towers, Sharp 1/10 Odd-Abelian Lasserre, SA_2(H_16)/SA_3(H_7,H_8)/SA_5(H_3), Universal Composite Cutoffs & k=10 Ladder)
    ("lean/AllKReducibleTowers.lean", "dirichlet_peeling_1D"),
    ("lean/AllKReducibleTowers.lean", "dirichlet_circle_peeling_all_m"),
    ("lean/AllKReducibleTowers.lean", "interval_gt_m_over_m1_not_reducible"),
    ("lean/AllKReducibleTowers.lean", "halfMod_reducible_all_m"),
    ("lean/AllKReducibleTowers.lean", "all_m_wrap_rigidity"),
    ("lean/AllKReducibleTowers.lean", "partial_wrap_split_at_m2"),
    ("lean/AllKReducibleTowers.lean", "halfIntervalBlock_isKBlock"),
    ("lean/AllKReducibleTowers.lean", "all_m_tilted_block_induction"),
    ("lean/AllKReducibleTowers.lean", "all_m_zm_pow_lower_bound"),
    ("lean/AllKReducibleTowers.lean", "concrete_F7_5ap_lower"),
    ("lean/AllKReducibleTowers.lean", "concrete_F11_5ap_lower"),
    ("lean/AllKReducibleTowers.lean", "concrete_F11_7ap_lower"),
    ("lean/Lasserre2AllOddAbelian.lean", "lasserre2_abelian_odd35_tenth"),
    ("lean/Lasserre2AllOddAbelian.lean", "lasserre2_zmod_coprime30_tenth"),
    ("lean/Lasserre2AllOddAbelian.lean", "lasserre2_F5_pow_tenth_all_n"),
    ("lean/Lasserre2AllOddAbelian.lean", "lasserre2_Fp_ge7_tenth_all_n"),
    ("lean/Lasserre2AllOddAbelian.lean", "lasserre2_Fp_all_odd_primes_tenth"),
    ("lean/Lasserre2AllOddAbelian.lean", "eg_uniform_gap_base14"),
    ("lean/Lasserre2AllOddAbelian.lean", "capset_Fp_exponential_gap_all_odd_primes"),
    ("lean/RookFolnerFastAnyR.lean", "certified_folner_upper_limit_fast_anyR"),
    ("lean/SAFrontierH16AndRound3.lean", "sa2_H16_exact_limit_3165_over_3406"),
    ("lean/SAFrontierH16AndRound3.lean", "sa3_H7_strict_separation_from_sa2"),
    ("lean/SAFrontierH16AndRound3.lean", "sa3_H8_strict_separation_from_sa2"),
    ("lean/SAFrontierH16AndRound3.lean", "sa5_H3_upper_426956_over_1221073"),
    ("lean/SAFrontierH16AndRound3.lean", "tamper_H16_tighter_rejected"),
    ("lean/SAFrontierH16AndRound3.lean", "tamper_H16_dropped_tpl_rejected"),
    ("lean/SAFrontierH16AndRound3.lean", "tamper_SA5_H3_tighter_rejected"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_k_lpf_exact_all_k"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_even_D2_exact_all_m"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_even_lpf_plateau_all_m"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_10_D1_exact_9_10"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_10_D2_exact_8_9"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_12_D2_to_D10_exact_10_11"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_14_D2_to_D12_exact_12_13"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_10_D3_exact_20_23"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_10_D4_exact_13_15"),
    ("lean/CutoffUniversalCompositeLaws.lean", "beta_10_D5_D6_exact_6_7"),
    ("lean/CutoffUniversalCompositeLaws.lean", "tamper_k10_D3_tighter_rejected"),
    ("lean/CutoffUniversalCompositeLaws.lean", "tamper_k10_D4_tighter_rejected"),
    # Paper 19 (AG27: Walsh-Hoffman Z4^n Spectral Collapse, All-Order Critical-Diagonal Localizing, Universal Super-Critical L_k(H_k), Complete 2D Full-Localizing Phase Diagram)
    ("lean/Z4WalshHoffmanCollapse.lean", "walsh_hoffman_folded_cube"),
    ("lean/Z4WalshHoffmanCollapse.lean", "foldedCube7_bounds"),
    ("lean/Z4WalshHoffmanCollapse.lean", "nonHyperplane_odd_cycle_spectral_bound"),
    ("lean/Z4WalshHoffmanCollapse.lean", "z4Pow_walsh_hoffman_all_n"),
    ("lean/Z4WalshHoffmanCollapse.lean", "z4Pow_macroscopic_collapse_all_ge_6"),
    ("lean/Z4WalshHoffmanCollapse.lean", "upper_Z4Pow6_1958"),
    ("lean/Z4WalshHoffmanCollapse.lean", "upper_Z4Pow7_7488"),
    ("lean/Z4WalshHoffmanCollapse.lean", "upper_Z4Pow10_477332"),
    ("lean/Z4WalshHoffmanCollapse.lean", "heavy_hyperplane_f2_5_le_22"),
    ("lean/Z4WalshHoffmanCollapse.lean", "z4Pow5_heavy_card_le_474"),
    ("lean/Z4WalshHoffmanCollapse.lean", "upper_Z4Pow5_488"),
    ("lean/Z4WalshHoffmanCollapse.lean", "lower_Z4Pow5_428"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "quadShift_muBern_mobius"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "bernoulli_loc_quarter_slack"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "critical_diagonal_full_loc_barrier"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "lasserre_critical_diagonal_full_loc_all_r"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "lasserre4_H5_full_loc_all_N"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "lasserre5_H6_full_loc_all_N"),
    ("lean/LasserreLocalizingCriticalAllR.lean", "lasserre6_H7_full_loc_all_N"),
    ("lean/LasserreSuperCriticalAllK.lean", "ceilKthRoot_spec"),
    ("lean/LasserreSuperCriticalAllK.lean", "kapTwinAllK_complete"),
    ("lean/LasserreSuperCriticalAllK.lean", "abs_deltaInt_le_inter"),
    ("lean/LasserreSuperCriticalAllK.lean", "abs_deltaShiftInt_le_inter"),
    ("lean/LasserreSuperCriticalAllK.lean", "asymmetric_amgm_dom"),
    ("lean/LasserreSuperCriticalAllK.lean", "supercritical_moment_psd"),
    ("lean/LasserreSuperCriticalAllK.lean", "loc_zero_row_of_subset_edge"),
    ("lean/LasserreSuperCriticalAllK.lean", "lasserre_supercritical_full_loc_all_k"),
    ("lean/LasserreSuperCriticalAllK.lean", "lasserre3_H3_full_loc_N23"),
    ("lean/LasserreSuperCriticalAllK.lean", "lasserre4_H4_full_loc_N34"),
    ("lean/LasserreSuperCriticalAllK.lean", "lasserre5_H5_full_loc_N45"),
    ("lean/LasserreSuperCriticalAllK.lean", "lasserre6_H6_full_loc_N56"),
    ("lean/Lasserre2DPhaseDiagramMaster.lean", "lasserre2_H3_full_loc_unified"),
    ("lean/Lasserre2DPhaseDiagramMaster.lean", "lasserre_complete_2d_full_loc_phase_diagram"),
    ("lean/Lasserre2DPhaseDiagramMaster.lean", "ag27_unified_four_link_master"),
    # Paper 20 (CP20: Unconditional Non-Symmetric Degree-6 Cap-Set Phase Transition, Sub-Boundary Localizing Barriers, Exact M_BF(5)=32, Exact Composite/k=7,9 Cutoffs)
    ("lean/Lasserre2LocSubBoundary.lean", "quadLoc1F3_muCap_exact_sos"),
    ("lean/Lasserre2LocSubBoundary.lean", "lasserre2_loc_capset_all_n"),
    ("lean/Lasserre2LocSubBoundary.lean", "lasserre2_loc_capset_exp_gap_all_ge_14"),
    ("lean/Lasserre2LocSubBoundary.lean", "lasserre2_loc_interval_all_N"),
    ("lean/Lasserre3LocH4.lean", "quadLoc2H4_muL3H4_nonneg"),
    ("lean/Lasserre3LocH4.lean", "lasserre3_loc_H4_all_N"),
    ("lean/Lasserre3CapSetData.lean", "f3_2_every_5_has_line"),
    ("lean/Lasserre3CapSetData.lean", "sq7_eq_Y7"),
    ("lean/Lasserre3CapSetData.lean", "sqF_eq_YF"),
    ("lean/Lasserre3CapSetData.lean", "dualTrace_exact"),
    ("lean/Lasserre3CapSetData.lean", "dual_ratio_le_13_40"),
    ("lean/Lasserre3CapSetPhase.lean", "indicator_feasibleL3F3"),
    ("lean/Lasserre3CapSetPhase.lean", "feasibleL3F3_cauchy_schwarz"),
    ("lean/Lasserre3CapSetPhase.lean", "lasserre3_F3_2_upper_4"),
    ("lean/Lasserre3CapSetPhase.lean", "lasserre3_F3_2_exact_4"),
    ("lean/Lasserre3CapSetPhase.lean", "μBar_eq_orbitVal"),
    ("lean/Lasserre3CapSetPhase.lean", "MF_eq_BF3"),
    ("lean/Lasserre3CapSetPhase.lean", "M7_eq_B7"),
    ("lean/Lasserre3CapSetPhase.lean", "μBar_dual_ineq"),
    ("lean/Lasserre3CapSetPhase.lean", "lasserre3_capset_exact_bound_all_n"),
    ("lean/Lasserre3CapSetPhase.lean", "lasserre3_capset_upper_all_n"),
    ("lean/Lasserre3CapSetPhase.lean", "capset_degree4_vs_degree6_phase_transition"),
    ("lean/Lasserre3CapSetPhase.lean", "lasserre3_F3_3_paraboloid_9"),
    ("lean/CompositeCutoffLaws.lean", "beta_k_exact_below_lpf"),
    ("lean/CompositeCutoffLaws.lean", "even_step2_parity_block_upper"),
    ("lean/CompositeCutoffLaws.lean", "beta_even_half_split_exact"),
    ("lean/CompositeCutoffLaws.lean", "beta_prime_plus_one_exact"),
    ("lean/CompositeCutoffLaws.lean", "periodicBlock_lower_bound"),
    ("lean/CompositeCutoffLaws.lean", "beta_7_lower_D8_31_42"),
    ("lean/CompositeCutoffLaws.lean", "beta_9_lower_D9_50_63"),
    # Paper 21 (Degree-6 Cap-Set Sandwich, F_3^3 Floor Separation & Universal Prime-Resonance SA_2)
    ("lean/Lasserre3CapSetLinearBarrier.lean", "lasserre3_capset_feasible_all_n"),
    ("lean/Lasserre3CapSetLinearBarrier.lean", "lasserre3_capset_barrier_all_n"),
    ("lean/Lasserre3CapSetLinearBarrier.lean", "lasserre3_capset_exponential_gap"),
    ("lean/Lasserre3CapSetUpper.lean", "S3_basis_literal_check"),
    ("lean/Lasserre3CapSetUpper.lean", "lasserre3_capset_upper_all_n_ge_4"),
    ("lean/Lasserre3CapSetUpper.lean", "lasserre3_strict_separation_from_L2_all_n_ge_4"),
    ("lean/Lasserre3CapSetUpper.lean", "link1_muCap3_shearFourier_feasible_n4"),
    ("lean/Lasserre3CapSetF33Exact.lean", "cap9_F33_valid"),
    ("lean/Lasserre3CapSetF33Exact.lean", "cap20_F34_valid"),
    ("lean/Lasserre3CapSetF33Exact.lean", "lasserre3_F3_3_unconstrained_upper_91_10"),
    ("lean/Lasserre3CapSetF33Exact.lean", "lasserre2_F3_3_feasible_52_5"),
    ("lean/Lasserre3CapSetF33Exact.lean", "f33_full_integer_floor_separation"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "rook_sa2_exact_polys"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "rook_sa2_convergent_det_two"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "rook_sa2_odd_unit_det"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "yModK3_perm"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "yModK3_density_strictly_above_rook"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "yModK3_saAtom_nonneg"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "yModK3_coprime_step_ap_lift_nonneg"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "yModK3_noncoprime_step_sharp_break"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "yModK3_prime_step_dichotomy"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "sa2_H17_exact_limit_3856_over_4129"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "tamper_H17_tighter_rejected"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "tamper_H17_dropped_tpl_rejected"),
    ("lean/SA2PrimeResonanceAllOddP.lean", "tamper_H17_omit_prime17_rejected"),
    ("lean/VerifyCapSetDeg6SandwichAxioms.lean", "capset_deg6_sandwich_and_separation_all_n_ge_4"),
    ("lean/UniversalBattleCore.lean", "allAreas_complete"),
    ("lean/UniversalBattleCore.lean", "allAreas_length"),
    ("lean/UniversalBattleCore.lean", "allSlots_length"),
    ("lean/UniversalBattleCertificate.lean", "certifyBool_true_iff"),
    ("lean/UniversalBattleCertificate.lean", "certifyBool_eq_scan"),
    ("lean/UniversalBattleCertificate.lean", "certifyBool_mono"),
    ("lean/UniversalBattleCertificate.lean", "counterexample_beyond"),
    ("lean/UniversalBattleExtrema.lean", "unit_increment"),
    ("lean/UniversalBattleExtrema.lean", "apfree_hereditary"),
    ("lean/UniversalBattleExtrema.lean", "apfree_unit_increment"),
    ("lean/UniversalBattleExtrema.lean", "witness3_APFree"),
    ("lean/UniversalBattleExtrema.lean", "witness3_maximal"),
    ("lean/UniversalBattleRamsey.lean", "mem_colorings"),
    ("lean/UniversalBattleRamsey.lean", "W23"),
    ("lean/UniversalBattleRamsey.lean", "ramsey_certificate"),
    ("lean/UniversalBattleRamsey.lean", "ramsey_certificate_W23"),
    ("lean/UniversalBattleNumberTheory.lean", "taxicab_unique"),
    ("lean/UniversalBattleNumberTheory.lean", "taxicab_witness"),
]


class JournalPapersIntegrityTests(unittest.TestCase):
    def test_01_zero_forbidden_bib_patterns(self):
        for rel, _, _ in JOURNAL_PAPERS:
            for fname in ("main.tex", "refs.bib"):
                txt = (ROOT / rel / fname).read_text(encoding="utf-8")
                for pat, reason in FORBIDDEN_BIB_PATTERNS:
                    self.assertIsNone(re.search(pat, txt), f"{rel}/{fname}: {reason}")

    def test_02_legal_hygiene_orcid_and_apache(self):
        apache_rx = re.compile(r"Apache(?:[- ]License[~ ]|-)2\.0")
        for rel, _, _ in JOURNAL_PAPERS:
            txt = (ROOT / rel / "main.tex").read_text(encoding="utf-8")
            self.assertIn("0009-0006-8168-9648", txt, f"{rel}: missing ORCID")
            self.assertIsNotNone(apache_rx.search(txt), f"{rel}: missing Apache-2.0 notice")
            self.assertTrue((ROOT / rel / "README.md").is_file(), f"{rel}: missing README.md")
            for ln in txt.splitlines():
                if re.search(r"0thernes\s+LLC", ln, re.I):
                    self.fail(f"{rel}: unauthorized corporate entity reference: {ln}")

    def test_03_required_sections_present(self):
        for rel, _, _ in JOURNAL_PAPERS:
            txt = (ROOT / rel / "main.tex").read_text(encoding="utf-8")
            self.assertRegex(txt, r"(?i)Claims\s+Ledger", f"{rel}: missing Claims Ledger")
            self.assertRegex(txt, r"(?i)Summary\s+of\s+Notation|Glossary", f"{rel}: missing Summary of Notation")
            self.assertRegex(txt, r"(?i)Limitations|Threats\s+to\s+Validity", f"{rel}: missing Limitations")
            self.assertRegex(txt, r"(?i)CRediT|AI[- ]Contribution", f"{rel}: missing CRediT/AI disclosure")

    def test_04_ams_latex_and_tone_hygiene(self):
        hype_rx = re.compile(r"\b(breakthroughs?|groundbreaking|revolutionary|game[- ]changing|unprecedented)\b", re.I)
        dotdot_rx = re.compile(r"\$[^$\n]*\.\.[^$\n]*\$")
        cli_dash_rx = re.compile(r"\\texttt\{[^}]*--[^}]*\}")
        map_colon_rx = re.compile(r"[A-Za-z0-9\}]\s+:\s+[^$\n]*\\(?:to|rightarrow|longrightarrow)\b")
        unbraced_bb_rx = re.compile(r"\\mathbb\s+[A-Z]")
        bad_diac_rx = re.compile(r"\b(?:Folner|Renyi-2)\b")
        prose_iff_rx = re.compile(r"(?<![\\A-Za-z_])iff(?![A-Za-z_])")
        for rel, _, _ in JOURNAL_PAPERS:
            txt = (ROOT / rel / "main.tex").read_text(encoding="utf-8")
            self.assertNotIn(r"\usepackage{xurl}", txt)
            self.assertNotIn(r"\usepackage[utf8]{inputenc}", txt)
            self.assertNotIn(r"\begin{table}[h!]", txt)
            body = "\n".join(re.sub(r"(?<!\\)%.*", "", ln) for ln in txt.splitlines())
            body = re.sub(r"\\(?:url|href|path|code|codesm|nolinkurl)\{[^}]*\}", "", body)
            self.assertIsNone(hype_rx.search(body), f"{rel}: hype wording found")
            self.assertIsNone(dotdot_rx.search(body), f"{rel}: ASCII '..' inside math span")
            self.assertIsNone(cli_dash_rx.search(body), f"{rel}: unescaped '--' inside \\texttt")
            self.assertIsNone(map_colon_rx.search(body), f"{rel}: bare ':' before map arrow")
            self.assertIsNone(unbraced_bb_rx.search(body), f"{rel}: unbraced \\mathbb")
            self.assertIsNone(bad_diac_rx.search(body), f"{rel}: missing Folner/Renyi-2 diacritic")
            self.assertIsNone(prose_iff_rx.search(body), f"{rel}: prose 'iff' found")

    def test_05_pdfs_a24_compliant_and_sha256_match(self):
        max_bytes = 5 * 1024 * 1024
        for rel, pdf_name, _ in JOURNAL_PAPERS:
            dist = ROOT / rel / "dist"
            pdf = dist / pdf_name
            self.assertTrue(pdf.is_file(), f"Missing PDF: {pdf}")
            sz = pdf.stat().st_size
            self.assertGreater(sz, 40_000, f"Tiny PDF: {pdf}")
            self.assertLessEqual(sz, max_bytes, f"A24 violation >5 MiB: {pdf}")
            mf = dist / "SHA256SUMS"
            self.assertTrue(mf.is_file(), f"Missing SHA256SUMS: {mf}")
            seen = set()
            for ln in mf.read_text(encoding="utf-8").splitlines():
                if not ln.strip():
                    continue
                digest, fname = ln.split(None, 1)
                target = dist / fname.strip()
                self.assertTrue(target.is_file(), f"Missing target {target}")
                actual = hashlib.sha256(target.read_bytes()).hexdigest()
                self.assertEqual(actual, digest, f"SHA-256 mismatch for {target}")
                seen.add(fname.strip())
            self.assertIn(pdf_name, seen)
            self.assertIn("arxiv_submission.tar.gz", seen)

    def test_06_clean_room_arxiv_tarballs(self):
        for rel, _, _ in JOURNAL_PAPERS:
            tar_p = ROOT / rel / "dist" / "arxiv_submission.tar.gz"
            self.assertTrue(tar_p.is_file(), f"Missing tarball: {tar_p}")
            with tarfile.open(tar_p, "r:gz") as tf:
                members = sorted(m.name for m in tf.getmembers())
            self.assertEqual(members, ["main.bbl", "main.tex", "refs.bib"], f"{rel}: dirty tarball {members}")

    def test_07_exact_bibtex_citation_parity(self):
        for rel, _, _ in JOURNAL_PAPERS:
            body = "\n".join(
                re.sub(r"(?<!\\)%.*", "", ln)
                for ln in (ROOT / rel / "main.tex").read_text(encoding="utf-8").splitlines()
            )
            cites = set()
            for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body):
                for key in m.group(1).split(","):
                    cites.add(key.strip())
            btxt = (ROOT / rel / "refs.bib").read_text(encoding="utf-8")
            bibs = set(re.findall(r"@\w+\{([^,]+),", btxt))
            self.assertTrue(bibs, f"{rel}: empty refs.bib")
            self.assertEqual(sorted(bibs - cites), [], f"{rel}: uncited BibTeX entries")
            self.assertEqual(sorted(cites - bibs), [], f"{rel}: undefined citation keys")

    def test_08_pure_math_papers_free_of_quantum_clutter(self):
        clutter_rx = re.compile(r"\b(Moonlab|QGTL|QRNG|libquantumsim|quantum_rng)\b", re.I)
        for rel, _, is_pure_math in JOURNAL_PAPERS:
            if not is_pure_math:
                continue
            txt = (ROOT / rel / "main.tex").read_text(encoding="utf-8")
            self.assertIsNone(clutter_rx.search(txt), f"{rel}: exploratory quantum clutter in pure-math paper")

    def test_09_cited_lean_symbols_exist_verbatim(self):
        for lean_rel, sym in CITED_LEAN_SYMBOLS:
            p = ROOT / lean_rel
            self.assertTrue(p.is_file(), f"Missing Lean file: {lean_rel}")
            txt = p.read_text(encoding="utf-8")
            self.assertRegex(
                txt,
                rf"(?m)^(?:private\s+)?(?:theorem|lemma|def)\s+{re.escape(sym)}\b",
                f"{lean_rel}: missing cited declaration {sym}",
            )

    def test_10_index_md_lists_all_seven_papers_and_hashes(self):
        idx = (ROOT / "papers/journal/INDEX.md").read_text(encoding="utf-8")
        for rel, pdf_name, _ in JOURNAL_PAPERS:
            pdf = ROOT / rel / "dist" / pdf_name
            sha16 = hashlib.sha256(pdf.read_bytes()).hexdigest()[:16]
            self.assertIn(pdf_name, idx, f"INDEX.md missing {pdf_name}")
            self.assertIn(sha16, idx, f"INDEX.md SHA-256 prefix drift for {pdf_name}")


if __name__ == "__main__":
    unittest.main()
