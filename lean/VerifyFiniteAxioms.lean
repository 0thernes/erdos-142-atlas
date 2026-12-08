import Cutoff19Plateau
import Cutoff27Period35
import Cutoff27Period54
import FiniteFrontier
import IntervalLaws
import SatPrefixCounter
import G2SequentialCounter
import ProgressionClauses
import SaturationCensusCriterion
import SaturationIncidence
import StrictPrefixReduction
import OppositeRegime
import SheraliAdams1
import SheraliAdams1Certs
import PSDSeparationTheory
import PSDSeparation
import MaxCardBitmask
import MaxCardFast
import MaxCardHigherK
import MaxCardBitFast
import MaxCardBitFast47
import MaxCardBitFast48
import GrokMaxCardBitFast49
import LratSoundness
import RothEscape
import StrictPrefixCertEngine
import RothEscapeD13
import RothEscapeD12
import Order64Abelian
import Order64AbelianExt
import LeanLRAT
import Order64LRAT
import Lasserre2Cert
import SA2DualSoundness
import SheraliAdamsHierarchyBarrier
import Cutoff27Plateau
import Cutoff52Plateau
import Cutoff5_25
import HeisenbergH5
import SheraliAdamsBarrier
import Cutoff65Plateau
import Cutoff69Plateau
import SA2CertsKernel
import K6RothEscape
import SAHierarchyBlindness
import GeneralCompression
import HigherCutoffsFrontier
import Exponent4GroupBound
import Z4RankObstruction
import MakerBreaker4AP
import CutoffFrontierExt
import SheraliAdamsUniversal
import SA2FullCerts
import H5AffineCap
import RothEscapeCascade
import MakerBreaker5APFinal
import SA2ExactLimit
import SAHierarchyExact
import ErdosSelfridgeKAP
import MakerBreakerKAPMaster
import SaturationEnergyGap
import Extraspecial3APEscape
import NonAbelianOrder16Atlas
import SA2ExactSixThirteenths
import RookFolnerSA
import PrimeBaseSaturation
import Lasserre3CyclicSOS
import NonAbelianInfiniteAP4
import Order64N8Engine
import Staircase64SplitEngine
import Staircase64M255Split
import Staircase64Q8Z4Z2
import Order64AbelianComplete
import AvoiderEnforcerOscillation
import NonAbelianOrder32Splitting
import SaturationK4Exact

-- These reports distinguish core reductions from the classical foundations of the general lemmas.
#print axioms Cutoff19Plateau.admissible
#print axioms Cutoff19Plateau.prefix_count
#print axioms Cutoff19Plateau.threshold_iff_of_upper
#print axioms Cutoff19Plateau.intercept_necessary
#print axioms Erdos142Patched.interval_r_step_le
#print axioms Erdos142Patched.interval_r_extension_le
#print axioms Erdos142Patched.interval_r_mono
#print axioms Erdos142Patched.interval_r_mono_terms
#print axioms Erdos142Patched.interval_r_short
#print axioms G2SequentialCounter.exists_extension_iff
#print axioms G2SequentialCounter.g2_model_iff
#print axioms G2SequentialCounter.missing_overflow_counterexample
#print axioms Erdos142Sat.satisfies_rows_iff_apFree
#print axioms Erdos142Sat.outside_interval_counterexample
#print axioms SaturationCensus.maximal_iff_free_and_blocked
#print axioms Erdos142Finite.period28_free_27
#print axioms Erdos142Finite.period28_fails_28
#print axioms Erdos142Finite.period28_ones
#print axioms Erdos142Finite.period52_free_51
#print axioms Erdos142Finite.period52_fails_52
#print axioms Erdos142Finite.period52_ones
#print axioms Erdos142Finite.r_4_7
#print axioms Erdos142Finite.r_4_8
#print axioms Erdos142Finite.r_4_6
#print axioms Erdos142Finite.r_5_9

-- Prefix counter and interval semantics of the r3_212 SAT experiment.
#print axioms SatPrefixCounter.rows_determine_cells
#print axioms SatPrefixCounter.canonical_rows
#print axioms SatPrefixCounter.interval_clauses_iff
#print axioms SatPrefixCounter.exists_extension_iff

#print axioms Erdos142Patched.Saturation.saturation_pair_incidence

#print axioms Cutoff27Period35.modular
#print axioms Cutoff27Period35.admissible
#print axioms Cutoff27Period35.prefix_lower
#print axioms Cutoff27Period35.density_lower
#print axioms Cutoff27Period35.density_bracket_of_upper
#print axioms Cutoff27Period35.bracket_width
#print axioms Cutoff27Period35.cutoff35_prefix_iff
#print axioms Cutoff27Period35.cyclic_witness
#print axioms Cutoff27Period35.period35_cap_of_cap22
#print axioms Cutoff27Period35.empty_of_period_le_cutoff
#print axioms Cutoff27Period35.bounded_period_cap
#print axioms Cutoff27Period35.attaining_period_ge_108
#print axioms Cutoff27Period54.cap18
#print axioms Cutoff27Period54.witness18_attains
#print axioms Cutoff27Period54.period54_cap
#print axioms Cutoff27Period54.units18_complete
#print axioms Cutoff27Period54.cap18_equality_cases
#print axioms Cutoff27Period54.distinct_affine_masks
#print axioms Cutoff27Period54.affine_masks_attain
#print axioms Cutoff27Period54.period54_counterexample_class
#print axioms Cutoff27Period54.witness54_attains
#print axioms Cutoff27Period54.period54_cutoff_equiv

-- P1 Lemma 5.2 (strict-prefix reduction) and Theorem 5.4 (finite certificate inequality)
#print axioms StrictPrefixReduction.strict_prefix_reduction
#print axioms StrictPrefixReduction.affine_bound_of_strict_prefix
#print axioms StrictPrefixReduction.r_bound_of_strict_prefix
#print axioms StrictPrefixReduction.r_le_div_of_strict_prefix
#print axioms StrictPrefixReduction.density_le_of_strict_prefix
#print axioms StrictPrefixReduction.nonvacuity_strict_prefix

-- P1 Proposition 5.16 (opposite regime N ≤ 2k for all k ≥ 3) and E19 refutation
#print axioms OppositeRegime.prop_5_16
#print axioms OppositeRegime.refutes_op01_even

-- P1 Theorem 5.10 (first-round Sherali-Adams SA_1(N) = 4N/7 for N ≥ 11, SA_1(10) = 166/29)
#print axioms SheraliAdams1.dual_sound_linear
#print axioms SheraliAdams1.dual_sound_psd
#print axioms SheraliAdams1.primal_sound_sa1
#print axioms SheraliAdams1.sa1_upper_ge_11
#print axioms SheraliAdams1.thm_5_10

-- P1 Theorem 5.11 (first PSD lift separation, 15-site bracket, window sandwich, limiting density 1/2)
#print axioms PSDSeparation.cauchy_schwarz_int
#print axioms PSDSeparation.integral_psd_feasible
#print axioms PSDSeparation.mod_odd_psd_feasible
#print axioms PSDSeparation.sos_psd_feasible
#print axioms PSDSeparation.uniform_psd_lower
#print axioms PSDSeparation.psd_window_upper
#print axioms PSDSeparation.psd_strict_upper_ge_15
#print axioms PSDSeparation.psd_limiting_density_half
#print axioms PSDSeparation.thm_5_11

-- Zero-Mathlib suffix-pruned exact r_3(N) table (0 ≤ N ≤ 44, OEIS A003002)
#print axioms MaxCardBitmask.noExt3_sound
#print axioms MaxCardBitmask.r3_table_0_to_44

-- Native-bitmask forward-checked r_3(0..48) extension (default CI) & general-k r_4(0..30), r_5(0..28), r_6(0..29)
#print axioms MaxCardFast.noExtFast_sound
#print axioms MaxCardFast.upper_of_noExtFast
#print axioms MaxCardFast.exists_left_heavy
#print axioms MaxCardHigherK.r4_table_0_to_30
#print axioms MaxCardHigherK.r5_table_0_to_28
#print axioms MaxCardHigherK.r6_table_0_to_29
#print axioms MaxCardBitFast.length_le_pop64
#print axioms MaxCardBitFast.le_msb64
#print axioms MaxCardBitFast.lsb64_le
#print axioms MaxCardBitFast.noExtBit3_sound
#print axioms MaxCardBitFast.upper_of_noExtBit3
#print axioms MaxCardBitFast47.r3_47
#print axioms MaxCardBitFast48.r3_48
#print axioms MaxCardBitFast48.r3_table_0_to_48
#print axioms GrokMaxCardBitFast49.r3_49

-- Constructive LRAT/RUP proof-checker soundness, 6 live CaDiCaL replays, 4 tamper controls, and zero-TCB W(2;3) ≤ 9
#print axioms LratSoundness.lrat_unsat_sound
#print axioms LratSoundness.vdw_2_3_W9_unsat
#print axioms LratSoundness.r4_N7_tot_unsat
#print axioms LratSoundness.r5_N9_tot_unsat
#print axioms LratSoundness.r6_N11_tot_unsat
#print axioms LratSoundness.cap3_Z8_unsat
#print axioms LratSoundness.f_3_D1_N12_unsat
#print axioms LratSoundness.tamper_truncated_rejected
#print axioms LratSoundness.tamper_corrupted_hint_rejected
#print axioms LratSoundness.tamper_deleted_id_reuse_rejected
#print axioms LratSoundness.tamper_wrong_literal_rejected
#print axioms LratSoundness.vdw_2_3_upper

-- Periodic Roth-escape witnesses (P5.7 period-177 56/177, k=4 27/56 & 33/70, k=6 11/15) and unconditional cap_3(Z_13..Z_19)
#print axioms RothEscape.periodic_prefix_lower
#print axioms RothEscape.word177_free_12
#print axioms RothEscape.word177_not_cyclic_free
#print axioms RothEscape.beta3_12_lower_all_n
#print axioms RothEscape.roth_escape_margin_exact
#print axioms RothEscape.cap3_Z13_upper
#print axioms RothEscape.cap3_Z15_upper
#print axioms RothEscape.cap3_Z17_upper
#print axioms RothEscape.cap3_Z19_upper
#print axioms RothEscape.word56_free_11
#print axioms RothEscape.word140_free_13
#print axioms RothEscape.word30_free_5

-- Second-round Sherali-Adams U(N) subadditivity, unconditional N ≤ 16 lower half, and N ≥ 17 block cover
#print axioms SA2DualSoundness.sa2_of_admissible
#print axioms SA2DualSoundness.sa2_ge_half_le_16
#print axioms SA2DualSoundness.sa2_below_half_all_ge_17
#print axioms SA2DualSoundness.sa2_limiting_density_26

-- Unconditional P1 Proposition 5.7 (D=12 Roth escape) and full Raff-Zeilberger ladder β₃(1..18)
#print axioms StrictPrefixCertEngine.affine_bound_of_bst
#print axioms StrictPrefixCertEngine.density_D11
#print axioms RothEscapeD13.density_D13_to_D18
#print axioms RothEscapeD13.max_cyclic_density_ge_13
#print axioms RothEscapeD12.density_D12
#print axioms RothEscapeD12.beta3_ladder_1_to_18
#print axioms RothEscapeD12.cyclic_attained_except_12
#print axioms RothEscapeD12.prop_5_7_roth_escape

-- Dual independent zero-Mathlib kernel proofs for 7 of 11 order-64 abelian groups + Z_64 ≤ 26
#print axioms Order64Abelian.z2_doubling
#print axioms Order64Abelian.cyclic_index2_upper
#print axioms Order64AbelianExt.upper_Z32_13
#print axioms Order64AbelianExt.exact_Z2xZ32
#print axioms Order64AbelianExt.upper_Z64_26
#print axioms Order64AbelianExt.upper_Z4xZ8_16
#print axioms Order64AbelianExt.exact_Z2xZ4xZ8
#print axioms Order64AbelianExt.seven_of_eleven_order64
#print axioms LeanLRAT.lrat_unsat_sound
#print axioms Order64LRAT.exact_Z2xZ32
#print axioms Order64LRAT.exact_Z2xZ4xZ8
#print axioms Order64LRAT.upper_Z64_26

-- Order-2 Lasserre soundness, live N=8/10 separation certificates, and N ≥ 17 block cover
#print axioms Lasserre2Cert.lasserre2_gram_sound
#print axioms Lasserre2Cert.l2_strict_sep_sa1_8
#print axioms Lasserre2Cert.l2_strict_sep_sa2_10
#print axioms Lasserre2Cert.lasserre2_ge_half_le_16
#print axioms Lasserre2Cert.lasserre2_below_half_all_ge_17
#print axioms Lasserre2Cert.lasserre2_limiting_density_23

-- Tier-A Q7 all-level Sherali-Adams barrier on H_k(N), Tier-B Q6 [6/13, 1137/2423] sandwich, and Z_7 exact 6/13
#print axioms SheraliAdamsHierarchyBarrier.sa_full_all_level_barrier
#print axioms SheraliAdamsHierarchyBarrier.sa_rounds_needed_for_density
#print axioms SheraliAdamsHierarchyBarrier.ufull_six_thirteenths_lower
#print axioms SheraliAdamsHierarchyBarrier.ufull_ti_dual_sound
#print axioms SheraliAdamsHierarchyBarrier.ufull_ti_upper_W8
#print axioms SheraliAdamsHierarchyBarrier.ufull_ti_upper_W24
#print axioms SheraliAdamsHierarchyBarrier.ufull_ti_upper_W36
#print axioms SheraliAdamsHierarchyBarrier.q6_two_sided_limit_sandwich
#print axioms SheraliAdamsHierarchyBarrier.ufull_Z7_exact_six_thirteenths

-- Neon4 v0.14.0 breakthroughs: Four27 (27..34 = 2/5), Triple52 (52..64 = 14/65), Five25 ([5/9, 3/5]), H_5 = 42, SA_t 2-moment improvement
#print axioms Cutoff27Plateau.upper_of_checkpoints
#print axioms Cutoff27Plateau.exact_of_checkpoints
#print axioms Cutoff27Plateau.intercept_sharp
#print axioms Cutoff27Plateau.drop_from_cutoff26
#print axioms Cutoff27Plateau.no_period_attains_11_27
#print axioms Cutoff52Plateau.step_compress3
#print axioms Cutoff52Plateau.affine_of_blocks3
#print axioms Cutoff52Plateau.exact_of_checkpoints
#print axioms Cutoff52Plateau.triple52_of_checkpoints
#print axioms Cutoff52Plateau.intercept_sharp
#print axioms Cutoff52Plateau.drop_from_cutoff51
#print axioms Cutoff5_25.all_words5_of_tree
#print axioms Cutoff5_25.upper_of_tree
#print axioms Cutoff5_25.bracket_25_26
#print axioms Cutoff5_25.intercept_sharp
#print axioms HeisenbergH5.h5_iff_ag35
#print axioms HeisenbergH5.witnessAG42_is_3cap
#print axioms HeisenbergH5.witnessH5_42_valid
#print axioms HeisenbergH5.cap43_has_plane_ge_10
#print axioms HeisenbergH5.ag35_max_le_42
#print axioms HeisenbergH5.h5_exact_42
#print axioms SheraliAdamsBarrier.sa_t_integrality_gap_all_k
#print axioms SheraliAdamsBarrier.sa_t_k3_formula
#print axioms SheraliAdamsBarrier.sa1_general_k_lower
#print axioms SheraliAdamsBarrier.sa2_full_six_thirteenths
#print axioms SheraliAdamsBarrier.beats_uniform_k3
#print axioms SheraliAdamsBarrier.beats_uniform_round1

-- Neon4 Wave 10 breakthroughs: Cutoff65Plateau (D=65..68 = 14/69), Unconditional T5.13 + N=40 record, Unconditional K6RothEscape (k=6 D=1..6 + D=5 escape)
#print axioms Cutoff52Plateau.upper_of_checkpoints_compact
#print axioms Cutoff52Plateau.exact_of_checkpoints_compact
#print axioms Cutoff65Plateau.modular
#print axioms Cutoff65Plateau.admissible
#print axioms Cutoff65Plateau.prefix_lower
#print axioms Cutoff65Plateau.cutoff69_prefix_iff
#print axioms Cutoff65Plateau.upper_of_checkpoints
#print axioms Cutoff65Plateau.exact_of_checkpoints
#print axioms Cutoff65Plateau.intercept_sharp
#print axioms Cutoff65Plateau.drop_from_cutoff64
#print axioms Cutoff65Plateau.no_period_above_14_69
#print axioms Cutoff69Plateau.modular
#print axioms Cutoff69Plateau.admissible
#print axioms Cutoff69Plateau.prefix_lower
#print axioms Cutoff69Plateau.cutoff85_prefix_iff
#print axioms Cutoff69Plateau.upper_of_checkpoints
#print axioms Cutoff69Plateau.exact_of_checkpoints
#print axioms Cutoff69Plateau.intercept_sharp
#print axioms Cutoff69Plateau.drop_from_cutoff68
#print axioms Cutoff69Plateau.no_period_above_1_5
#print axioms SA2CertsKernel.sa2Full_raw_10
#print axioms SA2CertsKernel.sa2Full_raw_12
#print axioms SA2CertsKernel.sa2Full_raw_17
#print axioms SA2CertsKernel.sa2Full_raw_26
#print axioms SA2CertsKernel.sa2Full_raw_40
#print axioms SA2CertsKernel.sa2Full_below_half_unconditional
#print axioms SA2CertsKernel.sa2Full_limiting_density_26
#print axioms SA2CertsKernel.sa2Full_limiting_density_40
#print axioms SA2CertsKernel.record_40_strictly_beats_26
#print axioms SA2CertsKernel.thm_5_13_unconditional
#print axioms K6RothEscape.affine_bound_of_bst_k6
#print axioms K6RothEscape.density_k6_D1
#print axioms K6RothEscape.density_k6_D2_to_D4
#print axioms K6RothEscape.density_k6_D5
#print axioms K6RothEscape.density_k6_D6
#print axioms K6RothEscape.max_cyclic_density_k6_ge_6
#print axioms K6RothEscape.k6_d5_roth_escape
#print axioms K6RothEscape.k6_d7_period50_lower
#print axioms K6RothEscape.resK6D7_has_step8_ap

-- Chained frontier proofs (SAHierarchyBlindness / E34, GeneralCompression, HigherCutoffsFrontier, Exponent4GroupBound, Z4RankObstruction)
#print axioms SAHierarchyBlindness.sa2Feasible_vacuity_4_over_7
#print axioms SAHierarchyBlindness.sa2Feasible_blocks_absurd
#print axioms SAHierarchyBlindness.sa2Full_symmetric_opt_6_over_13
#print axioms SAHierarchyBlindness.sa_general_level_blindness
#print axioms GeneralCompression.step_compress_all_k
#print axioms GeneralCompression.legal_iff_not_blocked_all_k
#print axioms GeneralCompression.k3_blocked_shift_formula
#print axioms GeneralCompression.compressed_potential_sound_all_k
#print axioms HigherCutoffsFrontier.word123_free_7
#print axioms HigherCutoffsFrontier.word412_free_8
#print axioms HigherCutoffsFrontier.word112_free_9
#print axioms HigherCutoffsFrontier.word26_free_10
#print axioms HigherCutoffsFrontier.word60_free_11
#print axioms HigherCutoffsFrontier.word123_step8_escape
#print axioms HigherCutoffsFrontier.word412_step9_escape
#print axioms HigherCutoffsFrontier.word112_step10_escape
#print axioms HigherCutoffsFrontier.word26_step11_escape
#print axioms HigherCutoffsFrontier.word60_step12_escape
#print axioms HigherCutoffsFrontier.tamper_mask123_rejected
#print axioms HigherCutoffsFrontier.frontier_rational_identities
#print axioms HigherCutoffsFrontier.beta6_7_isDensity
#print axioms HigherCutoffsFrontier.beta6_8_isDensity
#print axioms HigherCutoffsFrontier.beta6_9_isDensity
#print axioms HigherCutoffsFrontier.beta6_10_isDensity
#print axioms HigherCutoffsFrontier.beta6_11_lower_all_n
#print axioms Exponent4GroupBound.exponent4_abelian_upper
#print axioms Exponent4GroupBound.exact_Z4xZ4xZ4
#print axioms Exponent4GroupBound.upper_Z4_4_136
#print axioms Exponent4GroupBound.upper_Z2_6_algebraic
#print axioms Exponent4GroupBound.upper_Z2_4xZ4_algebraic
#print axioms Exponent4GroupBound.upper_Z2_2xZ4_2_algebraic
#print axioms Z4RankObstruction.no_skew_tournament_ge_4
#print axioms Z4RankObstruction.z4Pow_upper
#print axioms Z4RankObstruction.z4Pow_strict_drop_ge_4
#print axioms Z4RankObstruction.upper_Z4Pow4_135
#print axioms Z4RankObstruction.z4Pow_sharp_dichotomy

-- Maker-Breaker 4-AP exact thresholds (Q14: 13/17) + Erdos-Selfridge (1973) potential theorem
#print axioms MakerBreaker4AP.es_breaker_wins_breakerTurn
#print axioms MakerBreaker4AP.es_breaker_wins_makerTurn
#print axioms MakerBreaker4AP.breaker_wins_12_makerFirst
#print axioms MakerBreaker4AP.maker_wins_13_makerFirst
#print axioms MakerBreaker4AP.breaker_wins_16_breakerFirst
#print axioms MakerBreaker4AP.maker_wins_17_breakerFirst
#print axioms MakerBreaker4AP.maker_first_4ap_threshold
#print axioms MakerBreaker4AP.breaker_first_4ap_threshold

-- Extended k=6 high-period Roth escapes (P=123 28/41 & minimal-period-412 277/412 coprimality theorem)
#print axioms CutoffFrontierExt.period_ge_412_of_density_277_412
#print axioms CutoffFrontierExt.word123_free_7
#print axioms CutoffFrontierExt.word123_has_step8_6ap
#print axioms CutoffFrontierExt.beta6_7_lower_all_n
#print axioms CutoffFrontierExt.word412_free_8
#print axioms CutoffFrontierExt.word412_has_step9_6ap
#print axioms CutoffFrontierExt.beta6_8_lower_all_n
#print axioms CutoffFrontierExt.k6_frontier_strict_ladder

-- Frontier-Chain breakthroughs: independent binary-trie T5.13 (SA2FullCerts), sharper H_5 (+660>186, H5AffineCap),
-- 3-consecutive-cutoff k=6 hidden Roth-escape cascade + cyclic ceiling (RothEscapeCascade),
-- and first-reported Lean 4.35.0 k=5 Maker-Breaker winning strategy M_MF(5) <= 28 (MakerBreaker5APFinal)
#print axioms SheraliAdamsUniversal.erratum_E34_certified_blocks_vacuous
#print axioms SheraliAdamsUniversal.sa2Full_six_thirteenths_lower
#print axioms SheraliAdamsUniversal.sa_universal_blindness
#print axioms SheraliAdamsUniversal.sa_universal_blindness_k3
#print axioms SA2FullCerts.thm_5_13_unconditional
#print axioms SA2FullCerts.tamper_cert10_tighter_rejected
#print axioms SA2FullCerts.tamper_cert17_tighter_rejected
#print axioms SA2FullCerts.tamper_cert26_tighter_rejected
#print axioms H5AffineCap.h5_ap4Free_iff_ag35_isCap3
#print axioms H5AffineCap.witness42H5_valid
#print axioms H5AffineCap.subset_ge_42_has_plane_ge_10
#print axioms H5AffineCap.h5_exact_42_of_pencil_refutation
#print axioms RothEscapeCascade.periodic_rotation_lower
#print axioms RothEscapeCascade.k6D7_roth_escape_lower
#print axioms RothEscapeCascade.k6D8_record_period412_lower
#print axioms RothEscapeCascade.k6D9_roth_escape_lower
#print axioms RothEscapeCascade.cyclic6_ceiling_all_ge_8
#print axioms RothEscapeCascade.k6_three_consecutive_roth_escapes
#print axioms MakerBreaker5AP.makerWins5_mono_board
#print axioms MakerBreaker5AP.makerWins5_mirror28
#print axioms MakerBreaker5AP.maker_wins_5ap_28_mf
#print axioms MakerBreaker5AP.maker_wins_5ap_ge_28
#print axioms MakerBreaker5AP.tamper_empty_branch_rejected
#print axioms MakerBreaker5AP.tamper_bogus_fork_rejected

-- v0.17.0 Grand Unification: SA2ExactLimit (Q6 = 6/13), SAHierarchyExact, ErdosSelfridgeKAP, 4-AP Maker-Breaker, Q10 SaturationEnergyGap, Extraspecial3APEscape & NonAbelianOrder16Atlas
#print axioms SA2ExactLimit.sa2Full_exact_limit_6_over_13
#print axioms SAHierarchyExact.sa1_exact_limit_all_k
#print axioms SAHierarchyExact.sa_round_r_sharp_lower_all_k
#print axioms ErdosSelfridgeKAP.erdos_selfridge_breaker_wins
#print axioms MakerBreakerKAPMaster.makerFirst_4AP_iff
#print axioms MakerBreakerKAPMaster.breakerFirst_4AP_iff
#print axioms SaturationEnergyGap.saturation_triple_coverage
#print axioms SaturationEnergyGap.saturation_forces_dense_energy
#print axioms SaturationEnergyGap.super_sqrt_saturation_all_k_ge_4
#print axioms Extraspecial3APEscape.central_unique_square_escape
#print axioms Extraspecial3APEscape.nonabelian_sign_flip_k3_vs_k4
#print axioms NonAbelianOrder16Atlas.exact_alpha3_G_C4semiC4

-- v0.18.0 Edition 6.0: independent 2D Følner Q6=6/13 (SA2ExactSixThirteenths), universal Rook-Placement SA law (RookFolnerSA),
-- prime-base sub-N^{4/5} saturation (PrimeBaseSaturation), first pure-kernel L3<L2 separation (Lasserre3CyclicSOS),
-- and infinite non-abelian dihedral/quaternion 4-AP laws (NonAbelianInfiniteAP4)
#print axioms SA2ExactSixThirteenths.sa2Full_exact_limit_six_thirteenths
#print axioms SA2ExactSixThirteenths.sa3_all_rounds_quadratic_ladder
#print axioms RookFolnerSA.rookBoard_symm
#print axioms RookFolnerSA.rook_sa_lower_all_k_r
#print axioms RookFolnerSA.sa2_H4_exact_limit_21_over_34
#print axioms RookFolnerSA.sa2_H5_exact_limit_52_over_73
#print axioms RookFolnerSA.sa3_H3_strict_separation_from_sa2
#print axioms PrimeBaseSaturation.k_ge_4_uniform_energy_lower
#print axioms PrimeBaseSaturation.prime_k_plus_one_saturation
#print axioms PrimeBaseSaturation.k5_base43_sub_four_fifths
#print axioms PrimeBaseSaturation.neg_control_base6_k5_fails
#print axioms Lasserre3CyclicSOS.strict_L3_lt_L2_separation_Z13
#print axioms NonAbelianInfiniteAP4.dihedral_ap4_exact_all_n
#print axioms NonAbelianInfiniteAP4.exact_D64
#print axioms NonAbelianInfiniteAP4.quaternion_ap4_exact_all_n
#print axioms NonAbelianInfiniteAP4.exact_Q64

-- v0.19.0 Unified Grand Audit: Order-64 Commutator Staircase Core Engines, Complete 11/11 Order-64,
-- Avoider-Enforcer Parity Oscillations, Order-32 Non-Abelian Splittings, & Exact 4-AP Saturation Census
#print axioms SaturationEnergyGap.nonvacuity_k4_N5
#print axioms SaturationEnergyGap.k3_boundary_counterexample
#print axioms Extraspecial3APEscape.extraspecial_half_density_escape
#print axioms Extraspecial3APEscape.extraspecial_nonabelian
#print axioms Extraspecial3APEscape.exact_Q8_ap3
#print axioms Extraspecial3APEscape.exact_Q8_ap4
#print axioms Order64N8Engine.totEncode_extend
#print axioms Order64N8Engine.evalCNF_ap4ClausesOfWits
#print axioms Order64N8Engine.upperBound_of_n8_orbits
#print axioms Staircase64SplitEngine.n8_orbit_lrat_sound_ext
#print axioms Staircase64SplitEngine.n8_m255_extra_unit_sound
#print axioms Staircase64SplitEngine.upperBound_of_n8_orbits_gen
#print axioms Staircase64M255Split.n8_m255_reduce_v0
#print axioms Staircase64Q8Z4Z2.Q8xZ4xZ2_nonabelian
#print axioms Staircase64Q8Z4Z2.Q8xZ4xZ2_spectrum
#print axioms Staircase64Q8Z4Z2.Q8xZ4xZ2_ap4_cnt
#print axioms Staircase64Q8Z4Z2.exact_Q8xZ4
#print axioms Staircase64Q8Z4Z2.exact_Q8xZ4xZ2
#print axioms SA2ExactSixThirteenths.sa2Full_six_thirteenths_lower
#print axioms SA2ExactSixThirteenths.sa2_legacy_E34_vacuity
#print axioms SA2ExactSixThirteenths.sa2Full_telescoping_bound
#print axioms SA2ExactSixThirteenths.sa3_ladder_beats_complete_hypergraph
#print axioms SA2ExactSixThirteenths.sa3_rounds_lower_bound
#print axioms SA2ExactSixThirteenths.sa2Full_refutes_below_six_thirteenths
#print axioms PrimeBaseSaturation.k_ge_4_uniform_four_term_incidence
#print axioms PrimeBaseSaturation.base_generator_saturation_lift
#print axioms PrimeBaseSaturation.k4_base5_saturation
#print axioms PrimeBaseSaturation.k6_base7_saturation
#print axioms PrimeBaseSaturation.k10_base11_saturation
#print axioms PrimeBaseSaturation.k12_base13_saturation
#print axioms PrimeBaseSaturation.k16_base17_saturation
#print axioms PrimeBaseSaturation.k18_base19_saturation
#print axioms PrimeBaseSaturation.k5_base23_saturation
#print axioms PrimeBaseSaturation.k5_base31_saturation
#print axioms PrimeBaseSaturation.k5_base37_saturation
#print axioms PrimeBaseSaturation.k5_base43_saturation
#print axioms PrimeBaseSaturation.neg_control_k3_violates_four_term
#print axioms Order64AbelianComplete.exact_Z64
#print axioms Order64AbelianComplete.exact_Z8xZ8
#print axioms Order64AbelianComplete.z2x16_no_7_7
#print axioms Order64AbelianComplete.exact_Z4xZ16
#print axioms Order64AbelianComplete.all_eleven_order64_abelian_exact
#print axioms Order64AbelianComplete.neg_control_Z64_not_23
#print axioms Order64AbelianComplete.neg_control_Z8xZ8_not_27
#print axioms Order64AbelianComplete.neg_control_Z4xZ16_not_25
#print axioms Order64AbelianComplete.neg_control_tampered_clique_rejected
#print axioms Lasserre3CyclicSOS.l3_upper_Z11
#print axioms Lasserre3CyclicSOS.alpha3_Z11_le_4
#print axioms Lasserre3CyclicSOS.l3_upper_Z13
#print axioms Lasserre3CyclicSOS.alpha3_Z13_le_4
#print axioms Lasserre3CyclicSOS.l2_lower_Z13
#print axioms Lasserre3CyclicSOS.tamper_Z13_tighter_bound_rejected
#print axioms Lasserre3CyclicSOS.tamper_Z13_dropped_square_rejected
#print axioms Lasserre3CyclicSOS.tamper_mu13_psd_perturbation_rejected
#print axioms AvoiderEnforcer.enforcer_step2_monotonicity
#print axioms AvoiderEnforcer.enforcer_shift1_af_to_ef
#print axioms AvoiderEnforcer.ae_k3_avoiderFirst_complete
#print axioms AvoiderEnforcer.ae_k3_enforcerFirst_complete
#print axioms AvoiderEnforcer.ae_k3_nonmonotonic_parity_flip
#print axioms AvoiderEnforcer.ae_k4_quadruple_parity_oscillation
#print axioms AvoiderEnforcer.ae_k4_odd_allN_enforcer
#print axioms AvoiderEnforcer.ae_k4_even_allN_ef_enforcer
#print axioms AvoiderEnforcer.ae_k4_complete_of_N16
#print axioms AvoiderEnforcer.tamper_k3_N6_not_enforcer
#print axioms AvoiderEnforcer.tamper_k4_N14_not_enforcer
#print axioms AvoiderEnforcer.tamper_k3_N5_dag_rejected_on_N6
#print axioms NonAbelianOrder16Atlas.all14_are_groups
#print axioms NonAbelianOrder16Atlas.all14_pairwise_noniso
#print axioms NonAbelianOrder16Atlas.pauli_isospectral_4ap_drop
#print axioms NonAbelianOrder16Atlas.opposite_sign_3ap_isospectral_lift
#print axioms NonAbelianOrder16Atlas.modular_two_sided_4ap_splitting
#print axioms NonAbelianOrder16Atlas.tamper_pauli_alpha4_9_impossible
#print axioms NonAbelianOrder16Atlas.tamper_c4xc4_alpha3_5_impossible
#print axioms NonAbelianOrder16Atlas.tamper_m16_alpha4_2s_7_impossible
#print axioms NonAbelianOrder32.nonabelian_Q32_beats_all7_abelian32_on_3ap
#print axioms NonAbelianOrder32.quadruple_isospectral_3ap_splitting_order32
#print axioms NonAbelianOrder32.bidirectional_isospectral_4ap_splitting_order32
#print axioms NonAbelianOrder32.pauli2_extraspecial_isospectral_4ap_drop
#print axioms NonAbelianOrder32.tamper_Q32_cannot_be_le_7
#print axioms NonAbelianOrder32.tamper_Pauli2_lrat_rejected_on_G50
#print axioms SaturationK4.saturation_lower_sqrt_all_k_ge_4
#print axioms SaturationK4.saturation_k3_lower_all_N
#print axioms SaturationK4.exact_s4_1_to_22
#print axioms SaturationK4.upper_s4_23_to_46
#print axioms SaturationK4.palindromic_maximal_s4_33
#print axioms SaturationK4.tamper_s4_16_cannot_be_le_6
#print axioms SaturationK4.tamper_s4_16_lrat_rejected_on_17
