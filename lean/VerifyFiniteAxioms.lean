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
import SA2DualSoundness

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

-- Second-round Sherali-Adams U(N) subadditivity, unconditional N ≤ 16 lower half, and N ≥ 17 block cover
#print axioms SA2DualSoundness.sa2_of_admissible
#print axioms SA2DualSoundness.sa2_ge_half_le_16
#print axioms SA2DualSoundness.sa2_below_half_all_ge_17
#print axioms SA2DualSoundness.sa2_limiting_density_26
