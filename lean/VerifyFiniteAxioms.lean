import FiniteFrontier
import IntervalLaws
import SatPrefixCounter
import ProgressionClauses
import SaturationCensusCriterion
import SaturationIncidence

-- These reports distinguish core reductions from the classical foundations of the general lemmas.
#print axioms Erdos142Patched.interval_r_step_le
#print axioms Erdos142Patched.interval_r_extension_le
#print axioms Erdos142Patched.interval_r_mono
#print axioms Erdos142Patched.interval_r_mono_terms
#print axioms Erdos142Patched.interval_r_short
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
