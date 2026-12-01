import FiniteFrontier
import SatPrefixCounter

-- Kernel-checked finite facts: no `sorryAx`, no axioms beyond the kernel.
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
