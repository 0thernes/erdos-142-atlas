# Correlated head capacity

Exact theorem; no numerical improvement, no Lean, no public write.

For arbitrary measurable negative-first-head-carry-safe blocks X and history-indexed safe suffix blocks Y_A, physical concatenation with T^(high count A) on suffix coordinates gives exact volume sum_A |X∩P_A||Y_A| and remains safe. Mixed counts are allowed: if first divergence is before the cut its sign is settled, while if it is after the cut all prior histories agree. Includes two-torsion proper nonconstant APs. With common Y, volume product is exact.

Optimizing over trees, S_d is supermultiplicative. Single-count optimum R_d is also supermultiplicative and R_d≤S_d≤(d+1)R_d. Elementary Fekete argument gives a genuine common limit and sup of finite roots. Physical-terminal slicing comparison S_d/4≤W_d≤S_d shares that exponential rate. This is an exact capacity characterization within the architecture, not an evaluated constant. Appending one final arc costs only a single constant factor. Compact signed-height transfer remains a separate theorem invoked conditionally as in the predecessor.

A separately safe prefix and history-only separately safe suffix cannot beat the product optimum: delayed negative-carry repair or head-dependent correlated selection is needed to depart from this factorization.

Replay python verify.py, compare result.json. Actual rational mixed-count prefix resets on 16-grid at depths 1–3 (32, 1024, 32768 ordered APs, no negative cases), counts exact; restored lower-quarter mutation yields 2400 negative orientations including 104 repeated-endpoint cases. Both source manifests fully verified in the archived private replay; portable replay retains their fingerprints only. Tests are sanity controls for the analytic proof.
