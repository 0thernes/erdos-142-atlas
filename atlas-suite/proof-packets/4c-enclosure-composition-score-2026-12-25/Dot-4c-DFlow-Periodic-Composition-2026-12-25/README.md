# Actual integer carries versus single and periodic grouped compositions

25 December 2026 UTC. Scoped verification packet; no external novelty or leaderboard claim.

## Result
* Explicit three-digit even/odd-base integer AP trades and their mirrors force support at most 4B/5 (2B/3 + O(1)) in a safe complete histogram. Factorial cardinality then implies log(B^n/|H|) = Omega(log N/log log N), N=B^n. This order is sharp within this class: the m! permutations of 0..m-1 in base 2m, n=m, are AP-free, with direct all-N interpolation and D-zero-padding transfer.
* More generally fix any number p of position classes modulo p (p may grow). Replicate a t=3 or binary t=4 trade in disjoint windows whose start phases exhaust the classes. The complete tuple of phase histograms can be safe only if common support lacks a template (or binary some phase has a rare digit). Combining the resulting loss Omega(floor(n/p)) with exact grouped multinomial mass estimates shows log(B^n/|A|)/sqrt(n log B) → infinity for every sequence B^n → infinity.
* Restricted architecture only: this does not rule out arbitrary union of distinct histogram fibres, arbitrary proper subsets, nonperiodic grouping, or general D-safe words. The explicit positive family is much worse than classical Behrend; no improved unrestricted C4c.

## Replay
Run from this directory:
* py -3.12 -B verify.py (exact integer replay; compare replay.json)
* lean +leanprover/lean4:v4.36.0 -o PeriodicComposition.olean PeriodicComposition.lean
* Set LEAN_PATH to this directory; elan run leanprover/lean4:v4.36.0 leanchecker --fresh PeriodicComposition
* tectonic --keep-logs paper.tex

Ten Lean arithmetic declarations compile and independently fresh-replay (one axiom-free, nine standard axioms only). They establish the local carry trades, arithmetic reflection/embedding, digit and scalar support inequalities. The phase scheduling, combinatorial support counting, entropy inequalities and asymptotic theorem are proved in the paper, not claimed formalized.

Exact Python controls: 8,064 explicit templates including mirrors, 41,650 valid supports exhaustively found in B=3..16 (all 131,064 support masks attempted), 256 phase schedules, 1,272 integer grouped AP witnesses, 12,964,552 endpoint pairs in seven positive benchmark fibres, 3,101 multinomial/binomial arithmetic checks and two negative controls. All passed. Tectonic exits 0 with no TeX warnings; machine emits a Fontconfig configuration notice only.

No external source dependencies; the proof uses elementary arithmetic/combinatorics and the direct zero-padding argument. No new general theorem about r3(N) asserted.
