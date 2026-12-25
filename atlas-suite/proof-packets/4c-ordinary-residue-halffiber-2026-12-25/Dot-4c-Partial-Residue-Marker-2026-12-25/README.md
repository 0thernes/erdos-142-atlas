# Partial-residue carry cover, all-entering marker gate, and constructive isolated-tail unwrapping

25 December 2026 UTC. Scoped research packet; no novelty/leaderboard claim.

## Verified results
1. Arbitrary mixed radices B_i divisible by 4, B_i≥32; C_i contains even digits strictly inside (B_i/4,3B_i/4), T_i contains every odd digit. An arbitrary accepted binary category-word family U with full choices inside these *partial* residue classes, if it has no carried proper AP, has parent density at most 2^(1-n). Exact local transition: endpoint label XOR equals the incoming carry indicator; outgoing ±1 allowed except for CCC. The proof fixes an arbitrary midpoint mask Y, samples fair successor bits at Y-zero positions, and uses at most one compatible word per first bit. It is not limited to a DFA or periodic masks.
2. A nonconstant digit marker nonnegative on every local AP transition (all entering and exiting carries in {-1,0,1}) implies support ≤B/2 for every radix. Extreme marker labels T and complement C must have (C+S+{0,1}) disjoint (2T+{0,1}) modulo B. A self-contained adjacent sumset lemma (prime-grid interpolation and thickening) gives the exact bound. Reachability-restricted or state-coupled markers are outside this result.
3. Positive order-sensitive score construction: integer C=[.30B,.70B], T0=[.24B,.26B], T1=T0+B/2, B multiple 100. Union all isolated tail masks with last digit central, then choose one joint tail-count/transformed-norm fibre using u_i=2d_i−B*s_i+s_(i−1), where s marks T1. An AP in a fibre has identical masks; actual tail carries unwind into a coordinatewise AP under this injective transform, and squared norm forces equal endpoints. Explicit parent carried AP 4874,5025,5176 in base 100 is separated by the score. Growth rate λ=(.4+sqrt(.224))/2<.5; all-N and D-zero-padding transfer is proved with coefficient sqrt(8 log₂(1/λ))>sqrt8, so this is a valid but inferior construction. It demonstrates a carry-tolerant union of masks without any claimed general gain.

## Replay and boundaries
Run:
- py -3.12 -B verify.py
- lean +leanprover/lean4:v4.36.0 -o PartialResidueMarker.olean PartialResidueMarker.lean
- Set LEAN_PATH to this directory; elan run leanprover/lean4:v4.36.0 leanchecker --fresh PartialResidueMarker
- tectonic --keep-logs paper.tex

Exact replay passed 648 residue local transitions, 1,452 actual carried integer witnesses, 262 safe small mask families, 1,849 weighted compatibility class checks, 86,367 adjacent-sumset checks, 375 feasible marker partitions, 15,462 tail local transitions, 12,761 actual score bins and 580,100 endpoint pairs; one explicit preselection carry repaired. Seven Lean local arithmetic declarations compile and independently fresh-check with standard axioms; ordinary combinatorial/sumset/asymptotic proofs are in paper.tex, not claimed fully formalized. Tectonic exits 0 without TeX warnings (Fontconfig notice only).

Exploratory search.py/search.json are not used in the proof and are not part of the manifest: the small ≤3-state diagnostic used floating eigenvalues before the general exact cover was derived.

No density claim for arbitrary internal subselections or all general D-safe periodic words. These gates identify where a future architecture must depart from all-local marker or carry-free full-lift certification.
