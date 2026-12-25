# Layered digit-state memory vs progression-free density
25 December 2026 UTC. Research packet. No public/atlas edits.

## Exact theorem and quantitative consequence
Arbitrary deterministic or nondeterministic position-dependent
layered graphs accepting DISTINCT mixed-radix words, with arbitrary
nonseparable/value-dependent transitions. Trim states/edges to
accepting paths. For a contiguous block of product Q, any fixed
start/end-state block fibre has size at most r3(Q) when all accepted
values are AP-free. Fix one reachable prefix and one co-reachable
suffix; the embedding z → p*Q*U+z*U+h preserves proper APs
and multiplies the step by U. This proves the fibre statement
without counting path multiplicity or assuming product structure.

Partition into complete blocks: from each fixed start count
(end-state, DISTINCT block word) pairs ≤s_end*r3(Q). Select one
accepting path per word to inject into the sequence of state endpoints
and words. Unrestricted final tail needs count only tail words.
Multiple initial states contribute at most their number.
For deterministic graphs one may cap each block factor by Q;
that factorwise cap is NOT invoked for nondeterministic graphs,
since endpoints can be ambiguous. Entropy variant bounds
log|A| ≤ H(boundary state tuple)+sum log r3(Q) (plus any omitted
prefix/tail lengths), quantifying actual state information.

Primary quantitative input: Thomas F. Bloom and Olof Sisask,
"An improvement to the Kelley-Meka bounds on three-term arithmetic
progressions", arXiv:2309.02353v1, 5 September 2023, Theorem 1:
https://arxiv.org/html/2309.02353v1
Verified displayed density bound exp(-c(log Q)^(1/9)) for large Q.
No claim about best currently known exponent.
For X=log N, w=log(s+1), h=max log radix, greedily partition:
Y=max(C w^9,h,Y0), each complete block log Q between Y and 2Y,
remaining tail <Y. If Y≤X/4, at least X/(4Y) complete blocks,
density loss ≥(c/8) X/Y^(8/9) even after initial-state factor.
If Y>X/4, the following conclusion is immediate.
Thus Behrend-scale loss O(sqrt X) entails
max(w^9,h)=Omega(X^(9/16)); at each large scale either
log(s+1)=Omega(X^(1/16)) OR max log radix=Omega(X^(9/16)).
In particular fixed/small alphabet with poly(log N) state width
cannot achieve Behrend-scale density, even with nondeterminism.

## Bounded-step D-flow, period arbitrary
For nonempty D-safe periodic word of period P, necessarily P>D.
Choose largest least-significant suffix product Q≤2D+1.
Then log Q≥log D-h; all block APs in that suffix embed with step
≤D, so fibre lemma works even if global accepted words contain
large-step APs. Prefix arbitrary, at most s entry states. If
h≥log D/2 alphabet bound holds; otherwise log Q≥log D/2 and
same greedy proof. Hence low loss O(sqrt(log D)) requires
max(w^9,h)=Omega((log D)^(9/16)), EVEN P>>D. This is an exact
finite-state construction limitation, not a new restriction on
unrestricted beta3(D), r3(N), or C4c.

## Exact safety gate, separate from rate theorem
For homogeneous fixed-base full finite graph, product of 3 state
copies, carry {-1,0,1}, flag unequal endpoint digits. LSD-first
recurrence c'=(c+x+z-2y)/B when integral; carry0 at both ends.
Every accepted product path flag true represents proper integer
AP from 3 accepted words of SAME length; conversely every such AP
gives a product path by telescoping. BFS all-depth safety test
(shortest unsafe witness ≤6s^3-1 if unsafe), reverse original
automaton for MSD-first, and finite-horizon equivalent for layered
mixed radix. No cross-length safety assertion. This does not
automatically prove a density gain or improve unrestricted 4c.

## Controls and Lean
AMS-LaTeX paper.tex, PDF compiled. Exact Python replay:
r3(2..24) computed by exhaustive branch-and-bound; 270 accepted-word
enumerations, 3825 trimmed block fibres (1199 nonempty among
full-AP-safe fixtures), 80 block factor checks, 6 cloned-state NFA
fixtures; 32 cyclic AP centre/step checks on P=24,D=2 example
with proper large-step AP; 44 carry BFS automata (11 shortest
unsafe witnesses), 227 independent brute-force equal-length
checks. Negative controls: duplicate endpoints violate a naive
pair-count-by-word cap; noncontiguous binary places weights 1,4
give AP-free {0,1,4,5}, unlike contiguous block {0,1,2,3}.
Lean StateWidth.lean contains FIVE exact algebra/scalar components:
affine AP preservation, strict-order retention, step bound under
suffix scaling, carry range, scalar exponent arithmetic. First
four standard axioms only (propext, Quot.sound); fifth axiom-free.
Build and independent fresh leanchecker both exit0. No end-to-end Lean theorem for graph counting or external Roth.
Exact additional toy benchmark: one-state layered binary graph has max size 2^ceil(n/2), by the adjacent-free-digit obstruction and alternating free/fixed construction (base-four digits 0,1). Exhaustive 2046 pattern checks through n=10 passed. No priority claim.

Assumptions: contiguous place-value digit read order, finite
explicit states (no hidden infinite precision or extra memory),
single pass. Large alphabet may hide a hard set in transition
rule; state width alone is not full input complexity. Arbitrary
noncontiguous query order or multipass construction not ruled out.
