# Exact blocker-walk weighted history coding

26 December 2026 UTC. Private mathematical and exact finite combinatorial
audit, no fresh Lean, no general 4c or public record claim.
Read paper.tex / paper.pdf. Parent ShiftExtension manifest remains unchanged.

## Exact automaton, not just a necessary test

For maximal contiguous head shifts classify S=a≤1/12,
E=a=1/6, R=all other shifts. For any ordered history triple
with a unique high midpoint at first differing row, use cumulative
high counts of endpoints k1,k2 and midpoint k3. Actual primitive
relation coefficients are signed powers of two. Norm3 occurs iff
k3-k1=k3-k2=1, coefficients ±111 target1/2. Norm4 has coefficient
sum0 target0. All larger norms have even all-high interval length>1.
Thus subsequent exact coordinate feasibility has just two blockers:
pre-row difference vector (1,1), and either E with any two-high
pattern or S with all-high pattern. Every other label tuple is
feasible and physically lifts by prior Bezout lemma. This is exact
two-dimensional walk criterion, not a heuristic reachability test.
First unique high midpoint has actual negative carry; all first
two-high variations cannot start a negative carry.

For repeated endpoint history A<A's midpoint history B (lex),
difference delta=kB-kA starts1 at first split. Pair safe iff
a blocker at subsequent delta=1: E with A high/B low or S with
both high. R never blocks, so replacing any R by S/E can only
enlarge safe masks.

## Ordered set-pair bound

For each history h define P_h markers (i, high occurrence rank)
at high positions, Q_h markers (i, high rank-1) at small highs
and (i,current high count) at exceptional lows. Self-disjoint.
For lex A<B safe pair, a blocker forces P_A intersect Q_B.
Within fixed kS=u,kE=v, sets have sizes u+v and u+e-v.
Skew Bollobas/Frankl inequality (self-contained exterior wedge
triangular proof in paper) gives family count≤binom(e+2u,u+v).
This exact additional count-sensitive bound does not yet close
the residual asymptotic mixed-shift regime.

## Exact finite pair + triple mask optimization

Actual finite graph compatibility means pair walk blocked.
For each clique, forbid distinct triple if first varying unique-high
midpoint and full 2D walk unblocked. Integer history weight2^(d-|h|).
Exact greedy graph-coloring branch bound and exhaustive include/exclude
recursion; triple completion removes incompatible candidates.
Separate include/exclude DP without coloring independently checks
all schedules d≤4. Compare full interval feasibility and blocker
walk on every tested triple. Verify selected witness masks.

All 126 S/E schedules at depths 1..6, results:
d                 1   2   3   4   5    6
max pair only     2   4  12  32  80  240
max pair+triple   2   4   8  16  32   64

Each active history family at a physical terminal point obeys these
same constraints, so volume≤2^-d for d≤6 even with arbitrary
history-dependent measurable terminal sets. R substitution extends
this finite bound to all maximal contiguous shifts in these depths.
Nontrivial equal-weight witnesses include concatenations of 01/10
with exceptional second row in each block. No finite block sub2
candidate found. This does NOT imply an asymptotic rate1/2 bound:
finite block optima cannot be multiplied as upper bounds without a
new theorem. A larger d7 exhaustive exploratory pair search was
stopped rather than consuming the shared machine; no optimum claimed.

## Replay

py -3.12 -B verify.py --compare result.json
Exact 147066 graph pair controls, 304510 triple tests,
176546 search nodes,60 independent DP comparisons,256 skew count
checks,5184 full local interval/automaton controls; prior source pin
and all eight primary members verified. Exact order-dependent
rational interval feasibility checks, no MILP tolerance or third-party
SAT UNSAT claim. Four-dimensional/nonstationary geometry not sampled
as proof; exact continuum interval derivation is in manuscript.
No canonical edits.
