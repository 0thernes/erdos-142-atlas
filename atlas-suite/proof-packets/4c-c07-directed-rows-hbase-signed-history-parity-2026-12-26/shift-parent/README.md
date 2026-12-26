# Shifted-head history-terminal addendum

26 December 2026 UTC. Private exact mathematical proof. No new Lean,
global 4c bound, release or public claim. Parent HistoryTerminalCoding
manifest 2eb838f7d89e6d08655a23abb5bbe3cfd2ba000c24fc119da5f560736550c2d0
remains unchanged.

## Fixed maximal shifts completely covered

At each layer L=(a,a+.5), H=(a+.5,a+.75), a in [0,.25].
Repeat endpoint history A twice, midpoint history B lex greater.
First split low-low-high admits negative carry. For preceding high
counts k in A and j in B, exact primitive relation has repeated
endpoint coefficients. Every later pair-head relation interval is
feasible except:
- j-k=1, HHL when a=1/6 (H+H+L length1 missing target .5);
- j-k=1, HHH when a≤1/12 (all-high triple sum misses .5).
All other pair patterns have interval length>1 or a common-high
zero-sum coefficient relation with identical heads feasible.

Label each high occurrence by odd/even occurrence rank. For any
two histories with no opposite-parity common high, the HHH failure
cannot occur. If NO layer is exceptional a=1/6, HHL never fails,
so any such pair at a common physical terminal yields proper
negative-first-carry AP. Thus each active family's parity cylinders
in {0,1}^d are pairwise disjoint, cylinder measure2^(-|h|).
Since actual head weights are 2^(-d-|h|), volume≤2^-d, excluding
sub2 in every finite d+1 block. Nonstationary shifts allowed.
At fixed exceptional a=1/6 previous EG cap-set upper .689 applies.
All contiguous maximal fixed shifts now covered; all nonstationary
sequences with no exceptional shift, or all shifts>1/12, covered.

## Mixed shifts: scoped residual

S small a≤1/12, E exceptional a=1/6, R others. Counts s,e,r.
Fix exceptional branch bits and apply parity cylinders to others:
V ≤(.5)^(s+r)(.75)^e.
Fix small branch bits AND their high rank parity, apply decorated
cap on remaining coordinates: V ≤(.689)^(d-s), not .75^s times it.
Reason: summing the at-most 2^high parity signatures cancels the
small-head weighting factor.

Naive joint parity+cap projection false at shifts (0,1/6,1/6,1/6),
histories A=0100,B=1010,C=1001: same small parity vector,
exceptional unit projections rainbow, but all first-negative ordered
history triples actually blocked by exceptional HHL (or two-high
first difference). Unpartitioned fixed-small-mask projection also
false at shifts (1/6,0,1/6,1/6), histories 0110,0101,1100:
same small high bit, exceptional projections rainbow, small HHH
block at primitive ±111 prevents negative route. Exact counterchecks.

Refined valid tensor: for each fixed shared small parity vector encode
ordinary small bits in binary and other low/high bits by ternary
decoration. Local testers 2-x-y-z on binary small coordinates,
1-(x+y+z)^2 on ternary others (both F3). Nonzero offdiagonal would
realize a forbidden negative history path, since fixed parity excludes
small HHH norm3 failure. Restricted tensor diagonal. Standard primary
Naslund-Sawin arXiv:1606.09575 Lemma6 plus weighted degree slice count
and algebraic tensor powers gives
V ≤ [(3/4)*2^(1/3)]^s*(C0/4)^(d-s)
  < (.945)^s(.689)^(d-s).
Together with pair bound uniform V<(.716)^d, not quite sub2 ceiling.
Exact threshold comparisons close s/d≤2/25 or (s+r)/d≥3/20,
but intermediate mixed shifts still unresolved. This is not a claim
that remaining mixtures actually attain >1/sqrt2.

## Reproduce

py -3.12 -B verify.py --compare result.json
Exact pair classification over 25 rational shifts and counts0..8;
8100 controls, 3831 pair paths, 818 varied nonexceptional paths,
651 cylinder equivalence controls, 474 mixed pair slice cases,
1881 mixed cap slice cases, 23555 actual rational physical lifts,
both projection counterexamples and exact refined tensor constants.
Prior verifier imported only definitions, full prior manifest checked.
Mathematical arguments prove continuum and all-depth scope.
Four-page AMS PDF no TeX overfull boxes. No canonical edits.
