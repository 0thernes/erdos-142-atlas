# Arbitrary partial-cell selection: product AP gadget obstruction
25 December 2026 UTC. Private audit; no priority claim or improved global 4c bound.

Input: six disjoint fixed B15 shells (M=15^6=11390625) from
../Dot-4c-Complete-Histogram-2026-12-25/shells.json, SHA256
8f8f3a0e77716cc3040cebf7180692489d808fbf55100a1c02e3822c93e903b2.
Scores 355,367,379,391,403,415 have sizes 4406,4350,4309,4232,4244,4336.
Only disjointness, digit range and directed AP packings are needed here;
the earlier individual cyclic cap checks are not a premise.

## 1. Balanced-pair partition lemma
For disjoint A,B in [0,M), let m_A,m_B count vertex-disjoint directed
AP packings of types (A,A,B) and (B,B,A), respectively. In the two-order
alphabet U=(A x B) union (B x A), zip any two such triples into three
pair symbols. The first two symbols lie in A x B and the third B x A.
The symbols form a proper coordinatewise integer AP. The m_A*m_B
resulting triples are disjoint: any common symbol identifies a unique
packing triple and index in each coordinate. Thus U partitions into
these three-element gadgets plus singleton leftovers. A uniform U
symbol belongs to a gadget with probability p=3*m_A*m_B/(2*|A|*|B|).

verify.py searches every ordered (x,y) in A^2 for z=2y-x in B, greedily
packs disjoint triples, and repeats in the opposite direction. All
15 pairs have p ≥ p_* =424553/6388700 >0.06645. E.g. 355/367 has
2770,3049 directed APs and disjoint packings of 914,929 triples. Exact
packing lists and counts are in packing.json (no maximum claim).
There are 720 independent sampled product/gap AP checks.

## 2. Density theorem for arbitrary value-coupled selections
Let H_h be the complete n-block histogram of counts h=(h_0,...,h_5).
Let C be ANY subset whose integer values sum_i w_i M^i contain no
proper AP. No assumptions on C's label or value coupling.

The largest number of disjoint unequal-label pairs in the multiset is
r=min(floor(n/2),n-max h_j): necessity follows because each pair
uses two labels and at least one non-majority label. If the majority
exceeds floor(n/2), pair each minority with a majority. Otherwise
discard one label if n odd, sort the remaining length-2r list, and
pair positions t and t+r; no constant run exceeds r, so labels differ.
Include n=0 with r=0.

Fix such a maximum pairing and singleton labels in abstract slots.
Apply a uniform random permutation of the n positions to the slots.
Independently in each pair sample a uniform symbol from its balanced
U; sample each singleton value uniformly from its prescribed shell.
This is a uniform H_h word: permutation gives a uniform order of the
multiset labels and conditional on labels the values are independent
uniform in their shells.

Condition on the permutation, each pair's selected partition piece
(gadget or singleton), and singleton slot values. K, the number of
selected gadgets, is a sum of independent Bernoulli variables with
parameters p for the chosen pairs. The remaining random choices form
an injected uniform ternary K-cube [0,2]^K of H_h. Each pair gadget
has three ordered symbols with exact coordinatewise midpoint equality.
A proper geometric line (x+z=2y coordinatewise, x!=z) in this cube
therefore gives a proper integer AP, by multiplying individual block
equalities by M^position and summing. Base-M injectivity prevents
collapse. No approximation or gap restriction is used.

Writing m_k for the Moser number (maximum subset of [0,2]^k without
proper geometric line; m_0=1), conditional density of C is at most
m_K/3^K. Therefore |C|/|H_h| ≤ E[m_K/3^K].
The ratio m_k/3^k is nonincreasing by slicing along one coordinate.
Couple the Bernoulli variables with shared uniform random numbers to
Bernoulli(p_*); K dominates B~Binomial(r,p_*). Thus uniformly
  |C|/|H_h| ≤ E[m_B/3^B].

## 3. Exact finite and asymptotic consequences
m_1=2 and slicing give
  |C|/|H_h| ≤ 1-(1-(1-p_*)^r)/3.
Every mixed histogram needs to delete at least p_*/3 >0.02215 of its
complete fiber, rather than one sporadic witness.

moser_small.py computes m_0=1,m_1=2,m_2=6,m_3=16 exactly from integer
geometric-line hyperedges. Exhaustive hitting-set search branches on
all three ways to hit an extant edge, prunes only by disjoint-edge
lower bound, and checks each optimum cap independently against all
integer midpoints. Stronger bound:
  |C|/|H_h| ≤ 16/27 +(11/27)Pr(B=0)+(2/27)Pr(1≤B≤2).

If n-max h_j tends to infinity, r tends to infinity. Density
Hales-Jewett gives m_k/3^k →0, since every combinatorial line is a
geometric line. For epsilon>0 pick k0 so m_k/3^k≤epsilon for all
k≥k0. Then E[m_B/3^B]≤epsilon+Pr(B<k0), and the latter tends to 0
by Chebyshev for the binomial. Thus every AP-free selection from a
sequence of these mixed histograms retains asymptotically zero density,
even with arbitrary coupled values. Logarithmic cardinality loss from
the complete fiber diverges. This does NOT give a linear-in-n loss or
exclude subexponential repairs that preserve the exponential rate.
For bounded minority count it gives only the finite bound.

Negative control: multiplying a per-pair bound across dimensions is
invalid for arbitrary coupled selection. In a 2D ternary cube the six
points (x,y) with x!=y are AP-free, while multiplying the 1D rate
would allow only four points (m_2=6 verified).
Neither this result nor DHJ certifies that any residual subset is clean.
Changing block alphabets are not covered without a uniform gadget
bound. No improved Behrend constant, no global upper bound on r_3(N),
no Lean formalization, no end-to-end 4c claim.

Primary mathematical references: D. H. J. Polymath, A new proof of the
density Hales-Jewett theorem, Ann. of Math. 175 (2012), 1283–1327,
https://annals.math.princeton.edu/2012/175-3/p06
(preprint https://arxiv.org/abs/0910.3926); D. H. J. Polymath,
Density Hales-Jewett and Moser numbers, https://arxiv.org/abs/1002.0374.
The concrete fixed-shell gadget reduction is supplied here, not asserted
by the cited theorem. No literature priority claim.

Replay: python -X utf8 verify.py; python -X utf8 moser_small.py
Python 3.12, NumPy int64 with bounded values. No float decision.
SHA256SUMS binds this packet; source is the earlier audited sibling file.
