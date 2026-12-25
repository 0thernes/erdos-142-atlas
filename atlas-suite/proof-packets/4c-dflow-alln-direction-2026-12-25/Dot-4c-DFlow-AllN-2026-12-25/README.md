# D-flow all-length equivalence, core 29 November scale comparison
25 December 2026 UTC. Proof engineering; no priority claim or new numerical record.

## Main kernel-checked results
For every fixed integer k≥2, define finite optimum of occupied binary
words (positive AP step ≤D) f(k,D,n), unrestricted r_k(n)=f(k,n,n), and
beta(k,D) as the real Fekete limit of f(k,D,n)/n. Translation of positions
by one identifies this word model with conventional interval extrema:
support {i ∈ [0,N): w[i]=true} is an exact bijection between length-N
binary words and subsets of [0,N); List.count true is its cardinality,
Good k D precisely excludes the k-term positive-step progression
i,i+d,...,i+(k−1)d in that support. Adding 1 identifies [0,N) with
[1,N] and preserves cardinality and progression equations. For k3
positive-step triples are equivalent to the unordered midpoint
condition x+z=2y with distinct endpoints. Thus this is mathematically
the ordinary r3(N). The Lean optimum is initially the own finite binary-word
definition; the separate WordRothJoin.lean NOW proves the exact
support bijection, count and AP equivalence, inverse for every
Finset subset of range N, and wordOptimum_eq_rothNumberNat for every N.
It directly derives canonicalRothEquivalence and
canonicalRothGapTendsto on literal Mathlib rothNumberNat. Thus no
word-model equivalence remains as an unproved premise for k3.
No β existence or numerical premise is inserted.

Given D_N=floor((N−1)/(k−1)):
  β_k(D_N) ≤ r_k(N)/N ≤ (1+D_N/N) β_k(D_N).
For every N≥1 and D≥0:
  β_k(D) ≥ r_k(N)/(N+D).
The latter follows by repeating unrestricted extremizers with D zeros.

For D=D_N≥2, put G(D)=log₂(1/β_k(D))/sqrt(log₂D),
F(N)=log₂(N/r_k(N))/sqrt(log₂N). Kernel theorem:
  0≤G(D_N)−F(N)≤log₂((N+D_N)/D_N)/sqrt(log₂D_N)
                 ≤log₂((3k−1)/2)/sqrt(log₂D_N).
For k3 the last numerator is 2. Singleton-period lower bound
β≥1/(D+1) controls denominator change without assuming Behrend,
density-one comparison, slow variation or bounded normalized loss.
normDiffTendsto proves this difference tends to 0.
cutoffMapAtTop proves D_N preserves the atTop filter using
the cofinal exact right inverse N=(k−1)D+1.
exactLimsupLiminf proves both normalized limsup and liminf
equalities in ENNReal (extended nonnegative limits, no boundedness
assumption). In particular Tao C4c is exactly limsup G(D) for k3.
These are normalized loss identities, NOT a pointwise β~δ proof.

## Dense cutoff interpolation
For D_j≤D≤D_(j+1), rho_j=log D_(j+1)/log D_j:
 G(D_j)/sqrt(rho_j) ≤ G(D) ≤ sqrt(rho_j)*G(D_(j+1)).
Kernel normBetaBracket proves the actual monotone cutoff bracket.
Thus rho_j→1 suffices for both normalized limsup/liminf along
the subsequence to equal those of the full sequence. If
β(D_j)≥2^(−C sqrt(log₂D_j)−e_j), then explicitly
r_k(N)≥N*2^(−C sqrt(log₂D_(j+1))−e_(j+1))
for all N with D_N in that bracket. Rational lower b_j gives
r_k(N)≥ceil(N*b_(j+1)). A sparse-cutoff synthetic counterexample
shows monotonicity alone cannot justify skipping the log-gap test.
Paper gives the exact full argument and lower-bound direction.

## Universal diameter-pattern and 4b addendum (prose, not Lean)
For translation-invariant finite forbidden patterns of at least
two distinct points, truncating by diameter D gives same bound
β_P(N−1)≤R_P(N)/N≤(2−1/N)β_P(N−1), by tiling and D zero gaps.
For no positive square differences, σ_q = local limiting slope
avoiding square gaps 1²,...,q², q=floor sqrt(N−1):
 σ_q≤r(N)/N≤(1+q²/N)σ_q,
 C4b=1−liminf_q log(1/σ_q)/(2 log q).
Complementary liminf exponent =1−limsup same loss.
This matches actual Tao 4b definition; no new square-free bound.
Finite memory graph gives slope by maximal cycle mean. This does
not equate 4a's finite-field problem with an integer diameter model.

## Exact independent finite controls
verify.py recomputes 11 small β values (k3 D1..6; k4 D1..3;
k5 D1..2), candidate from exact rational maximum-cycle-mean DP
plus independently checked primal periodic word and dual potentials
on every finite-memory edge, with graph reachability. All k3
values match the historical beta3.csv. Tests 29 all-N sandwiches
against exhaustively computed interval extrema, 154 direct padded
word controls. verify-square.py independently gives σ1=1/2,
σ2=σ3=2/5; 13 square-gap finite sandwiches pass.
Finite certificates do not replace the all-scale theorem.

## Source pins and evidence boundary
Historical local read-only sources SHA256 verified in verify.py:
- erdos-142-atlas/SCALE_COMPARISON.md
  11a9f4060e06fd7437867692de0139ce6d222ab8dce61e9be1bfdb5c20748639
  Nov29 note / Dec1 erratum explicitly contains pointwise comparison.
- erdos-142-atlas/lab/dflow17/DFlow17.lean
  8d3945a2e4b6742f95f213c4d300db060abb9ee809cfbd664cca7704bb7816ee
  k6,D11 fixed-cutoff kernel lower / external TreeCheck premise.
- erdos-142-atlas/lean/RothEscapeCascade.lean
  2df143972cdd40d940e134851f343d9d87be926108669f03eb9f4211ee105493
  periodic rotation lower machinery at fixed cutoffs.
  Neither prior source's externally checked finite upper premise is
  used in this all-length theorem.
- external-references/optimizationproblems/constants/4c.md
  c3efc7d0e70a394df09da789640d1cd8760605240acdb6dfd6cb34cfb98f810b
  defines C4c via limsup normalized loss.
- constants/4b.md
  354e5f19b4a8c494c720a8075c5533b9962ffaf4cae8326090bd75e91894b041
  defines C4b upper exponent; square addendum follows.
Primary Raff and Zeilberger arXiv:0907.2831v2,
https://arxiv.org/html/0907.2831v2, defines α exactly as fixed-difference
limiting density; rational eventual periodic structure stronger than
the existence needed here. No novelty claim over historical note.

Lean4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc)
Mathlib clean HEAD 56a005855ea17e0b0958f73ec801ae140b0a1679
at external-references/lean435-pinned/.lake/packages/mathlib.
Mathlib/Analysis/Subadditive.lean SHA256
9361eab87dc9b7c7a8c3850be1c66f0b493f3a3aabdc48635180422296e339bd.
Subadditive.olean SHA256
b94ac2b07ea9528b67f92afea4d6a852305897b6fb9d7ba43929e09797acc01b.
18 main plus 7 canonical-join named axiom reports standard axioms only. No custom axioms, sorry
or native_decide. Main theorem works on literal finite binary
word extrema; WordRothJoin.lean proves the complete Mathlib k3 bridge.
The diameter-pattern addendum is a mathematical proof, not in Lean.
No claim of solved Erdős 142, stronger numerical bound or all-scale
algorithm to compute β converging at any particular rate.

Public replay: clone `https://github.com/teorth/optimizationproblems` and check out a revision matching both listed source hashes; run `python -B verify.py --catalogue /path/to/checkout` and `python -B verify-square.py --catalogue /path/to/checkout`. The scripts access the canonical atlas checkout containing this packet and assert the source pins. For Lean,
set LEAN_PATH to all package build lib/lean paths in the pinned
Mathlib environment, then lean +leanprover/lean4:v4.35.0
-o DFlowAllN.olean DFlowAllN.lean. Include this directory in
LEAN_PATH and run leanchecker +leanprover/lean4:v4.35.0 --fresh DFlowAllN.
Then lean +leanprover/lean4:v4.35.0 -o WordRothJoin.olean WordRothJoin.lean.
AMS-LaTeX paper.tex, tectonic --keep-logs paper.tex.
