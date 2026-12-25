# Independent free-set substitution: rigorous recurring-operator ceilings
25 December 2026 UTC. Private proof packet; no publication/atlas edits.
Read paper.tex / paper.pdf for the full integral proof and scope.

## Exact result
Relax the Elsholtz–Roth operator to allow independent free sets in every
row/level, arbitrary nonlinear cuts/windows, and only the paired constraint
C(w+1/2) ≥ U(w), i.e. weaker than the full wrapped-triple condition.
Input profile b supported in [0,3/4); a=total mass, l=low mass, h=a−l.
Let mu bound the low slice supremum and every free row measure.
High output slices are subsets of the input above cut C; low windows
of length at most 1/4 ending at U are doubled, inherit b for tau<1/4
and have arbitrary mu-bounded free rows otherwise.

1. Pair low w with high w+1/2; one gets
   a' ≤ a/4 + h/4 + mu/8, low slice ≤mu/2, high mass ≤a/2.
   This closes the dimensional envelope a≤lambda^d,
   h≤lambda^(d−1)/2, low slice≤lambda^(d−1) at
   lambda=(1+sqrt(17))/8 = 0.640388... .
   It survives independent DAG free substitutions and products
   (block level inherited from a block factor); no monotone cut needed.
2. If the input high profile is nonincreasing, put alpha=a/mu,
   z=l/mu, and assume a≤mu. Averaging the high initial interval
   and optimizing the low window gives
   a'/mu ≤ 3alpha/8 +1/8−z/8 +alpha*z/2−z^2/2
          ≤ alpha^2/8 +5alpha/16 +17/128.
   The gap is (z−alpha/2+1/8)^2/2. At lambda=17/28 the polynomial
   equals lambda^2 exactly, closing the stronger envelope
   a≤lambda^d, low slice≤lambda^(d−1). Exact high profile with
   nondecreasing cut remains monotone; products preserving block level
   preserve the envelope. Arbitrary high row restrictions are not
   allowed to destroy monotonicity in this variant.
3. The argument also propagates any common envelope rate r between the
   indicated threshold and 1, provided every seed already obeys the
   corresponding volume/profile bounds at r. No bootstrap across the
   sub-2 density threshold 1/sqrt(2) merely by changing independent free
   descendants or products inside this class. External seed families
   not obeying the bounds are outside the theorem.

Examples of admitted seeds: half interval and original E(gamma) blocks
(volume at most 7/24, low slice at most 1/2, high monotone, high mass
at most 1/4). Potential free-only seeds need only satisfy volume bound.

In the ER volume-potential transfer C=2 sqrt((2/d) log2(1/v)),
the monotone architecture floor is 2 sqrt(2 log2(28/17))
=2.3998201279..., the nonmonotone floor is given in result.json.
Both exceed 2. This is a scoped obstruction, NOT a lower bound for
the true Behrend constant, no claim of sub2 or sub1, and no claim
all relaxed outputs satisfy the required progression potential.

## Sources reviewed and exact scope distinctions
Primary: Christian Elsholtz, Arnd Roth, arXiv:2611.40206v1,
https://arxiv.org/html/2611.40206v1.
Remark 3.6 allows independent free F and convex/curved cuts;
Proposition 4.10 is slice recursion; Proposition 6.2 and Theorem 6.6
give potential transfer; Proposition 7.7(c) gives the original
floor-two-lower ceiling (1+sqrt3)/4. Our paired-cut derivation treats a
broader recurring closure and improves that ceiling under explicit
envelope conditions. No literature priority assertion.

Local own-research sources (read only) distinguish a different operator:
- erdos142-row-memory-behrend-2505332611/lean/RowMemoryBehrend/RowTowerGeom.lean
  SHA256 5ce979057829eb0271eb6e52350c6d0e090f5432fe257c1a0f7d3bc2aec8d100.
  Its inRowTower and inClosedTrimTower select state-dependent child
  tail profiles xChildLow/xChildHigh, including reflTail. Not inherited
  slice cuts of this proof.
- erdos142-row-memory-behrend-2505332611/README.md
  SHA256 412a43e0a2017246162a90a1c58cf439004e6c7358477a0d674a93d3a3edac3c.
  Pinned Gu construction and reported rate 116103669/200000000.
- erdos-142-behrend-4c-record-v3/studies/two-regime/README.md
  SHA256 1c3f392c58b6f6d299f272554b4639a71e99bd9f4cd507e6e8bfd953f5112fc8;
  conditional signed-memory rate/upper comparison.
- erdos-142-behrend-4c-record-v3/studies/paired-windows/README.md
  SHA256 1120bf303b5e5a2271ed7e7ee6f4460ce8709126d7415bcfbd4b8f62ec6825d9;
  separate paired-window relaxation; our paired level profile inequality
  is not its selector-cancellation argument.
No claim that Gu/Lewis actual signed memory obeys the present envelope,
nor that reported finite rates imply their universal upper bounds.

## Evidence
Python 3.12 verify.py checks exact Fraction arithmetic on 3200 random
step profiles, 24000 actual paired window/high-cut integrals, four grid
sizes, independent row-dependent free fractions; 52381 scaled integer
polynomial controls; two exact counterexamples dropping paired cut or
high monotonicity. The latter are profile relaxation controls, not
geometric constructions. Float values in JSON only report decimal
conversion after exact decisions.
Lean 4.36.0 FreeOperator.lean checks seven named dependencies: square
gap, polynomial bound, factored rate gap, monotone rate inequality,
paired before and after maximal inequalities, nonmonotone rational
upper envelope at 641/1000 (slightly looser than radical). Measurable
integration and geometric closure proofs are prose, not Lean.
Replay: python -X utf8 verify.py; lean +leanprover/lean4:v4.36.0
-o FreeOperator.olean FreeOperator.lean; set LEAN_PATH to this
directory then leanchecker +leanprover/lean4:v4.36.0 --fresh FreeOperator;
tectonic --keep-logs paper.tex.
