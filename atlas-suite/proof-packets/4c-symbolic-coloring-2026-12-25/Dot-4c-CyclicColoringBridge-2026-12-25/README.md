# Exact 4c reformulation via cyclic hypergraph coloring
25 December 2026. Structural equivalence, not an improved coefficient or a priority claim.

Let a(M) denote the maximum size of a subset of Z/MZ with no three distinct terms of a three-term AP. Let G_M be the 3-uniform hypergraph on residues with edges every three distinct residues forming an AP in some ordering. Its independence number is a(M); write chi(M) and chi_f(M) for ordinary and fractional chromatic numbers. A fractional coloring assigns nonnegative weights to independent sets with total incident weight at least one at each vertex, minimizing total weight. Define H_j=sum_(i=1)^j 1/i.

## Exact finite sandwich
r_3(floor((M+1)/2)) ≤ a(M) ≤ r_3(M),
chi_f(M)=M/a(M),
ceil(M/a(M)) ≤ chi(M) ≤ floor((M/a(M))*H_(a(M))).

Proof. A proper integer AP in [0,M) is a proper cyclic AP. Conversely, embed [0,floor((M+1)/2)) in Z/MZ: every progression difference x+z-2y has absolute value strictly below M, so modular zero means integer zero. These give both inequalities on a(M). Summing fractional cover constraints gives total weight times a(M) ≥ M. If A is a maximum independent set, its M translates cover each vertex exactly a(M) times, since each element of A determines one translate containing a given residue. Give each translate weight 1/a(M), aggregating duplicates: equality of the fractional bound follows.

For integral coloring, greedily cover remaining vertices using translates of A of greatest uncovered overlap, and color each vertex when first covered. Charge each newly covered vertex the reciprocal of the number covered in that step, so total charge equals the number of colors. In any fixed translate of size a(M), order vertices by when covered. At the vertex's turn, the selected translate covers at least as many uncovered vertices as remain in the fixed translate before that step. Thus the charges on that translate sum to at most H_(a(M)); summing over all M translates counts each vertex charge a(M) times and gives the upper bound. The lower bound is immediate from color classes. This is the classical greedy harmonic cover argument specialized to the cyclic AP hypergraph (see V. Chvatal, A Greedy Heuristic for the Set-Covering Problem, https://doi.org/10.1287/moor.4.3.233); no claim of priority.

## Asymptotic equivalence
Tao's 4c definition is C4c=limsup_(N→∞) log_2(N/r_3(N))/sqrt(log_2 N). The finite comparison bounds above imply
C4c = limsup_(M→∞) log_2(M/a(M))/sqrt(log_2 M)
    = limsup_(M→∞) log_2(chi_f(M))/sqrt(log_2 M)
    = limsup_(M→∞) log_2(chi(M))/sqrt(log_2 M).
Indeed M/floor((M+1)/2) is bounded by 2, and the logarithms of the two scales differ by at most one; the limsup of the scaled r_3 loss on the halved index is unchanged (it traverses every positive integer). Also H_(a(M)) ≤ 1+ln M, so the additive log_2(H_(a(M))) overhead is o(sqrt(log_2 M)).

This is a nonnumerical exact research target: a uniform family of progression-hypergraph colorings using 2^o(sqrt(log_2 M)) colors would prove C4c=0; a family of upper bounds on chi with explicit smaller exponential coefficient transfers to C4c, and matching lower bounds on color requirements bound it from below. Arbitrary finite coloring improvement does not prove any of these. Fractional coloring is exactly equivalent to the cyclic independence problem, not an approximation shortcut. This does not say a coloring algorithm is easier; it maps the problem to a reversible structural formulation.

Scope: four Lean declarations cover the arithmetic no-wrap embedding and exact unique shift, with separate analytic coloring and asymptotic arguments. Python standard-library replay exhaustively computes interval and cyclic independent-set maxima for M=1..18 and verifies exact greedy partition, rational charges, fractional translate multiplicities and sandwich. No claim that these greedy colorings are optimal. Source for definition: https://github.com/teorth/optimizationproblems/blob/0252d21c8a4dc44298e489a7945e2aa716ed4b7d/constants/4c.md .


## Reusable bridge to other progression lengths (including M03)
For every fixed k≥3, define the cyclic hypergraph with edges the k distinct points of an ordered cyclic AP. The same half-interval embedding works: each consecutive second difference has absolute value below M, so modular zero becomes integer zero and all consecutive integer gaps agree. The translation and cover arguments are unchanged for arbitrary hyperedge size. Hence the interval/cyclic/ordinary-coloring/fractional-coloring sandwiches extend to r_k(M), with a_k(M) in place of a(M). This is a reusable equivalence, not a new r_4 bound or solution of Erdős 142.
