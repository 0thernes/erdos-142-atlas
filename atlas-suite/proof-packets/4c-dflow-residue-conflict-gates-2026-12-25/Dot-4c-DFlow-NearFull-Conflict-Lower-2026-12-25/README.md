# Near-full partial quadratic fiber pools necessarily retain many cross-label conflicts

Analytic weighted Fourier count and exact small controls. This does not rule out arbitrary partial selection, only near-full pools and the attempt to certify them via sparse class-choice conditions. No Lean claim, no new 4c coefficient.

Let p odd prime, alpha≠0 in F_p, B⊂F_p, b=|B|>0, delta=b/p. The complete translated parent A has p b encoded sites x_b(u)=u+p(alpha u²+b modp). Denote by P a partial pool of retained parent vertices, partitioned into arbitrary disjoint chunks per label (not necessarily balanced). For class-choice conflict counting, E denotes the number of distinct forbidden assignments of three chunks belonging to three different labels, and L the maximum number involving a single label. Multiple actual APs with the same chunk triple are deduplicated.

## Short no-wrap parent AP lower count
Choose integer K with
1≤K≤min(D,p/10,b²/(32p)), and K delta≥8 H,
where H=sqrt(p)(2+ln p).
For each ordinary positive step d≤K and low midpoint u, IN THE FORMAL unrestricted low-midpoint count (u modp), residual labels
b_-=b_0+2alpha u d-alpha d²,
b_+=b_0-2alpha u d-alpha d²
obey b_-+b_+-2b_0=-2alpha d². Conversely for each ordered residual triple with this second difference, u is uniquely determined since 2alpha d≠0, and v=alpha u²+b_0 fixes the encoded midpoint. The values -2alpha d², d=1..K, are distinct (K<p/2). Let S be this set. Thus the unrestricted count is exactly T=sum_{x,y,z∈B}1_S(x+z-2y).

The incomplete quadratic estimate max_nonzero |hat 1_S|≤H follows by completing the interval [1,K] into complete nondegenerate quadratic Gauss sums; the interval Fourier L1 norm ≤p(2+ln p), and complete magnitude sqrt(p). Fourier inversion and Parseval give
T ≥ K b³/p - H b² ≥ (7/8) K b³/p,
using K delta≥8H. No all-distinct assumption yet.

To realize actual no-wrap integer APs in a common high digit, remove low midpoints u<d or u≥p-d. These contribute at most 2d b per d, hence ≤K(K+1)b≤2K²b≤(1/16)K b³/p by K≤b²/(32p). Remove also repeated-label triples. Since the d values have distinct second-difference values and u is fixed per ordered residual triple, at most 3b² unrestricted occurrences have a repeated label (three equal-pair possibilities). Since H≥3, K delta≥8H implies 3b²≤(1/8)K b³/p. Therefore at least (1/2) K b³/p ACTUAL no-wrap AP occurrences survive with three distinct labels. Each has low difference d>0 and ordinary x±d inside the same high-digit block, so the modular AP test is valid too.

## Robustness under near-full pool deletion and deduplication
Suppose P retains at least (1-epsilon) p b vertices with epsilon≤delta²/12. A removed site participates in at most 3K AP occurrences (each choice of positive d≤K, each of three roles). Removing ≤epsilon p b sites destroys at most 3K epsilon p b ≤(1/4) K b³/p of the counted occurrences. Hence P contains ≥(1/4) K b³/p short all-distinct-label AP occurrences.

Every such AP lies in one actual chunk assignment if all P vertices partition into chunks. A fixed ordered residual triple corresponds to at most one counted occurrence: d unique by square injectivity, u unique by linear equation, v fixed by b_0. A deduplicated assignment on three distinct labels can represent at most six such occurrences (six orderings of those labels), irrespective of chunk size. Thus
E ≥ K b³/(24p),    L ≥ 3E/b ≥ K b²/(8p).
This is a lower bound on actual distinct forbidden chunk assignments, not a generic upper bound. It holds for any chunk partition of a sufficiently near-full pool.

## Asymptotic scope
Assume growing D,p with D<p², p≤D^(2-eta) for fixed eta>0, and label density delta≥exp(-C sqrt(ln D)) for fixed C. Set K=floor(min(D,p/10,delta²p/32)). Since p>sqrt(D) and delta=D^(-o(1)), K delta/H tends to infinity (if K=D, use p≤D^(2-eta); otherwise K approximately delta²p/32). All theorem hypotheses hold eventually. For a pool deleting ≤delta²/12 fraction, L and E/b are polynomially large in D: when K approximately delta²p/32, lower order is delta^4 p², and when K=D, lower order is D delta² p. In either case log2 L/sqrt(log2D) and log2(E/b)/sqrt(log2D) diverge.

Therefore the sufficient symmetric LLL condition e(3L-2)≤C³ and sufficient discard-label alteration condition E≤b C³/2 from the class-choice packet cannot certify a finite coefficient using a subexponential-in-sqrt(log D) number C of equally sized choices from such near-full pools. These are sufficient conditions, not necessary conditions for safe assignments to exist. An assignment might be conflict-free even with very large E or L, and exceptional structured deletions exceeding delta²/12 fraction are not covered. In particular this does NOT prove a polynomial loss for arbitrary partial fibers. It only quantifies why sparsity cannot come from partitioning an almost untouched quadratic parent; removing even a small structured fraction may change the problem completely.

Exact controls independently compare unrestricted residual triple counts, ordinary no-wrap AP counts, repeated-label removal, partial-pool deletion and class-dedup powers. A large full-B closed-form instance verifies all nonvacuous theorem inequalities with rational/integer comparisons; no numerical fit is used.
