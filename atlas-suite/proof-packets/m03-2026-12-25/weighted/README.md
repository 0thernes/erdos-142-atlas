# M03: density-sensitive Gowers–von Neumann and an explicit integer bound
25 December 2026. Source-adapted research, not peer reviewed.

## Actual formalized statement
For N >= 2 and every nonempty 4-AP-free subset A of [0,N) (represented as a duplicate-free list), put D=floor(N/|A|)+1. Then

    floor(log2(floor(log2 N))) <= 2^66822 * D^10102.

The literal Lean theorem is M03.WeightedR4.r4_weighted_explicit. The previous local archived source theorem used C=2^72200 and K=15400. The new result reduces K by 5298 (34.40%), increases the decay exponent 1/K by a factor 15400/10102, and lowers the exact inequality's multiplicative C by 2^5378. This is a strictly stronger source-adapted bound in the same integer log-log framework. It is not an improvement to the asymptotically stronger Green–Tao 2017 integer log bound; not an exact value of r4(N); not a claimed GOAT ranking or priority.

## New weighted theorem (formalized)
With distinct slopes s0,s1,s2,s3 in Z/PZ for prime P, write F=sum_{x,d} product_i g_i(x+s_i d). Let W0(g)=sum_x g(x)^2. The three exact-square Cauchy–Schwarz stages give raw upper bound
  F^8 <= A0^4 * A1^2 * A2 * P * U3Raw(g3),
where A0=W0(g0), A1=sum_{h,z}(Delta_{(s1-s0)h} g1(z))^2, A2=sum_{h,k,w}(Delta_{(s2-s1)k} Delta_{(s2-s0)h} g2(w))^2.
The nonzero slope differences imply A1=W0(g1)^2. If |g2|<=1 pointwise, dropping the fourth square factor and reindexing the two independent shifts gives A2<=W0(g2)^3. Hence if the three non-target square masses are <=M,
  F^8 <= M^11 * P * U3Raw(g3).
This is actual exact-rational finite-sum formalization, not a scalar recurrence assumption. Original unit-count bound corresponded to M=P.

For the integer 4-AP-free A, use P prime, 4N<P<=8N and f=1_A-alpha*1_[0,N) on the prime cycle, alpha=|A|/N. All three remaining telescoping factors are 1_A or alpha*1_[0,N); both have square mass <=|A|. The original exact deficit guarantees a term T with P^2 <= 16384 D^4 |T| when N>=64D^4 and N>=32. Raise to the eighth power and apply the new bound:
  P^16 <= 2^112 D^32 |A|^11 P U3Raw(f).
Since D|A|<=N+|A|<=2N<P, cancel P^12 to obtain
  P^4 <= 2^112 D^21 U3Raw(f).
The eleven saved density powers come from the weighted Cauchy–Schwarz factors 4+4+3. This finite-to-balanced-input step is formalized in BalancedWeighted.lean.

The existing downstream source construction has K_u3=2^112 D1^21, D1=D+1; K_E proportional to K_u3^4, G proportional to K_E^120, K_C proportional to K_u3*G. Thus the exponents become 84, 10080 and 10101 instead of 128,15360 and15392. The exact iteration (not merely a heuristic exponent substitution) yields 10102, 2^66822. We retained the original phase removal, integer unwrapping, density-increment and log-scale proof bodies. All four new modules built against pinned existing zero-Mathlib Lean 4.36.0 imports and individually passed leanchecker --fresh. The full original dependency source tree has not been recompiled in a clean isolated environment in this pass; exact compiled imports and source bytes are hash-bound in receipt. The final bound does not assume a new external analytic black box or custom axiom. Standard Lean axioms only.

## New target audit: a power below 8 is impossible for this uniform balanced-U3 lower estimate
This is a separate analytic counterexample, not yet Lean-formalized. It is stronger than the elementary cube bound excluding powers below 4. Fix 0<a<1/4. Take a Behrend-type 3-AP-free set B in [0,N) of density N^{-o(1)} (O'Bryant, arXiv:0811.3057). Choose a prime 4N<P<=8N and independently keep each point of B with probability theta=N^{-a}, producing A. With probability tending to one, |A| is between theta|B|/2 and 2theta|B| by the variance estimate for a sum of independent Bernoulli variables. Then D~1/alpha=N^{a+o(1)} and N>=64D^4 eventually, so the literal hypothesis of BalancedWeighted is met.

For a cube with vertices x+omega dot h in Z/PZ (omega in {0,1}^3), let W be the span over F_P of differences omega-omega' for pairs of equal vertices. Let r=dim W. There are only finitely many possible W uniformly in P, since differences come from {-1,0,1}^3, and each such W imposes r independent linear equations on h, giving at most P^{4-r} tuples (x,h). In the quotient F_P^3/W, some 3-r standard-coordinate images form a basis, so their binary subset sums are distinct. Two cube vertices have equal field evaluations exactly when their binary index difference lies in W: equality implies membership by definition; membership implies equality by linearity. Consequently the cube has at least 2^{3-r} distinct vertices. Its probability of lying in A is at most theta^{2^{3-r}}, even when some vertices are outside B (then zero).

Thus E[U3Raw(1_A)] <= O(P^4 theta^8 + P^3 theta^4 + P^2 theta^2 + P theta) = O(P^4 theta^8), because theta>=P^{-1/4}. Markov with a fixed multiplier and the size concentration give a deterministic choice of A with both properties. The normalized U3 norm of 1_A is O(theta). By the Gowers norm triangle inequality, ||f||_U3 <= ||1_A||_U3 + alpha ||1_[0,N)||_U3 = O(theta), because alpha<=2theta. Hence ||f||_U3^8=O(theta^8). For any fixed e<8, D^e ||f||_U3^8 = O(N^{a(e-8)+o(1)}) tends to zero. A uniform estimate P^4 <= C D^e U3Raw(f) with finite absolute C therefore fails for every e<8, including e=4. This does not establish that e=8 is achievable. It exploits exactly the same size and prime padding hypotheses as the formalized weighted estimate; it is not a refutation of 4-AP Szemeredi or a density bound. This is an analytical proof using standard Behrend, Bertrand, Markov and norm triangle facts, not a Lean theorem or priority claim.

A separate additive-energy argument also excludes e=4: if 4-AP-free integer sets of unbounded cardinality had E(A)>=c |A|^3, BSG and Freiman give a positive-relative-density subset in a proper bounded-rank GAP of size O_c(|A|); some longest-coordinate fibre has positive density and diverging length, contradicting Szemeredi. Therefore E(A)=o(|A|^3); U3Raw(1_A)<=|A|E(A); the triangle inequality and density zero imply U3Raw(f)/|A|^4 ->0 for such sets. This argument uses no probability, but is weaker than the thinning barrier above.

## User targets: K=1, C=2 and D-power
K=1, C=2 is the literal all-N target log2log2 N <= 2D. It is much stronger than the current proof but would still imply only an integer O(N/loglog N) upper bound; it is not exact r4(N). Green–Tao 2017 already gives asymptotic O(N/(log N)^c), which implies the K=1,C=2 relation for all sufficiently large N (with a threshold depending on its constants). Proving it uniformly and explicitly for every N is separate. A pure D^4 input lower estimate is impossible by the preceding counterexample; the defensible power target is at least 8, and the current pipeline would still suffer its large downstream powers even if e=8 were achieved. To approach K=1 a new analytic recurrence interface is necessary, not simply improved arithmetic.

## Sources and attribution
- Green–Tao 2017, arXiv:1705.01703 (integer log benchmark).
- Green–Tao 2012, arXiv:1205.1330 (finite-field bound; separate target).
- O'Bryant, https://arxiv.org/abs/0811.3057 (Behrend-type sets).
- Shao, https://arxiv.org/abs/1308.2247; Reiher–Schoen https://arxiv.org/abs/2308.10245 (energy structure).
- Tao, https://arxiv.org/abs/math/0405251 (Szemeredi).
- Gowers Cauchy–Schwarz and norm triangle: https://cseweb.ucsd.edu/~slovett/files/survey-higher_order_fourier.pdf.
- Baseline archived source: Wave8Crowns/GowersU3InverseZ.lean and Gowers1998R4Z.lean (Alexander Stephen Donahue, Apache-2.0). Exact source/olean hashes in receipt. The eponymous repository lookup returned HTTP 404, so no public commit or registry status is asserted for this local baseline. No new priority or publication claim.
AI-assisted derivation, code adaptation, computation, formalization and audit.

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
