# Partial slope selector: repeated-pair packing and adaptive Bohr repair obstruction

Analytic, no Lean or global 4c bound. Uses exact repeated-pair parameterization in Dot-4c-DFlow-SlopeSelector manifest c778dca3fae0174e327e4c914c48aa7f4f4120f9016989a7d9e34220f2274623 and elementary Bohr controls in Dot-4c-DFlow-AdaptiveBohr manifest b5f2052d2aec8c57595bbd5be3c8027f970e35f3a074cdfd0de9a1a8eb88021c.

Fix p≥5 prime, alpha!=0, a!=b. For each d in [1,K] with K≤p/10, u(d)=-alpha*d^2/(a-b), e(d)=ad-2alpha^2*d^3/(a-b). The exact repeated-pair witness has endpoint slopes a,a, midpoint slope b. Its low digits are u-d,u,u+d; high digit at each slope lambda is alpha*x^2+lambda*x mod p. If ordinary u in J=[K+1,p-1-K] (so all three low digits nonzero) and e in H=[0,floor(D/p)-1], p≤D<p^2, then the three cyclic positions form an actual positive-step AP with 1≤d+p*e≤D.

## 1. Vertex-disjoint witnesses

Since d ranges over positive integers <p/2, u(d) is injective in F_p. Also each polynomial u(d)+d or u(d)-d has degree two with nonzero leading coefficient, so each endpoint low digit occurs in at most two witnesses of either type. A vertex of slope a appears in at most four witnesses; each midpoint vertex of slope b in at most one. For T valid distinct d, greedy matching of these triple edges selects at least T/7 disjoint edges, since choosing an edge removes at most 1+3+3=7 edges. Thus every D-safe proper selection across slopes a,b must omit at least ceil(T/7) of their 2(p-1) possible vertices. For D comparable to p^2 the earlier uniform count implies T≥c*p for an absolute c>0 depending only on the lower ratio D/p^2 once p grows. Summing over all unordered slope pairs, each omitted vertex counted |S|-1 times, so |S|≥2 implies at least c*p*|S|/14 total omitted vertices. This is a constant-fraction requirement only and does not establish polynomial density loss or rule out general proper subfibers.

## 2. Common low mask transfer

Suppose the actual retained low sets U_a,U_b share U'. Define
F(u,d)=1_I(d)1_J(u) 1_U'(u-d)1_U'(u)1_U'(u+d).
Let L=sum_{u,d in F_p} F(u,d), exact ordinary low AP count in the restricted rectangle. Let G=||hat(1_U')||_1/p and R=2+ln p. The normalized L1 of the 2-dimensional transform of F is at most G^3 R^2 by the product convolution inequality: each linear pullback of a one-dimensional factor preserves its L1, since its frequency map is injective. The H mask has norm ≤R.

Expand F and H and substitute u(d),e(d). The complete degree≤3 phase C*u(d)+E*d+zeta*e(d) is constant iff C=E=zeta=0 (look at cubic, quadratic, then linear coefficients). Every nonconstant sum has magnitude ≤sqrt(2)*p^(3/4) by the exact differencing/Gauss argument in the slope parent theorem. The zero tuple contributes exactly L*|H|/p^2. Hence the actual restricted pair-witness count is at least
 L*|H|/p^2 - sqrt(2)*p^(3/4)*G^3*R^3.
Positivity forces an AP in the retained pair.

## 3. Arbitrarily adaptive translated Bohr masks on each slope

Take U_lambda=g(lambda)+Bohr(rho), possibly clipped to remove u=0, with fixed nonzero frequencies a_j, positive radii rho_j≤1/2, and arbitrary slope-dependent g. Set M=product ceil(8/rho_j). If |S|>M, two distinct slopes share a phase bin; their low sets both contain g0+Bohr(rho/2), except perhaps zero. Define U'=g0+Bohr(rho/2), before clipping; F's ordinary interval J ensures no zero low digits, so clipping does not affect the selected witnesses.

The Bohr(rho/8) W has |W|≥p/M by bin differences and at least K/(4M) distinct positive d≤K whenever K≥2M (same-bin pair count). Choose K=floor(min(p/(8M),p/10)); for p large, at least p/(2M) centers in g0+W survive J (excluded ≤2K+1), all three low positions inside U'. Thus L≥pK/(8M^2), and G≤R^r. If M=p^o(1), G=p^o(1), and p≤D^(4/7-epsilon) for fixed epsilon>0, the lower main term L*floor(D/p)/p^2≥D/p^(1+o(1)) eventually dominates p^(3/4+o(1)). Hence no such complete adaptive Bohr repair on more than M slopes can be safe. Its total density is then ≤ M/p=p^(-1+o(1)), yielding divergent normalized coefficient as D<p^2 grows.

This excludes broad adaptive low-complexity partial slope masks including shrinking or constant fractional retention. No claim about arbitrary partial slope selections, high-complexity U, a changing Bohr frequency family per slope, p>>D^(4/7), or nonquadratic selectors.
