# Complementary translated low-fiber gate and its general residual-only obstruction

Analytic sufficient nonlocal construction gate, universal (within this certificate) obstruction by translate intersection, and exact finite controls. No Lean claim, no new coefficient, no obstruction to arbitrary actual partial fibers.

Let p≥5 odd prime, D<p, alpha≠0, residual labels B⊂F_p, low pattern U⊂F_p, and arbitrary shift function g:B→F_p. Define actual partial translated fibers
A={u+p v modp² : b=v-alpha u² modp lies in B, u-g(b)∈U}.
Each label has exactly |U| retained low sites, so periodic density delta=|B||U|/p². The low pattern is allowed to be arbitrarily fragmented and the shift g arbitrary nonlinear.

Write Delta(X)=X+X-2X (2X is dilation {2x}, not X+X).
For any actual integer-periodic AP of step d∈[1,D], low digits form a modular AP. In ordinary representatives, c=(u_-+u_+-2u_0)/p∈{-1,0,1}; high-digit second difference modulo p is -c because the encoded values form an AP modulo p². Hence
Delta(b) = b_-+b_+-2b_0 = -c-2alpha d² modp.
For the retained low values r_i=u_i-g(b_i)∈U, modular second difference is
Delta(r)= -Delta(g(b)) modp.
These identities are exact even when low or high digits wrap; the high relation is modulo p. Put T_D={-2alpha d²-c:1≤d≤D,c=-1,0,1}.

## Sufficient compatibility gate
If for every ordered triple of labels in B with Delta(b)∈T_D one has -Delta(g(b)) notin Delta(U), then A is D-safe. If the condition is imposed only for all-distinct labels, it suffices after an independent partial repair that deletes every repeated-label short AP. A zero term in T_D cannot be ignored: all-equal labels give zero differences on both sides, making the complete gate impossible when 0∈T_D and B,U nonempty. For p≡1 mod4 choosing -2alpha QR to be the nonresidue coset ensures 0 notin T_D for D<p, because ±1 are residues and d nonzero. For p≡3 mod4 and full d range this avoidance is not available.

In the linear case g(b)=kappa b with kappa≠0, the sufficient condition is the complementary difference-set criterion
T_D ∩ Delta(B) ∩ (-kappa^(-1) Delta(U)) = empty.
This permits both B and U separately to admit many forbidden difference values, provided they do not overlap in this complementary relation. It is a nonlocal partial-fiber mechanism, not a product of independent ordinary digit alphabets.

## General polynomial obstruction to the residual-only certificate
Put K=min(D,floor((p-1)/3)), M=floor((K+1)/2), and S={-2alpha d²:odd d≤K}. The earlier short-step quadratic packet proves max_nonzero |hat 1_S|≤H=sqrt(p)(2+ln p), and:
(i) if J-J avoids S then |J|/p≤H/M;
(ii) if no all-distinct triple from J has Delta in S then |J|/p≤(H+3)/M.
Both follow by the elementary incomplete Gauss and Fourier incidence argument, the latter bounding repeated triples by 3|J|².

Choose shift t maximizing the size of J={b∈B:g(b)∈t-U}. Each label belongs to exactly |U| of the p translates t, hence some J has |J|≥|B||U|/p. This needs no injectivity or algebraic structure of g. Any label triple in J has g(b_i)=t-u_i' with u_i'∈U, so -Delta(g(b))=Delta(u')∈Delta(U). Therefore the complete compatibility gate forces J-J to avoid S (take two of the labels equal); the distinct-only gate forces J to have no all-distinct triple with Delta∈S. In either case the product density obeys
delta=|B||U|/p²≤|J|/p ≤ (H+3)/M
(or H/M for complete gate).
Thus for p≤D^(2-epsilon), D<p, the certificate incurs polynomial density decay in D, even for arbitrarily fragmented U,B and arbitrary nonlinear g. A subsequent repeated-label repair only decreases density further. This is an impossibility for this SUFFICIENT residual-only certificate, NOT for actual translated partial fibers: an algebraically compatible residual triple may still lack the specific low positions dictated by its actual step d and midpoint. That distinction is the remaining loophole. Huge p>>D² is outside the nontrivial range.

## Independent interval-product obstruction
For completeness take g(b)=kappa b, B,U ordinary or circular intervals of lengths b,u. Delta(B),Delta(U) contain centered residue intervals I_b,I_u of radii floor((b-1)/2),floor((u-1)/2) (translation does not alter Delta). Define F(s)=1_Ib(s)1_Iu(-kappa s).
To lower bound |F|, take the integers x=0,...,floor((b-1)/2) and partition the residues -kappa x into consecutive bins of at most floor((u-1)/2)+1 sites. One bin has at least (floor((b-1)/2)+1)(floor((u-1)/2)+1)/(2p)≥bu/(8p) points. Subtract a fixed x in this bin from the others, obtaining distinct s in F. Therefore |F|≥bu/(8p).

For K'=min(D,floor(p/3)), the count sum_{d=1}^K' F(-2alpha d²) has Fourier main term K'|F|/p≥K' bu/(8p²). The product transform L1 bound is ||Fhat||_1 ≤ ||I_bhat||_1||I_uhat||_1/p ≤ p(2+ln p)², since multiplication by nonzero kappa permutes frequencies. Incomplete quadratic bound H yields error ≤sqrt(p)(2+ln p)^3. Thus if K' bu/(8p²)>sqrt(p)(2+ln p)^3, some d hits both centered intervals and the complementary gate fails (c=0 suffices). This proves the interval obstruction directly and is consistent with the stronger arbitrary-g translate-intersection theorem.

## Explicit small complementary construction
Take p=101, D=100, choose alpha=1 if -2 is a nonresidue (as verified), B=U={0,1,2,3,4}, and choose kappa inverse of 11 modulo101. Delta(B),Delta(U) are the residues -8..8. The scaled set -11 Delta(U) meets Delta(B) only at zero: smallest nonzero absolute ordinary product is11, largest88<101-8. Since -2 QR is the nonresidue class for this prime, T_D avoids zero. The compatibility gate gives a valid period-10201 word of size25, verified directly below. This is a positive nonlocal complementary example, but density25/10201 is very weak and not a beta3 record. General mixed-radix intervals of lengths b,u with scaling kappa^-1≥2b+1 and 2(2b+1)(u-1)<p-2(b-1) likewise meet only at zero, so product size is O(p), polynomial loss. No extrapolation to a good asymptotic coefficient is claimed.

Finite replay checks exact wrapped residual identities, translate-intersection averaging for arbitrary nonlinear shift functions, interval intersection lower count, and the explicit periodic word. The Fourier bounds are analytic from the earlier packet.
