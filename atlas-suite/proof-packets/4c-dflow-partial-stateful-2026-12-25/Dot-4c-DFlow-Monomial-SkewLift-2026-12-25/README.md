# Fixed-degree monomial translated fibers: common short-step obstruction

Analytic theorem, elementary differencing, exact finite controls. This unifies quadratic and cubic mechanisms and extends to fixed homogeneous powers. No Lean claim, no general polynomial or partial-fiber theorem, no new coefficient.

Let integer ell≥2 be fixed, p>ell odd prime, alpha≠0 in F_p, B⊂F_p, and A={u+p v mod p²: v-alpha u^ell∈B} with identical full translated residual fibers. Assume D-step avoidance. Density delta=|B|/p. Put eta=2^(1-ell), gamma=1-eta.

## Elementary complete monomial-frequency bound
For any polynomial P over F_p of degree n with 2≤n≤ell and nonzero leading coefficient,
|sum_x e_p(P(x))| ≤ 2 p^(1-2^(1-n)).
For n=2 the exact complete Gauss magnitude is sqrt(p). For n≥3, square the sum and shift h; when h!=0, P(x+h)-P(x) has degree n-1 with leading coefficient n h a_n!=0 since p>ell. If the preceding bound holds with constant C_(n-1)≤2, then
|G_n|² ≤ p+(p-1) C_(n-1) p^(1-2^(2-n)) ≤(1+C_(n-1))p^(2-2^(2-n)).
Hence C_n=sqrt(1+C_(n-1))≤2, with C_2=1. The interval Fourier L1 estimate p(2+ln p) follows by geometric sum p/(2|frequency|) at centered nonzero frequencies. Consequently a complete polynomial sum restricted to one ordinary interval has magnitude ≤2 p^gamma (2+ln p); two interval restrictions, including one on t x, cost ≤2 p^gamma (2+ln p)² by Fourier completion, which changes only linear terms.

## Even exponent: all sufficiently large primes
Assume ell even and p does not divide 3^ell-1 (the exact finite prime exclusion for this route). Put K=min(D,floor((p-1)/3)), M=floor((K+1)/2), and C=alpha(1-3^ell)/2^ell !=0. For odd 1≤d≤K choose ordinary low midpoint u=(p-d)/2, with u±d in the low interval. Since ell even, f(u+d)=f(u). Also f(u)-f(u-d)=C d^ell modulo p. The same-high-digit progression with step d therefore has residual labels b+Cd^ell,b,b. A valid B-B avoids all these differences. Define weighted W(z)=number of odd d in [1,K] with Cd^ell=z; mass M. No distinct-power assumption is needed. Its nonzero Fourier magnitude is bounded by 2 p^gamma(2+ln p) by writing d=2n+1 and completing one interval. The zero weighted difference incidence, Fourier inversion and Parseval yield
delta ≤ min(1, 2 p^gamma(2+ln p)/M).

## Root-of-unity route: any exponent with an appropriate divisor
Let h>2 divide ell, with p≡1 mod h. Choose primitive h-th root zeta∈F_p. Put t=(zeta-1)^(-1), C=alpha[t^ell-(t-1)^ell]. Its nonvanishing is guaranteed by excluding primes dividing the explicitly defined nonzero integer
R_ell = Res_X((X^ell-1)/(X-1), (2-X)^ell-1).
Indeed the only common complex root of X^ell-1 and (2-X)^ell-1 is 1 (two unit circles tangent at 1), which is not a root of the first quotient. Their resultant is a nonzero integer; modulo any p not dividing it, no common root exists. If C=0 then zeta^ell=(2-zeta)^ell=1 and zeta!=1, a contradiction. No claim is made for the finitely excluded primes.

Choose K=min(D,floor(p/10)), J=[K,p-1-K]. For d∈[1,K] with ordinary low midpoint u=td modp in J, u±d stay inside the low interval, u+d=zeta u modp, and residual labels at the actual same-high-digit short step are b+Cd^ell,b,b. Thus B-B avoids each eligible Cd^ell.

### Lattice lower count
Let g=phi(h)≥2, and use the homogeneous cyclotomic form
Q_h(d,u)=u^g Phi_h(1+d/u)=product_{zeta' primitive h}((u+d)-zeta' u).
It is an integer homogeneous polynomial, defined at u=0 by d^g. It is nonzero on every nonzero real pair because no primitive h-th root is real for h>2. For (d,u) in Lambda={u≡td modp} the form is zero modp (primitive zeta is a root of Phi_h modulo p, since p not dividing h). Hence any nonzero integer lattice vector has |Q_h|≥p. Every factor is bounded by |d|+2|u|≤sqrt(5)||(d,u)||, giving shortest length lambda≥p^(1/g)/sqrt(5). Determinant p lattice has lambda≤2sqrt(p) by elementary pigeonholing. A shortest vector is primitive and extends to a lattice basis; reduce second basis vector's parallel component to ≤lambda/2, perpendicular component p/lambda. Fundamental cell diameter ≤1.5lambda+p/lambda ≤6 p^(1-1/g).

For the half-integer rectangle of side lengths K,p-2K, the inner rectangle inset by this diameter on each side is covered by cells anchored at lattice points in the original rectangle. Thus eligible count N satisfies
Np ≥ (K-12p^(1-1/g))_+ (p-2K-12p^(1-1/g))_+.
If 24p^(1-1/g)≤K≤p/10, this yields N≥K/4. (The second factor is at least p/2.)

### Weighted Fourier incidence
Define W(z)=number of eligible d giving Cd^ell=z. Its nonzero Fourier transform is an incomplete degree-ell sum over d∈[1,K], td∈J, with nonzero leading coefficient. The double interval completion bound above gives max_nonzero |hat W|≤2 p^gamma (2+ln p)². The zero weighted difference incidence and Parseval then give
delta ≤ min(1,8 p^gamma(2+ln p)²/K)
when the eligible-count condition holds. Again W may have multiplicity; no assumption of injectivity of powers is made.

## Polynomial regime and compatibility
For either route, assume D<p² (necessary for any nonempty periodic word) and p≤D^(1/gamma-epsilon) for fixed epsilon>0. Then p>sqrt(D). In the comparable or smaller p regime K or M is a constant fraction of p, giving density polynomial in p and hence D. If D is smaller than p by a sufficiently large factor, K or M is a constant fraction of D, and p^gamma/D ≤D^(-gamma epsilon). Logarithmic factors do not affect polynomial decay. The cyclotomic count threshold is compatible: gamma≥1-1/phi(h) because phi(h)≤ell≤2^(ell-1) for ell≥3. Thus p^gamma/K→0 in the intermediate regime, and K≈p in the comparable regime. All assertions are along growing D,p subject to the exact prime and degree assumptions. This rules out a finite square-root-log coefficient for these fixed monomial complete-fiber architectures in the stated range, not for arbitrary polynomial/nonlinear f, partial fibers, unbounded ell with varying constants, prime classes lacking the needed root, or p far larger than the indicated cutoff scale.

Finite replay checks even pair identities, root-of-unity pair identities, exact integer resultants for sampled degrees, homogeneous cyclotomic congruences and coefficient bounds, and repeated differencing leading coefficients. No numerical estimate substitutes for the analytic proof.
