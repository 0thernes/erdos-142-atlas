# High-spectral complete multiplicative-coset repair of quadratic slope selectors

Analytic theorem with exact finite controls. This concerns actual proper cyclic APs; no Lean, global bound or achieved coefficient.

Fix prime p≥5 and alpha!=0. Let m≥2 divide p-1, psi a multiplicative character of exact order m. For each slope a in S retain all nonzero low digits u in one selected coset psi(u)=omega_a, where omega_a is an m-th root of unity, with high digit v=alpha*u^2+a*u mod p. The resulting density is exactly |S|*(p-1)/(m*p^2). The choices omega_a may depend arbitrarily on a.

For distinct a,b use the repeated endpoint slope a, midpoint b parameterization:
t=-alpha/(a-b), u=t*d^2, e=a*d+2*alpha*t*d^3,
valid for actual cyclic step d+p*e if d in I=[1,floor(p/10)], u in J=[ceil(p/4),floor(3p/4)], e in H=[0,floor(D/p)-1], with p≤D<p^2. All low digits u-d,u,u+d are nonzero, and the high digits form the correct cyclic AP, as established in preceding slope packet c778dca3fae0174e327e4c914c48aa7f4f4120f9016989a7d9e34220f2274623.

## 1. Character expansion and exceptional exponents

On the restricted rectangle expand the three exact coset indicators:
  1_{psi(u_i)=omega_i}=(1/m)sum_{k=0}^{m-1}(psi(u_i)/omega_i)^k.
Each has coefficient absolute sum one. Here u=t*d^2 and u+-d=d*(t*d+-1). Thus apart from a constant unit phase the product character is
  psi(d^(2k0+k_-+k_+) (td-1)^k_- (td+1)^k_+).
The three roots 0,1/t,-1/t are distinct because p≥5. Exponents may be reduced modulo m, with no change on the valid rectangle. This polynomial is an m-th power iff k_-=k_+=0 and 2k0=0 mod m. For m odd the only exceptional tuple is all zero. For m even the additional tuple is k0=m/2,k_-=k_+=0, giving constant factor chi(t)/epsilon_b, where chi=psi^(m/2) is the quadratic character and epsilon_b=omega_b^(m/2) in {+1,-1}.

Write T for the number of d meeting I,J,H (before coset filters). Hence the exceptional contribution is exactly T/m^3 for odd m, and T*(1+epsilon_b*chi(t))/m^3 for even m. In the incompatible even case the actual count is zero because the midpoint sign is always chi(t); no claim of positivity there.

## 2. Uniform complete nonexceptional bound by elementary differencing plus ordinary multiplicative Weil

Expand I,J,H by Fourier inversion. Their normalized L1 product is at most R^3, R=2+ln p. Each complete term is
  sum_d psi(F(d)) e_p(P(d)),
where P has degree ≤3, and F is a product over the three distinct roots with exponents 0..m-1, at least one nonzero. This reduction on d outside the valid rectangle is harmless because the three interval factors vanish there; use the reduced polynomial consistently before completion.

Three successive Cauchy-Schwarz/differencing steps give
 |E_d psi(F(d))e_p(P(d))|^8 ≤ E_{h in F_p^3} |E_d product_{w in {0,1}^3} (psi(F(d+w.h))e_p(P(d+w.h)))^{conj(w)}|,
with conjugation on alternating parity. The additive third difference is constant in d, even if P has degree<3. Exponents of multiplicative factors with conjugation are reversed modulo m.

Outside at most 576p^2 bad h, all translated roots arising from distinct w are distinct: every collision for distinct w is one nontrivial affine hyperplane, and the crude count (8*3)^2=576 suffices. Roots within a fixed w are distinct. Consequently after converting inverse characters to positive exponents, the product polynomial has degree ≤24(m-1) and at least one root exponent in {1,...,m-1}, hence is not an m-th power. No division at roots is necessary: each occurring root has nonzero exponent, both the original product and positive-exponent version vanish there. Ordinary multiplicative Weil bound gives absolute complete sum ≤24m sqrt(p). (For a nontrivial multiplicative character of order m and a polynomial not an m-th power, the standard bound by degree times sqrt(p) suffices; no mixed additive/multiplicative bound is assumed.) Bad h use bound p.

Therefore
 |S_complete|^8/p^8 ≤576/p+24m/sqrt(p) ≤600m/sqrt(p),
 |S_complete| ≤ 3*m^(1/8)*p^(15/16).
The standard ordinary multiplicative Weil theorem as stated in Mei-Chu Chang, Short character sums for composite moduli, section 1, is sufficient; author-hosted source: https://math.ucr.edu/~mcc/paper/Char06011.pdf . The above differencing is a separate elementary analytic derivation, not quoted from that paper.

Sum over nonexceptional coset frequency tuples with total absolute coefficients ≤1. Total error is bounded by 3*m^(1/8)*p^(15/16)*R^3. The previous pure additive completion gives
 T ≥ |I||J||H|/p^2 - sqrt(2)*p^(3/4)*R^3.
Thus positivity follows whenever T/m^3 > 3*m^(1/8)*p^(15/16)*R^3 in odd m, or for compatible midpoint sign in even m. It suffices that D/(p^(31/16)*m^(25/8)*R^3) tends to infinity. In particular m=p^o and p≤D^(16/31-epsilon) for fixed epsilon>0 imply positivity uniformly in a,b,alpha,coset choices. This includes the desired p comparable to sqrt(D) regime.

## 3. Exact label restriction under the positivity condition

For odd m, every pair of distinct slopes gives a witness, hence |S|≤1.
For even m, absence for every ordered pair a!=b requires epsilon_b*chi(-alpha/(a-b))=-1, i.e. chi(a-b)=-epsilon_b*chi(-alpha), constant over a for each fixed b.

If p=1 mod4, chi(-1)=1. Pairwise symmetry implies these constants agree for all b if |S|≥2. Therefore all ordered distinct pair differences have the same sign. Let A=1_S. The signed character correlation sum has absolute value |S|(|S|-1). Fourier transform of chi is zero at zero and has magnitude sqrt(p) elsewhere by the elementary quadratic Gauss identity (equivalently the convolution matrix norm is sqrt(p)). Parseval/Cauchy gives |S|(|S|-1)≤sqrt(p)|S|, hence |S|≤sqrt(p)+1. If p=3 mod4, chi(-1)=-1, and the constants attached to every pair must be opposite; among three labels this is impossible, so |S|≤2.

Consequently the complete adaptive coset architecture in the stated range has density at most (sqrt(p)+1)/p. Its normalized log loss diverges as p grows and D<p^2. This excludes high-spectral full cosets of subpolynomial index, not arbitrary proper subsets of cosets, unions of many cosets, or general low-position selections. A genuine construction would require correlated value removal beyond this mask library, or another scale regime.

A simple extension: if each slope contains at least one complete selected coset (possibly more), select one such coset arbitrarily. The same label bound applies. The total density of full coset unions is then at most |S|/p, still polynomial loss.
