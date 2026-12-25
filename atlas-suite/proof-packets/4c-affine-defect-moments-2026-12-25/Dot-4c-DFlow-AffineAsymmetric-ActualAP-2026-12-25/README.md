# Actual affine-coupled AP obstruction without symmetric Fourier phases

Analytic convolution energy lower bound + exact sector computation. Generalizes the symmetric actual-AP packet to arbitrary asymmetric B,U, subject to low spectral complexity. No Lean or global 4c claim.

Let p≥5 odd prime, alpha,kappa nonzero, B,U arbitrary nonempty subsets of F_p of sizes b,u and densities delta_B=b/p, delta_U=u/p. Retain
A={x=v p+l mod p²: b0=v-alpha l²∈B, r0=l-kappa b0∈U}.
This is actual affine-coupled partial selection U_b=U+kappa b, density delta_B delta_U. No residual-only compatibility assumption. Let G_B=||Bhat||_1/p, G_U=||Uhat||_1/p, R=2+ln p.

Choose integer K satisfying
2≤K≤min(D+1,p/10,b^6 u^6/[8 p^8 min(b,u)^3]),
K delta_B^6 delta_U^6 ≥ 4 sqrt(p) R G_B^3 G_U^3,
K delta_B^5 delta_U^5 >2.
Then A contains an actual ordinary no-wrap AP of positive step ≤K-1≤D.

## Weighted convolution AP lower bound with no Fourier phase assumption
Write X=kappa B, Y=U, F=1_X * 1_Y (unnormalized convolution). For h∈F_p let X_h={x∈X:x+h∈X}, Y_h similarly, rho(h)=|X_h||Y_h|, and F_h=1_Xh*1_Yh.
Every representation t=x+y with x∈X_h,y∈Y_h gives a representation of t,h+t,2h+t (shift neither, shift x only, shift both, respectively). Each map is injective on representing pairs. Therefore F(t),F(t+h),F(t+2h) are each ≥F_h(t), so summing over t,
sum_t F(t)F(t+h)F(t+2h) ≥ sum_t F_h(t)^3 ≥ rho(h)^3/p²
by Jensen (sum F_h=rho).
The functions |X_h|,|Y_h| are autocorrelations; each Fourier transform is nonnegative (squared absolute Fourier of its set indicator). Their pointwise product rho has nonnegative Fourier by the convolution formula for product transforms. Moreover
sum_h rho(h)=sum_t F(t)^2 ≥ (bu)^2/p
by additive energy identity and Cauchy.

Use triangular weights w(h)=(1-|h|/K)_+ on centered residues as in symmetric packet. They have sum K and nonnegative Fourier, normalized Fourier L1 exactly1. Therefore
sum_h w(h) rho(h) ≥ (K/p) sum_h rho(h) ≥ K b²u²/p².
Weighted Jensen (total weight K) gives
sum_h w(h) rho(h)^3 ≥ (sum_h w rho)^3/K² ≥ K b^6u^6/p^6.
Combining,
sum_{t,h} w(h)F(t)F(t+h)F(t+2h) ≥ K b^6u^6/p^8.
This is a completely nonnegative lower argument that works for arbitrary asymmetric X,Y, without positivity of Fhat itself. It also does not use any Roth theorem.

## Actual AP Fourier sectors, normalization and boundary
Use ordinary low midpoint l∈J=[K,p-1-K] and signed d with |d|<K; all three low positions l+i d are in range, fixed high v. Let b_i=b0-alpha i²d²-2alpha i l d, r_i=l+i d-kappa b_i for i=-1,0,1. The weighted actual count T sums product of six indicators over l,d,b0 with 1_J and w, counting d=0 (at most b u).
Expand six Fourier factors xi_i for B, eta_i for U; set s_i=xi_i-kappa eta_i. Sum over b0 forces sum_i s_i=0 and leaves normalization p^-5. Remaining phase in l,d:
-alpha(s_++s_-)d² +2alpha(s_--s_+) l d + linear terms in l,d.
Main sector all s_i=0 is exactly
p^-2 sum_{l,d}1_J(l) w(d) F(l-d)F(l)F(l+d),
because Fhat(eta)=Bhat(kappa eta) Uhat(eta), and three expansion normalization is p^-3. Full l,d sum lower bound above gives main ≥K b^6u^6/p^10. Removing 2K boundary midpoints costs ≤2K² min(b,u)^3/p² (since F≤min(b,u)), which is ≤one quarter of full main by hypothesis.

All other sectors after completing J,w have complete two-variable magnitude ≤p^(3/2): if ud coefficient nonzero, sum over l leaves one d, magnitude p; otherwise d² coefficient is nonzero (since p odd and sum s_i=0), l sum is zero or p and d complete quadratic sqrt(p). Normalized L1 of J ≤R and w=1. Sum absolute six frequency weights ≤(pG_B)^3(pG_U)^3. Hence total off-sector error after p^-5 normalization ≤p^(5/2) R G_B³G_U³ ≤one quarter of full main.
Therefore T≥K delta_B^6 delta_U^6 p²/2 >b u by K delta_B^5 delta_U^5>2. A nonzero d survives; reverse if negative to get actual positive step ≤D.

## Scope and spectral escape requirement
For growing D,p with D<p² and p≤D^(2-epsilon), fixed epsilon>0, suppose delta_B delta_U≥exp(-C sqrt(lnD)). Then each density p^-o since p>sqrt D. The boundary upper scale b^6 u^6/[8p^8 min(b,u)^3] is p^(1-o(1)). Choosing K=floor(min(D+1,p/10,this scale)) gives K≥p^(1/2+epsilon') for some fixed epsilon'>0. If G_B,G_U=p^o(1), all hypotheses eventually hold, so no finite coefficient within this ACTUAL affine-coupled architecture with low spectral masks. B and U need not be reflected, aligned, similar, or centrally symmetric. Unions of subpolynomially many ordinary intervals have normalized spectral L1=p^o by geometric-series bound.

More generally, if this architecture is D-safe while the density and boundary scale are as above, it must violate K delta_B^6 delta_U^6 ≥4 sqrt(p) R G_B³G_U³. Thus G_B G_U >[K delta_B^6 delta_U^6/(4 sqrt(p) R)]^(1/3). For p comparable to D, K=p^(1-o(1)), requiring G_B G_U≥p^(1/6-o(1)), at least one G≥p^(1/12-o(1)). This is a necessary spectral complexity threshold, not a sufficient construction. High-spectral masks may be random or structured; mere high G does not imply D-safe selection.

Remaining loopholes: arbitrary high-spectral B or U, non-affine g(b), label-specific pattern not translates of one U, huge primes p≫D². No actual AP conclusion is claimed in these cases or for all partial residual architectures.

Finite replay checks weighted convolution AP domination for every h and t on arbitrary asymmetric sets, additive energy identity, triangular weighted lower count with integer scaling, actual affine role membership, and a large closed-form nonvacuous full-mask parameter instance. The Fourier sector estimate is analytic, independent of finite fit.
