# Actual short APs for nonlinear fixed-degree low translations

Analytic elementary Weyl bound and exact finite controls. This is an actual partial-array AP theorem, not a residual-only sufficient certificate. No Lean claim, no general nonlinear/4c bound.

Let fixed integer n≥2, odd prime p>n and alpha≠0 in F_p. Let g be any polynomial over F_p of degree exactly n (coefficients may vary with p), and B,U arbitrary nonempty subsets with densities delta_B,delta_U. Retain encoded points
A={l+p v modp² : b0=v-alpha l²∈B, r0=l-g(b0)∈U}.
Thus low sets are U_b=U+g(b), arbitrary fragmented translates of one pattern; density delta_A=delta_B delta_U. Define G_B=||Bhat||_1/p, G_U=||Uhat||_1/p, R=2+ln p, epsilon_n=2^(1-n). The theorem below excludes low-spectral choices, not arbitrary high-spectral sets.

Choose K≤min(D,p/10), J=[K,p-1-K], I=[1,K]. For ordinary low midpoint l∈J, step d∈I and arbitrary midpoint residual b, high digit v=alpha l²+b stays fixed at both endpoints l±d. Let h0=0, h_-=-alpha d²+2alpha ld, h_+=-alpha d²-2alpha ld, and b_i=b+h_i, r_i=l+i d-g(b_i). Then membership of all three encoded points is exactly product_i B(b_i) U(r_i). Let T be sum of this product over l∈J,d∈I,b∈F_p. It counts only actual ordinary no-wrap positive-step APs (d=0 absent), so D-safety implies T=0.

## Six-factor Fourier expansion
Expand the six indicators with frequencies xi_i for B and eta_i for U using unnormalized Fourier and p^-6 factor. The exponent in b is
P(b)=sum_i xi_i (b+h_i) + sum_i eta_i(l+i d) - sum_i eta_i g(b+h_i).
For all frequencies zero, the contribution is exactly |J|K p (delta_B delta_U)^3, at least (p²K/2)(delta_B delta_U)^3. Bound every other sector absolutely as follows.

## Nonlinear-frequency sector: eta not all zero
Let g_n!=0 be leading coefficient, and write E=sum eta_i.

If E!=0 then P has degree n with nonzero leading coefficient -g_n E for every l,d. The elementary complete degree-n bound (prior monomial packet) is ≤2 p^(1-epsilon_n): quadratic base sqrt p, repeated differencing recursion C_n=sqrt(1+C_(n-1))≤2, p>n ensures leading difference coefficient nonzero.

If E=0, the coefficient of b^(n-1) is -n g_n sum_i eta_i h_i when n≥3. For n=2 the extra B linear coefficient sum xi_i is added. Here
sum eta_i h_i=-alpha(eta_-+eta_+)d² +2alpha(eta_- - eta_+)ld.
For eta_-!=eta_+, every d!=0 gives at most one low midpoint l where the displayed coefficient vanishes. For eta_-=eta_+=eta, E=0 and eta not all zero imply eta!=0 (p odd). In degree n≥3 the coefficient is then nonzero for every d!=0. In degree n=2 it is a nonzero quadratic polynomial in d plus constant sum xi_i, hence vanishes for at most two d residues, allowing at most 2p exceptional l,d pairs. Thus in all cases at most K+2p exceptional pairs. Outside exceptions the degree is n-1, complete sum ≤2 p^(1-epsilon_n) (degree1 nonconstant has complete sum0). On exceptional pairs use trivial p. Consequently for every nonlinear frequency tuple, the sum over (l,d,b) has magnitude ≤2K p^(2-epsilon_n)+(K+2p)p. Sum absolute six Fourier weights, bounded by p^6 G_B³ G_U³. Including normalization p^-6 gives error
E_n ≤ [2K p^(2-epsilon_n)+(K+2p)p] G_B³G_U³.
No interval completion needed for this sector, and coefficients g_n may vary arbitrarily provided nonzero.

## Linear residual sector: eta all zero, xi not all zero
Now U factors contribute |U|³. Sum over b forces sum_i xi_i=0 and gives factor p. Remaining phase
-alpha(xi_++xi_-)d²+2alpha(xi_--xi_+)ld.
Complete the ordinary indicators of J,I (normalized Fourier L1 ≤R each), adding arbitrary linear shifts. For xi_-!=xi_+, summing l leaves exactly one d, complete magnitude p. If equal nonzero, d² coefficient nonzero since p odd, l sum either 0 or p, and quadratic d sum sqrt p. All other zero coefficient possibilities would force xi all zero, excluded. Thus restricted l,d sum ≤p^(3/2)R². Sum absolute B coefficients ≤p³G_B³, with normalization p^-5 after b sum, and factor |U|³. Error
E_lin ≤ p^(5/2)R² G_B³ delta_U³.

## Exact sufficient AP condition and asymptotic regime
If
(p² K/2)(delta_B delta_U)^3 > E_n + E_lin,
then T>0, i.e. an ACTUAL no-wrap AP of positive step ≤D exists. This condition is completely independent of residual-only compatibility gates and of Fourier phase signs. No optional d=0 subtraction needed.

For growing D,p with D<p², p≤D^(2-eta) fixed eta>0, actual density delta_B delta_U≥exp(-C sqrt(lnD)) and G_B,G_U=p^o(1), we have p>sqrt(D), both densities p^-o, and K=floor(min(D,p/10)) ≥p^(1/2+c) for fixed c>0 eventually. Relative to main, E_n vanishes because fixed n gives epsilon_n>0 and K grows polynomially, while E_lin/main ≤O(sqrt(p) R² G_B³/(K delta_B³))→0. Hence no D-safe family of this fixed nonlinear polynomial low-translation architecture with low spectral masks can achieve a finite square-root-log coefficient. The result is uniform in nonzero leading coefficient and lower polynomial coefficients.

Remaining loopholes: high spectral B or U (random masks are not automatically useful), unbounded selector degree growing with p, arbitrary non-polynomial/non-translate per-label choices, huge p≫D², and different high translation f. This does NOT establish any result for general arbitrary partial arrays or arbitrary fixed b-dependent chunk selection.

Finite replay checks exact actual membership identities, binomial phase coefficients, leading-degree cases, exceptional pair counts for fixed frequencies (including equal-frequency roots), and a large full-mask nonvacuous parameter check. Numerical Fourier estimates are not used in the proof.
