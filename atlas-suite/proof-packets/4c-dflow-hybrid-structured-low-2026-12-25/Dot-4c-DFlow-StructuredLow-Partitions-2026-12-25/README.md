# Structured low-position selections across residual labels: two-dimensional Fourier obstructions

Analytic theorems with exact finite controls. This addresses proper quadratic partial fibers, not merely complete parents. Scope: shared low-position arithmetic progression segments (even label-dependent fragmented sets with few pieces), or a small common library of positive-density low spectral masks. Arbitrary high-complexity graph chunks remain open. No Lean claim, no global 4c bound, no sub-2 construction.

Let p≥5 odd prime, alpha≠0, and partial quadratic translated set P={(u+p v) mod p² : b=v-alpha u² mod p is an allowed residual label, and u∈U_b}. Density delta_P=|P|/p². Assume D<p² and P avoids every integer step 1..D. We do not require the U_b to be identical, to have low spectral complexity, or even to be nonempty; the two theorems impose their own independent structure.

## I. Shared ordinary AP segment, arbitrary label set B
Suppose a collection B of b distinct labels has a common retained low AP segment
U0={r+q i:0≤i<L}, ordinary integers in [0,p-1], step 1≤q<p, length L. Choose integer K≤min(D,floor(p/10),floor(qL/10)), K≥2q, L≥4. Let U be the central part of U0 excluding low endpoints within distance K, and I={q,2q,...,q floor(K/q)}. Then |I|=M≥K/(2q), |U|≥L-2ceil(K/q)≥L/2 for L≥4 and K≤qL/10 (small L check directly; K≥2q in fact implies L≥20). For u∈U,d∈I, both u±d stay in U0, and no wrap in the low digit occurs. For residual b0∈B, high v=alpha u²+b0 mod p stays fixed, and endpoint labels are b0-alpha d²±2alphaud.

Define T as count over u∈U,d∈I,b0∈B for which both endpoint labels are in B. This counts actual ordinary positive-step APs of P inside a common high-digit block. Expand endpoint indicators using Fourier convention hat F(xi)=sum_x F(x)e_p(-xi x), then sum b0. Exactly
T = p^(-2) sum_{xi,eta} Bhat(xi) Bhat(eta) Bhat(-xi-eta)
      sum_{d∈I} e_p(-alpha(xi+eta)d²)
      sum_{u∈U} e_p(2alpha d(xi-eta)u).
The zero pair contributes |U| M b³/p².

Diagonal xi=eta≠0: u sum =|U|, d sum is incomplete quadratic with nonzero leading coefficient -2alpha xi q² in progression parameter (q invertible). Its magnitude ≤H=sqrt(p)R, R=2+ln p, by ordinary interval completion; complete quadratic Gauss magnitude sqrt(p). Parseval and max|Bhat|≤b give total absolute diagonal error ≤ |U| H b²/p.

Off-diagonal xi≠eta: as d∈I varies, 2alpha d(xi-eta) visits distinct residues, so sum of absolute u transforms ≤||Uhat||_1≤pR because U is an ordinary arithmetic progression of invertible step q (Fourier transform is an interval transform under frequency permutation and phase shift). The same interval L1 bound follows from geometric sum ≤p/(2|centered frequency|) at nonzero frequencies. For each xi, sum_eta |Bhat(eta) Bhat(-xi-eta)|≤p b by Cauchy and Parseval, while sum_xi |Bhat(xi)|≤p sqrt(b), hence the triple absolute Fourier sum ≤p² b^(3/2). Total off-diagonal error ≤p R b^(3/2).

Therefore
T ≥ |U| M b³/p² - |U| H b²/p - p R b^(3/2).
Also repeated-label tuples contribute ≤3b²: the d² value is determined by the ordered residual triple and injective on d≤p/10, the low midpoint is uniquely determined by their difference, and high midpoint fixed. Thus the same lower bound minus 3b² gives actual all-distinct-label AP count. In particular, if the right side for T is positive, the given shared segment and label family cannot be D-safe, regardless of whether repeated labels are already forbidden.

For a fixed congruence assignment h(b)∈{0,...,q-1}, where U_b contains the ENTIRE ordinary class u≡h(b) modq, choose the largest label group B_c. It has at least |B|/q labels sharing one AP segment of length ≥floor(p/q). This applies even when h is arbitrary nonlinear in b and label set B has arbitrary Fourier complexity. For q=p^o(1), b/p=p^(-o(1)), D<p² and p≤D^(2-epsilon), choose K=min(D,p/10,qL/10) rounded down. Then K≥p^(1/2+kappa) for some fixed kappa>0 eventually (because qL≥p^(1-o(1))), |U|=p^(1-o(1)), M=p^(1/2+kappa-o(1)), and b=p^(1-o(1)). Both error/main ratios vanish:
diagonal ≤H/(M b/p),
offdiag ≤p³ R/(|U| M b^(3/2)).
The repeated term is negligible too. This gives a polynomial-complexity congruence-color obstruction, not a theorem about all graph colorings.

## II. Label-dependent uneven AP fragmentation
Suppose for each label b, U_b is a union of at most J ordinary AP segments of positive steps ≤Q, not necessarily disjoint, with J,Q=p^o(1), and arbitrary nonlinear b-dependence or uneven sizes. If delta_P≥exp(-C sqrt(ln D)) along growing D,p with D<p² and p≤D^(2-epsilon), then delta_P=p^(-o(1)). At least delta_P p/2 labels have |U_b|≥delta_P p/2: the smaller fibers account for at most half the total occupied sites, and each larger label has at most p sites. Each such label has a constituent AP segment of length at least delta_P p/(2J).

Put L=floor(delta_P p/(8J)), which is p^(1-o(1)). For each step q≤Q and residue c<q, index the ordinary q-progression of low digits by consecutive integers, and partition that index list into full blocks of L sites plus a possible short last block. Any constituent segment with ≥4L sites contains a complete aligned block of L sites (remove partial first and last blocks, at most 2L sites). The total possible aligned full blocks over all q,c is ≤Q²(p/L+1)=p^o(1) (crude bound sufficient). Assign each large label one contained block. Pigeonhole a collection B' of p^(1-o(1)) labels sharing the identical ordinary AP segment of length L and step q≤Q. Apply Theorem I with K=floor(min(D,p/10,qL/10)). All asymptotic conditions hold and actual short APs exist. Contradiction.

Thus in this prime/cutoff regime any hypothetical finite-coefficient quadratic partial-fiber family must violate the subpolynomial AP-fragmentation/step-complexity assumption. Merely choosing irregular per-label intervals, bounded congruence colors, or polynomial-log many ordinary AP pieces of bounded steps cannot suffice. This statement concerns actual label-dependent partial selection and is not a complete-cell theorem.

## III. Common-library positive-density low spectral masks
Separate generalization: suppose each U_b is a set from a library of p^o(1) low subsets, all with density at least a fixed c>0 and uniform normalized Fourier L1 bound G_U=p^o(1). Then any residual label group density p^-o has a subcollection B' of density p^-o sharing one actual U. Fix K=floor(min(D,c p/10)), I=[1,K], J=[K,p-1-K]. For u∈J and d∈I there is no ordinary low wrap. Count T with u-d,u,u+d∈U and all three residual labels in B' (density delta=b/p). The same B expansions as in I now insert 1_U(u-d)1_U(u)1_U(u+d) before the double sum. At xi=eta=0 its exact main term is b³/p² times the number of ordinary low APs with u∈J,d∈I all in U.

For clarity this number is ≥c1 p K for large K, c1>0 depending only on the fixed c. Indeed U∩J has at least c p-2K≥4cp/5 vertices. Partition J into complete ordinary blocks of length L=floor(cK/4) plus a tail (<L); the tail loses at most c p/40. At least a positive fraction (depending on c) of full blocks have density ≥c/2 by averaging. For a block of length L and set S of density ≥c/2 choose fixed integer t with r3(t)<ct/8, available by Roth's theorem. For each 1≤e≤floor(cL/(16t)), length-t progressions of step e and all possible starts in the block have total S incidences ≥t(|S|-2te)≥ctL/4, by counting interior S vertices in all t positions. If g such progressions contain a 3AP then total incidences ≤r3(t)L+t g, forcing g≥cL/8. Across Omega_c(L) values e, at least Omega_c(L²) progressions contain a 3AP. A given 3AP lies in at most t² of these progressions: its step must be k e for 1≤k≤floor((t-1)/2), and its first position is one of t values. Thus Omega_c(L²) distinct ordinary APs occur in each dense block. Sum over Omega_c(p/L) dense blocks to obtain Omega_c(pK), with every midpoint in J and every d≤K. This is a fixed-density statement only; no quantitative shrinking-density Roth assumption is used.

Expand the three U factors and the indicators of J,I by Fourier inversion. Their normalized L1 product is ≤G_U³ R², where R=2+ln p. For a fixed B frequency pair xi,eta and all U/interval frequency shifts, the resulting complete two-variable sum has exponent of form
- alpha(xi+eta)d² + 2alpha(xi-eta)ud + C u + E d
with C,E arbitrary field elements from linear shifts. If xi!=eta, summing over u leaves exactly one d and magnitude p. If xi=eta!=0, the u sum is either zero or p, and the remaining complete d sum is a nondegenerate quadratic, magnitude sqrt(p). Thus the restricted double sum is ≤p G_U³R² or p^(3/2)G_U³R² respectively. Summing the three B Fourier coefficients with the earlier Cauchy/Parseval bounds gives total error at most
p G_U³ R² b^(3/2) + sqrt(p) G_U³ R² b².
With delta=b/p=p^-o, G_U=p^o, this is p^(5/2+o(1)). Main is Omega_c(K delta³ p²)=p^(2+1/2+epsilon'-o(1)) when K≥p^(1/2+epsilon') (as under p≤D^(2-epsilon), D<p²). Repeated triples cost at most 3b² as before. Hence actual all-distinct short APs exist. This common-library theorem assumes fixed density c>0, not shrinking c.

## Scope and remaining loopholes
The proofs exclude broad structured partial label architectures in the same prime/cutoff range as the earlier quadratic full-fiber theorem. They do not constrain arbitrary per-label low sets with no long ordinary AP segments, a huge library of unique high-spectral masks, p much larger than D², other f, or nonquadratic correlated phases. A successful fixed-C graph-chunk construction would have to use such genuinely fragmented or high-complexity low selections, rather than simple congruence/interval/short-list low masks. No improved coefficient or universal upper bound is claimed.

Exact replay checks shared progression no-wrap identities, quantization/pigeonhole with label-dependent segment starts, complete two-variable exponent distributions, and fixed finite Varnavides incidence multiplicity controls. The actual asymptotic proof uses standard Roth qualitative theorem only for the fixed-density common-library case; the AP-segment theorem is elementary Fourier and does not invoke shrinking-density Roth estimates.
