# 4c: integer Euclidean-shell barrier and the Gamma route
Analytic research note, 25 Dec 2026. No priority claim. Not an end-to-end Lean proof.

## Main result (sharp in this specific family)
Let d>=2, integer digit widths m_i>=2, integer radices b_i>=2m_i-1 for 1<=i<d, and b_d>=m_d (leading radix need not be guarded). Let N=product b_i, P=product m_i. Embed the digit box into [0,N-1] by x↦sum x_i product_{j<i} b_j. A single ordinary unweighted Euclidean shell S consists of x with sum x_i^2=s. It is 3AP-free after embedding: digitwise midpoint equality follows successively mod b_i because each lower digit difference x_i+y_i-2z_i has absolute value <=2(m_i-1)<b_i. The final digit equality follows by division, and strict convexity forces x=y=z. We permit any nonempty subset of a shell. Let K denote its cardinality. Define H=ln N,L=ln(N/K),F=ln(N/P), and X1>=X2 the logarithms of the largest two widths. Along any sequence of such shells with N→∞, liminf L/sqrt(H) >= 2 sqrt(2 ln 2). In binary units the sharp coefficient is 2 sqrt(2)=2.82842712474619..., which is worse than the cited 4c candidates near 2.50533. Those constructions are outside this class; no global lower bound is inferred.

## Proof
Fix any all-but-two coordinates, choosing the two largest widths M1,M2. The unfixed digits satisfy u²+v²=t, 0<=t<=2(M1-1)^2. For t=0 one choice; for t>0 the classical sum-of-two-squares count r2(t)=4 sum_{k|t} chi_4(k) <=4 tau(t), counting ordered signed representations in Z². For every eta>0 there is C_eta such that tau(t)<=C_eta t^eta. Elementary proof: tau(t)=product(e_p+1). For p>=2^(1/eta), e+1<=2^e<=p^(eta e); for finitely many smaller p, bound (e+1)p^(-eta e) by the convergent sum (1-p^-eta)^-2. Choose eta=epsilon/2. Then the pair fiber is at most some B_epsilon M1^epsilon (t=0 included) for 0<epsilon<1. Consequently
K M1 M2 <= B_epsilon M1^epsilon P,
L >= F+(1-epsilon)X1+X2-ln B_epsilon >= F+(2-epsilon)X2-ln B_epsilon.
Deleting just the largest digit gives an injective map on the shell because its nonnegative square is uniquely determined by the others; hence X1<=L-F<=L, F<=L.

Fix T>=2. Put c_T=ln(2-1/T), c0=ln(3/2), k=# of guarded digits with m_i>=T. Their contributions to F each >=c_T, so F>=k c_T. Every guarded digit contributes >=c0, so the number of small guarded digits is <=F/c0. After removing one largest digit, the number of remaining large digits is <=k: if the largest is leading this is immediate; if the largest is guarded and large, one of k was removed, leaving at most k-1 plus the leading digit. If no width >=T, the remaining large count is zero. The small digits contribute at most (F/c0+1) ln T. Thus
H = F+sum_i ln m_i <= F+X1+k X2+(F/c0+1)ln T <= 2L+k X2+(L/c0+1)ln T.
If the liminf L/sqrt(H) is infinite the claim is trivial; otherwise restrict to a subsequence attaining a finite liminf, on which L=O(sqrt H). Then k X2/H>=1-o(1), for each fixed T. By AM-GM,
L+ln B_epsilon >= c_T k+(2-epsilon)X2 >= 2 sqrt(c_T(2-epsilon)k X2).
Divide by sqrt H, take the liminf along the subsequence, then T→∞ and epsilon↓0. This proves the wall, including bounded widths or bounded dimensions (no presupposed growth of either). In particular, if widths are bounded then H=O(F+1) and L/sqrt H→∞, and if d is bounded then H<=F+d X1<= (d+1)L, again diverging. For d=1 any single shell contains at most one point, giving L=H. The exact coefficient is asymptotic: some finite ratios are below 2sqrt2; this is NOT a finite all-N inequality.

Sharpness within this class: take d=2k, m_i=m=2^k, b_i=2m−1 all i (including leading), N=b^d. There are at most d(m−1)^2+1 integer shell scores, so a largest shell has K>=m^d/[d(m−1)^2+1]. Thus L<=d ln(b/m)+ln(d(m−1)^2+1), while H=d ln b. Since ln m=k ln 2, this upper ratio tends to 2sqrt(2 ln 2); coupled with the wall it gives equality for the optimized family. Binary conversion: (log_2(N/K))/sqrt(log_2 N)=L/sqrt(H ln 2). This reproduces the known classical Behrend leading constant, now as a rigidity statement for the specified mixed-width single-shell class. No novelty claim.

## Gamma interpretation
Volume of a d-dimensional ball of radius R is kappa_d R^d, kappa_d=pi^(d/2)/Gamma(d/2+1), and kappa_d=(2 pi/d)kappa_{d-2} (kappa_0=1,kappa_1=2). Thus gamma arguments are integers or half-integers, not pi+1. For fixed numerical gamma factor, its log is O(1), so it cannot change a sqrt(log N) coefficient. A factor to the d-th power could matter if genuinely realized by the geometry, but exact sphere-volume improvements cannot breach the above counting wall within this class. Stirling gives kappa_d=(2pi e/d)^(d/2)(pi d)^(-1/2)(1+O(1/d)); improving remainder precision concerns lower-order log loss. A full ball may extend outside the carry-free digit box; its un-clipped volume is not a valid count of admissible digit points. Elkin-type annuli, multiple shells, nonseparable scores, different carry/transfer rules and coupled towers are not covered by the theorem. These are precisely real ways to pursue leading improvements.

## Audit and reproducibility
Run python -X utf8 verify.py in this directory. Independent integer sieve evaluated r2(n)=4 sum chi_4(d) and r2(n)<=4 tau(n) for every 1<=n<=72,962; 1,278 mixed-width families, 131,705 nonempty shells, 395,115 exact fiber inequality checks; 117 heterogeneous explicit embeddings, 19,930 distinct endpoint tests. result.json records exact counters; 70-digit Decimal evaluations illustrate the asymptotic constant, not proof. Analytic theorem depends on the standard r2 formula (source below); no fresh Lean kernel or global 4c closure is claimed.

Sources:
* UC San Diego algebra lecture notes, Theorem 4.6, Gaussian integer factorization and r2 formula: https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Spring/104C/l_4.pdf
* NIST DLMF 5.11, Stirling expansion: https://dlmf.nist.gov/5.11
* Michael Elkin, "An improved construction of progression-free sets", arXiv:0801.4310 (known classical leading exponent and improved log prefactor): https://arxiv.org/abs/0801.4310
* Prior separate research note (not included here) has weaker but broader arbitrary-injective-coordinate-score wall, 2sqrt(ln(3/2)) natural, not superseded outside this unweighted Euclidean class.

## Supplement: ℓ_p Gamma bodies and the integer-score obstruction
For real p>0, the ℓ_p unit sublevel body's volume is
V_{p,d} = [2 Gamma(1+1/p)]^d / Gamma(1+d/p).
Proof: integrate exp(-sum |x_i|^p) over R^d. Product integration gives [2 Gamma(1+1/p)]^d; radial scaling, with sublevel volume V_{p,d} r^d, gives V_{p,d} Gamma(1+d/p). For p>=1 these are norm balls; strict convexity holds for p>1. In particular 1<p<2 may appear attractive for score range O(m^p), but the traditional exact integer score pigeonhole cannot use this directly: x^p is generally nonintegral and a short real range does not bound the number of distinct sums.

More precisely let f:{0,...,n}->Z be strictly discretely convex, i.e. f(i+1)-2 f(i)+f(i-1)>0. Because the differences are integers, f(i+1)-f(i) >= f(i)-f(i-1)+1. For k=floor(n/2), telescoping yields
f(n)-f(n-k) - (f(k)-f(0)) = sum_{j=1}^k [(f(n-k+j)-f(n-k+j-1)) - (f(j)-f(j-1))] >= k(n-k).
Each of the four values is between minimum and maximum, so 2(range f)>=k(n-k)=floor(n²/4): its range is Omega(n²), independent of normalization by an integer translation or linear term. This rules out O(m^p) range for p<2 within strictly convex *integer-valued* scalar score schemes. It does not prove that every other convex shell fails and does not establish the two-square divisor wall for general scores. Noninteger score selection, thick annuli with a separate 3AP-removal argument, or coupled geometry may still yield leading advances.
