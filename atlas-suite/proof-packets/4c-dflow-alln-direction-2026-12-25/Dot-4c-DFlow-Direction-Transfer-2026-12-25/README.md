# Direction-sparse constructive transfer to bounded-difference periodic D-flow

Analytic transfer and explicit all-D classical baseline; exact finite Python controls. No sub-2 improvement, no Lean claim, and no claim of priority.

For prime p, integer m≥1, 1≤D<p, A subset V=F_p^m, define E(A) as all nonzero h for which some x,x+h,x+2h all lie in A. If a direction a≠0 satisfies ja notin E(A) for all 1≤j≤D, then every affine line section t → 1_A(x+ta) is a periodic binary word of period p (not necessarily minimal), and has no integer 3AP of any step 1..D, including wraparound. The affine lines partition V, so a densest line has density at least |A|/p^m. In particular if D|E(A)|<p^m-1, such an a exists by the union bound on scalar dilations, each a bijection of V. More generally check |union_{j=1}^D j^(-1)E(A)|<p^m-1, which can be strictly weaker. This does not require A to be globally AP-free, and allows large steps in the selected periodic word. It also applies to proper nonlocal subsets with no carry-free assumption.

## Classical constructive all-scale baseline
For every integer D≥2 choose any m≥1, L=ceil(D^(1/m)), p prime >max(2D,24L), R=floor(p/(12L))≥2, M=(p+1)/2. In digit cube [0,M-1]^m put an ordinary unweighted squared-norm score S. Partition scores into integer bins of width W+1, W=mR², and select A on the densest bin (contains every cube point in that bin). There are at most 1+m(M-1)²/(W+1) bins, at most 2M²/R² since R≤M. Hence delta=|A|/p^m ≥ (M/p)^m R²/(2M²).

Any modular AP in this cube is an integer coordinatewise AP because each coordinate second difference has absolute value ≤2(M-1)=p-1 and is divisible by p. Writing its integer midpoint y and common difference h, (S(y+h)+S(y-h))/2-S(y)=||h||². If all three scores are in the same bin, ||h||²≤W. The representative h is unique in the centered cube since |h_i|≤M-1. Therefore E(A) is contained in the reduction of the integer ball norm²≤mR². The number of such integer vectors is bounded by
N ≤ exp(m/2) [sum_{n in Z} exp(-n²/(2R²))]^m
 ≤ [sqrt(e)(1+sqrt(2pi)R)]^m ≤ (8R)^m.
Here the second inequality is the elementary integral bound for a decreasing Gaussian on nonnegative integers; sqrt(e)<2, sqrt(2pi)<3, R≥1. Thus D|E(A)| ≤ D(8R)^m ≤ (2/3)^m p^m < p^m-1. The final strict inequality follows from p>24L≥24 and m≥1. Choose a nonzero direction a with ||centered(ja)||² > W for all j≤D, possible by the same counting bound, and then choose a densest affine line. This gives a period-p word avoiding every step ≤D, with density at least delta.

Since R≥p/(24L), M≤p, M/p≥1/2, and L≤2 D^(1/m), we have
beta_3(D) ≥ delta ≥ 2^(-m)/(4608 D^(2/m)).
Choosing m=ceil(sqrt(2 log_2 D)) yields log_2(1/beta_3(D)) ≤ 2sqrt(2 log_2 D)+O(1) for all D, the classical Behrend coefficient, not an improvement. Prime existence follows from infinitude of primes; if period size control is desired Bertrand's postulate allows p≤2max(2D,24L) up to rounding. The construction is exact and finite for every D; computational cost of exhaustive cube/line enumeration grows rapidly, not claimed efficient at arbitrary D.

## More general alteration gate
For arbitrary A subset V define delta=|A|/|V| and tau=T/(|V|(|V|-1)), where T counts ordered pairs (x,h) with h≠0 and x,x+h,x+2h in A. Assume p odd and D<p. Choose uniform nonzero a and uniform basepoint x; the line word's expected occupied count is p delta. For each j in [1,D] and t in Z/p, (x+ta,ja) is uniform in V times V\{0}, so expected number of listed forbidden AP occurrences is p D tau. Retain each selected site independently with probability theta in [0,1]. Since p odd and j nonzero, each listed progression has three distinct sites, hence expected occupied count p theta delta and forbidden list count p D theta³ tau. Delete at most one site per surviving forbidden occurrence. Taking a best outcome gives the exact rigorous lower bound
beta_3(D) ≥ max_{0≤theta≤1} (theta delta - D theta³ tau).
It is constructive via conditional expectation or exhaustive finite selection if desired; independent sampling establishes existence. Negative right-hand sides are simply replaced by zero.

In particular tau≤delta/(2D) implies beta_3(D)≥delta/2 at theta=1. Thus for a genuine sub-c construction it suffices to find p,m,A with this AP-sparsity condition and delta ≥ 2^{-(c+o(1))sqrt(log_2 D)} for growing D, rather than an entirely AP-free parent. Equivalently, the stronger direction criterion above permits keeping the entire line unchanged. This is a concrete gate for proper value-level/nonlocal shell corrections; it does not itself provide a sub-2 candidate.

## All-scale requirement
If witnesses exist only at increasing D_i→infinity, their densities lower bound beta_3(D) for every integer D≤D_i by monotonicity. If log D_(i+1)/log D_i→1 and limsup log_2(1/delta_i)/sqrt(log_2 D_i)≤c, choose first D_i≥D to get the same all-D limsup bound. Sparse scales with unbounded log ratios, or a single finite row of beta3, do not suffice. SCALE_COMPARISON dated Nov 29 already supplies the fixed-factor comparison with unrestricted extremal r_3; this packet is a new constructive transfer angle, not a replacement for that comparison.

Finite controls build actual words, check all steps 1..D by independent cyclic tuple enumeration, verify line densities against exact cube bins, and independently verify expected AP incidences in a small vector-space instance. No claims beyond the stated analytic theorem depend on numerical fit.

## Direct all-N transfer and a nonlocal large-step control
For any N≥3 take D=floor((N-1)/2). Every nonconstant 3AP in [N] has step ≤D. The average, over the p translates of a period-p D-safe word, of its occupied sites in [N] is N times its density. Hence one translate gives r_3(N)/N≥that density, with no further transfer loss. The D-indexed lower bound therefore gives an all-N coefficient with the same limiting number (log D/log N→1).

A concrete nonproduct large-step control: in F_101^2 take Q={3k,3k+1:0≤k≤32} and A={(x,y):x-y² mod101 lies in Q}. Every horizontal line section is a translate of Q, with density 66/101, avoiding steps 1,2 including the wrap, but containing the proper AP (0,3,6) on y=0. Direction a=(1,0) qualifies even though E(A) is nonempty and large. This shows the exact orbit criterion does not require global AP-freeness. Generalizing the phase function merely reproduces the original Q density; it does not improve asymptotic coefficient. Indeed arbitrary A can encode a known periodic word in this way, so the new gate only yields substantive progress if the geometric/nonlocal parent A has a separately justified density/AP-sparsity tradeoff.

The Gaussian bound above uses the standard Gaussian integral (e.g. NIST DLMF 7.2.1, https://dlmf.nist.gov/7.2.E1 ); prime existence follows from Euclid's elementary product-plus-one proof, so the theorem requires no unverified prime-gap premise.
