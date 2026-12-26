# Score-aware random-prime rank alteration

A rigorous constructive sufficient gate for PROPER subfibers, beyond complete masks and sparse carry. No claimed improved family, no Lean, no global 4c solution.

## Exact rank property of remaining APs

Let B≥2,d≥2, S a subset of length-d base-B digit words, interpreted injectively as integers in [0,B^d). Assume S has no proper coordinatewise-midpoint 3AP. In particular S may be ANY proper subset of a single exact integer square score shell sum_i x_i²=T: if x+z=2y coordinatewise and all three squared norms equal, then sum_i ((x_i-z_i)/2)^2=0, hence degenerate. Centered square scores work identically.

For any proper integer AP X,Y,Z in S, set U=X-Y,V=Z-Y in Z^d. They are linearly independent over Q. Otherwise U,V both nonzero (proper AP) and V=t U over Q; applying positional encoding v=(1,B,...,B^(d-1)) gives v dot V= -v dot U, nonzero, hence t=-1. That is coordinatewise midpoint, contrary to S hypothesis.

Some integer 2x2 minor of [U V] is therefore nonzero, of absolute value ≤M=2(B-1)^2. Also rank modulo EVERY prime p is at least 1. To see this, let delta=U+V be digit residual. Unique signed carries c_0,...,c_d satisfy c_0=c_d=0 and delta_i=B c_(i+1)-c_i, c_i in {-1,0,1} (exact positional carry derivation in Dot-4c-SparseCarryCorrection-2026-12-25). At least one internal c_i is nonzero, otherwise coordinatewise midpoint. At the largest such index j, delta_j=-c_j=+-1. So U and V cannot both vanish modulo p. This is why small random primes suffice; treating rank-zero exceptional primes as possible would lose the estimate.

## Finite random-prime coloring and alteration

Let Q≥2 be integer, and P(Q) the number of primes in [Q,2Q], assumed nonzero. Choose prime p uniformly from these primes, independent uniform vector w in F_p^d and independent uniform residue t in F_p. Retain the proper subfiber of S satisfying w dot x=t modulo p. Expected retained count is E_p |S|/p ≥ |S|/(2Q).

For a fixed proper integer AP in S, condition on p and let R=rank_Fp(U,V). Monochromatic retention means w dot U=w dot V=0 and t=w dot Y. The probability is exactly p^(-R-1), by independent uniform w,t. Good primes (rank2) give p^-3, exceptional primes (rank1) give p^-2; rank0 impossible by above. Fix any nonzero minor for this AP. Every exceptional prime divides it. The count of such primes in [Q,2Q] is at most ln M / ln Q, since product of distinct divisors ≥Q^count. Thus each AP's average retention probability is at most

 Q^-3 * [1 + Q ln M / (P(Q) ln Q)].

Let T be the number of proper integer APs in S, counted once with increasing endpoints (ordered midpoint). By linearity of expectation, delete one point from each retained AP (or fewer if some APs already destroyed). There exists a completely integer-3AP-free subset A of S with

 |A| ≥ |S|/(2Q) - T/Q³ * [1 + Q ln M /( P(Q) ln Q)].

Use max(0, right-hand side). This does not assume independence among different APs. A finite deterministic construction exists by enumeration of primes, w,t, and greedy deletion. The selected set is generally a proper value-level subfiber; the theorem does NOT require sparse carries, complete label masks, or digitwise product support.

## Uniform asymptotic selection

The prime number theorem implies P(Q)≥(Q/(3 ln Q)) for all sufficiently large Q (since pi(2Q)-pi(Q)~Q/ln Q); fix an absolute Q0≥2 beyond which this holds. This classical theorem is the only asymptotic prime distribution input. For finite Q the exact P(Q) bound above requires no asymptotic assumption. Thus define C_B=1+3 ln M. For any nonempty S choose Q=max(Q0,ceil(2 sqrt(C_B*T/|S|))). The displayed inequality gives |A|≥|S|/(4Q). If T=0 simply use S. Rounding costs a bounded multiplicative factor.

Suppose a uniform growing-base family with log B comparable to d satisfies

 |S| ≥ B^d * 2^{-a d-o(d)} / B²,
 T/|S| ≤ 2^{b d+o(d)}

for fixed a,b≥0 (a digit-volume loss, b actual AP incidence exponent). Here S itself already meets the score-safe hypothesis above; the B² factor models the usual one-time square score layer and is a premise, not automatic for arbitrary S. Then ln M=O(d), and log2 Q ≤ b d/2+o(d). Hence

 log2(B^d/|A|) ≤ (a+b/2)d + 2 log2 B + o(d).

If a+b/2>0, for every large N choose d nearest sqrt(2 log2 N/(a+b/2)), B=floor(N^(1/d)); then B^d≤N, N/B^d=1+o(1), and the coefficient bound is

 C4c ≤ sqrt(8*(a+b/2)).

Uniform family at these B,d (or a separately proved dense-scale transfer) is required. For a+b/2=0 the stated comparable-log regime alone does not justify taking unbounded d/sqrt(log N); varying the ratio would be an additional premise. In particular strict sub2 is guaranteed if 0<a+b/2<1/2. To improve a given coefficient C_old, target a+b/2<C_old²/8.

This is a new explicit score-aware density/incidence tradeoff: no need to kill all bad carries before score selection. It can tolerate exponentially many APs per point when the volume gain compensates. However no family satisfying the improved tradeoff is presented. Arbitrary random masks on dense cube generally have vastly larger T/|S|; finite score witness or a good finite alteration decimal is not a uniform all-N result.

## Verification controls

verify.py enumerates actual equal-square-score APs in small cubes, checks Q-independence and signed-carry residual ±1, exact prime divisibility and monochromatic-retention probabilities by enumerating weights and targets, and compares expected count to bound. It also constructs explicit proper score subfiber witnesses by random-prime enumeration and exact deletion. Finite controls support the identities, not asymptotic family existence.
