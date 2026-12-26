# A corners-theorem bridge for the missing even-radix nonlinear parity case

26 December 2026 UTC. Private analytic research. Extends all-even selected parity-feature contamination to arbitrary nonlinear parity maps with sufficiently low entropy deficit, including polynomial image range. It uses a genuine external quantitative corners theorem, not a new proof of that theorem. No unrestricted 4c bound, no arbitrary proper-subset implication, no all-subexponential range assertion for B≡2 mod4.

External primary theorem: Jaber, Liu, Lovett, Ostuni and Sawhney, *Quasipolynomial bounds for the corners theorem*, arXiv:2504.07006v2, Theorem 1.3, https://arxiv.org/html/2504.07006v2 . It supplies an absolute c>0 such that every corner-free subset of F2^h×F2^h has size ≤4^h exp(−c (h log 2)^(1/178)). Use exponent δ=1/178. Theorem 1.3 is a quantitative finite-field corners result, not an exponential-density upper bound. Prior work on this project did not close the corners problem. We invoke it as cited, not as a theorem formalized here.

Companions: scattered selected parity entropy proof manifest 79a9abe45a0fe1fc7866ace1371564fee9ba416644940046a4c486462ad5e103; contiguous extension 89df8e626d90e013926656b1c65867c70a39fac2178134386085c05fe8acf7a9; all-even parity-linear theorem f0f09c932e9743e8706e6584c36604a5db74f909a044a548ab6072741bf4146b; sharp binary rectangle e5ff1119b88292471223f988d2a4d5d9ef61e7c35ee81336681ecc332a23181f.

## Statement

Let B even growing, common support S⊂[0,B), s=|S|>B/2, integer center m, and n growing. Let exact squared norm Q and ANY parity-pattern feature G be selected. Suppose full selected joint bin mass at least

  s^n B^(−2) exp(−o(n^δ)), δ=1/178.

Either assume (I) S arbitrary scattered with limiting α=s/B>1/2, n/log B→τ∈(0,∞), and strict τ log(α/(1−α))>1; or (II) S contiguous interval of digits of size>B/2, center m inside S, B/n→∞ and log B=O(n). Then for all sufficiently large B the actual selected full joint bin contains a proper integer 3AP. In particular largest complete joint bins for any parity-only feature of image cardinality exp(o(n^δ)) are contaminated (including every fixed polynomial range). Claims for B divisible4 under broader parity entropy margins are already in the companions; this proof supplies the missing B≡2 mod4 case. Selected bins with larger deficit, arbitrary proper thinning, scores depending on actual digits rather than parity alone, and other aspect regimes outside.

## 1. Recover a high-density selected pattern set with ONE fixed parity count

As in the scattered companion, choose parity count r whose joint contribution ≥B^−2 exp(−o(n^δ)) under uniform random word, by dividing total selected mass by n+1 possibilities (log n=o(n^δ)). Let P be selected G=t patterns of that weight, product parity probabilities p_j=s_j/s, and M_r their common conditional norm mass.

The generic suffix two-square bound gives M_r≤B^−2+o(1) uniformly if each s_j=Ω(B); here true in both regimes. Thus initially Pr(P)≥exp(−o(n)), and binomial concentration implies r/n−p_1=o(1). We now use a STRONGER uniform bound M_r=O(B^−2), not just B^−2+o(1).

In scattered case (I), the complete parity-grid localization and weighted minor-arc estimate of companion, with these typical parity counts, gives minor integral o(B^−2) using the strict aspect margin. Finitely many major arcs have total length O(B^−2); integrand modulus≤1 without any near-unit analysis. So by Fourier inversion M_r=O(B^−2). In contiguous case (II), each conditional parity support is itself a progression of length comparable to B and step2. The same full quadratic grid localization applies with shifted interval start and center (still O(B)), and any desired small fixed minor modulus η>0. Pick η so (n−2)log(1/η) exceeds log B by a fixed factor for sufficiently large n (possible since log B=O(n)). Parseval of one class gives minor integral O(B^−1)η^(n−2)=o(B^−2). Major arcs again O(B^−2). Hence in either regime

  Pr(P) ≥ exp(−o(n^δ)).

This stronger estimate is important: the generic divisor subpower alone might lose more entropy than the corners exponent. No uniform selected rare-bin lower probability asserted.

## 2. Choose GOOD parity blocks and a corner inside one suborbit

If B≡2 mod4, antipodal a,b=a+B/2 have OPPOSITE parity. Adjacent u,v=u+1 also have opposite parity. On four-digit block, GOOD means p0≠p2 and p1≠p3, exactly four orientations. Uniform across all patterns is not assumed; under product parity probabilities p_j bounded away from0,1, good probability (2p0p1)^2 is bounded below. Thus deleting patterns with fewer than c0 n good blocks costs exp(−Ω(n)), negligible compared with Pr(P). Also keep Ω(n) centered-even bits for four-square completion in contiguous regime. Call remaining set P_good.

In each good block represent its two orientations by bits (A,U)=(p0,p1), other bits are complements. Choose h=o(n) tending to infinity with h^δ≫log(1/Pr(P_good)); exists because deficit o(n^δ), e.g. select h/n tending slowly to0. Partition all typical patterns into size-4^h suborbits by allowing the two independent complementary-position swaps in the FIRST h good blocks, freezing other positions. This is a product F2^h×F2^h via A,U. The good index list stays unchanged and full parity weight fixed (two bits of each type per good block). Product parity measure equal across the suborbit. If no P_good intersection contained a corner, primary Theorem 1.3 would imply Pr(P_good)≤exp(−c(h log2)^δ), by summing the uniform per-suborbit density bound. Contradiction. Thus some suborbit has three patterns

  endpoints (A,U), (A,U+D); midpoint (A+D,U),    D∈F2^h nonzero,

all with identical selected score t and fixed parity count r. They differ only on nonempty subset of ≤h=o(n) good blocks.

## 3. Exact local corner-to-integer-AP conversion

For each changed block D_i=1, fix any antipodal pair a,b=a+B/2 in S (or in majority S' of padding construction below), and a0=a mod2. Choose an adjacent pair u,v=u+1 with u parity

  u0 = U_i xor A_i xor a0.

Both adjacent orientations are available: even-start pairs {0,1},{2,3},... cover B, so avoiding all costs ≥half; odd-start pairs {1,2},{3,4},..., leave just two singletons, so avoiding all permits at most B/2+1. Thus in scattered majority support density >1/2 by a fixed margin both exist eventually. A contiguous interval above half length also contains both orientations for large B.

The rectangle ranks 0,1,2,3 correspond to Z,Y,X,W in ordinary integer four-term AP, where X=(b,u,a,v),Y=(a,v,b,u),Z=(b,v,a,u),W=(a,u,b,v). For local parity state (A,U), its rank is

  j = 2*[U=u0] + [A=a0].

If A=a0, then U=u0 and the two endpoints have ranks3 and1 while the corner midpoint, with A flipped, has rank2. If A≠a0 then U≠u0, endpoints have ranks0 and2 and midpoint rank1. In both cases actual local integer AP with signed step ±(B³−B)/2, exact boundary reset and common complete digit histogram. Choose the indicated digits for the three words. Unchanged blocks use identical padding with the common parity pattern. Greatest nonzero signed block dominates all lower, so joined AP is proper. Full resulting parity patterns (A,U),(A+D,U),(A,U+D) therefore all have G=t, even if G nonlinear. Each changed block contributes two even/two odd digits and identical norm in all three, preserving majority residue counts.

## 4. Exact padding in each support regime

Scattered (I): before choosing good-block corner, extract the persistent finite subgroup and majority square classes S'_j from the original conditional laws exactly as in companion. Their union retains density α+o(1)>.5, so choose the above antipodal and both adjacent pairs in S'. Conditional high-mass norm proof in §1 gives (1) of companion by prefix concentration + suffix square bound; r typical. Remove ≤4h=o(n) chosen rectangle digits and ≤g−1 reserved exceptions from actual feasible Q representation by zero-sum deletion preserving residual modulo g. Both parity counts remain Ω(n), mean residual within o(1) normalized conditional mixture mean. Apply common θ=o(1) tilt, same weighted minor bound, finite persistent unit phases and exact compatible origin Gaussian local limit from the now-sealed companion. There is positive padding probability for EXACT Q. This is not an assumption of Lagrange completion over scattered S.

Contiguous (II): conditional norm mean is inside central band by a uniform fixed margin. Each parity class is an arithmetic progression of step2 on S of length comparable to B; its variance is ≥(s²−O(B))/(12)~≥B²/48, and gap from max squared amplitude D²≥B²/24−O(B) by comparison with full interval mean (conditional mean differs O(B) from full mean). High conditional mass and prefix Hoeffding plus suffix square bound force Q/n within o(B²) of its actual mixture mean, so the central band is satisfied for some fixed ε. Then remove o(n) rectangle digits and use the EXACT parity-preserving four-square completion from contiguous companion: rounded amplitudes on longer side, four centered-even reserve, remainder R≤4nB divisible by4, √R≤D eventually. No lattice local limit needed in this regime.

Thus the corner-to-AP reduction gives a proper actual integer AP in the precisely selected full joint score fibre. Its proof is by contradiction if no AP on infinite subsequence. The corner-free density bound uses the cited external quantitative theorem with its unknown absolute constant; no explicit finite cutoff or exponential-rate claim in δ. Diagonal argument also gives some uniform positive constant c' such that AP-free full fibres have selected mass ≤s^n B^-2 exp(−c' n^δ) in the fixed applicable regimes; otherwise counterexamples with deficit o(n^δ). This stretched-exponential penalty is not a positive coefficient gap at n~log B.

## Exact controls

Finite verifier explicitly converts all local corner orientations into actual block AP ranks and original digit values, checks multi-block signed geometric AP equality and common histograms, and exhaustive small finite corners pattern correspondence. It does not prove or re-run the primary 2025 corners theorem. No Lean build while C07 serial work proceeds. No claim that arbitrary subexponential feature range exp(o(n)) is covered in B≡2; the δ exponent is tiny and exact from the primary theorem.

Independent internal reviewer audit_aux, 26 Dec UTC: PASS of primary theorem pin and original bridge (finite F2 field exponent1/178, conditional max mass O(B^-2), good-suborbit count, all D-bit rank mappings including adjacency orientation availability, common norm counts, both exact padding interfaces). Stretched penalty constant c' depends on fixed regime parameters, including bound on log B/n for contiguous case; no explicit finite cutoff. This is not external peer review or a new corners theorem.
