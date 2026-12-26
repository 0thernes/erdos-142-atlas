# Selected actual norm fibres and arbitrary parity-pattern entropy

26 December 2026 UTC, private math research. A genuine selected-bin contamination theorem for contiguous FULL digit alphabet, growing radix B divisible by 4, common integer norm center, and parity-based extra feature. No unrestricted 4c lower bound, no arbitrary proper subset assertion and no scattered-support theorem. It is not merely an adversarial full-histogram fixture.

## Setup

Let n→∞ and B divisible by4, B/n→∞. Integers in [0,B^n) use length-n digits x_i∈{0,...,B−1}, least significant first. Fix common integer center m∈[0,B−1], possibly varying with B,n, and D=max(m,B−1−m). Define exact squared norm Q(x)=sum (x_i−m)^2 and parity pattern p(x)=(x_i mod2). Let G be ANY function of this parity pattern, possibly depending on n,B and the target norm value, with arbitrary codomain. Fix Q and t, and define

 P={p∈{0,1}^n : G(p)=t, # {i:p_i != m mod2} ≡ Q mod4}.

The congruence is necessary for the actual norm fibre since integer squares are 0 or1 mod4. Assume fixed ε>0 and central-band norm ε n B² ≤ Q ≤ nD²−ε n B².

### Theorem A (selected parity fibre of entropy n−o(n))

If |P|≥2^{n−o(n)}, then for all sufficiently large n the EXACT selected full joint fibre {x: Q(x)=Q,G(p(x))=t} contains an actual proper integer 3AP. In particular no such selected bin can be fully AP-free. The proof builds a proper AP, not only a cost estimate or existence of some unrelated bad bin.

### Theorem B (every feasible parity-linear target)

Let G(p)=Lp for any binary linear map of rank k=o(n). Every nonempty joint norm+hash bin satisfying the central-band conditions contains a proper integer 3AP, because feasibility guarantees |P|≥2^{n−k−3} as proved below. This requires no assumption on chosen bin being the largest.

## Parity orbit extraction for Theorem A

Partition the first 4 floor(n/4) parity positions into consecutive four-position blocks. Call a block GOOD if p_0=p_2 and p_1!=p_3; these equalities refer to local offsets. Under uniformly random independent parity bits, each block independently good with probability 1/4. Also the number of centered-even bits (p_i=m mod2) is Bin(n,1/2). By standard Chernoff/Hoeffding inequalities, the total number of patterns with fewer than floor(n/4)/8 good blocks or fewer than n/3 centered-even bits is at most 2^n [exp(-floor(n/4)/32)+exp(-n/18)]. This is exponentially smaller than |P|. Let P_good be the remaining patterns in P, of cardinality 2^{n-o(n)}.

Swapping bits at local offsets 1 and 3 of a good block preserves its goodness and the complete parity weight (hence congruence mod4 and centered-even count); it preserves the list of good block indices. Write the entropy deficit h=n−log2|P|=o(n). Choose integer g=ceil(h)+3; for large n every good pattern has ≥g good blocks. Partition the ambient set of good patterns into size-2^g suborbits by permitting such swaps in the FIRST g good blocks (the same indices within an orbit), freezing all other orientations and bits. Suborbits may cross score targets, but there are at most 2^{n-g} suborbits total. Eventually |P_good|≥|P|/2>2^{n-g}. Thus two distinct patterns p,p' within P_good lie in the same suborbit. They differ on nonempty set J of at most g=o(n) good block swaps, and agree everywhere else. This pigeonhole controls the modification budget even for arbitrary nonlinear G. Both patterns have target t and congruence Q mod4.

## Actual integer AP on changed blocks

B/2 is even. Given a good midpoint pattern p=(p0,p1,p0,p3) in a changed block, select a∈{0,...,B/2−1} of parity p0, b=a+B/2 (same parity), u∈{0,...,B−2} of parity p3 and v=u+1 (parity p1). Form three words
 X=(b,u,a,v), Y=(a,v,b,u), Z=(b,v,a,u).
Their parity patterns are p',p,p respectively. All three words have the same entire digit histogram and ordinary positional AP equality:
 X−Y=(B³−B)/2, Z−Y=−(B³−B)/2 in a four-digit radix-B block. They reset carry at both block boundaries. Joining all changed blocks and identical padding elsewhere gives genuine ordinary AP equality; the endpoint difference is sum of positive step block weights (if choosing all X as first endpoint), therefore strictly nonzero. The words' full parity patterns are p',p,p, all having target score G=t. Each changed block has the same norm contribution to the three words. It remains to select common padding to achieve exactly Q, not just a nearby value.

## Exact centered norm completion by parity-preserving four squares

Freeze s=|J|≤g=o(n) changed blocks and let A be their squared norm contribution, common to all three words. Let N=n−4s be the number of padding positions and Q'=Q−A. Each digit contribution ≤D²≤B², so the original central band implies, for all sufficiently large n,

  (ε/2) N B² ≤ Q' ≤ N D²−(ε/2) N B².

Indeed both losses from freezing are at most 4sB²=o(n B²). The padding p pattern has at least n/3−4s centered-even positions, hence at least four. The necessary congruence Q' mod4 equals the number of centered-odd padding positions mod4, because the changed midpoint pattern was exactly p on those positions. Reserve four centered-even padding coordinates. For the other N−4 positions choose amplitude a_i as the largest nonnegative integer of the required centered parity ≤sqrt(Q'/(N−4)). This exists (the root tends to infinity), and is ≤D by the fixed central band and large N. Use the side of the integer center with D available steps, so the actual digit m±a_i is in [0,B−1] and has exactly the required parity.

The remainder R=Q'−sum a_i² is nonnegative, divisible by4, and at most 4(N−4)*sqrt(Q'/(N−4))≤4nB for large n; each downward parity rounding moves amplitude by <2. By Lagrange's four-square theorem, R/4=u_1²+u_2²+u_3²+u_4². Fill reserved amplitudes 2|u_i|, all even and ≤sqrt(R)≤2sqrt(nB)≤D eventually because B/n→∞ and D≥(B−1)/2. Then the norm is EXACTLY Q and parity is unchanged. Identical padding for all three words completes the actual AP. This is ordinary integer arithmetic, no approximate score equality.

## Proof of Theorem B

Feasibility yields a parity vector satisfying Lp=t and centered weight congruence Q mod4. Restrict the affine binary coset Lp=t by the mod2 weight bit (one linear constraint), obtaining a nonempty affine subspace of dimension d≥n−k−1. On that subspace the second binary bit of centered weight is the Boolean polynomial sum_{i<j} p'_i p'_j, where p'_i=p_i xor (m mod2): for weight w, binomial(w,2) mod2 equals floor(w/2) mod2. The required second-bit level is nonempty and has degree at most two in affine coordinates. A nonzero Boolean polynomial of degree≤2 in d variables has at least 2^{d−2} ones. If nonconstant, take a variable with nonzero formal Boolean derivative; it is a nonzero affine-linear polynomial in d−1 other variables, hence one on at least half those inputs. Each such derivative-one pair has exactly one polynomial value one. Constants are immediate, including dimensions <2. Apply this to the indicator of the desired quadratic level (nonzero by feasibility), obtaining |P|≥2^{n−k−3}=2^{n-o(n)}. Theorem A applies. No assumption of uniform parity scores, no group-image condition and no claim of feasibility just from linear equations (the bin is assumed nonempty, or congruence-compatible with central norm).

## Consequence for actual high-mass selected fibres, not just parity count

Assume also log B=O(n), so any uniform B^{o(1)} factor is 2^{o(n)}. For each fixed parity vector, exact common-centered sphere count is ≤(B/2)^{n−4} B^{2+o(1)}: fix the first n−4 digits in at most (B/2)^{n−4} ways, then two of the remaining four in B² ways. The remaining two integer centered amplitudes lie on a circle, with ≤B^{o(1)} possibilities by Jacobi's two-square bound r2(T)≤4 τ(T), T=O(B²), and elementary divisor subpower growth. (Here the center is integer; no arbitrary real rational reconstruction is necessary.) Hence actual selected-bin mass ≥B^{n−2}2^{−o(n)} implies |P|≥2^{n-o(n)}. Theorem A contaminates every such central high-mass bin for ANY nonlinear function of parity pattern.

If total score-image size of G (per norm or uniformly) is 2^{o(n)}, then among central norms and these scores a largest full joint bin has at least B^{n−2}2^{-o(n)} words. Indeed under independent uniform digits the expected squared centered digit is (B²−1)/12 + ((B−1)/2−m)^2 ≥(B²−1)/12, and is at least ~B²/6 below D². For any fixed small ε (e.g. 1/100), Hoeffding places 1−exp(−Ω(n)) of all words in the central band. There are at most nD²+1 norm values and 2^{o(n)} score choices, so pigeonhole gives the stated mass. In fact a globally largest full joint-score bin is eventually central: for Q outside that band, fixing n−4 digits forces their norm sum to deviate from its mean by Ω(n B²) (the last four digits contribute at most 4D²), hence at most B^{n−4}exp(−Ω(n)) such prefixes by Hoeffding. The suffix sphere bound is B^{2+o(1)}, giving B^{n−2}exp(−Ω(n))2^{o(n)}, strictly below the central largest-bin guarantee. Thus the largest full bin of any subexponential-range nonlinear parity-only feature added to common centered norm is not AP-free in this scale regime.

This is a genuinely selected full bin result. It still does not cover a deliberately smaller rare-score bin (unless Theorem B or A applies), any proper selection inside a bin, variable actual digit supports, odd radix, B≡2 mod4 (antipodal parity changes), actual-value nonlinear cross-position scores, or unrestricted 4c. The AP witness existence does not bound the number of deletions required to repair a contaminated bin. No new global coefficient is claimed.

Primary inputs: classical Lagrange four-square theorem and Jacobi two-square representation estimate; Hoeffding/Chernoff elementary concentration. The exact selected-fibre construction does not require prime distribution, external numerical optimization, or random finite sample extrapolation.

## Reproduction
Exact Python verifier constructs actual integer APs in explicitly chosen central Q and parity target, independently checks equality, histogram on changed blocks, hash/nonlinear parity target and exact four-square padding. Analytic entropy argument proves the universal scope; finite controls check arithmetic, not asymptotic sampling. No Lean build performed during C07 serial work.
