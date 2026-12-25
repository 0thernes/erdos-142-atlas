# High-tail complete score levels: balanced-deficit midpoint construction
25 December 2026. Private scoped mathematical proof. No global 4c lower bound, record or priority claim.

## Scope and result
Let B=2q+1 with q≥4, prescribe all-even digits 2x_i (scaled coordinates x_i in [0,q]), and dimension d. A complete score level contains every word with its stated squared scaled-digit sum. We address AP-free unions of these COMPLETE levels, not arbitrary proper selected subsets. In the joint growing regime d,q→infinity, any such union has binary normalized logarithmic loss at least the sharp classical 2sqrt2. This complements the preceding lower/central complete-level obstruction. The high tail itself has divergent normalized loss. The result is only an obstruction to this specific union architecture; it does not imply that a high-density proper subfiber, a different parity pattern, or another construction cannot beat sub-2.

## High-tail parameterization
Fix a positive integer constant C (use C=15 when joining the prior lower/central interval), and require d≥max(36,8(C+1)). For selected high score L near d q^2, use deficit D=d q^2-L, 0≤D≤Cq^2. Put
m0=ceil sqrt(32q/d), S0=max(4qd,2q(d m0+2)).
If S0>Cq^2, the sufficiently large deficit range below is empty.

For 0≤U≤Cq+1 write U=dm+r, 0≤r<d. Balanced slack coordinates z consist of d-r copies of m and r copies of m+1; their square score is V0(U)=dm^2+r(2m+1). Put F(U)=2qU-V0(U). Exactly
F(U+1)-F(U)=2q-(2 floor(U/d)+1).
This holds at every m transition too. In this U range m+1≤q/2 (from d≥8(C+1), q≥4), so F increases strictly, and F(U)≡U mod2 because every integer square is congruent to its integer mod2. For deficit D≥S0, choose U of parity D minimal with F(U)≥D. Such U exists: U_hi is Cq or Cq+1, chosen to have parity D, and F(U_hi)≥ (3q/2)U_hi≥Cq^2. Since F(U)≤2qU, minimal U≥D/(2q)≥dm0+2, hence U-2 lies in range of the same parity. Therefore F(U-2)<D≤F(U). The two-step increment is at most 4q, including m transitions, and F(U)-D is even. We have m≥m0 and m≥D/(4qd): the latter follows by floor(U/d)≥D/(2qd)-1 and D≥4qd.

## Construct an actual midpoint at D with many even forbidden gaps
Pair balanced slack entries of equal value (m,m or m+1,m+1). There are P=floor(r/2)+floor((d-r)/2)≥(d-2)/2 pairs. Reserve any four pairs as untouched core. Group the remaining pairs into ell full groups of four pairs. Then ell=floor((P-4)/4)≥(d-18)/8≥d/16 for d≥36.

Inside each group of four pairs, perturb each pair symmetrically by plus/minus a_i, preserving its sum and increasing its square score by 2 sum a_i^2. Lagrange four squares realizes every integer j in [0,m^2] as sum of four squares with each a_i≤m. All perturbed slack digits remain in [0,q] because each mean is m or m+1≤q/2. Independently allocating j across ell groups realizes every integer J in [0,ell m^2] and square increment 2J. In particular ell≥d/16 and m≥m0 give 2ell m^2≥4q. Set J=(F(U)-D)/2, which is attainable by overlap above. The resulting slack vector z has sum U, squared sum V0(U)+2J, and exactly the desired deficit D=2qU-sum z_i^2. The corresponding midpoint x=q-z lies in the scaled digit box; the four untouched core pairs are still equal coordinates with slack at least m and at most q/2.

Now for EVERY integer gap t=2j with 1≤j≤m^2, use a four-square representation j on the four untouched pairs, displacing midpoint scaled coordinates by +a_i,-a_i. These displacements are valid in [0,q] (both slack and actual midpoint value at least m), sum to zero and are orthogonal to x because each pair has equal midpoint values. Their squared norm is t. Thus midpoint score L=dq^2-D and both endpoint scores L+t are attained with nonzero displacement. Coordinatewise midpoint relation gives a proper integer AP at actual even-digit encoding. In deficit labels, the two levels D and D-t are incompatible in a complete-level AP-free union. The forbidden even gaps go through 2m^2≥D^2/(8q^2d^2).

## Dyadic packing count for the large-deficit part of the high tail
Partition D in [S0,Cq^2] into dyadic intervals [R,2R), R=2^j S0, truncated at endpoint. In such interval define T_R=floor(R^2/(8q^2d^2))≥2 (since R≥4qd). Any two different same-parity selected deficit levels in a window of T_R+1 consecutive integers have an even difference between 2 and T_R. Apply the previous construction at the larger deficit D; the gap is ≤D^2/(8q^2d^2)≤2m(D)^2 and the smaller deficit is present. Therefore every window has at most two selected deficit labels, one per parity.

There are at most R integers in the dyadic interval, giving ≤2 ceil(R/(T_R+1)) ≤16q^2d^2/R+2 selected labels. Summing the geometric series over intervals gives
K_high ≤32q^2d^2/S0 + 2(1+log2(Cq^2/S0))
when nonempty. Since S0≥2qd m0≥2 sqrt(32) q^(3/2) sqrt(d), this is O_C(sqrt(q) d^(3/2)+log q), not O(q^2). Thus ln K_high ≤ (1/2)ln q+(3/2)ln d+O_C(1). This necessary packing bound is not a certificate of AP-free completeness for any extremal packing.

Apply the prior many-level parity counting inequality with B=2q+1, parity width q+1, and K=K_high. For the union of such levels the natural-log loss is at least
d ln(B/(q+1)) + (3/2) ln B - (3/2)ln d - O_C(1+ln ln B).
The direct AM-GM bound gives normalized binary coefficient at least sqrt(6), but the high-tail restriction also supplies a stronger second inequality. See below.

## The smallest-deficit portion is negligible uniformly
For D<S0, every slack coordinate satisfies 2qz-z^2≥qz, so U=sum z_i≤D/q<S0/q≤8d+12 sqrt(qd) (from m0≤1+sqrt(32q/d)). Count all nonnegative slack vectors with total sum bounded by this, ignoring individual upper caps. Weak compositions give at most binom(floor(8d+12 sqrt(qd))+d,d) ≤ [e(9+12 sqrt(q/d))]^d ≤ (21e sqrt(q))^d, valid uniformly for q/d small or large. With ambient N=(2q+1)^d this yields loss ≥ (d/2) ln q-O(d), hence divergent normalized binary loss as d,q grow. This includes the case S0>Cq^2, when the whole high tail belongs to this cardinality estimate. No AP-free condition needed for this portion.

## Sharpening: the entire high tail has divergent normalized loss
Every high-tail word with D≤Cq^2 has slack U≤D/q≤Cq. Thus the total number of such words, regardless of levels, is at most binom(Cq+d,d) ≤ [e(Cq+d)/d]^d. For the large-deficit part we have both this density bound and the previous level-count loss bound
L ≥ a_B d +(3/2)ln B -(3/2)ln d-O_C(1+ln ln B), where a_B=ln(B/(q+1))→ln2.
Suppose along some subsequence d,q→infinity the normalized loss L/sqrt(d ln B) is bounded. Since ln d=o(d) and ln ln B=o(ln B), for all sufficiently large parameters L≥c1*d+c2*ln B for fixed positive constants c1,c2 (for example c1=ln2/2 and c2=1). Bounded normalized loss then forces both d/ln B and ln B/d bounded, i.e. d comparable to ln B. In particular q/d->infinity. Now Cq+d≤(C+1)q for q≥d. The complete high-tail composition bound gives
L ≥ d ln B - d ln(e(C+1)q/d) ≥ d ln d - O_C(d).
After dividing by sqrt(d ln B), the last bound tends to infinity because d/ln B is bounded below and d→infinity. This contradicts bounded normalized loss. Thus the large-deficit part in an AP-free complete-level union has divergent normalized loss along *every* jointly growing d,q sequence. The small-deficit portion already has divergent normalized loss from its uniform bound. The union of two portions changes the minimum loss by at most ln2, so all high-tail scores combined are negligible on the square-root-log density scale. This proof does not assume d comparable to ln B in advance; the level-count bound forces it whenever a bounded normalized loss is contemplated.

## Combine with the prior complete-level theorem
Use C=15. Prior packet Dot-4c-Central-CrossLevel-2026-12-25 (manifest 3eef4e371c4bd7de3322e28b05a958a44b2b5bc1c00e806162155635af239e9c) bounds all selected complete levels from zero through L0(floor(q/2))+(d-15)q^2 by O(d+log q) when d≥16,q≥9. All remaining levels have deficit D<15q^2-L0≤15q^2. The lower/central portion has coefficient floor 2sqrt2 by the preceding parity multi-level theorem; the high tail has divergent normalized loss as just proved. Combining cardinalities costs at most an additive ln2 in log loss. Therefore any AP-free complete-level union on the all-even parity box with d,q→infinity has liminf binary normalized loss ≥2sqrt2. This is sharp within the class: the earlier all-even single largest shell at B=2^k+1,d=2k achieves the classical leading coefficient.

The fixed-base q case with d→infinity has divergent normalized loss by parity box density, independently of this proof. For any fixed d≥128 as q→infinity the same central/lower K=O(log q), high-deficit K=O(sqrt q+log q), and small-deficit O(q^(d/2)) cardinality bounds give loss at least a positive multiple of ln q, hence divergent normalized loss. Fixed small dimensions d<128 are not covered; in particular d=1 admits arbitrary subsets because the nonnegative square map is injective. Arbitrary proper value-level selections can remove the constructed AP witnesses and remain wholly outside this packing theorem. This is a scoped method obstruction, not a universal lower bound for C4c.

## Exact replay
python -X utf8 verify.py. Constructs actual midpoint/endpoints at explicit deficits and all requested gap types; verifies parity-compatible minimal U and two-step overlap, reserved equal pairs, tail capacity, exact deficits and squared scores, and proper integer AP at even-digit radix encoding. 22517 high-tail witness controls (including exhaustive q100,d128 feasible deficit interval for gap2), 28 nonempty sampled parameter pairs, 772 packing/threshold controls. The proof uses Lagrange four squares for all admissible parameters; finite replay is a regression, not the general proof. No Lean certification, publication or priority claim.
