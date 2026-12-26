# All even radices for a low-rank linear parity feature: selected norm bins

Private, 26 December 2026 UTC. This extension replaces the B divisible4 hypothesis by all even radices when the extra score is BINARY LINEAR in digit parity with rank k=o(n). It does not remove that divisibility hypothesis for arbitrary nonlinear parity maps, and does not assert arbitrary proper-subset contamination or general 4c bounds.

Companions:
- Selected-Norm-Contiguous-Parity manifest 89df8e626d90e013926656b1c65867c70a39fac2178134386085c05fe8acf7a9 and Selected-Norm-Parity-Entropy e9cddf4ae4a89b90568f23a6cab962863fcad2b8053ecb17e5e797ae552d9a7a.
- Scattered-Selected-Parity-Entropy manifest 79a9abe45a0fe1fc7866ace1371564fee9ba416644940046a4c486462ad5e103.
- Binary-Rectangle-Sharp manifest e5ff1119b88292471223f988d2a4d5d9ef61e7c35ee81336681ecc332a23181f.

The full contiguous central-norm theorem and scattered high-mass / explicit c* theorem of these companions already apply to B divisible4. Suppose instead B≡2 mod4, so B/2 odd. Any support S above half still contains an antipodal pair a,b=a+B/2 and adjacent pair u,v=u+1. Now both pairs have opposite parities. The four reset words

 X=(b,u,a,v), Y=(a,v,b,u), Z=(b,v,a,u), W=(a,u,b,v)

realize exactly all four parity patterns satisfying p0≠p2 and p1≠p3, each with two even and two odd digits. Their digit histograms match and actual integer values are a proper four-term AP in order Z,Y,X,W. Call a four-position block GOOD if these two inequalities hold.

## Exact parity-linear target on a small reserve of good blocks

Let p be an actual compatible parity pattern of target hash t=Lp with Ω(n) good blocks and Ω(n) centered-even positions when needed for contiguous completion. Choose any 2k+1 of the good blocks, where k is rank of the binary linear map L. For large n this is possible and reserves o(n) original digits. The restriction of L to these blocks has rank ≤k; all four local reset patterns occur as actual rectangle words supported on S. Thus the original p restricted to the reserve belongs to the parity image of that four-state product, and has an attainable target score on it (include any common baseline translation). Apply sharp binary rectangle theorem, since 2k+1>2 rank, to this exact target score. It provides a proper actual integer AP wholly within the reserved block product with that same extra score, and identical complete histogram across its three words. At least one reserved block is nonconstant; actual AP remains proper when blocks are embedded at their original separated positions, because each nonconstant block has signed step ±(B³−B)/2 at its place value and the greatest nonzero block dominates all lower block magnitudes. Each complete block always contains two even/two odd digits; therefore each of the three words uses the same counts of both parity types as the original p on the reserve, whether or not actual parity bit patterns differ there.

Fill all unreserved positions identically for the three words, matching p's bits there. Full hash t is attained because reserved score is exactly preserved, and complete norm contribution on reserve common. We do NOT need each of the three reserved parity patterns to equal p, and do not assume this. We only need count preservation for mod4 or lattice padding.

## Contiguous theorem

For S any contiguous interval of size>B/2, integer center m∈S, B/n→∞, and every feasible central norm Q with ε n B²≤Q≤nD²−ε nB² as in companion, the affine weight-mod4 argument yields ≥2^{n−k−3} compatible parity patterns. Under unbiased bits GOOD probability1/4, centered-even typical count ≥n/3. Exponential tail removal guarantees p compatible with both many good blocks and enough centered-even padding. (Theorem only requires feasible Q and t; no bin mass threshold.)

Removing 4(2k+1)=o(n) template digits leaves the same central norm margins for padding, and congruence modulo4 compatible because the number of centered-odd reserved digits equals original pattern's count (two per block). The previous four-square completion with amplitudes along the longer side in S gives exact Q and identical p-parity outside reserve. Hence EVERY feasible central selected joint bin with parity-linear rank o(n) is contaminated for ALL EVEN B, not just divisible4.

## Arbitrary scattered support

Under density α>.5, aspect τ with strict τ log(α/(1−α))>1, and high-mass selected bin as in the scattered companion, choose a high-contribution parity count r and event P of target t. Typical r/n≈p_1 and Pr(P)≥exp(−o(n)). After extraction of persistent frequency subgroup choose antipodal/adjacent pairs from majority residue union S', as before. The GOOD probability for product parity p_j is (2p_0p_1)^2 bounded below uniformly. Thus some p∈P has Ω(n) good blocks; select reserve 2k+1 as above. The reserved rectangle digits are in S', so removing their common score preserves the lattice compatibility relative to their even/odd counts. Use the same ≤g−1 exception selection from an actual original feasible score representation, then exact compatible mixed-parity tilted padding local-limit proof. Because only o(n) blocks removed, the strict aspect margin remains sufficient.

This also applies to the explicit scattered entropy-tax c* theorem (fixed exponent), since its parity count and good-block concentration estimates apply with GOOD probability≥4γ^4 (at least as high as the bound 2γ^4 in previous proof), and reserving o(n) blocks costs at most 24c*n digits eventually. The same estimates on new parity proportions, residual target mean, minor-arc product and lattice phases hold, with room. Thus ALL even B have the scattered selected high-mass / c* contamination theorem for parity-linear rank o(n). No extrapolation for arbitrary nonlinear G at B≡2 mod4.

## Exact controls

verify.py builds actual B≡2 mod4 rectangle APs with prescribed binary parity hash target from randomly selected good patterns, via exact quotient basis reserve and paired linear dependence, and fills contiguous support norm exactly by Lagrange four squares. Independent direct digit-value equality and residue counts are checked. The analytic scattered completion is established in the companion proof, not by these finite controls. No Lean build in this packet.
