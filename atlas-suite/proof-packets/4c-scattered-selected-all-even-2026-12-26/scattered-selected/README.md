# Arbitrary scattered supports: high-mass selected parity-score norm fibres

26 December 2026 UTC. Private mathematical manuscript, analytic proof. This extends the contiguous selected-bin theorem without assuming Lagrange padding on scattered digits. No unrestricted 4c lower bound, arbitrary proper subfibre claim, new public record, or full Lean formalization.

## Statement

Let B→∞ through multiples of 4, S_B⊂{0,...,B−1}, |S_B|/B→α∈(1/2,1), with arbitrary scattered support. Let n/log B→τ∈(0,∞), natural log, and assume the strict margin

  τ log(α/(1−α)) > 1.                                             (A)

Fix any integer center m_B∈[0,B), ordinary squared norm Q(x)=sum_i(x_i−m_B)^2, and ANY feature G_B of the full parity pattern (possibly nonlinear, with arbitrary codomain and depending on target norm). Suppose a selected full joint fibre {x∈S_B^n: norm Q_B, G_B(parity)=t_B} has mass at least

  |S_B|^n * B^(−2) exp(−o(n)).                                    (B)

Then for all sufficiently large B it contains a genuine proper integer 3AP. In particular largest full joint bins for any parity-only feature with image cardinality exp(o(n)) are contaminated, by pigeonhole over ≤nB²+1 norms (or fixed per-norm feature range ≤exp(o(n))). This theorem applies to actual chosen HIGH-MASS bins, not merely some bad fibre. No claim is made for smaller rare bins, arbitrary deletions inside a bin, B≡2 mod4, unequal supports by position, actual-digit nonlinear features, or when (A) fails.

The relevant companions are the scattered norm Fourier localization (Dot-4c-Scattered-Norm-Largest-Bin-2026-12-25 manifest fe7c67d61cf1390340a9ec1267b1abb53d5ccf05d18bc22709bb8b42bc9bdab0) and selected parity orbits (Dot-4c-Selected-Norm-Parity-Entropy-2026-12-26 manifest e9cddf4ae4a89b90568f23a6cab962863fcad2b8053ecb17e5e797ae552d9a7a). The new proof below resolves conditional-parity lattices and exact padding using a finite limiting frequency subgroup.

## 1. Select one high-mass parity count and control the mean

Put s=|S_B|, s_j=|S_B∩{d≡j mod2}|, β_j=2s_j/B and p_j=s_j/s, j=0,1. Both β_j and p_j uniformly bounded away from zero because α>1/2. Let μ_j be the law of (d−m_B)^2 for a uniform digit of parity j in S_B; ν_j be its normalized version divided by B². For a fixed parity pattern with r odd bits, the conditional norm law μ_0^(n−r)*μ_1^r depends only on r. Write its mass at Q_B as M_r. Use product parity measure with probabilities p_0,p_1.

By (B) and at most n+1 choices of r, choose an r for which the parity event P={patterns of weight r with G_B=t_B} has joint contribution Pr(P) M_r ≥ B^(−2)exp(−o(n)). The uniform bound M_r≤B^(−2+o(1)) follows by conditioning on all but two digits, whose centered squared values have at most B^o(1) representations of their fixed sum: classical r_2(T)≤4 τ(T) for positive T≤2B² (T=0 has at most one representation, T<0 none), and each digit parity support is Ω(B). Thus Pr(P)≥exp(−o(n)) and M_r≥B^(−2)exp(−o(n)). Hoeffding on the parity count implies r/n−p_1=o(1), since P is contained in that exact weight event. In particular each count n_j=(n−r,r)_j is Ω(n).

The target normalized mean is also close to the actual conditional mixture mean:

  Q_B/(n B²) − sum_j(n_j/n) Eν_j = o(1).                         (1)

If not, condition on all but two digits. The normalized prefix sum must deviate by Ω(n) from its expected value after allowing the last two contributions (bounded by2), and Hoeffding gives prefix probability exp(−Ω(n)). The same uniform last-two digit probability B^(−2+o(1)) yields M_r≤B^(−2)exp(−Ω(n)+o(n)), since log B~n/τ. Contradiction. No exact norm support statement has yet been used beyond positive mass.

## 2. Full parity-grid quadratic localization and minor arcs

Write φ_j(t) for μ_j characteristic functions e(t a) with e(s)=exp(2πi s), and ψ_j(t) for the full uniform parity-grid centered square sum over d∈[0,B), d≡j. For each fixed η>0, there exist a finite set R of rational centers and a fixed U such that |ψ_j(t)|≤η outside their arcs |t−r|≤U/B², uniformly for both parity j and integer center.

Proof: write d=2l+j, K=B/2, so phase t(2l+j−m_B)^2 has quadratic coefficient 4t. Apply the previous complete quadratic differencing estimate to coefficient 4t; linear coefficient affects no absolute differencing bound. Dirichlet approximation of 4t with denominator q≤K^(3/2) gives bound O(q^−1 + log(2q)/K + q log(2q)/K²) for squared normalized sum. For q≥log² K this vanishes. For smaller q split l by residue mod q. At rational a/q for 4t the linear coefficient is (j−m_B)a/q, so the complete Gauss sum with quadratic and integer linear terms has bound √(2q) by differencing. The smooth residual factor e(β[l²+(j−m_B)l]) has derivative integral O(|β|B²), normalized Riemann sum error O(q/B+q|β|B). The normalized quadratic oscillatory integral O(min(1,(|β|B²)^(-1/2))) forces bounded q and |β|B². Since 4t is near a/q, t is near a rational of denominator≤4q. This proves the claimed localization with constants independent of j,m_B. These are the direct parity-grid versions of the pinned companion estimates.

On minor arcs outside R, decompose the full parity grid into retained S parity class and complement:

  |φ_j(t)| ≤ min(1,(1−β_j+η)/β_j).

Then the arithmetic average with weights p_j=β_j/(2α_B) satisfies

  sum p_j |φ_j| ≤ (1−α_B+η)/α_B.

The weighted geometric mean is no larger. If parity counts n'_j/n'→p_j (difference o(1)), and conditional characteristic functions are modified by o(1) uniformly (discarding o(1) probability or a small tilt), the same bound holds up to o(1). By (A) choose η and a fixed ρ<exp(−1/τ) so all such weighted geometric means ≤ρ for sufficiently large B. Parseval for either modified conditional square law is O(1/B), since each square has at most two digit preimages and bounded weights O(1/B). Reserving two factors of that conditional modulus, the mixed product integral on minor arcs is

  O(B^−1) ρ^(n'−2) = o(B^−2 / sqrt(n'))

whenever n'=n−o(n). This is why the total support density >1/2 can still control minor arcs despite a single sparse parity fibre. No individually dense >half parity assumption.

## 3. Persistent unit-frequency subgroup and exact residue compatibility

Argue by contradiction on any infinite subsequence where the selected fibre is AP-free. Extract a further subsequence on which all conditional |φ_j(t_0)| at the finite rational centers R have limits, m_B/B converges, and parity proportions converge. Let U_0 be those rational centers t_0 where BOTH conditional moduli tend to one. Origin included. This set is a finite subgroup of R/Z:

For a unit random phase Z, if |E Z|→1 then Z concentrates in mean-square around its mean direction (E|Z−E Z/|E Z||²=2−2|E Z|). Therefore for two persistent frequencies the product or quotient of their phases also concentrates, so both conditional moduli at sum/difference tend to one. If this rational sum/difference were not a center in R, eventually it would be in the minor arcs and violate the strictly <1 weighted bound above. Hence U_0 is closed under addition and inverse, thus equals {l/g : 0≤l<g} for a fixed positive integer g.

At 1/g (or trivial g=1) concentration on finitely many g-th roots implies for each parity j, after subsequence there is a fixed dominant square residue a_j mod g with probability→1. Let S'_j be the digits in this majority residue. Both retain 1−o(1) of their original parity class; union S' has |S'|>B/2 for large B. Thus S' contains antipodal a,b=a+B/2 and adjacent u,v=u+1. Because B divisible4, a,b have the same parity. The majority restrictions depend on this subsequence but are now fixed during the construction.

The importance of retaining original exact feasibility: there is a word with parity counts n_j and norm Q_B since M_r>0. For each of its exceptional digits outside S'_j, record residue (d−m_B)^2−a_j in Z/g. Their sum is Q_B−sum_j n_j a_j mod g. This residue can be matched by a submultiset of at most g−1 exceptional digits: whenever ≥g entries remain, prefix sums including zero yield a nonempty consecutive zero-sum sublist; delete it, iterating. These exceptional digits will be placed identically in padding, in positions of matching parity. This works even for rare residue classes of vanishing probability and makes no unjustified lattice-span assumption. It preserves the required deviation modulo g, not necessarily original exceptional counts or values beyond that residue.

## 4. Selected parity orbit and actual reset AP

Partition parity patterns into four-position blocks. A block is GOOD if positions0,2 both have the fixed parity of a and positions1,3 are complementary. Under product parity probabilities p_j bounded away from zero and one, good blocks independently have probability p_a²*2p_0p_1 bounded below. Thus patterns with fewer than c n good blocks (some fixed c>0) have exponentially small product probability. Since Pr(P)≥exp(−o(n)), their removal leaves probability exp(−o(n)).

Swapping complementary positions1,3 in a good block preserves the set of good blocks, total parity count and the product measure of every pattern. Choose integer h=o(n) with 2^h Pr(P_good)>1; e.g. ceil(log2(1/Pr(P_good)))+1. Partition all patterns with enough good blocks into suborbits that allow swaps only in the first h good blocks; every suborbit has 2^h patterns of equal probability. If P_good contained at most one per suborbit, its measure would be at most 2^−h. Thus choose distinct p,p' in P differing on a nonempty set J of at most h good-block swaps, preserving parity count r and feature target G=t.

For each changed block use the exact rectangle
 X=(b,u,a,v), Y=(a,v,b,u), Z=(b,v,a,u), W=(a,u,b,v)
in S'. Depending on orientation, use ordinary AP (X,Y,Z) or (Y,X,W), midpoint parity p, first endpoint parity p', second endpoint parity p. All three histograms identical on block; signed AP step ±(B³−B)/2 and terminal carry zero. Concatenate; identical padding remains to choose. Greatest nonzero geometric step dominates lower signed steps so full AP proper.

Let n'_j be remaining parity counts after changed blocks and the ≤g−1 reserved exceptional digits in suitable same-parity positions. Both n'_j=n_j−o(n) are Ω(n), since changed blocks O(h)=o(n). Let Q' be required residual norm after subtracting common rectangle scores and exceptional scores. By exact residue compatibility,

  Q' ≡ sum_j n'_j a_j mod g.                                   (2)

Removing o(n) scores each ≤B² shifts normalized mean by o(1), and conditioning majority classes changes their individual means by o(1). Using (1), Q'/(n' B²) (n'=sum n'_j) is within o(1) of the majority conditional mixture mean.

## 5. Positive exact scattered padding via mixed-parity local limit

Each majority normalized digit measure is dense (Ω(B) digits), dominated in every weak limit by a fixed multiple of Lebesgue measure. The normalized square function (x−m_B/B)^2 is nonconstant on any positive-measure set. By compactness its variance has a uniform positive lower bound in each majority parity distribution. This remains true under bounded exponential tilts of the normalized square. Hence the derivative of the weighted mixture mean under a common tilt θ is uniformly positive near0. Since target average differs by o(1) from untilted mean, the intermediate value theorem yields a common θ=o(1) matching total expected norm EXACTLY Q'. We show positive local mass under that tilt; tilting does not change support.

Write χ_j(t) for tilted integer-square characteristic functions. Relative to original conditional φ_j they change by o(1) uniformly (conditioning and θ=o(1)); minor arc bound of §2 applies with n'_j. At rational centers outside U_0, at least one original conditional modulus has limit strictly below1, giving a uniform gap in sufficiently small scaled offset |u| near0 (uniform Lipschitz in u). At any bounded-u arc with u bounded away from0, any conditional modulus approaching one would after subsequence have unit phase average of
 e(t_0(d−m_B)^2 + u(d−m_B)^2/B²)
over a limiting positive-density measure, with at least one rational residue class having positive limiting mass. Because u has nonzero limit and m_B/B converges, a nonconstant quadratic has only finitely many preimages of any fixed circle phase on [0,1]. Unit phase average would force mass concentrated there, impossible. Thus all arc portions away from small neighborhoods of U_0 are bounded away from one in at least one conditional factor. Their integrals are O(B^−2 exp(−c n'))=o(B^−2/sqrt(n')) because each parity count Ω(n') and total finitely many arcs.

In a small scaled neighborhood of origin, use normalized square variable Z_j and centered characteristic function. For fixed v and u=v/sqrt(n'), Taylor expansion (uniform bounded supports) gives product after multiplying by e(−u Q'/B²) equal to
 exp(−2π² v² σ_bar² + O(|v|³/sqrt(n'))),
where σ_bar² is weighted average of tilted conditional variances, bounded above and below. For |u| sufficiently small, modulus ≤exp(−c n' u²) by the same uniform variance and bounded support (or |χ|² as paired cosine). Dominated convergence on v (subsequence of variance limits if necessary) yields a strictly positive origin integral asymptotic c_*/(B² sqrt(n')) with c_* bounded away from zero. Exact expected-mean matching removes linear phase. At any t_0=l/g∈U_0, majority residues give χ_j(t_0+u/B²)=e(t_0 a_j)χ_j(u/B²). By (2), the inverse Fourier integrand there is IDENTICAL to its origin translate, so all g major contributions add positively. Other arcs and minor arcs negligible as above. Fourier inversion therefore gives strictly positive probability of EXACT integer norm Q' in this mixed-parity tilted padding law.

Select any such padding digits and place them in positions of matching parity, with the reserved exceptional digits placed identically. The resulting three full words have exact norm Q_B, parity p',p,p and feature t; their ordinary positional AP is proper. This contradicts the chosen AP-free subsequence and proves the theorem. No approximate interval-to-integer completion or hidden uniform residue-span assumption.

## Limitations and next target

This theorem critically uses the strict aspect margin (A) to make the minor arc integral smaller than the B−2 local scale; it is not a proof at arbitrary aspect/density. The high-mass condition (B) may be false for deliberately chosen smaller bins; a stronger entropy-loss theorem would require tilted parity distributions and paired conditional composition rate. B divisible4 ensures antipodal pair same parity; general even B needs different feature trade or residue labels. Arbitrary proper thinning of contaminated bins is untouched. The finite subgroup and zero-sum argument is valid for each extracted subsequence; the proof of eventual contamination is by contradiction, not a uniform explicit finite cutoff.

Finite controls are not substitutes for the analytic local-limit argument. No publication or full Lean compilation performed during C07 resource work.


## 6. Quantitative entropy tax for arbitrary selected full parity-score bins

The preceding theorem can be strengthened to an explicit positive exponential loss (conservative constants, not optimized). Fix α,τ as in (A), put

  γ=(α−1/2)/2,
  v=(γ/1024)^4,
  ρ=(1−α)/α,
  r0=(ρ+exp(−1/τ))/2,
  A0=τ log(1/r0)>1,
  c*=min{γ^4/1000, 1/10000, [v(r0−ρ)/1000]^2, (A0−1)/(100A0)} >0.

For every sufficiently large B under the stated limit hypotheses, every full selected parity-score norm bin of mass at least |S|^n B^(−2) exp(−c* n) is contaminated. Thus all AP-free full bins incur at least the explicit entropy tax c* n beyond the usual quadratic score scale. Normalized natural-log architecture loss ≥(ln(1/α)+c*)sqrt(τ)+2/sqrt(τ). This is not a bound on unrestricted r3, and the numerical c* may be far too small to exclude a competitive rare-bin proposal. The strict aspect margin remains essential to this proof.

Proof: write c=c*. Repeat §1 with this mass threshold. Uniform suffix multiplicity and polynomial number of parity counts imply, for sufficiently large n, a count r with Pr(P)≥exp(−2cn) and conditional norm mass M_r≥B^−2 exp(−2cn). Hoeffding therefore gives |r/n−p_1|≤2 sqrt(c): otherwise the parity-count probability is ≤2exp(−8cn). Similarly the difference of normalized target mean from the mixture mean ≤2 sqrt(c), because after two-digit conditioning a deviation >2 sqrt(c) n forces eventually ≥(3/2)sqrt(c) n prefix deviation and probability ≤exp(−(9/2)cn), multiplied by B^−2 exp(o(n)). These contradictions use c fixed positive as B grows.

Extract same persistent finite frequency subgroup from the ORIGINAL conditional laws, before tilting; majority square residues and exceptional selection unchanged. For large B, s_j≥γB and p_j≥γ, hence good block probability p_a² 2p_0p_1 ≥2γ^4. There are floor(n/4)≥n/5 blocks, so good count below γ^4 n/5 has probability at most exp(−γ^4 n/20) by multiplicative Chernoff. This is negligible compared with exp(−2cn) because c≤γ^4/1000. Thus Pr(P_good)≥(1/2)exp(−2cn), and first-h suborbit argument works with h=ceil(log2(1/Pr(P_good)))+1≤6cn for sufficiently large n, less than γ^4 n/5. It changes at most 24cn digits; adding ≤g−1 exceptions gives total removed R≤25cn eventually. Therefore N=n−R≥(1−25c)n, R/N≤26c, and remaining parity proportions differ from original p_j by at most 2 sqrt(c)+26c≤3 sqrt(c), since c≤10^−4. Both counts remain Ω(n) because c≤γ^4/1000.

After removal, the target mean changes by at most R/N≤26c (normalized scores in [0,1]); the mixture mean changes by at most R/N≤26c from changed proportions and o(1) by majority conditioning. Hence residual average target differs from untilted majority mixture mean by at most 2 sqrt(c)+52c+o(1) ≤4 sqrt(c) eventually. The congruence (2) is exact as before.

Uniform quantitative variance: majority parity support has ≥γB/2 digits for large B. Under any tilt |θ|≤1, each digit has mass≤2e²/(γB)<16/(γB). The preimage of any interval of normalized squared scores of width ℓ has total ordinary length ≤2 sqrt(ℓ) (on at most two monotone branches); hence contains ≤2B sqrt(ℓ)+2 grid points. With ℓ=(γ/256)^2 its probability is at most 1/8+32/(γB)≤1/4. Centering such an interval at the mean yields variance≥3ℓ²/16 ≥v. This bound holds for both parity laws and their weighted mixture derivative. By the intermediate value theorem, the common tilt matching the residual mean satisfies |θ|≤4 sqrt(c)/v, since this is <1 by the chosen c. We may use the looser 10 sqrt(c)/v bound.

For minor arcs, original weighted arithmetic bound is eventually ≤ρ+(r0−ρ)/4 by taking the full-grid threshold η sufficiently small. Changed parity counts, including reserving two Parseval factors, alter this weighted bound by ≤4 sqrt(c) eventually. Majority conditioning changes it by o(1). Tilt changes each characteristic function by at most exp(2|θ|)−1≤8|θ| (|θ|<1/2), so total new weighted bound ≤ρ+(r0−ρ)/4+4 sqrt(c)+80 sqrt(c)/v+o(1) <r0, using v<1 and sqrt(c)≤v(r0−ρ)/1000. The minor integral therefore O(B^−1)r0^(N−2)=o(B^−2/sqrt(N)): indeed (1−25c)A0≥A0−(A0−1)/4>1 and n/log B→τ.

At persistent unit centers the majority score residue remains exact, independent of tilt. For other centers a tilted modulus tending to one would imply the ORIGINAL conditional modulus tends to one: bounded tilt density ratio is bounded above and strictly below, and conditioning changed o(1) of mass, so concentration of the circle phase under tilt implies concentration under the original law. This contradicts the persistent classification. Away from zero scaled offset the positive-density phase-level-set argument is equally valid under bounded tilt. Consequently the same major-arc gaps and lattice-compatible origin Gaussian argument of §5 give positive padding probability (variance lower bound now explicit). No need θ→0 for this part. The signed block AP with exact chosen Q and G follows as before.

All constants are fixed real numbers determined solely by α and τ; this is quantitative in the exponent, not an explicit finite B cutoff. The constants rely only on standard bounded-variable concentration and elementary square-level measure estimates; their usefulness is a rigorous selected-bin entropy tax, not a claim that the optimized coefficient reaches 2.5 or 2.


Independent internal mathematical review (separate reviewer audit_aux, 26 Dec UTC): parity-grid localization, weighted minor-arc exponent, finite persistent subgroup closure, exact exception compatibility, near-unit phase matching and bounded-tilt variance proof, and the explicit entropy-tax constants were adversarially inspected with no material gap identified. This is internal analytic review, not external peer review or a complete Lean proof. Exact arithmetic controls in result.json cover 2040 exception residue cases, 1200 finite annihilator subgroup cases, 2027 weighted minor inequalities, 110 actual scattered selected-score APs using independent integer dynamic padding, and retain 50 finite cases with too few good orbit blocks. These finite tests do not replace the analytic local limit.
