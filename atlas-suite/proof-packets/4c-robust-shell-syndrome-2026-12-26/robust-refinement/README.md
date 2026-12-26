# Central norm robust deletion refinements (independently internally reviewed)

Companion to reviewed base proof Dot-4c-Central-Norm-Robust-Thinning-2026-12-26. The base §§1–6 passed separate internal analytic review. The material here §§7–8 is an original analytic refinement, author checked, exact finite controls passed, and independently internally reviewed by a separate internal mathematical reviewer on 26 December UTC. §9 is an explicitly open research target, not an established theorem. No external peer review or complete Lean proof is claimed. No public edit. It proposes stronger necessary deletion fractions ≥2−sqrt(3)−o and ≥1/3−o under the same central full-digit norm shell assumptions, still no exponential or global 4c claim.
## 7. Explicit refinement: at least 2−sqrt(3) of a central shell must be deleted asymptotically

The preceding constant-fraction theorem can be sharpened by treating the pair matrices' central Gaussian contributions exactly, rather than only upper bounding their mass. Under the SAME full-digit, even-radix and central-band hypotheses, every AP-free subset retains at most sqrt(3)−1+o(1) of the full shell (about 73.2%). This is a necessary repair fraction, not an achieved optimal deletion, not an exponential penalty, and not a numerical 4c record.

### 7.1 Pair zero-state mass and rational gauge

For the paired carry matrix at t=0, the limiting P_pair again has identical rows π_pair: input carries divided by B vanish, leaving free normalized digits uniform on the cube. Some π_pair components vanish for shared midpoint (opposite nonzero carries); all limit rows have the SAME recurrent support J={d:π_pair(d)>0}, and the limit has simple eigenvalue1, other eigenvalues0 whether or not some states transient. In both configurations J contains (0,0), (−1,0) and (0,−1), each with positive-volume digit region; e.g. shared midpoint y=3/4 and x=1/8, x'=3/4 gives outgoing(−1,0), interchangeable for (0,−1), and shared endpoint x=1/2,y=7/8,y'=1/2 gives (−1,0). Strict interior neighborhoods are implicit. No pair irreducibility assumption.

For a rational center, the limiting character matrix L obeys |L_(c,d)|≤π_pair(d). If spectral radius1, a maximal-modulus eigenvector row and triangle equality force all coordinates with indices in J to have maximal modulus. Applying equality on every row indexed by J then forces all transition phase averages unit for c,d∈J. These selected transitions have full residue grids in their positive-volume cells. At c=d=(0,0), constancy of polynomial phase obtained by free variables set to 0,1 (and pair combinations) forces all displayed diagonal and cross coefficients in §2 to be integers. At c=(−1,0), d=(0,0), only first k0=Bd−c changes to1; its linear term −2t_z forces 2t_z∈Z. Likewise c=(0,−1) gives 2t_z'∈Z. Hence only four candidate centers:
- shared midpoint: t_x=t_z=a/2, t_x'=t_z'=b/2, t_y=0;
- shared endpoint: t_z=a/2,t_z'=b/2, t_y=t_y'=0,t_x=(a+b)/2 mod1,
with a,b∈{0,1}. Formula follows explicitly from integer diagonal coefficients and cross conditions, not invertibility modq.

At these centers all variable polynomial terms are integral, constant phase is (−1)^(a c+b c') since B even. Limit matrix is rank one signed rows times π_pair, sole possible nonzero eigenvalue E_{π_pair}[(−1)^(a d+b d')]. Each marginal has single-carry π, so one-flag means vanish. For double flag:
- Given shared normalized midpoint y, the two independent free endpoints yield independent conditional carry outcomes with P(d=0|y)=g(y)=1−|2y−1|=2min(y,1−y). Thus π_pair(0,0)=E g²=1/3 and the double-flag signed mean is E(2g−1)²=1/3.
- Given shared normalized endpoint x, the two independent free midpoints each give d=0 with probability1/2 (d=+1 probability x/2, d=−1 probability(1−x)/2). Hence π_pair(0,0)=1/4 and double-flag signed mean0.

All nonorigin candidate spectral radii <1. Same finite-center compact contraction argument as §4 eliminates their contributions. For scalar norm law, only origin possible: rational phase of t(x−m)^2 constant on all residues forces t∈Z via x−m=0,1.

### 7.2 Pair centered covariance and local limit constants

Pair matrices at zero have exactly uniform marginal digits in every input state for all five role-variables. Thus their centered first derivatives applied to the all-ones vector vanish, and simple leading eigenvalue derivative calculation of §5 applies, NO irreducibility assumption: rank-one limit with isolated simple eigenvalue1 suffices for uniform spectral contours. For shared midpoint, given y the free x,x' are independent uniform and z,z' are their independent permutations; pairwise independence holds except each pair (x,z),(x',z') has conditional parity correlation O(1/B) as in §5. For shared endpoint, given x the free y,y' independent; z,z' conditionally independent uniform on their respective parity classes; their conditional square means differ from overall μ_B by O(1/B), so Cov(z,z')=O(B^−2); (x,z),(x,z') covariance O(1/B); other pairs independent because of independent free variables or the uniform x permutation for fixed y. All marginal variances equal v_B. Consequently centered leading eigenvalue Hessian is −4π²Σ_B with Σ_B=v_B I_5+o(1), uniformly PD. The same Gaussian integral and spectral projection at initial/final (0,0) yield exact asymptotic constants in dimension5 with π_pair(0,0) as above. Scalar dimension1 analogous. All five target coordinates Q have bounded same normalized deviation, and compact subsequence argument gives uniform relative limits.

Put d_B=(Q/B²−n μ_B)/sqrt(n) and f_B=(2π v_B)^(-1/2) exp(−d_B²/(2v_B)), bounded above and below by positive constants. Let R_B=B^(n−4)n^−1 f_B². Denote shell size A_n=|A|. Then uniformly in the stated central band,

 A_n ∼ B^(n−2)n^−1/2 f_B,
 T0 ∼ (1/2) B^(2n−6)n^−3/2 f_B³ ∼ (1/2) A_n R_B,
 sum m_y² ∼ (1/3) B^(3n−10)n^−5/2 f_B⁵ ∼ (1/3) A_n R_B²,
 sum e_x² ∼ (1/4) A_n R_B².

Here m,e denote proper ordered role degrees as in §6; the pair local limits initially count all triples, including diagonals. Removing the one trivial triple per shell vertex changes first moments by A_n and second moments by at most twice first moments plus A_n, negligible since R_B→∞. Unordered T∼A_n R_B/4. Also sum e_x∼A_n R_B/2. Thus average (e_x/R_B−1/2)²→0, i.e. endpoint ordered degree is asymptotically regular in L² on this shell.

### 7.3 Weighted final digit moment identifies midpoint degree profile

Let g(y)=2min(y,1−y). For any word Y let y_top denote its most significant digit and g_Y=g(y_top/B). Count the ordered AP triples weighted by g_Y. Its Fourier coefficient is obtained by replacing ONLY the final transition M_B(t) by the weighted matrix N_B(t) whose summand has additional bounded factor g(y/B). Initial and final states unchanged. All the minor and nonorigin major bounds apply to the n−1 unweighted factors, with weighted factor norm≤1. At origin scaled frequency u=v/sqrt(n), the centered weighted matrix converges to its zero-frequency limit, and the leading projector tends 1π. Its (0,0) final matrix factor becomes sum_c π_c N_lim(c,0)=∫_0^1 g(y) P(d=0|y)dy=∫ g²=1/3. Thus the weighted Gaussian count is asymptotic to A_n R_B/3.

Likewise scalar norm count weighted by ANY bounded continuous function w(y_top/B) replaces the last scalar factor by its weighted digit sum. Origin amplitude tends ∫_0^1 w, other arcs negligible, so conditional top digit converges weakly to uniform. In particular average_A g_Y²→1/3 and the distribution of g_Y tends uniform on [0,1].

Subtracting trivial triples from weighted count is negligible. It follows average_A (m_y/R_B−g_Y)²→0, because the three expanded terms tend 1/3, −2/3, 1/3. Combined with endpoint regularity,

 average_A (deg(y)/R_B−(1/2+g_Y/2))² → 0

for unordered degrees. This is a full L² statement, not an assumed uniform per-vertex bound.

### 7.4 Deletion bound from the degree profile

Let a sequence of deletion fractions δ_B=|D0|/A_n tend to δ along any subsequence. L² control and Cauchy–Schwarz ensure uniformly for any chosen deleted set that sum_{D0} deg/(A_n R_B) differs from average over those vertices of profile (1+g_Y)/2 by o(1). Moreover g_Y≤(1−δ)+(g_Y−(1−δ))_+, and top-digit weak uniformity yields

 limsup (1/A_n) sum_{D0} g_Y ≤ (1−δ)δ + ∫_0^1 (t−(1−δ))_+ dt = δ−δ²/2.

Hence maximal normalized incident degree removed ≤δ−δ²/4+o(1). Hitting every proper AP requires T/(A_n R_B)→1/4 ≤ δ−δ²/4. Solving δ²−4δ+1≤0, with δ∈[0,1], gives δ≥2−sqrt(3). As every subsequential limit has this property, arbitrary AP-free proper selection retains at most sqrt(3)−1+o(1). This does NOT prove the fraction attainable, and no extension to rare norm layers, scattered supports, odd bases or leading-coefficient barrier is implied.

## 8. Stronger explicit one-third deletion lower by restricting top-digit steps

Under the same central shell hypotheses one can improve the preceding necessary fraction to

  liminf deleted fraction ≥ 1/3,

so any proper AP-free subset has size at most (2/3+o(1)) of the central full shell. This is still ONLY constant-fraction resistance, not a claim of optimality or a global rate.

Fix any 0<η<1/4. Count only APs whose most significant digit deviations from midpoint satisfy BOTH |x_top−y_top|≤η B AND |z_top−y_top|≤η B (integer cutoff implicit). This symmetric condition is invariant under endpoint reversal, including finite incoming carry ±1, so ordered-to-unordered conversions remain exact. In the normalized top-digit limit, outgoing carry0 means z=2y−x, so restriction is |x−y|≤η (the two deviations agree in the limit).

For fixed top midpoint t∈[0,1], allowable free endpoint x has interval length
  l_M(t)=2 min(η,t,1−t).
For fixed first endpoint t, allowable free midpoint y must satisfy |y−t|≤η and 0≤2y−t≤1, giving interval length
  l_E(t)=min(η,t/2)+min(η,(1−t)/2).
Both continuous and ≤2η, with E l_M=E l_E=2η−2η² under uniform top coordinate.

Repeat the weighted final-transition argument of §7.3, now with indicator of the symmetric top-step restriction rather than just a function of one top digit. The weighted matrix entry norm is still ≤1, so n−1 unweighted powers supply all minor, nonorigin and Gaussian domination estimates. In the origin scaled limit its normalized Riemann sum converges to the indicated top-digit polygon integral: the indicator discontinuities lie on a finite union of measure-zero planes, and the incoming carry divided by B tends zero. Thus no continuity assumption on this indicator is needed. For ordered restricted APs Tη,0, outgoing zero probability after applying the weight is ∫ l_M=2η−2η² for each input carry. Hence Tη,0/(A_n R_B)→2η−2η². Removing diagonals and dividing by2 gives proper unordered Tη/(A_n R_B)→η−η². In particular these are many actual restricted proper APs, not a proxy.

Let mη(y),eη(x) be restricted ordered midpoint and first-endpoint degree. To count their squared sums, use the SAME five-role pair matrices and weight the final transition by the product of the two top-step indicators, one for each AP. Earlier localization, rational gauge and Gaussian estimates are unchanged for the n−1 unweighted factors; the weighted final matrix contributes only its zero-frequency limit integrated over free top digits. At fixed shared midpoint t, the two endpoints are independently integrated with length l_M(t), and analogously two independent midpoints at a shared endpoint yield l_E(t). Thus limiting final amplitudes are exactly ∫ l_M² and ∫ l_E². It follows

  sum mη(y)^2 /(A_n R_B²) → ∫ l_M²,
  sum eη(x)^2 /(A_n R_B²) → ∫ l_E².

Identical/overlap pair counts still included, harmless for the asymptotic as R_B→∞. To obtain mixed first moments with target profile, weight the single-AP final transition by its indicator TIMES l_M(y_top/B) or l_E(x_top/B). Its limiting integral is again ∫ l_M² or ∫ l_E². Conditional top-digit uniformity on A (§7.3 scalar) supplies the remaining square moments. Therefore
 average_A (mη/R_B−l_M(top))² →0,
 average_A (eη/R_B−l_E(top))² →0.

As before the restricted unordered degree is mη/2+eη, so its normalized profile is l_M/2+l_E ≤3η everywhere. If D0 is any deletion set hitting all APs, it hits this symmetric restricted family, and by Cauchy L² approximation (uniform over choices of D0),

 Tη/(A_n R_B) ≤ sum_{D0} degη/(A_n R_B) ≤ 3η |D0|/A_n + o(1).

Take any subsequential deletion fraction δ and limit B→∞ for fixed η to obtain η−η²≤3η δ, hence δ≥(1−η)/3. Now let fixed η decrease through positive constants. Since the deletion sequence and its limit did not depend on η, δ≥1/3 follows. This argument deliberately takes limits in this order; it does not claim a uniform bound for η tending to zero with B or exact regularity of top-restricted finite graphs.

The one-third threshold is necessary, NOT claimed sufficient or optimal. Iterating this constant loss over a growing number of blocks is unjustified. Even for ordinary coordinatewise APs on a fixed finite integer alphabet P⊂[0,M], a largest equal sum of squared BLOCK VALUES in P^t is coordinatewise AP-free and has density at least 1/(tM²+1), so constant deletion losses for one block cannot simply multiply into exponential loss under tensor powers. Actual cross-block carries and growing score range need independent proof.

## 9. Open higher AP transfer (not an established theorem)

If one could count all fixed-k APs in the central shell with nearly uniform restricted role degrees as above, every proper AP-free subset would retain at most r3(k)/k, potentially forcing o(1) retention as k grows. But k>3 has k norm frequencies and only three free-variable quadratic coefficients per single transition, so the full-rank localization argument in §2 no longer applies directly. Carry-dependent phase constraints or other methods are necessary. No higher-AP extension is claimed.

Reviewed base manifest SHA256: dc4bbc36062f32791ff508df0e3c6c11c2ecb62a314ec44b83e9c29bcf01b87c


Independent internal analytic review receipt (separate internal review, 26 Dec UTC): §§7–8 PASS. Recurrent pair support rational gauge uses required positive rows, candidates nonorigin eigenvalues 0 or 1/3; within-step five-role covariance and stationary projection exact limits; weighted final-step Gaussian amplitude and L² midpoint/endpoint profiles validated. Symmetric BOTH-deviation top-step restriction and conditional product integrals yield bound ≥(1−η)/3 for each FIXED η>0; ordered limit η↓0 gives one-third. No uniform small-η or stronger exponent inferred. §9 appropriately remains open by quadratic coefficient rank defect. This receipt is internal reviewer judgment, not external peer review.
