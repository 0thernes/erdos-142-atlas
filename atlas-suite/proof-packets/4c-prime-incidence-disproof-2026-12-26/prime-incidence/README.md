# Maximal leading AP incidence in largest square shells of the parity-state 3/4 parent, prime-base family

Analytic theorem with independent finite arithmetic controls. This is a scoped falsification of the relaxed conditional incidence gate for the raw complete largest or constant-factor near-largest square-score shells of the specified parent. It is NOT a global lower bound on Erdős #142 4c, does not rule out proper subfiber selection or alternative cleanup, and does not cover arbitrary bases or other parent languages.

## 1. Statement

Let B=16P with P an odd prime, n→infinity and 0<c1≤log B/n≤c2<infinity. Let k=3B/4. A valid word of n radix-B digits is read low-to-high, previous digit initially even; digit x_i belongs to {0,...,k-1} if previous digit even and {B-k,...,B-1} if previous digit odd. The integer value is sum_i x_i B^i. Let Q(x)=sum_i x_i^2, and A_R the complete valid shell Q=R, size s_R. If s_R≥c max_t s_t for fixed c>0, let T_R count proper ordered integer APs (X,Y,Z) inside A_R (X+Z=2Y, X!=Z). Then uniformly over all such shells,
 log_B(T_R/s_R)/n → 1.
The same leading conclusion holds for unordered endpoints, dividing T by 2.

In particular the previously proposed conditional gate log(T/s)=o(n^2), with log B proportional to n, is false along this prime-base family for every such complete shell. The random prime-padding dilation + elementary deletion budget D~p*s/T then yields log D/log p→0 instead of 1 (p comparable to B^n). This refutes that particular sufficient incidence criterion, NOT every possible AP-removal strategy.

## 2. Exact 20-digit block example and general block family

Use fixed integer m≥8, block length K=2m+4. Initial and terminal state even, and initial/final signed carry 0.

Choose even a in [P,2P-2], set b=a+B/2, choose even d in [4P,8P]. Let even Delta in [0,P] to be specified, and form four-digit carry gadget
 X=(a+Delta,b,b+1,d),
 Y=(b+Delta,a,b+1,d),
 Z=(a+Delta,b+1,b,d).
The signed carry equations delta digit+c_i=B c_(i+1), with delta=X+Z-2Y componentwise, have carries -1,+1,0,0. States after rows (endpoint,middle,endpoint parity) are 000,001,110,000. All ranges valid: row1 a+Delta and b+Delta≤11P-2<12P; row2 all low b,b+1≤10P-1; row3 b+1 low for X,Y and b high for Z; row4 d in the common low/high intersection and even. Thus every block starts/ends even and carries telescope to actual integer AP. At Delta=0 the three digit multisets coincide (different words). Shifting first row of each by Delta changes both Q(X)-Q(Y), Q(Z)-Q(Y) by -B Delta. Initially those differences zero, so both are now exactly -B Delta.

Append two halves of m ordinary columns. Let H=floor(P/(4m)), choose g_i in {1,...,H}, with S=sum g_i^2 divisible by P. Choose all y_i even in a fixed positive-length normalized interval within (1/2,5/8) containing sqrt(5/16), narrow as needed. Let D=sum y_i g_i. Independently choose another pair g'_i,y'_i with the SAME S,D. In first half midpoint y_i, endpoint deviations +4g_i,-4g_i; in second half midpoint y'_i, deviations -4g'_i,+4g'_i. All digits even, all low intervals valid since 4g_i≤P/m and normalized interval stays a fixed margin from both low boundaries (m≥8 suffices for chosen range). Carry0 in every ordinary column. Square difference of each endpoint versus midpoint in both halves totals 32S: the linear terms cancel by equality of D, and two norm contributions 16S each remain. Set Delta=2S/P, an even integer, positive and ≤2m H^2/P≤P/(8m)≤P. Then B Delta=32S exactly. Both entire endpoint square score differences vanish. This is a proper AP with all three scores equal, even state and carry0 at end.

For explicit m=8, length20, one may take y_i in [9P,(9+1/8)P] even, g_i≤P/32, and the stated a,d ranges. The exact count construction below yields Omega(B^28) distinct ordered proper APs.

### Counting g solutions (self-contained elementary Gauss argument)

Write e_P(x)=exp(2 pi i x/P). For t!=0 mod P and any r, complete quadratic sum G(t,r)=sum_x e_P(t x^2+r x) over x mod P has squared modulus P: expand absolute square, put h=x-y, inner y sum of e_P(2thy) vanishes except h=0 since P odd prime. For interval I={1,...,H} its Fourier coefficient hat I(r) has magnitude ≤min(H,P/(2 min(r,P-r))) for r!=0 by geometric-series formula and sin bound. Thus sum_r |hat I(r)| ≤P(2+log P). Fourier completion gives |sum_{g=1}^H e_P(tg^2)|≤sqrt(P)(2+log P) for t!=0. Orthogonality then bounds the number of m-tuples with S=0 mod P as
 H^m/P + error of magnitude ≤ P^(m/2)(2+log P)^m.
For fixed m≥8, H~P/(4m), main order P^(m-1) dominates error. Therefore at least c_m P^(m-1) such g for all sufficiently large primes P (no requirement on arithmetic of individual norm beyond divisibility).

There are Omega(P^m) choices of even y in the fixed midpoint interval. Thus M=Omega(P^(2m-1)) first-half pairs (g,y). S and D are nonnegative integers of size O_m(P^2), so at most O_m(P^4) exact ordered (S,D) classes. Cauchy-Schwarz yields at least M^2/O(P^4)=Omega(P^(4m-6)) ordered matching pairs of halves, including identical half pairs. Independently choose a,d (Omega(P^2) choices). The resulting full ordered AP triple uniquely determines its parameters: a=Y second digit, b=a+B/2, Delta=Y first minus b, d=Y fourth, then ordinary midpoints and signed endpoint deviations recover both g halves. No collision between distinct chosen parameters. Hence at least c B^(4m-4) distinct ordered equal-score proper AP blocks for fixed m and fixed positive-length midpoint interval, all reset even and carry0.

Uniform block score control: choose m sufficiently large and ordinary midpoint interval narrowly around sqrt(5/16)B. The 2m ordinary midpoint squares normalized by B^2 are uniformly near 5/16; the four gadget squares lie in [0,1] after normalization and their fraction 4/K tends to zero as m grows. Thus for any fixed delta>0, by choosing fixed sufficiently large m and sufficiently narrow positive-length rational normalized interval, EVERY block's common score divided by K B^2 lies within delta of 5/16. Constants in block count depend on these choices but not on B,n.

## 3. Every largest or constant-factor near-largest shell is central

Uniform valid word has independent r_i uniform in {0,...,k-1}, with x_i=r_i+(B/4)*(r_(i-1) mod2) for i>1 and x_1=r_1. This is exact because B/4 is even and digit parity equals r_i parity; each row has exactly k choices. For i≥2, prior r parity fair and independent of r_i. The normalized expected x_i^2/B^2 is average of bottom interval and shifted top interval means, 5/16+O(1/B); first digit contributes only O(1) in total. Hence expected Q/B^2=5n/16+O(n/B+1).

For any prefix length N0, changing one independent r_i changes at most normalized squares i,i+1, by at most2 in total. Bounded-difference concentration (Doob martingale + Hoeffding's exponential lemma) gives
 Pr(|Q_prefix/B^2-E|≥t)≤2 exp(-t^2/(2N0)).
Use N0=n-4. If R/(nB^2) lies outside any fixed delta-neighborhood of 5/16, every prefix of length n-4 extensible to a word of score R has deviation ≥delta*n/2 for large n,B, because final 4 digits contribute ≤4B^2. Thus such prefixes at most 2 k^(n-4) exp(-delta^2 n/8).

For each prefix, the number of last-four completions of exact score is bounded by Jacobi's four-square formula (ignore all digit and state restrictions). For integer t>0, r4(t)≤24 t(1+log t) using divisor sum bound sigma1(t)≤t sum_{j≤t}1/j; r4(0)=1. Last-four score t≤4B^2 gives O(B^2 log B) completions. Classical formula source NIST DLMF 27.13 (https://dlmf.nist.gov/27.13), which also directly implies Lagrange four-square existence. Thus any tail shell
 s_R ≤ C k^(n-4) B^2 log B exp(-delta^2 n/8).
Max shell ≥k^n/(n(B-1)^2+1). Ratio tail/max ≤C' n log B exp(-delta^2 n/8)→0 for log B=O(n). Therefore all shells with size at least a fixed positive multiple of max have R/(nB^2)→5/16, uniformly. No assumed local limit law.

## 4. Abundant exact common padding, uniformly over every central residual integer

Let p be remaining length with p a fixed positive fraction of n, required residual integer q such that q/(pB^2) lies in a fixed small neighborhood of 5/16, e.g. [0.28,0.35]. Starting previous-even, we construct at least B^(p-o(n)) valid common suffixes of EXACT score q, ending even. Assumptions B/sqrt(p)→infinity, B→infinity (given log B proportional to n). All constants uniform for q in the indicated interval.

Residue correction: put h=q mod4 (0..3) pairs (1,B/2). Each valid from even, odd 1 low then even B/2 high, resets even. Their score h(1+B^2/4) congruent q mod4 since B divisible16. Subtract their length 2h and score, giving q' divisible4 and p'=p-2h.

Reserve r=ceil(100 sqrt(p)) of remaining positions (for large p, r<p'). Let t=p'-r free even low digits and M=floor((k-1)/2); largest allowed even low digit is 2M, Qmax=(2M)^2≥B^2/2 for large B. Target free total expectation q'-(r-4)Qmax/2, per-digit expectation mu. Since r=o(p), mu/B^2 remains in a fixed interval e.g. [0.25,0.40] for large p,B.

Choose free digits independently uniform from a sliding interval of h_B=floor(B/100) consecutive even low digits. There is a starting even digit within [0.4B,0.65B] whose squared mean differs from mu by at most 4B: at low start the mean normalized is below 0.25, at high start above 0.40, shifting the start by2 changes squared mean by at most4B. The available interval ends below .75B. Thus total expectation error ≤4tB. Variance of total free score ≤t B^4. Chebyshev gives at least 99% of free words within 10 sqrt(p) B^2 of their expectation. Consequently each such free word leaves residual q_res in [0,(r-4)Qmax] for large p, because the chosen expectation centers this reserve interval and half its width ≥(r-4)B^2/4, while 4tB=o(sqrt(p)B^2) by B/sqrt(p)→infinity. Residual divisible4 since all free digits even.

Write q_res/4=j M^2+u, 0≤u<M^2; then j≤r-4. Fill j reserve digits by 2M. By Lagrange four-square theorem, represent u as sum of four integer squares (magnitudes ≤M), fill 4 digits with twice their nonnegative magnitudes and rest zeros. This uses exactly r slots, all even low digits. If j=r-4, u=0, valid. It reaches q exactly including residue pairs. For each free word choose a deterministic such completion; injection because free positions retained. At least 0.99 h_B^t distinct suffixes, which is ≥B^(p-o(n)) (t=p-O(sqrt(p)), h_B≥B/200, fixed constants). No assumption that q already belongs to a particular shell, beyond its central residual range.

## 5. Incidence exponent in every near-largest shell

Fix any desired epsilon>0. Choose fixed f in (0,1) sufficiently close to1, and fixed sufficiently large m≥8 so that
 f*(2m-8)/(2m+4)>1-epsilon.
Choose delta=(1-f)/100; enlarge m if necessary and narrow the fixed ordinary midpoint interval so EVERY block score/(K B^2) is within delta of 5/16. Section3 gives, uniformly for all near-largest shells for large n, |R/(nB^2)-5/16|≤delta. Set Mblocks=floor(fn/K), p=n-K Mblocks. Choose any ordered sequence of Mblocks equal-score AP blocks; their common total score S may vary with each sequence. Each triple's residual q=R-S obeys
 |q/(pB^2)-5/16| ≤ 2 delta/(1-f)=0.02.
Thus Section4 applies to EACH independently chosen block sequence, giving at least B^(p-o(n)) common suffix completions. No need to pigeonhole block scores or impose a shared score across different block sequences.

Concatenate low-to-high using zero terminal/initial carries and even states; each resulting X,Y,Z valid and proper, common score exactly R. Block choices and suffix choices inject into ordered AP triples because fixed radix digit and block boundaries recover them. Therefore
 T_R ≥ (c B^(4m-4))^Mblocks * B^(p-o(n))
     ≥ B^(n + (2m-8)Mblocks - o(n)).
The constant c^Mblocks contributes only O(n/log B)=O(1) to the base-B exponent. Divide by s_R≤B^n; get log_B(T_R/s_R)/n ≥ f*(2m-8)/(2m+4)-o(1)>1-epsilon-o(1). Trivial upper T_R≤s_R*B^n (for each midpoint and first endpoint there is at most one other endpoint) gives limsup≤1. Let epsilon→0 across the family of fixed constructions; no changing m or f within a fixed asymptotic estimate is required. The bound is uniform over near-largest shells. For unordered endpoints count differs by exactly factor2.

This is maximal leading incidence for this complete-shell architecture along B=16P, P prime. Since log B proportional to n, log(T_R/s_R)=(1-o(1)) n log B, not o(n^2). Prime padding and dilation can reduce average forbidden steps only by an inverse-density factor; this incidence-based sufficient cutoff cannot stay at power-close-to-ambient. There is no proof here excluding arbitrary proper subfibers, different state masks, different sparse-step selection, or other bases; 4c remains open.

## 6. Replay controls

verify.py independently checks exact parent membership, carries, proper integer AP and equal scores for 100 length20 block examples across odd primes257,521,1009,2017,4001, including DP exact counts of g norm congruences; validates the elementary four-digit balanced motif across multiple even bases, and 200 exact padding-with-reserve controls including every mod4 residue. Four-square corrections in controls use exhaustive two-square pair lookup, not assumed optimizer output. verified.json stores the receipts. Finite controls are not the asymptotic proof: Sections2-5 supply that proof. search.py and motif-K*-M2.json are optional preliminary connected Euler discovery artifacts. No Lean or novelty-priority claim.
