# Many-level parity-shell density barrier in odd radix
25 December 2026. Private scoped analytic proof. No priority, global 4c lower bound or new coefficient claim.

## Setting and relation to prior work
Let B≥3 be odd, d≥1, N=B^d, and prescribe independently for each coordinate whether its digit is even or odd. Each parity alphabet has width at most m=(B+1)/2. Embed digits by ordinary radix B. Let A be any nonempty subset supported on at most K distinct unweighted squared-digit sums. No AP-free property is assumed for this counting upper bound: it applies to arbitrary value-level repairs within those levels. Contrast prior Dot-4c-Gamma-Shell-Barrier-2026-12-25, which proves the sharp single ordinary Euclidean-shell barrier with mixed carry-free radices using two-square fibers. The present statement addresses prescribed parity in odd radix and an arbitrary many-level selection; not claimed as novel general mathematics.

## Exact per-level and K-level upper bound
For d≥4 fix any d-4 coordinates. The remaining four must satisfy u_1^2+...+u_4^2=t for an integer 0≤t≤T=4(B-1)^2. The number of allowed solutions is bounded by the unrestricted ordered signed count r4(t). At t=0 it is one. For positive t use Jacobi's four-square identity
r4(t)=8 sum_{a|t,4 not dividing a} a ≤8t sum_{j|t}1/j ≤8t(1+ln t).
Primary proof source: M. D. Hirschhorn, A simple proof of Jacobi's four-square theorem, J. Austral. Math. Soc. 32 (1982), 61–67, DOI 10.1017/S144678870002440X; author's PDF https://web.maths.unsw.edu.au/~mikeh/webpapers/paper18.pdf.
For a fully integer bound use H_t≤1+ceil(log2 t), by grouping the summands into dyadic intervals, and set C_B=32(B-1)^2[1+ceil(log2(4(B-1)^2))]. Then
|A| ≤ min(m^d, K m^(d-4) C_B).
The logarithmic loss L=ln(N/|A|) therefore satisfies
L ≥ d ln(B/m) + max(0,4 ln m - ln K - ln C_B)
≥ d ln(B/m) + 2 ln B - ln K - O(1+ln ln B),
where constants are absolute. This is exact finite counting before asymptotic normalization.

For d=2 or3 fix d-2 coordinates and use r2(t)≤4 tau(t) for t>0 (r2(0)=1), hence for every epsilon>0,
|A| ≤ K m^(d-2) O_epsilon(B^epsilon).
The standard divisor bound tau(t)=O_eta(t^eta) follows by splitting the prime factors into a fixed finite set and larger ones, as in the prior gamma proof. Thus L ≥ (2-epsilon)ln B-ln K-O_epsilon(1) in these dimensions. For d=1, each nonnegative square determines its digit, so |A|≤K and L≥ln B-ln K.

## Uniform asymptotic and sharpness
Write H=ln N=d ln B, L_2=log2(N/|A|), H_2=log2 N. Suppose N tends to infinity and log2 K=o(sqrt(H_2)). If B remains bounded on a subsequence, parity alone gives L≥d ln(B/m) with a uniform positive ln(B/m), so L_2/sqrt(H_2) diverges. If d remains bounded and B tends to infinity, the preceding small-dimension bounds or the four-coordinate fiber bound for d≥4 force divergence, since ln K=o(sqrt(H)). Thus on any subsequence attaining finite normalized liminf, both B and d tend to infinity. Then a_B=ln(B/m) tends to ln2. AM-GM gives
d a_B+2 ln B ≥ 2 sqrt(2 a_B H).
Also (1+ln ln B)/sqrt(H) →0 (even d≥1 suffices as B grows), and ln K=o(sqrt H). Hence
liminf L_2/sqrt(H_2) ≥ 2 sqrt(2).
This is a counting floor on the actual cardinality, not just a pigeonhole label method. It applies even if value-level selection among allowed K scores is nonlocal.

Sharpness within the stated class already occurs at K=1: take B=2^k+1 odd, d=2k, all-even parity. Pigeonhole over at most d(B-1)^2+1 scores to obtain |A|≥m^d/[d(B-1)^2+1]. Each shell is AP-free: at any digit with zero incoming carry, parity makes x_i+z_i-2y_i even; it lies in [-2(B-1),2(B-1)] and divisible by B. Since B is odd, only zero is possible. Inductively all carries zero, and equality of Euclidean norms forces identical endpoints by strict convexity. The upper log loss d ln(B/m)+ln(d(B-1)^2+1) has binary normalized limit 2 sqrt(2). This recovers the classical rate, not an improvement.

## Necessary many-level budget
More generally, if a sequence in the stated class satisfies L_2 ≤ (C+o(1)) sqrt(H_2) for fixed finite C, then
log2 K ≥ (2 sqrt(2)-C-o(1)) sqrt(H_2).
Indeed a bounded B subsequence is impossible by box density; if d is bounded, ln K must grow at least a positive multiple of ln B by the dimension-specific estimates, giving an even stronger normalized requirement. Otherwise apply the AM-GM bound with a_B tending to ln2 in the growing B,d regime. In particular C≤2 requires at least 2^((2 sqrt(2)-2-o(1)) sqrt(log2 N)) levels, whose exponent coefficient is approximately .828427124746. A fixed strict sub-2 target demands an even stronger exponent. This requirement is necessary, not a sufficient recipe for a clean set.

In the growing B,d regime another convenient parametrization is K≤B^(beta+o(1)) with fixed beta<2. Then replacing 2 lnB by (2-beta-o(1))lnB gives binary normalized floor ≥2 sqrt(2-beta). Strict sub-2 requires beta>1. Degenerate bounded-dimension regimes should instead use the explicit finite formulas above.

For raw cardinality only (ignoring AP), selecting the K largest levels gives ≥min(1,K/[d(B-1)^2+1]) m^d points in the all-even parity box: order the levels by size and compare their average to the global average (include empty levels if needed). Thus many-level cardinality budget is plausible in itself, but no cross-level AP exclusion follows. All actual integer APs within the parity box have no carries, so the remaining challenge is geometric cross-level midpoint control. In a score interval of width W, any such AP obeys ||x-z||^2=2(E(x)+E(z)-2E(y))≤4W. A proper subfiber with endpoint distances >2 sqrt(W) would suffice, but its retention must be proved, not inferred from the counting ceiling. Sparse local deletion, codes for close pairs, or nonlocal proper subfibers need a quantitative size proof; no claim of meeting the many-level requirement here.

## Exact replay
Run python -X utf8 verify.py. Independent signed pair convolution and Jacobi divisor sieve agree for r4(t) for all t=1..4096; exact dyadic bound controls. 308 parity profiles across odd B3..15 and d1..8, 24,996 actual shell levels, 1,809 top-K union cardinality checks, 393 endpoint checks of small selected largest shells. High-precision Decimal sharpness values are illustrative, not asymptotic proof. No Lean certification; the elementary analytic argument and standard four-square theorem prove the scoped statement. No public writes.
