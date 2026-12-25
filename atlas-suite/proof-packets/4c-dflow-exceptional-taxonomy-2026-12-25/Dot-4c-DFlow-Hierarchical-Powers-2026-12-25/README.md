# Power-ladder exceptional directions with period much larger than cutoff

Analytic scoped obstruction to the global trigonometric score-bin average extraction, not a universal D-flow bound and not an improved coefficient. Separate from the matched same-scale slow-root construction.

Let p odd prime, D<p, k≥3, q=floor(p^(1/k))≥max(8,2k). Take frequency vector a=(1,q,...,q^(k-1)) modulo p. No assumption p=O(D). Put
I={i∈{0,...,k-1}: q^i≥p/D}, R=|I|.
Since p<(q+1)^k≤2q^k, R≥log_q(D)-2 (possibly vacuous if the right side is negative). Indeed the first eligible index is ceil(log_q(p/D)); the formula R=max(0,k-ceil(log_q(p/D))) and p/q^k<2 imply this lower bound.

For each eligible i define j_i as nearest integer to p floor(q/2)/q^(i+1). Then j_i≥1 since p≥q^k and i≤k-1, and j_i≤p/(2q^i)+1/2≤D/2+1/2≤D. The primary phase q^i j_i/p differs modulo one from 1/2 by at most 1/q. Other phases differ from zero by at most 1/q: before rounding the expression q^h floor(q/2)/q^(i+1) is ≤1/(2q) for h<i and integral for h>i; rounding error ≤ q^(k-1)/(2p)≤1/(2q). Hence primary trig weight ≥3/4, all others sum ≤π² k/q².

For the global curvature region K={x: sum_h sin²(π j a_h/p) cos(2πx_h/p)≥T>0 for every j≤D}, each eligible fast coordinate cosine must be ≥-4π² k/(3q²). Under kR/q²=O(1), these masks have collective proportion at most C2^-R (in the growing regime where q²≫k; for bounded R the estimate is trivial after enlarging C). This follows from per-coordinate mask proportion ≤1/2+O(k/q²+1/p) and product independence.

Any proper subset of K on score S(x)=sum_h cos(2πx_h/p) in a bin of width W≤T has global density ≤C2^-R(W+1/p) by fixing all but three coordinates: at least R-3 masks remain; for three independent continuous cosines the sum density is bounded (Young convolution of L^(3/2)); circle-cell jitter extends this to the grid with error O(1/p). Step j=1 gives T≤pi² k/q², since every frequency is ≤p/q in magnitude. Thus
log2 inverse global bin density ≥ R+2 log2 q - O(log k)
≥ log2(D)/log2(q) + 2 log2(q) - O(log k)
≥ 2 sqrt(2 log2 D)-O(log k).
In particular under k polynomially bounded in log D, q≥2k, kR/q²=O(1), the classical coefficient cannot be improved by this power-ladder global score-bin density budget even if p≫D and most low powers never reach half-periods. This does not bound a specially dense affine line, other potential functions, arbitrary sparse exponent patterns, or arbitrary exceptional directions.

The exact integer replay tests p much larger than D; each listed mask is independently verified directly modulo p. The global asymptotic statement is the analytic argument above, not a numerical fit.
