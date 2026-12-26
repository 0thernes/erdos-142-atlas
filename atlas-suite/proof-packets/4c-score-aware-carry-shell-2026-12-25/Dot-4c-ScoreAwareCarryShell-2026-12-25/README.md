# Score-aware negative-carry obstruction for complete majority-interval square shells

Analytic result restricted to complete shells, not arbitrary subfibers or global C4c. It addresses the stronger requirement that a bad carry AP must already have equal final square score, rather than merely lie in a preselection domain.

Let B≥4 be even, choose an integer digit interval I=[a,a+w] within [0,B-1] with w≥B/2. In I^d use centered quadratic score Q(x)=sum_i (x_i-a)^2. Let S_T be the COMPLETE score shell Q=T. More generally S may be a union of complete score shells. Suppose each proper integer AP in S has at most s negative signed internal carries. Here c_0=c_d=0 and x_i+z_i-2y_i=B*c_(i+1)-c_i in least-significant digit order.

## Exact equal-digit-multiset gadget

Choose L0=a,H0=a+B/2,A=a,C=a+1. All lie in I. Four columns of actual digits, not just category labels:

  X     Y     Z     carry
  L0    H0    L0     0 → -1
  A     A     C     -1 →  0
  H0    L0    H0     0 → +1
  C     C     A     +1 →  0.

Residuals are exactly -B,+1,+B,-1, equal to B*c'−c. Their base-B weighted sum telescopes to zero. X,Y differ, hence proper AP. Each role contains identical digit multiset {L0,H0,A,C} and therefore identical value of EVERY position-independent additive digit score, including squares. Common centered square score is M=B²/4+1.

Let k=s+1 with d≥4k+4. Repeat the gadget k times with carry0 at each block boundary, and then add any remaining common digits to all three roles. This is a proper integer AP with k>s negative carries and equal score k M plus the common padding score.

Lagrange's four-square theorem: every nonnegative integer is a sum of four integer squares. For any integer R with 0≤R≤(d-4k-4)w², write R=t w²+R0, 0≤R0<w², t≤d-4k-4. Pad t copies of digit a+w, use four digits a+z_j for nonnegative z_j≤w representing R0 by Lagrange (since R0<w² each abs z_j<w), and pad remaining slots with digit a. This exactly uses d-4k slots. Hence every integer score T in

 k M ≤ T ≤ k M +(d-4k-4) w²

has a proper integer AP with >s negative carries in its complete shell, AFTER equal-score selection. Any sparse-safe union of complete shells must exclude the entire interval.

## Extreme-tail rate estimate

Let d→infinity, B→infinity, w≥B/2, and s=o(d). Then k=o(d). The lower excluded endpoint kM is ≤k(w²+1). The deficit of the upper endpoint from maximum d w² is at most (4k+4)w². Thus every retained word has either total normalized energy Q/w²≤epsilon_d*d or total normalized deficit d-Q/w²≤epsilon_d*d with epsilon_d=(4k+5)/d+1/(d w²)→0.

For any fixed theta in (0,1/2), a low-energy word has at most epsilon_d*d/theta² coordinates with x_i-a≥theta w. For all other coordinates at most floor(theta w)+1 digits are possible. By a binomial union bound over exceptional positions, its fraction of all I^d words is at most

 sum_{j=0}^{min(d,floor(epsilon_d*d/theta²))} binom(d,j) [(floor(theta w)+1)/(w+1)]^(d-j).

Since epsilon_d→0, for fixed theta this sum has d-th root limsup ≤theta (binomial entropy o(d), j=o(d), w→infinity). A high-score word with x_i-a≤(1-theta)w on some coordinate has deficit ≥theta w², so at most epsilon_d*d/theta such exceptional coordinates. At all remaining coordinates there are at most ceil(theta w)+1 digits. The same root bound ≤theta holds. Union of both tails multiplies the larger by at most 2, irrelevant to d-th roots. Since theta can be arbitrarily small, the exponential rate of retained words relative to I^d tends to zero, and hence relative to the full B^d cube also tends to zero.

Thus complete interval square shells, even chosen after the final score restriction, cannot give any positive density rate under the sparse-negative-carry requirement in this growing even-radix regime. This is an obstruction to this precise strategy, stronger than only checking all APs before score selection. Arbitrary proper subfibers, masks coupling coordinates, different multivariate scores, and odd radix are not asserted.

## Controls

verify.py checks exact digit-level multiset gadget, negative carry count, repetition, every score-padding value in bounded sample ranges against independently enumerated four-square remainders, and tail exceptional-position inequalities. Lagrange is a classical exact theorem; no computation is used as proof for unbounded scores.
