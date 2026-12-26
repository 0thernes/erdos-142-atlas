# Robust actual-value deletion extension to the AP-walk height obstruction

This extends the earlier adaptive AP-walk equivalence, for arbitrary
deletion of actual digit values rather than complete parity profiles.
It concerns strict scalar integer midpoint heights, not arbitrary
AP-free thinning of a pre-existing equal-score set.

Let B≥128 divisible by 8, H=3B/4-2, J=3B/4-1.
Start with D={By+x: 0≤y≤J, 0≤x≤H, x even}.
In a selected subset A of D, allow r arbitrary bad high rows. In every
other row at most q of the D values are missing. Put m=q+1, kappa=r+1,
assume m,kappa≤B/128.

**Theorem.** Every strict integer midpoint height on A (or any alphabet
containing A) has oscillation at least B⁴/(66560 m² kappa²). Equivalently
the maximal fair adaptive AP lifetime starting in A is at least
B⁴/(33280 m² kappa²). In particular subpower uniform row deletions
q=B^{o(1)} with no bad rows preserve the sharp B^{4-o(1)} height
exponent. The theorem applies to arbitrarily chosen missing values
inside rows and even completely deleted bad rows.

## Exact transition policy

Select a good high row y0 in [floor(J/2), floor(J/2)+r] (r+1 choices)
and any retained low even x0 there. There is at least one such x0 because
q is less than the number of low digits. Stop at high rows y<L or
y>J-L, L=2r+1; all visited rows will be good. Starting row is interior.

At 4m≤x≤H-4m, try d=2,4,...,4m. All 2m choices stay in the current
good row. At most q choices fail due to each of the two distinct
endpoint maps; at most2q<2m total. Choose a surviving d.

For x<4m or x>H-4m use d=kB+B/2+2j, with k in {0,...,2r},
j in {0,...,2q}. Lower boundary endpoint rows are y-k-1,y+k;
upper boundary rows y-k,y+k+1. They stay in [0,J] because y is
interior. As each endpoint row map is injective in k, at most2r
choices hit a bad row. Fix a surviving k. For j in the indicated
range, the two endpoint low values are x+(B/2+2j) and
x+B-(B/2+2j) in the lower case, or x-(B/2+2j) and
x+(B/2+2j)-B in the upper case. They are even and in [0,H].
Indeed 4m≤B/32, 4q< B/32 and H=3B/4-2 ensure all
these images lie in the respective valid digit intervals.
The endpoint maps are individually injective in j, high rows
fixed, so at most2q choices hit missing values. Choose the surviving j.
The fair AP walk uses actual integer steps +/-d, always within A.

## Quantitative lifetime

Let F(x)=(x-H/2)^2. Interior conditional drift is d²≤16m².
At a boundary, F(x)≥(3B/8-1-4m)^2≥(11B/32-1)^2.
Each new low value has distance from H/2 at most B/8+1+4m+4q ≤3B/16+1.
Thus the drop is at least (11B/32-1)^2-(3B/16+1)^2
=85B²/1024-17B/16≥B²/16 for B≥128.
(The displayed lower and upper bounds also hold with either sign
of j in the endpoint formulas.) Let T be the row-stop lifetime,
N_J the number of boundary jumps. Using 0≤F≤9B²/64 and the
telescoped stopped drift gives E N_J≤256m² E T/B²+9/4.
The actual integer martingale has conditional variance d², with
interior d≤4m and boundary d≤2kappa B. Hence
E(V_T-V_0)^2 ≤1040m² kappa² E T+9kappa² B².
The process has finite expected duration by the prior standard integer
martingale quadratic variation bound (d²≥1, bounded integer support).
Truncate first, then use bounded convergence of the state functions
and monotone convergence for the counts and variance.

Terminal high-row difference from y0 at least 3B/8-1-3r, so actual
value displacement at least B(3B/8-1-3r)-H ≥B²/4. Therefore
B⁴/16 ≤1040m² kappa² E T+9kappa² B².
Since kappa≤B/128, the additive term is below B⁴/32, giving
E T ≥ B⁴/(33280 m² kappa²). The natural optimal AP walk may continue
past the chosen row stop, so Umax is at least this duration.
Strict integer midpoint height f entails E T≤2 osc(f) by
the telescoped positive drift (at least1/2), proving the theorem.

## Arbitrary total deletions S

If at most S actual values are deleted from D, set
m=ceil(sqrt(S+1)), q=m-1 and let r be the number of rows
with at least m deletions. Then r≤floor(S/m),
m(r+1)≤S+m≤2(S+1). For B≥256 and S+1≤(B/256)^2, both
m and r+1 are ≤B/128. Consequently osc(f)≥B⁴/[266240(S+1)^2].
For any fixed epsilon>0, S≤B^(1-epsilon) eventually meets the
threshold, and forces height range Omega(B^min(4,2+2epsilon)). For 0<epsilon≤1 this is the exponent 2+2epsilon; for epsilon>1 integer S is eventually zero, so the exponent is exactly 4 for the full rectangle, by the prior quadratic-height upper bound. See the accompanying ERRATUM.md.
This is a quantitative robust obstruction to sparse actual-value
repair of the indicated rectangle, not a universal obstruction to
a different alphabet. Large deletions, arbitrary NP-scale nonlinear
selections, or alphabets avoiding all such rectangles remain open.
No global 4c bound or Lean result is claimed.
