# Exact sign-pure root support ceiling and next signed-state constraint

Analytic scope: a specific recursive carry architecture, not general torus potentials or 4c. No Lean or new coefficient.

Let A subset [0,1) be measurable, partitioned into low-sign L and high-sign H. Suppose every algebraically possible negative-root-carry triple x,z,y in A, x+z-2y=-1 in representatives, has endpoint signs L,L and midpoint sign H. This assumption includes repeated root endpoints x=z (actual tail endpoints can differ). It concerns all root coordinate triples before checking tail feasibility. A construction that excludes some root triples using tail correlations may evade the premise.

## 1. Sharp root support measure 3/4

For each t in [0,1/4), consider four roots t,t+1/4,t+1/2,t+3/4. They cannot all lie in A: the negative-carry diagonal pair (x,z,y)=(t,t,t+1/2) forces t+1/2 in H, while (t,t+1/2,t+3/4) forces t+1/2 in L. Contradiction. Integrate at most three retained members of each quarter orbit to obtain |A|≤3/4. This holds for entirely irregular or disconnected measurable root support.

Sharpness: A=(0,3/4), L=(0,1/2), H=(1/2,3/4) (remove seam 1/2 if necessary). Every negative root carry in this support has y>1/2 and x+z=2y-1<1/2, hence both endpoints low. Thus measure3/4 achieved in the root-only model; no tail or asymptotic density construction follows.

## 2. Consequence for Gu-like branch transformation

With a low branch applying tail identity and a high branch applying W=τ−2X (τ the all-half vector), the ordinary parent tail relation X+Z−2Y=0 mod1 becomes, in the L,L,H case, W_X+W_Z+W_Y=τ. This all-positive coefficient relation permits the known recursive all-low forcing argument in Gu's construction.

In H,L,H (high endpoint and high midpoint) the same parent relation becomes
 -W_X + 2W_Z + 2W_Y = τ
mod1: substitute W_X=τ−2X, W_Z=Z, W_Y=τ−2Y and simplify τ+2(X+Z−2Y)=τ. Such root configurations necessarily occur if root support exceeds3/4 AND one insists on labeling every negative root triple with fixed signs L,L,H; the sign contradiction means at least one different pattern is unavoidable (not necessarily specifically H,L,H for arbitrary irregular labeling). For the usual threshold cut at1/2 and contiguous support (0,w) with w>3/4, H,L,H examples exist by choosing x in (1/2,2w−1), z small positive, y=(1+x+z)/2<w.

A naive all-low forcing method for the signed relation (-1,2,2) cannot exclude a nonempty high interval by independent current-row interval bounds alone if the other two available row intervals have widths>1/2. Indeed the real linear combination over the Cartesian product of those three intervals is an interval of length sum |coefficient|*width. The two untouched coefficients have absolute sum at least3, contributing >3/2, so the interval already covers every residue modulo1. In particular it includes the target1/2 regardless of state shifts. This is only a coordinate-level obstruction: child/tail restrictions may reject these combinations, but signed relations require new propagation states or genuinely correlated restrictions rather than the unchanged all-positive interval argument.

This root-only result does not bound Gu's volume growth rate below3/4, and does not preclude achieving the 4c target via a different state mechanism, allowing certain root carries but compensating height, correlated tails, or nonbinary transformations.

## 3. Finite controls

Exact root-cell sign-purity checks use open intervals (i/q,(i+1)/q), two colors, and all algebraically possible negative root triples determined by nonempty overlap of endpoint-average-plus-half interval and center interval. The exploratory MILP rows for q8,12,16,24,32,48 returned candidate sign-pure masks of measure3/4 wherever known; the independent checker validates each candidate and the general quarter-orbit ceiling for q divisible by4. No reliance on MILP optimality. The packet is analytic, not a numeric extrapolation.
