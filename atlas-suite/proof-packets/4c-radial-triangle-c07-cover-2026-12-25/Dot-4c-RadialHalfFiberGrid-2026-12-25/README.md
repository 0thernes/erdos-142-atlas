# Variable half-lift radial potential: exact full-quotient bound and certified rational grids

Analytic restricted theorem and exact RUP-checked finite grid maxima for q=3,4 in dimension 2. No global 4c bound, no new coefficient, no Lean. Larger grids are unresolved at benchmark threshold.

Let z=2x mod1 be the quotient on T^n, represented in [-1/2,1/2)^n. Fix G(z)=||z||^2 and F(x)=G(2x). For any quotient point z choose a support E_z subset {0,1}^n of half lifts x=(z+e)/2 modulo1. U comprises the chosen lifts; on U require nonnegative defect for every proper AP. For potential-height transfer each full open cell is uniformly strongly convex as a quadratic function of x, so the known piecewise-quadratic sublevel argument applies when all these defects are nonnegative. No claim that U must have this specific F.

## 1. Full quotient V and exact antipodal pair bound

Suppose V=2U is full (up to a null set suffices for almost every pair in the following computation, provided antipodal midpoint quotient half-grid values are retained; the theorem here assumes full V exactly). For two endpoints represented by z,z' with support bits e,e', put s=(z+z')/2,h=(z-z')/2,a=e+e' mod2. All their torus midpoints have doubled quotient y=s+a/2 mod1; since V is full, at least one is retained? A lift of y must additionally satisfy the original midpoint relation. Indeed the four (2^n) possible midpoint lifts of y are exactly all lifts of y (solve 2x_mid=x_left+x_right), so any nonempty E_y supplies one. For distinct endpoints, the defect is
  D/2 = ||h||^2 + sum_{i:a_i=1} (|s_i|-1/4).
This follows coordinatewise from |s_i+a_i/2 mod1| = |s_i| if a_i=0 and 1/2-|s_i| if a_i=1. Thus nonnegative iff ||h||^2+sum_{a_i=1}|s_i|≥|a|/4.

In dimension 2 choose z'=-z, away from measure-zero representatives with z=z'. All support pairs must have cross Hamming distance ≤floor(4||z||^2). When ||z||<1/2, both supports nonempty imply both singleton and equal. Outside that disk, interior points have ||z||^2<1/2, so cross distance ≤1. In the two-dimensional binary cube, any nonempty A,B with all cross distances ≤1 obey |A|+|B|≤4: each is contained in a radius1 ball about any vertex of the other; if either has three points the other has at most one, since intersections of distinct radius1 balls have size2. Otherwise both have size≤2. Integrating |E_z|+|E_-z| and dividing by 8 yields
 |U| ≤ (8-pi)/16,
 volume root ≤ sqrt((8-pi)/16) approximately 0.551, strictly below 0.58051804. This assumes full quotient and the radial G; nonfull quotient could exclude the relevant midpoint points and invalidates this argument.

## 2. Nonfull quotient rational grid search

Partition the quotient cube into q^n open equal cells. Permit independent arbitrary support bits on each cell, including no support. U consists of entire corresponding open half-lift cells. Each has volume (2q)^(-n).

For every pair of endpoint cells and every possible quotient center cell, determine whether some proper AP within those cell interiors gives negative defect. A midpoint from any center support is admissible, as noted above. To compute exactly, scale each quotient coordinate by q, so endpoint intervals are [i-q/2,i+1-q/2], [j-q/2,j+1-q/2]. With s,h midpoint and half-difference, the chosen parity gives y=s+L, L=a*q/2-t*q, t in {-1,0,1}; restrict y inside the candidate quotient center interval. For fixed s the minimum h^2 is attained at h=0 if endpoint intervals coincide, otherwise at absolute h=max(later_lower-s,s-earlier_upper). The coordinate defect divided by 2, scaled by q^2, is h^2-2Ls-L^2. This gives exact piecewise-quadratic minimization on closed s intervals: endpoints, switch point, and stationary points suffice. Keep only nonempty open feasibility regions; closed min<0 then gives actual negative defect by continuity and density of interior. Closed min≥0 certifies full open-cell nonnegativity. Coordinates separate, so the sum of minima gives the exact forbidden triple test. If endpoints coincide, a negative defect cannot occur exactly at equal points (those have zero defect when midpoint lift projects to the same quotient), but may occur at a repeated-endpoint midpoint of order2; any negative open neighborhood then yields distinct endpoints as required. Thus the negative test remains exact for proper APs.

MILP or SAT variables x_l select lifted endpoint cells and y_k indicate nonempty quotient cells. Add x_l=>y_quot(l), and every forbidden triple imposes not(x_l and x_r and y_k); same endpoint variable deduplicates. Since y_k can be chosen exactly as the nonempty supports, these constraints are exact, not a relaxation. Cardinality objective counts selected lifted cells.

## 3. Results and evidence scope

q | dimension | exact lower baseline | exact certified maximum | benchmark SAT status
---|---:|---:|---:|---
3 | 2 | 9/36 | 9/36 | target10 UNSAT
4 | 2 | 16/64 | 16/64 | target17 UNSAT
5 | 2 | 25/100 | unresolved | target34 budget exhausted
6 | 2 | 36/144 | unresolved | target49 budget exhausted
3 | 3 | 27/216 | unresolved | target43 budget exhausted

The trivial baseline selects every quotient cell with one fixed lift bit vector; ordinary midpoints stay in that centered half-box and quadratic defect is nonnegative. Unclosed MILP heuristic incumbents 31/144 and 21/216 for the last two poor runs are weaker than this explicit baseline and not mathematical maxima.

Independent rational polygon verifier checked all 172 one-coordinate minima for q=3,4,5,6 by listing vertices, minimizing along all feasible segments, and handling open feasibility by strict centroid test. Independently verified 10 feasible selected/baseline sets and regenerated 5,972 exact CNF clauses. The archived Glucose4 DRUP certificates were independently RUP replayed, retaining deleted clauses (valid as a conservative superset): q3 1,398 RUP additions, q4 39,019. Cardinality constraints are standard sequential-counter CNF. No proof for larger unresolved grids and no extrapolation to finer grids, triangular cells, different G, or arbitrary measurable U.

The actual constructive remaining direction is nonradial quotient height or noncommon geometric subdivision/support masks; this grid family and full-quotient radial root bound do not constrain Gu's recursive state constructions.
