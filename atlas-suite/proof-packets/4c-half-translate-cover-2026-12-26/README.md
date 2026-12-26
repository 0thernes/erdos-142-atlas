# Half-period translate union and continuous cell-offset search

A rigorous constructive interface and independent exact finite candidate replays. No improved coefficient: tested candidates below even the original mixed-even block. No global no-go, no Lean.

## 1. Exact order-two union criterion

Let K in T^k have bounded measurable nonnegative AP defect and uniform/integrated small-defect tube bound O(eta^(k/2)) sufficient for fixed-block Behrend transfer. Let t!=0 with 2t=0. Take measurable K' subset K such that NO points X,Y,Z in K' (including all repeated-point cases) satisfy X+Z-2Y=t in torus coordinates. Then K' and K'+t disjoint: if X and X+t both in K', take midpoint and one endpoint X and other endpoint X+t, residual t.

Let U=K' union (K'+t) with height F(x)=f(x-beta*t) on copy beta in {0,1}. For any retained AP x,z,y in U, subtract each vertex's own copy shift. The residual of mapped points is -(beta_X+beta_Z-2beta_Y)t. If endpoints different copies it is t, forbidden. If endpoints same copy beta it is 0, regardless of midpoint copy gamma, so mapped points are AP in K'. If original endpoints distinct, base endpoints remain distinct (same translation). Thus nonnegative defect inherited. Fixed midpoint, the corresponding base step equals h+(beta-gamma)t, one of two translates, so small-defect uniform step tube increases by at most factor2. For integrated tube, partition midpoint copy gamma and endpoint copy beta and change variables to base midpoint/step: the sum has at most four terms and the normalized constants change by only fixed factors. Hence U carries the requisite fixed-block transfer and has volume exactly 2 vol(K'). If vol(K')>vol(K)/2, this improves rate over K.

Asymmetric version: choose K0,K1 subsets K; retain disjoint physical copies K0 and K1+t; exclude every cross-endpoint residual t with midpoint in K0 union K1. Same proof gives volume vol(K0)+vol(K1), potentially better. This version does not assume any extra midpoint-copy condition.

## 2. Stronger weak-continuum LP interface (no discrete-center shortcut)

Use a finite collection of open convex rectangle cells with piecewise quadratic heights, each endpoint Hessian uniformly positive definite, and permit arbitrary rational additive cell constants. The candidate support is disjoint physical cells; translated base charts may offer alternative height choices, but at most one chart selected for each physical cell.

For every ordered triple of selected cells and every feasible modular carry, compute the minimum of BASE quadratic defect over the full closed feasible triple polytope. If open AP feasibility is absent skip it; otherwise the open feasible set is dense in its closure (linear convex interval constraints with strict feasibility). Requiring constant-offset defect ≥ negative of the exact minimum proves nonnegative defect everywhere on actual APs in the open cells. This includes limiting repeated endpoints and proper points; a negative minimum in closure with open feasibility yields actual proper negative triple by approaching from open feasible interior and perturbing endpoints oppositely. No discrete LP at cell centers is used.

For each fixed midpoint Y and endpoint cell/chart choices and carry choice, feasible steps form convex regions in local real coordinates (with affine integer representatives). D_Y(h)=f(Y-h)+f(Y+h)-2f(Y) has positive definite Hessian in h equal to sum of endpoint Hessians; choose common positive lower curvature kappa. Since D≥0 on region, any two points h1,h2 of sublevel ≤eta obey midpoint inequality
  0≤D((h1+h2)/2)≤eta-kappa*||h1-h2||²/8.
Hence diameter ≤sqrt(8eta/kappa), yielding O(eta^(k/2)) step volume in each chart patch. Finitely many patches, bounded height, fixed block => standard all-N transfer. This remains valid even when proper zero-defect APs occur, so no invalid strict/reducible promotion or direct Farkas full-cell lift. Source comparison: EHPS arXiv:2406.12290, ER arXiv:2611.40206; integrated transfer already documented in Dot-4c-Integrated-Defect-Transfer-2026-12-25.

## 3. Actual target and bounded searches

Use explicit mixed-even K (Dot-4c-MixedEvenTwoDimensional-2026-12-25, manifest 3880ff29e61b6440e99cc41545734516ac75a18532086f0f16cedb80bbf30e3e) of area 127/448 ~=.28348. Its simple two-coordinate height is x²+rho*w² where w is centered v in low branch and doubled representative in high. Root-shift and tail-shift order-two t choices tested. To beat current .5805185 rate in dimension2 need final area >.337002, so symmetric translated K' needs area>.168501.

Grids M16,24,32,40: use only entire cells inside exact rational K branch inequalities; search strict shifted-residual exclusion and asymmetric copy masks. Further M16,24 optimize copied height by actual continuous negative-defect constraints; M16 explore free cell offset LP/MILP with exact rational recheck (larger trials stopped after bounded runtime, no useful gain). Solver objectives and duals are diagnostics only; no finite optimality asserted or global extrapolation.

The exact selected witnesses retained for reproducibility:
- strict shift M32 t=(0,16)/32: 122 base cells, doubled area 61/256=.23828125;
- copied-height M24 t=(12,0)/24: 136 physical cells, area 17/72=.23611111;
- cell-offset M16 t=(8,0)/16: 36 physical cells, area 9/64=.140625.

All are below classical .25 area and original K .28348: no improved result. They demonstrate operational criterion and exact continuous checking, not proof against all variable masks, larger grids or different base K.

## 4. Exact independent verification

Search used polygon vertices, edge stationary points, interior stationary points for each coordinate's quadratic. Independent verifier instead parameterizes endpoint mean s and half-difference h. For fixed s the h-minimum is clamped linear unconstrained minimizer (positive h² coefficient from endpoint Hessians). Partition s at all affine-bound/minimizer intersections and evaluate exact one-dimensional quadratic minima on each segment. This is mathematically complete for each rectangle residual polytope, independent of search candidate engine.

PASS strict shift 1,815,848 actual ordered base-cell triple exclusions; copied height 39,924 feasible ordered continuous AP triple checks; offset height 1,224 checks; exact min defect zero for both height witnesses, exact physical disjointness and base-cell inclusion. witnesses.json contains only selected certificate data; results from all bounded solvers excluded from SHA manifest. Verify via standard Python 3.12.

Next constructive target: different base geometry or asymmetric nonlinear chart height with exact nonnegative defects at higher volume; possible gradient-cycle necessary constraints in Dot-4c-WeakGradientCeiling-2026-12-26 provide exact pruning. No claimed gain here.
