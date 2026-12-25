# Exact 12-triangle obstruction beyond common Hessian: independent per-triangle curvature and convex order

This addendum concerns exactly the same 12 half-lift triangles of area 3/8 from Dot-4c-Triangle12-ExactFarkas-2026-12-25 (manifest f8e834babd896d7769c48e61236a6c0d11ed3c0dc93a3f5b385d6c103e47f620). No global 4c bound or Lean.

The exact geometry, support and actual proper AP inequalities are identical in setup to the parent packet: on centered quotient triangles, endpoints X=s+h,Z=s-h and midpoint Y=s+L with parity-selected L. Every archived closed source point lies in the closure of a full-dimensional open feasible 4D AP polytope, so continuous extension of its triangle branch functions forces the corresponding nonnegative AP defect inequality (proper APs dense within the open feasible polytope). The independent verifier reconstructs all 14 source inequalities and interior feasibility with exact rational arithmetic.

## 1. Different positive-definite Hessians on every triangle

For each quotient triangle i allow independent local function
 G_i(z)=z^T Q_i z+ell_i^T z+c_i
where Q_i any real symmetric positive-definite matrix and affine terms arbitrary. For an actual AP the height defect is nonnegative. Our 14-row rational certificate gives a nonnegative weighted sum of these necessary AP inequalities in which all affine coefficients cancel separately on every triangle. The combined per-triangle symmetric quadratic matrix sums M_i (stored as xx,xy,yy) are:
 i=0: (-1/5,0,-1/10)
 i=1: (-1/10,0,0)
 i=2: (0,0,-1/10)
 i=3: (0,0,0)
 i=4: (-1/5,0,0)
 i=5: (-1/10,0,-1/10)
 i=6: (0,0,0)
 i=7: (0,0,-1/10).
All are negative semidefinite and total trace is -1. Thus sum_i trace(Q_i M_i)<0 for any such independently chosen matrices, contradicting the sum of nonnegative AP inequalities. No common Hessian or coefficient bound is required.

## 2. Stronger convex-order obstruction

For each triangle i, collect the 14 weighted AP terms as a signed atomic measure mu_i, positive endpoint weights and negative midpoint weights (combine coincident atoms). Affine cancellation ensures total positive and negative masses and first moments agree separately within each triangle.

The explicit rational transportation certificate in convex-order-result.json moves each positive atom mass into a distribution of negative atoms with barycenter equal to that positive atom. The verifier checks every row mass, negative column mass, and exact two-dimensional barycenter relation. There are 16 transport edges, eight nontrivial splits across six triangles, and exact transport variance sum m*||x-y||^2 = 1.

Hence for any continuous functions G_i on the closed triangles that are uniformly strongly convex there, Jensen gives sum_i integral G_i d mu_i<0. More quantitatively, if the common minimum strong-convexity parameter is c>0 with G_i(z)-c||z||^2/2 convex, then the sum is ≤-c/2. The exact nonnegative AP constraints demand the same sum be ≥0. Contradiction.

This rules out continuous-on-closure, locally uniformly strongly convex branch functions, not simply quadratic ones. The strong-convexity assumption is precisely a useful sufficient tube control in fixed-dimensional piecewise-smooth height transfer. Strict convexity only in the open interior need not imply strict convexity along boundary segments: transport atoms here are on boundaries. A diagnostic linear program seeking simultaneous interior perturbation of all source and transport atoms returned maximal margin 0; no exact infeasibility certificate for that auxiliary program is claimed. We therefore do not claim the stronger general arbitrary open-interior strict-convex-function result.

Other triangle shapes, subdivisions, nonsmooth heights without uniform local strong convexity, and general torus constructions remain open. The packet proves the selected 3/8-area shape cannot deliver the desired potential through these broad function classes; it is not a universal volume upper bound.

Replay: verify.py uses only exact rational arithmetic and independently checks source geometry, per-triangle dual matrices, 16 transport edges, exact barycenters and variance. It passed. No solver is necessary for certificate verification.
