# Exact one-shape obstruction: 12 triangular half-fiber cells of area 3/8

Analytic finite rational Farkas certificate with independent source geometry replay. No global 4c bound, no Lean, no assertion about other triangle masks.

The selected U is the union of 12 open triangles among 32 possible half-lift triangles in T^2, specified exactly in line-result.json. Divide centered doubled quotient z=2x into q=2 equal square cells (index i,j in {0,1}), split each square on its increasing diagonal (orientation 0 below, 1 above), and choose arbitrary half-lift bits e in {0,1}^2. Each lifted triangle has area 1/32. The 12 selected cells have area 3/8, root sqrt(3/8)>0.58051804, and pass the stored 144 rational necessary circle-occupancy inequalities (not sufficient for a potential). This is a genuine geometric candidate only.

We prove no continuous-within-each-triangle local height of the form
 G_i(z)=z^T Q z + ell_i^T z+c_i
on the centered quotient triangles, with one common positive-definite real symmetric Q and arbitrary real affine terms ell_i,c_i, can have nonnegative defect on every actual proper AP of U when F(x)=G(2x). The coordinates in the certificate are scaled by q; any fixed positive scaling of Q and affine coefficients preserves the stated class. No coefficient bound is imposed.

## Source AP constraints

For endpoint quotient triangles i,j, selected half-lift bits e,f give parity a=e+f modulo2. In q-scaled coordinates write endpoints X=s+h, Z=s-h. Their midpoint quotient representative Y=s+L where each coordinate L=a*q/2-t*q for an integer t. Any selected lift of Y is an actual midpoint in the original torus because 2x_mid=x_left+x_right and all lifts of that doubled quotient are precisely the possible midpoints.

For each cert row we record triangles i,j,k, the parity trigger index, L and (s,h). The point is in the closure of a full-dimensional open feasible polytope: X,Z,Y lie in their respective triangles. The exact checker enumerates rational vertices of this 4D polytope and verifies the average vertex point satisfies all nine inequalities strictly. A nonnegative-defect statement on actual proper APs therefore forces the closed-point inequality by approach through the open polytope, since repeated endpoints form a lower-dimensional subset and each branch formula is continuous up to its own boundary.

At each such point the inequality is
 A·(all affine coefficients) + trace(Q M) ≥ 0,
where A places endpoint vectors (X,1),(Z,1) and midpoint vector -2(Y,1) into their respective triangle slots, and M=XX^T+ZZ^T-2YY^T. The checker independently reconstructs A and M from every source AP; verifies endpoint and midpoint supports are present; verifies parity/lift and all rational geometry. No numerical eigenvalue or solver assertion is used in the proof.

## Exact certificates

The original 12-row certificate has nonnegative rational multipliers lambda, with exact sum lambda*A=0 and sum lambda*M= -1/2 [[1,1],[1,1]]. Hence summing its necessary AP inequalities would give
 -1/2 (1,1)Q(1,1)^T ≥ 0,
impossible for any positive-definite Q. In particular Q=I gives contradiction -1≥0.

The independent 15-row certificate similarly has sum lambda*A=0 and sum lambda*M=-I, yielding -trace(Q)≥0, again impossible. This supplies a separate simple contradiction over the entire common-Hessian class.

The certificates were discovered by vertex LP and exact 4D quadratic minimum counterexample cutting; the discovery solver is unnecessary for replay. verify.py uses only exact Fraction and integer arithmetic to independently validate all 27 source inequalities, polytope interior feasibility, and both dual sums. The 12-row certificate already covers common SPD Q, stronger than its initially intended identity-Hessian scope.

Remaining open: different Hessians per triangle, different shape or subdivision, coupled non-quadratic potentials, and general torus constructions. The result eliminates one tempting high-area circle-feasible shape with explicit rational proof. It does not establish a volume ceiling for all triangular masks, nor any 4c lower bound.
