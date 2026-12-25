# Strongly convex branch heights: signed scalar aggregate obstruction

Analytic addendum to Dot-4c-SignedAggregateBadStep-2026-12-25 (manifest SHA-256 570afee07bfa3b4380ac8fb0b00e0abe2cbfa5a286345b2d4dcdb25c2d020751). No Lean or global 4c assertion.

## Hypotheses

K is a measurable subset of the d-dimensional torus, d≥1. Its bounded scalar height F is twice continuously differentiable with positive definite Hessian on a union of open coordinate charts contained in K. Assume a retained AP has all three vertices in such open chart interiors and strictly negative midpoint defect. Assume some chart is nonempty. All claims are local; no regularity on chart boundaries is needed.

Use normalized Haar measure on pairs of midpoint Y and step h. Retain only triples X=Y-h,Z=Y+h,Y all in K. Write increments A=F(X)-F(Y), B=F(Z)-F(Y). Let nu be their subprobability law. Swap symmetry is automatic.

## Lemma: two-copy local full rank

Fix any nonempty open AP chart O where all three branch representatives are smooth. Locally the endpoint coordinates X,Z vary independently in open Euclidean boxes; the chosen midpoint representative is Y=(X+Z)/2+k/2 for a fixed lattice carry k. The nonsingular local coordinate change from (Y,h) preserves a positive constant multiple of Lebesgue measure.

Let H(X,Z)=(A,B). Its two Jacobian rows in endpoint coordinates are

 (p-q/2,-q/2), (-q/2,r-q/2),

where p=grad F(X), q=grad F(Y), r=grad F(Z).

The linear span of the derivative ranges of H over O is all R^2. Otherwise a fixed nonzero row vector (a,b) annihilates each derivative and

 a p=(a+b)q/2, b r=(a+b)q/2

throughout O. If a+b is nonzero, fix Z in an open product subbox and vary X. The second equality makes q constant, contradicting the positive definite Hessian at Y: its gradient is locally injective by the inverse function theorem. This includes b=0. If a+b=0, then a is nonzero and the first equality forces p=0 throughout an open X box, likewise impossible.

It follows that two points of O (possibly the same) have derivative ranges spanning R^2 jointly: pick a nonzero image vector at one point and an independent vector at another if needed. The sum-map on O x O, H(X,Z)+H(X',Z'), has rank two there. Its pushforward of the local Haar product therefore dominates a positive constant times planar Lebesgue measure on an open square around its image. Precisely, submersion coordinates identify a neighborhood in the domain with an open target square times an open transverse rectangle. After shrinking to compact subrectangles, the continuous positive local Jacobian density has positive minimum. Integration over that transverse rectangle gives the required constant. In particular nu*nu has this domination.

If O consists of negative-defect triples, the center image has negative coordinate sum. If O consists of positive-defect triples, it has positive coordinate sum.

## Theorem

The hypothesis of a strictly negative defect on chart interiors gives an open negative chart by continuity. A positive chart exists at any interior point Y of a smooth branch: for sufficiently small h != 0 the entire segment Y-h to Y+h is in the chart and positive definite Hessian gives strict midpoint convexity. Its defect is positive and remains so on an open neighborhood.

Apply the lemma to both sign charts. The convolution nu*nu dominates a planar square around a center of each strict sign. Take the smaller common lower constant and smaller common radius. The retained AP increment law for K x K with height F_2(x_1,x_2)=F(x_1)+F(x_2) is exactly nu*nu by independent normalized Haar coordinates. The previous signed aggregate theorem therefore applies to this doubled block with ambient dimension 2d.

Consequently, on independent products of these paired blocks, with even j asymptotically comparable to sqrt(log N) pairs, and layer width eta comparable to N^(-2/(2dj)), the expected monochromatic AP count exceeds expected retained point count by a factor tending to infinity. Direct one-deletion-per-monochromatic-AP first-moment estimate is vacuous eventually. The proof does not require that the original one-block increment law have a rank-two point.

No consequence for optimal hypergraph deletion, deterministic special affine lines or offsets, correlated products, multiple scores, nonsmooth heights, or arbitrary subfibers follows. This is a method-specific obstruction, not a lower bound on C4c. Negative boundary-only defects are outside the strict interior hypothesis.

## Exact controls

For d=1, F(t)=t², the determinant in independent endpoint coordinates for ordinary triples is -(X-Z)² (because p=2X,q=X+Z,r=2Z). For a one-dimensional singular-law caution, F(t)=-log|t| on t!=0 has F''=1/t²>0, and for ordinary triples Y=(X+Z)/2 its row determinant is identically zero, since p=-1/X,q=-1/Y,r=-1/Z. Both signs occur: at (X,Y,Z)=(1,2,3), D=log(4/3)>0; at (-1,1/2,2), D=log(1/8)<0. Yet the paired sum map has rank two on each sign chart: the derivative ranges at tuples (1,2,3),(1,3,5) are distinct, as are those at (-1,1/2,2),(-1,1,3). The latter negative defects are log(1/8),log(1/3). These local Euclidean tuples may be scaled and translated into a torus coordinate chart with all bounded F values on smaller neighborhoods. This is a real singular one-block law example, hence the convolution argument is needed (a single rank-two-point shortcut fails in d=1).

verify.py checks determinant identities and the two independent tangent pairs exactly over rationals. Signs use rational ratios before logarithm; no numerical inference.
