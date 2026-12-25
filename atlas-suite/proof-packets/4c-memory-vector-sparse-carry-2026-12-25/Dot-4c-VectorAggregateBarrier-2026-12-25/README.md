# Finite-vector additive score: interior defect hull obstruction

Analytic theorem; no global C4c assertion. Generalizes the prior signed scalar product-height first-moment obstruction. No Lean.

## Setup and exact hypotheses

Take K subset T^d, d≥1, measurable with positive Haar measure mu, and a bounded measurable vector score F:K→R^m with fixed finite m≥1. Write U for open branch charts contained in K, on each of which F is C^1. Retained AP triples use endpoint coordinates X,Z and midpoint Y=(X+Z)/2+k/2 for a fixed carry k locally. In each such chart define H(X,Z)=(F(X)-F(Y),F(Z)-F(Y)) in R^(2m). Let nu be the subprobability law of H from independent uniform midpoint and step, retaining only triples entirely in K. It is invariant under swapping the two m-dimensional blocks.

Assume linear independence modulo affine functions on every nonempty open subbox of each smooth branch: for any nonzero a in R^m, a dot F is not affine on any such subbox. This is a sufficient condition, not a necessary one. Separately assume 0 is in the interior in R^m of the convex hull of the defect vectors D=F(X)+F(Z)-2F(Y) at smooth interior retained triples.

## 1. Local rank completion by finitely many copies

In any open retained triple chart, the derivative ranges of H jointly span R^(2m). Otherwise there is a fixed (a,b) not both zero annihilating every derivative. Differentiation in independent endpoint coordinates gives

 grad(a dot F)(X) = grad((a+b) dot F)(Y)/2,
 grad(b dot F)(Z) = grad((a+b) dot F)(Y)/2.

Fix Z and vary X in a product subbox. If a+b is nonzero, the second equality makes grad((a+b) dot F)(Y) constant on an open midpoint box, contradicting the nonaffinity hypothesis. If a+b=0, then a is nonzero and the first equality makes grad(a dot F)(X) zero on an open box, likewise impossible.

Choose at most s=2m chart points whose derivative ranges span the whole space by successively adding any new direction. Pad to exactly s with any chart point. The sum of s maps from the independent product of chart neighborhoods has full rank. The submersion theorem gives local coordinates consisting of target and transverse coordinates; on a smaller compact product neighborhood the Haar density in those coordinates is continuous and bounded below positively. Integrating over the transverse rectangle proves nu^{*s} dominates c times Lebesgue measure on a cube around the sum image. Since the original chart may be chosen arbitrarily small, this cube center can have its defect vector arbitrarily close to s times the original triple defect.

## 2. Balanced defect centers after rank completion

By finite-dimensional convexity, a finite list of original smooth defect vectors has convex hull containing a ball of positive radius about 0. For example choose finitely many convex representations of small positive and negative coordinate-axis points within the hull. Choose small charts about these triple points and complete the rank as above so the resulting cube centers P_i in R^(2m) have summed-block defect vectors V_i arbitrarily close to s D_i. Interior containment persists: the support function of the convex hull in any unit direction changes by at most the maximum perturbation norm of a vertex; positive minimum support remains positive.

Use common c>0 and r>0 (minimum over finitely many cubes) as lower density and sup radius. Thus nu^{*s} dominates c Lebesgue on P_i+[-r,r]^(2m) and on swapped cubes. There are weights alpha_i≥0, sum alpha_i=1, sum alpha_i V_i=0.

Let j=2n. Round n alpha_i to nonnegative integers n_i summing to n, with each error at most 1 (largest remainder rounding). The sum of n_i pairs P_i,swap(P_i) is (W,W), where W=sum_i n_i V_i and ||W||_infty≤R:=sum_i||V_i||_infty. Shift each chosen center by -(W,W)/j; for j≥4R/r the shift is at most r/4. The adjusted centers sum to zero.

Choose first j-1 increments within sup radius r/(8j) about their adjusted centers. Their cumulative error is less than r/8 and each cube remains inside its original domination cube. Given those increments, choose the last one within sup radius eta/4 about minus their sum, for 0<eta≤r. This last cube is also inside its original domination cube since r/4+r/8+eta/4<r.

By independent product integration,

 (nu^{*s})^{*j}([-eta/4,eta/4]^(2m))
 ≥ [c (r/(4j))^(2m)]^(j-1) c (eta/2)^(2m).

The law includes all retained AP conditions. No independence of A and B within a triple is assumed.

## 3. Random layer count and consequence

On K^(s*j), use the m-dimensional aggregate sum score. Layer by a rectangular grid of side eta with independently uniformly random offsets in all m coordinates. For each coordinate, on the small-increment event the three scores lie in interval length at most eta/2; hence all three fall into one bin with probability at least 1/2. Independence of shifts yields ≥2^(-m) overall.

In a standard random affine line in T^(d*s*j), every proper integer AP gives uniform midpoint-step pair; there are floor((N-1)^2/4) positive-step APs. Expected retained count is N mu^(s*j); the lower bound on expected same-cell AP count is at least N²/8 times 2^(-m) times the convolution bound for N≥4. For j even comparable to sqrt(log N), any eta with log(1/eta)=O(log N/j), fixed d,m,s and fixed local chart constants, the logarithm of the ratio tends to +infinity: it is at least log N - O(j log j) - 2m log(1/eta) - s*j log mu. Thus the direct one-deletion-per-monochromatic-AP first-moment estimate becomes negative. This includes usual width eta comparable to N^(-2/(d*s*j)).

## 4. Design implications and scope

If the convex hull of the smooth defects avoids 0 entirely, a strict separating functional exists provided the hull has positive distance from 0. If 0 is not interior, convex separation provides a nonzero functional with all defect scalar projections nonnegative (weak separation, not necessarily strict). Therefore the interior-hull barrier isolates candidate escape mechanisms: boundary-hull degeneracies, special nonlinear dependence among scores that defeats local rank completion, scores not additive across independent blocks, or a genuinely different extraction argument. In particular this does not imply that every finite vector score has a strict scalar separator, or that arbitrary nonnegative scalar defects already supply an effective tube bound; zero defects and boundary points require separate control.

No consequence for optimal deletion, a deterministic special line or offset, correlated products, nonlinear scores of whole words, growing m, or the exact value of C4c follows.

## 5. Computational controls

The checker exercises exact rational Jacobian ranks for F(t)=(t²,t³), with two different smooth AP points giving full 4-dimensional rank on their combined map; checks sample signed balancing in 2D with exact largest-remainder counts, and cube-volume inequalities. These controls are finite only; the proof is analytic.
