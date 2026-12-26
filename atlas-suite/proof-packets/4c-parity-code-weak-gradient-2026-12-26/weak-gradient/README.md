# Weak potential torsion ceiling via density-point gradient matching

Analytic extension of the standard torus strict-potential ceiling. It applies to measurable proper subfibers of countably many smooth charts, and genuinely weak potentials with zero-defect proper APs. No bound on true C4c, no Lean or external priority claim.

## Statement

Let K be a measurable subset of the d-dimensional torus T^d and f:K→R a scalar function with weak midpoint inequality

 f(X)+f(Z)-2f(Y) ≥ 0

for every torus AP X+Z=2Y with X,Y,Z in K and X!=Z. Suppose K is partitioned up to null sets into countably many measurable pieces E_j, each in local torus coordinate neighborhoods (further subdivide as needed), on which f agrees with a continuously differentiable real extension F_j defined in a neighborhood of E_j. Require that the gradient of F_j is injective on E_j. More generally the proof only needs the assigned gradient map on the union of density-point pieces to have finite fibers almost everywhere. Measurability of gradients follows from the measurable partition and continuous local extensions.

Then Haar measure(K)≤J_infinity^d, where J_infinity is the large-odd-prime Ellenberg--Gijswijt ratio from Elsholtz--Roth arXiv:2611.40206v1, Props 7.3,7.5 and Cor7.6, https://arxiv.org/html/2611.40206 . Thus if such weak potentials are used with the ordinary scalar quadratic tube exponent d/2 in the fixed-block all-N transfer, their possible coefficient via density alone is bounded below by sqrt(8 log2(1/J_infinity)), approximately 1.41160. This is NOT a lower bound on true C4c, not a restriction on other transfer exponents, and it does not assert K itself is reducible.

## 1. Density-point local derivative lemma

Replace each E_j by its Lebesgue density points belonging to E_j; this changes K only by a null set. Let X,Y,Z belong to these respective density-point pieces and form a proper torus AP of zero defect. Choose local torus lifts around X,Y,Z; their relation X+Z-2Y is a fixed integer vector. For small endpoint variations a,b in R^d, use lifts X+a,Z+b,Y+(a+b)/2. They preserve the torus AP relation and remain proper for sufficiently small a,b because X!=Z.

Let D(a,b) be the defect computed using the three C¹ extensions, not requiring perturbed points to be in K yet. It is differentiable at (0,0), D(0,0)=0, with derivative

 (grad F_X(X)-grad F_Y(Y), grad F_Z(Z)-grad F_Y(Y)).

If derivative nonzero, choose a small open ball of directions inside the unit 2d-cube on which the derivative is strictly negative bounded away from zero. Scaling to radius r, differentiability gives D<0 on that fixed positive-proportion set for all small r.

Invalid X+a positions (a in [-r,r]^d outside the X density piece) have measure o(r^d); with b arbitrary this removes only o(r^(2d)). Similarly for Z+b. For midpoint, for each fixed a in cube, the map b → (a+b)/2 has Jacobian 2^-d and range within the radius-r cube. The measure of b with Y+(a+b)/2 outside the Y piece is at most 2^d times the midpoint bad set measure o(r^d), uniformly in a. Integrating over a removes o(r^(2d)). Thus for small r, some negative-defect perturbations lie in all three actual pieces. This contradicts weak inequality. Therefore the derivative is zero and all three assigned gradients equal.

This argument justifies admissible endpoint perturbations even for arbitrary measurable, non-open proper subfibers. Mere smooth extension without density points or injectivity would not suffice.

## 2. Prime-grid matching removal

First use only M finite pieces, whose density-point union has full measure in that finite subunion. Denote it K0 and its assigned gradient G. For every odd prime p, set

 B_p={x in K0: exists nonzero h in T^d[p] with x+h in K0 and G(x)=G(x+h)}.

This is measurable: T^d[p] has finitely many shifts and G is measurable. For fixed x, there are at most M points of K0 having its gradient (at most one per piece). Each distinct y gives a nonzero shift y-x; such shift can be p-torsion for at most one prime p (distinct prime-order torsion sets intersect only at zero, by Bezout). Hence x belongs to at most M-1 exceptional B_p. In particular 1_{B_p}(x)→0 along primes p→infinity and dominated convergence gives measure B_p→0. The same argument works directly if gradient fibers finite a.e., without uniform cardinality bound.

Let K_p=K0\B_p. In any translated p-torsion slice of K_p, take a nonempty finite subset and choose a vertex Y with maximal f. If it is the midpoint of distinct X,Z in the subset, weak inequality forces equality (endpoint values ≤f(Y)); density-point lemma then gives G(X)=G(Y)=G(Z). Since p is odd, X,Z,Y are pairwise distinct on a proper slice AP; they are p-torsion translates. This contradicts removal of B_p. Thus every slice is non-mid-point reducible.

By ER Proposition7.3, any reducible subset of F_p^d has size ≤(J_p p)^d: tensor peeling lift gives progression-free capacity, then EG bound. Integrate over fundamental cube of p-grid translations (equivalently use ER Prop7.5(b)'s averaging argument) to get measure K_p≤J_p^d. As p→infinity, measure B_p→0 and J_p→J_infinity, so measure K0≤J_infinity^d.

If countably many pieces, truncate to a finite subunion of their density-point parts; weak inequality inherited. Apply previous bound to each finite subunion and use continuity from below of measure. This proves the full claim.

## 3. Why this is not merely the known strict-potential theorem

ER's standard ceiling applies to reducible sets; strict midpoint potentials imply reducibility. Weak potentials need not. Example odd q≥3, K={x in T: qx mod1 in (0,1/2)}, f(x)=(qx mod1)^2. Every retained AP projects to an ordinary midpoint in (0,1/2), hence nonnegative. Each branch derivative is affine injective; gradient fibers have size q. A full kernel fiber contains a proper order-q AP cycle (q=3 gives all three cyclic orientations), hence K is not reducible. Yet the weak potential has quadratic defect tube (pullback of interval tube) and mu=.5. Its nonzero matching shifts are q-torsion; for primes not dividing q, B_p empty. This confirms the method ceiling extends beyond sets covered by ER's direct reducibility hypothesis.

The same odd-cover example applied to any known certified torus block preserves Haar and the integrated defect law exactly (multiplication q is a surjective Haar-preserving homomorphism); it yields an equivalent weak non-reducible representation, NOT an improved numerical construction.

A constant f on full torus would violate the claimed bound without finite-gradient-fiber premise, showing why smoothness alone is insufficient. Other weak potentials with infinite gradient fibers, nonsmooth scores, correlated line maps or altered tube exponents are not covered. The theorem concerns a method class and does not prove C4c>0.

## 4. Defect cycle and optimizer implication

For any finite collection of APs of density-point vertices with a nonnegative balanced incidence circulation, sum weighted defects is zero. Each supported AP therefore has zero defect and by Lemma1 equal gradients at its three vertices. Thus a discrete Farkas cycle is not automatically fatal for weak potentials, but cannot be rescued by cell-height constants alone when actual gradients differ. This provides an exact robust chart-selection cut, including F3 cyclic APs and F5 four-point cycles.

No automatic finite-grid-to-open-cell lift follows. Genuine continuum inequalities and uniform/integrated step tube still need verification as in the existing IntegratedDefectTransfer proof.

## Controls

verify.py checks exact rational odd-cover example (weak defects, nonreducible F3 fiber, gradient matching removal) and actual p-grid reducibility over several primes and shifts; constant-height negative control. Analytic density argument and ER theorem, not finite enumeration, prove the ceiling.
