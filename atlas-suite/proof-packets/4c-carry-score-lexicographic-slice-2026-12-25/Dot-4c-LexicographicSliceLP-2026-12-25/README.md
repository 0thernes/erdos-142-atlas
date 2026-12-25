# Exact one-sided root-carry area barrier in dimension two

Analytic theorem; exact finite length-LP dual controls included. No Lean, global 4c bound or improved coefficient.

Let K be an open subset of T^2, and choose first-coordinate real representatives in a fixed interval of length one, translated to [0,1). Null root cut lines may be ignored. Write S_u={v:(u,v) in K} on the circle, and ell(u)=Haar(S_u). Suppose:
1. each vertical fiber has ell(u)≤1/2 (e.g. each inherits a bounded nonnegative height with a uniform-in-midpoint one-dimensional small-defect tube estimate);
2. no actual proper torus AP in K has negative first-coordinate carry x+z-2y=-1 for the chosen real first-coordinate representatives.

Then area(K)≤1/3. If first-coordinate support lies in an interval of length w≤3/4, with the same choice of interval origin and carry convention, the stronger upper bound area≤5/16 holds. Consequently the volume-root of this particular 2D architecture is at most 1/sqrt(3)<0.58051804, even with arbitrary nonlinear/noncommon vertical slice shapes and supports.

## 1. Vertical length assumption and proper AP issue

For a one-dimensional fiber S with bounded height f and uniform estimate |{h:y+-h in S, D_y(h)≤v}|≤C v^a for a>0, let H=sup f. If |S|>1/2, each y in S has at least 2|S|-1 measure of h with both endpoints retained, by intersection of two translates of S. On those steps the height defect D_y(h)≤2(H-f(y)). Let y approach the supremum to contradict the tube estimate. This is purely a fiber hypothesis; it is not inferred from arbitrary nonnegative height on T² without vertical control. For finite piecewise uniformly strongly convex heights, restriction to a fixed vertical circle inheriting the nonnegative defect has such a 1D tube estimate, by branchwise strong convexity and finitely many wrap pieces.

For any root values x,z,y satisfying x+z-2y=-1, if the three fibers are nonempty then S_x+S_z and 2S_y are disjoint. Otherwise v_x+v_z=2v_y would lift a negative-carry AP. If x!=z the endpoints are already distinct. If x=z, any equality of tail endpoints can be perturbed by small opposite nonzero tail shifts within the open S_x, preserving their sum, to obtain distinct endpoints. Thus the proper-AP definition causes no exception. Empty fibers imply ell=0. Openness is a sufficient clean condition; no extension to arbitrary nonopen sets with possible isolated points is claimed.

## 2. Circle sumset lower bound

For measurable open A,B in T, |A+B|≥min(1,|A|+|B|). One way to prove this without any continuous black box is to approximate A,B from inside by finite unions of closed intervals, whose measures approach the open-set measures. Their sums are also finite unions of intervals. For primes p tending to infinity, intersect these compact approximants with the p-grid. Grid cardinalities divided by p converge to their Haar measures; Cauchy-Davenport on F_p gives |grid A+grid B|/p ≥ min(1,(|grid A|+|grid B|-1)/p). Since grid sums are contained in the grid intersection of the compact sumset, take p to infinity and then exhaust the open inputs.

For completeness, Cauchy-Davenport follows by the field polynomial argument: if a=|A|, b=|B| and a+b>p, every translate intersects by pigeonhole, so sums fill F_p. Otherwise suppose |A+B|≤a+b-2, enlarge it to C of that size and let P(X,Y)=product_{c in C}(X+Y-c). It vanishes on A×B, yet coefficient of X^(a-1)Y^(b-1) is the nonzero binomial(a+b-2,a-1) modulo p. The coefficient equals the sum of P(x,y) divided by the products of pair differences within A and B (Lagrange interpolation identity for total degree≤a+b-2), contradiction.

Doubling on T preserves normalized Haar measure in the preimage sense; S is contained in the preimage of 2S, so |2S|≥|S|. Open-set images and sums are measurable.

Therefore, whenever all three fibers are nonempty, disjointness gives
 min(1,ell(x)+ell(z))+ell(y)≤1.
Since ell(y)>0 for a nonempty open fiber, this implies ell(x)+ell(z)+ell(y)≤1. If any fiber is empty, the same bound follows from each other fiber having length≤1/2. Thus the length inequality holds unconditionally for every such negative-carry root triple. Diagonal case x=z yields 2ell(x)+ell(y)≤1 when both fibers nonempty; if y empty this holds by ell(x)≤1/2, and if x empty it holds by ell(y)≤1/2.

## 3. Full-range 1/3 bound by one mixed carry pattern

For every t in (0,1/3), choose root endpoints x=t,z=t+1/3 and root midpoint y=t+2/3. Then x+z-2y=-1. Apply the length inequality to obtain
 ell(t)+ell(t+1/3)+ell(t+2/3)≤1.
Integrating over t in (0,1/3) partitions the entire unit root interval, giving area≤1/3. This includes w>3/4, where mixed low/high endpoint carries are unavoidable in general. No restrictions on affine movement, folding or complexity of vertical fibers are needed beyond the stated two premises.

The continuous length-only relaxation is sharp: define ell_*(u)=min(1/6+u/2,7/6-u) for 0≤u≤1. It lies in [0,1/2], has integral 1/3, and every x+z-2y=-1 satisfies ell_*(x)+ell_*(z)+ell_*(y)≤ (1/6+x/2)+(1/6+z/2)+(7/6-y)=1. This is a feasible length profile ONLY, not actual compatible fibers or geometric construction.

## 4. Shorter root support

For 1/2≤w≤3/4 translate the root representative interval so that support is [0,w]; constant translation does not alter additive defect. For u in (0,w-1/2), pair x=z=u with y=u+1/2. Then ell(u)+ell(u+1/2)≤3/4 from 2ell(u)+ell(u+1/2)≤1 and ell(u+1/2)≤1/2. The unpaired root interval (w-1/2,1/2) has length1-w and fibers≤1/2. Hence area≤ (3/4)(w-1/2)+(1/2)(1-w)=w/4+1/8≤5/16. For w≤1/2 the simpler area≤w/2≤1/4 applies.

## 5. Exact finite LP controls (optional)

For q even and common fractional root offset t in [0,1/q), sample u_i=t+i/q. Negative carries require i+j-2k=-q. The necessary length LP has ell_i in [0,1/2] and ell_i+ell_j+ell_k≤1. The result.json contains rational primal and dual certificates for q=2,4,8,16,32,64,128. They validate finite length relaxations only; the continuum theorem above is simpler and stronger. The separate checker verifies all constraints and dual objectives without relying on floating-point LP status.

## Scope

This eliminates every 2D one-sided first-negative-carry-free architecture with 1D admissible vertical fibers from beating the cited volume root, even if supports are irregular or nonlinear and use different folds. It does NOT bound general mixed-sign/compensated carry potentials, other root coordinate changes, recursive high-dimensional state construction (a higher-dimensional fiber has only absolute ≤1/2 rather than a tensor density bound), or genuine 4c. A new 2D construction beating the benchmark must permit some negative root carry with compensated height, use a different geometric mechanism, or invalidate another stated premise.
