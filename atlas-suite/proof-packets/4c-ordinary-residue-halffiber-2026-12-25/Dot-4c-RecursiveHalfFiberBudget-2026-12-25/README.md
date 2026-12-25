# Exact half-fiber accounting for lexicographic carry-free recursive torus constructions

Analytic structural theorem with exact finite controls. No global 4c bound, no Lean, no improved coefficient.

Consider any recursive open torus sets K_d(s), with each state s admitting disjoint open intervals of first-coordinate representatives (within a unit interval). Branch membership and child state may depend on the current coordinate; the chosen branch transforms every remaining torus coordinate by the same integer multiplier m≠0 and translation (the translation may depend on current coordinate/state). The finite-state matrix statement below assumes finitely many branches, fixed child per branch, fixed integer multipliers and branch interval lengths. For the geometric argument, all selected points must lie in open branch charts and in open K_d; membership of a point stays unchanged under sufficiently small perturbation.

Assume for every admissible state and every dimension that no proper torus AP in K_d(s) has negative first-coordinate carry x_1+z_1−2y_1=-1 in that state's chosen real representatives. This is a local lexicographic architecture hypothesis, not a consequence of arbitrary nonnegative height.

## 1. Odd-only ceiling

Suppose two retained points X,Y differ by a nonzero half-lattice vector, so 2X=2Y in T^d. Let j be the first coordinate where their difference is nonzero. Earlier coordinates are equal; hence their branches, states and tail affine maps agree. If all earlier multipliers are odd, the half-shift in coordinate j remains a half-shift after those maps, while earlier equality remains intact. The current j-th coordinate representatives belong to the same state and differ by exactly 1/2 (in a unit representative interval). Let the lower point supply both endpoints and the higher point the midpoint; perturb the lower point by opposite small nonzero changes only in the original j-th coordinate. By openness both perturbed endpoints remain retained, earlier branches and coordinates remain equal, and the transformed AP is proper with current real first-coordinate defect -1. This contradicts the local negative carry hypothesis in that state.

Consequently if all branch tail multipliers are odd, doubling on K_d(s) is injective. Haar measure then obeys |K_d(s)|≤2^-d by the degree-2^d covering map. This rules out any rate better than .5 from odd-only recursion in this architecture, independently of branch/interval/state complexity. Even multipliers are essential to the known Gu-type mechanism: they can annihilate future half-shifts.

## 2. Exact mixed-parity multiplicity

For each X in K_d(s), let j(X) be the first row before the terminal row whose tail multiplier is even, or d if no earlier even branch occurs. Consider all half-lifts in the doubling fiber of X.

Every other retained half-lift agrees with X in the first j bits, meaning their original first j coordinates have zero difference mod1. Otherwise choose the earliest differing coordinate at or before j and apply the previous negative-carry argument, since all earlier multipliers along the common path are odd.

Conversely, all 2^(d-j) choices of half-shifts in the original remaining d-j coordinates are retained: before row j the earlier odd multipliers preserve half-shift differences and branch/state path, and the even multiplier at row j kills all of those differences modulo1. The transformed remaining vector then coincides, hence membership is identical. If there is no earlier even row, j=d and the unique choice is X. Thus the retained doubling fiber size is EXACTLY 2^(d-j(X)); in particular j is constant along that fiber.

By change of variables under the degree-2^d covering (or partition into half-sized fundamental boxes),
 |2K_d(s)| = integral_{K_d(s)} 2^(j(X)) dX ≤ 1.
This is an equality for the doubling image, not merely an upper estimate. It gives an operational exact budget for early even carries.

## 3. Finite-state spectral necessary condition

With fixed finite state rows and branch interval lengths, write M_o and M_e for transition matrices counting lengths of odd/even branches; M=M_o+M_e. Let v be the positive terminal-volume column vector. Tail multiplications by any nonzero integer preserve Haar norm, so volume at d rows is M^(d-1)v.

Partition by first even row. For each initial state s,
 e_s^T [ 2^d M_o^(d-1) v
    + sum_{j=1}^{d-1} 2^j M_o^(j-1) M_e M^(d-1-j) v ] = |2K_d(s)| ≤1.
The first term accounts for entirely odd preterminal paths. Since v_min>0 and every state satisfies the inequality, ||M_o^(d-1)||_infinity ≤2^-d/v_min. Spectral radius formula therefore gives rho(M_o)≤1/2. Full transition radius rho(M) is not thereby bounded by1/2. It is exactly the even branches that can raise the rate above the classical odd-only ceiling.

No implication that these necessary conditions suffice for a valid negative-carry recursion; the actual branch relation invariant still must be certified.

## 4. Finite controls and exploratory context

The accompanying checker verifies exact half-lift multiplicity on rational-grid restrictions of simple admissible recursive templates, including an even branch with reflected doubling, and exact matrix/Haar arithmetic on continuous row lengths. Grid membership excludes seam endpoints and does not replace the analytic openness/perturbation proof.

A reflection-only finite relation automaton search (57,000 randomized templates, one to four states) found no positive candidate; the odd-only theorem now explains why such a class cannot beat .5 even if admissible templates are found. No extrapolation from search counts is used.

A separate one-state standard low-identity/high-(τ−2X) branch closure obstruction: for low length l, high length h, suppose a negative root L,L,H seed gives forbidden child relation (1,1,1)=τ. If 2l+h>1 then a one-high/two-low scalar triple in that relation must exist, since interval linear-combination width>1 covers all residues. Transform it to (-1,2,2)=τ. If 3l+2h>1 then a scalar triple with the high branch on one coefficient2 and the other two low exists for the same reason; transform it to (-1,-1,2)=0. In a one-state closure this last relation admits identical terminal points, so an invariant excluding every scalar-feasible child relation cannot close. In particular the simple low-width1/2, high-positive one-state template fails that closure. This is only a coordinate-closure obstruction; refined tail correlations may discard a scalar-feasible tuple. It motivates noncommon state transitions and more detailed invariants.
