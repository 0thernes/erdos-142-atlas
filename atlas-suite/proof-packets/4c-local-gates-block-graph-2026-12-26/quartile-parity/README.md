# Outgoing-residue masks with one common convex carry score: exact half-density barrier

Private, 26 December 2026 UTC. No unrestricted 4c lower bound, no public edit.

## Actual local constructive gate

Fix q≥2 and measurable sets A_p⊂[0,1), p∈Z/q. Let growing radix B divisible by q. Each digit x_i is retained if its normalized value x_i/B is in A_{p_{i+1}}, where p_{i+1}=x_{i+1} mod q. Under uniformly approximable finite interval supports, the labels of a digit's coarse value and its low residue become asymptotically independent as B grows. For union of trimmed equal-width grid cells one can count exactly: each cell has asymptotically equal population of each low residue mod q, and the masks pair disjoint label coordinates across digit boundaries. Thus the normalized parent growth is μ=(sum_p |A_p|)/q per digit up to o(1), with a constant terminal correction.

Let f:[0,1]→R be continuous strictly convex, with a realizable integer score range O(B²) per coordinate after scaling (e.g. centered squared norm). For an actual integer AP, digit residual satisfies Δx_i=B c_{i+1}−c_i. If c=c_{i+1} nonzero, the next-digit residues p_x,p_y,p_z satisfy p_x+p_z−2p_y≡−c mod q. Thus the proposed simple sufficient gate is:
For all normalized x∈A_r, y∈A_p, z∈A_s with x+z−2y=c∈{−1,+1} and r+s−2p≡−c modq, require Δf>0, uniformly away from zero after compact trim. With current-digit squared norm, perturbation by prior c_i/B is O(1/B) per affected coordinate, so at most O(#carry/B) can be absorbed by the finite positive carried margin. Noncarried coordinatewise defects are nonnegative and strictly positive somewhere for a proper no-carry AP. One ordinary score then gives coefficient ≤sqrt(8 log2(1/μ)) assuming the exact support count and uniform all-N transfer. This gate deliberately forbids negative local carried defects; more general signed compensation is outside it.

## Universal half-density barrier for this gate

Suppose μ>1/2, set δ=2μ−1>0. Let U=union_p A_p, and M=ess sup_{u∈U} f(u) (ignore measure-zero points). Since f strictly convex on interval, any level set contains at most two points. Thus choose ε>0 such that the set {u∈U:f(u)>M−ε} has measure <δ/4. Choose y∈U with f(y)>M−ε/2 and a label p for which y∈A_p. Such y exists by essential supremum. We may choose y≠1/2; points have zero measure. If y<1/2 take c=+1, if y>1/2 take c=−1.

For this p,c, r→s=2p−c−r is a permutation of Z/q. Average |A_r|+|A_s| over r equals 2μ. Therefore some r,s satisfy |A_r|+|A_s|≥2μ=1+δ. On the normalized circle, reflected intersection

  E = A_r ∩ (2y−A_s mod 1)

has Lebesgue measure ≥δ. Remove x or z=2y−x mod1 in the near-maximal level set, eliminating <δ/2 of measure. Choose a remaining x so that x,z distinct (only finitely many excluded values). Then f(x),f(z)≤M−ε and f(y)>M−ε/2, giving strictly negative defect.

But x+z−2y is an integer. It cannot be zero, because strict convexity and distinct endpoints would imply a strictly positive ordinary midpoint defect. If y<1/2 the only possible nonzero integer residual for x,z∈[0,1) is +1; if y>1/2 it is −1. Thus the resulting carried triple has exactly the chosen c and r+s−2p≡−c, contradicting the proposed gate. Even NONNEGATIVE local defect on all such carried triples is impossible. Hence μ≤1/2.

For compact sets with global max one can simply choose a maximizing y and exclude the at most two score-maximizing endpoints from the positive-measure reflected intersection. This proof handles arbitrary measurable supports, arbitrary fixed or growing q at each stage, and arbitrary common strictly convex bounded f. It does not claim existence of a full actual integer AP across a multi-state accepted graph: the triple demonstrates that THIS local all-compatible inequality certificate is impossible above half. It does not rule out label-dependent scoring, correlated actual masks involving additional coordinates, negative carried defects compensated globally, selected proper subfibres, or nonconvex score.

Strict sub2 or even improvement on nominal ~2.50533 requires μ>.7071 or >.5805 in this one-score budget, respectively. No gain through this local mask gate.

## Finite exact search corroboration

search.py computes exact rational minimum of centered quadratic defect on trimmed equal-grid intervals x,z,y constrained by x+z−2y=c, marks forbidden label triples based on actual next endpoint parity, then uses MILP for maximal mask. Exact minima: y-range from endpoint sum intervals; minimum |x−z| is maximum of 0 and four affine functions, then the squared convex function plus linear term minimized at breakpoints and stationary vertices. The MILP outputs are discovery diagnostics; exact no-go proof is above. No need for solver optimality certification. For q=4..16 even and several trim widths all searched solutions remained at half mask count when solved within resource limit. Each candidate mask was independently tested against exact forbidden hyperedges.
