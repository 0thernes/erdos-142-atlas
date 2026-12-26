# Sparse one-sign carry correction: exact finite-state gate and thick-box barrier

Analytic method-specific theorem. No global 4c claim. Builds on Dot-4c-SparseCarryCorrection-2026-12-25, manifest 252e4b59a5180a0a4ef0b4697372469125c71854615a081215034a8a0b791a3e.

## Exact finite-state sufficient gate

Read digits least significant first. A deterministic finite-state digit language with initial state s0, accepted terminal states and allowed digit alphabets on transitions has a triple product graph with states (sX,sY,sZ,c), c in {-1,0,1}. A transition to (tX,tY,tZ,c') is possible exactly if three digits from the respective transition alphabets satisfy x+z-2y=B*c'-c. Initial state (s0,s0,s0,0); terminal states have three individually accepted states and carry0. Every accepted actual integer AP yields such a path (including degenerate APs; those always have zero carry). Concatenating exact digit-transition witnesses along any graph path gives actual words satisfying the midpoint equation, by unique carry recurrence.

Trim to vertices reachable from initial state and able to reach a terminal. If no directed cycle contains an edge whose target carry is -1, any accepted path has at most |trimmed vertices|-1 such negative edges: remove subpaths between repeats, which cannot contain negative edges by hypothesis. The remaining simple path has length bounded by the vertex count. Equivalently check no negative edge within an SCC of the trimmed graph. This bound is uniform in word length, though if machine size grows it need not be o(d). The graph can allow arbitrary positive carry cycles. Coupled with the sparse checksum theorem, any growing-base family of such machines with uniform bound o(d), accepted count ≥B^d lambda^d 2^-o(d) and log B comparable to d yields all-N C4c≤sqrt(8 log2(1/lambda)). This is a design gate, not an improved construction.

For disjoint equal-width integer interval categories i=0,...,q-1, each containing [iL,(i+1)L-1], B=qL and L≥3, the category triple (i,j,k) permits a carry transition c→c' iff |i+k-2j-q*c'|≤1. Sum of two interval digits is contiguous, subtraction of twice a third interval preserves contiguity since L≥2; residual min=(i+k-2j-2)L+2 and max=(i+k-2j+2)L-2. If difference in category residual units has abs≤1, any incoming c is feasible since L≥3. If abs≥2, incoming |c|≤1 cannot repair endpoint loss 2. Thus outgoing feasibility is independent of incoming carry. One may use three-state tuple graph projected to category transitions labelled c', provided initial carry0 and final label0 are retained in the trim logic. The complete-language theorem below means no spectral gain through this architecture is possible asymptotically.

## Thick-box theorem (all B, including odd)

Let S subset [B]^d be a disjoint union of full integer-coordinate boxes, each side a consecutive interval of length ≥L>5. Suppose every actual proper integer AP in S has at most s negative internal carries (the residue recurrence c_0=c_d=0 above). Define h=floor(B/2). Pair digits u and u+h for 0≤u<h; if B is odd, the lone unpaired digit B-1 is excluded. Trim two integer values from each end of each box side and exclude the unpaired digit in each coordinate (can omit this exclusion in final coordinate; conservative bound below uses all). Because boxes are disjoint, resulting T has |T|≥(1-5/L)^d |S|: each side retains at least its original length minus five.

Partition T into quotient fibers by the paired-digit index of each first d-1 coordinate and the EXACT final digit. There are at most h^(d-1)*B fibers. Their elements are represented by binary strings of length d-1, indicating which of each paired digit was chosen.

Take two distinct such words X,Y in one fiber. For i<d-1 define c_(i+1)=-sign(Y_i-X_i), with c_0=c_d=0. Define

 Z_i=2Y_i-X_i+B*c_(i+1)-c_i.

At i<d-1 the difference Y_i-X_i is 0 or +-h. Hence |Z_i-X_i|=|(2h-B)*sign(Y_i-X_i)-c_i|≤2.

For the final coordinate Y_i=X_i and |Z_i-X_i|=|c_i|≤1. All Z digits lie in the same full box as X, by the two-digit margin. Thus X,Y,Z belong to S and their exact base-B integer residual telescopes to zero. It is a proper AP since X!=Y. Negative carries are exactly coordinates where Y uses the upper paired digit and X the lower. Interchanging the roles X,Y (and constructing a new Z in the new X box) reverses the sign counts. Consequently for any two binary strings in the same fiber their Hamming distance is ≤2s.

Choose any representative string in a nonempty fiber. Its entire fiber lies in the Hamming ball of radius min(2s,d-1), so

 |S|/B^d ≤ (1-5/L)^(-d) * 2^(-(d-1)) * sum_(k=0)^min(2s,d-1) binom(d-1,k).

This inequality is valid for every such B,d,L,s. If L→infinity and s=o(d), the binomial sum is 2^{o(d)} (elementary binomial upper bound), so the exponential density rate is ≤1/2. It is asymptotically sharp at the rate level: the full carry-free product [0,floor(B/2)-1]^d satisfies s=0 and rate approaching 1/2. No claim that the displayed finite prefactor is optimal.

Equal-width even-category version without margin loss: if q even, L≥3, B=qL, fix final CATEGORY (not digit) and quotient each first d-1 category by pairing i with i+q/2. For two accepted category words differing in half-bits choose X,Y at their category centers, with identical final digit; Z_i=X_i-c_i remains inside the X category. The same diameter argument gives exact density upper bound 2^(-(d-1)) sum binom(d-1,k) with no (1-5/L)^(-d) factor. This applies arbitrary complete-category languages, not just finite-state.

## Scope and next route

The theorem excludes a uniform rate above 1/2 from complete thick box families under sparse one-sign carry, irrespective of state complexity. It does not exclude thin or value-level proper subfibers, arbitrary non-axis shapes with fine-scale structure, correlated selections after score restrictions, or alternative AP-free constructions. In particular the sparse correction gate remains mathematically sound; the required S cannot be a thick complete rectangular language. A real escape requires high-rate proper subfiber geometry not admitting this half-partner perturbation.

## Exact controls

verify.py checks arbitrary odd/even digit pairing and midpoint completion in trimmed boxes; category residual transition equivalence; exact SCC check on explicit positive-free/negative-free and dirty examples. search.cpp is optional numerical 2/3-state category exploration; it is not an exact proof of a spectral bound and is excluded from manifest. The analytic theorem supplies the asymptotic barrier without any search.
