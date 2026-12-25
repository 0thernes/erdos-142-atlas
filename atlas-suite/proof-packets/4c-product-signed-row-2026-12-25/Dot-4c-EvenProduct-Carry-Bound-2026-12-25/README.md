# Even-radix independent-product universal carry-free bound

Companion to odd-radix exact capacity packet; analytic theorem using Kneser, finite exact controls. No Lean or general 4c claim.

Let B≥2 be even, M=B/2, and use the same universal integer carry-free Cartesian-product definition and three-state transition Δ+c=B c' as the odd packet. Write S for the reachable nonzero signed carries. A dense alphabet |A|>M starts both signs and has consecutive ordinary digits (both ±1 returns). Thus every dense coordinate begins with no active signs. Between any two dense coordinates, some first clear to empty must occur.

At first clear, no starts Δ=±B are allowed, and for any previously active sign c, (A+A) ∩ (2A-c)=empty in Z/B. In particular A contains no pair of antipodal residues (would give x=z, Δ=±B), so doubling is injective on A.

Put H=stab(A+A), with order h and quotient order n=B/h≥2. As in the odd theorem, disjointness descends to the quotient because A+A is a union of H-cosets. Let m'=|πA|. Kneser gives |πA+πA|≥2m'-1. If h=1, doubling is injective on A, so 3|A|-1≤B. If h>1, each residue fiber has size ≤ceil(h/2) by the min-translation start lemma applied in the fiber (otherwise Δ=h in scaled digits, hence Δ=B originally). When n odd, quotient doubling is bijective and m'/n≤2/5, while ceil(h/2)/h≤2/3, yielding |A|/B≤4/15. When n even, quotient doubling has kernel size two, so (5/2)m'-1≤n, and m'/n≤1/2 (n=2 by integer rounding, n≥4 by direct inequality). The fiber factor ≤2/3 therefore gives |A|/B≤1/3. Thus every first clear, regardless of incoming sign set, has cardinality ≤(B+1)/3.

Charge each dense coordinate except the final dense together with the first subsequent clear to empty. The disjoint pairs cost at most B(B+1)/3. Unpaired non-dense coordinates cost at most M; a final unpaired dense costs at most B. Therefore |P|≤B * (sqrt(B(B+1)/3))^(d-1) (the square-root factor exceeds M). In growing even B,d, geometric mean density is at most 1/sqrt(3)+o(1). Applying the single-square-score Jacobi count from the prior packet (fix all but the four largest alphabets, average size deficits) gives liminf log2(B^d/|T|)/sqrt(log2(B^d)) ≥ 2 sqrt(log2 3) = 2.5177... for any T contained in a single unweighted square-score level of such a parent. This is not an optimal asymptotic floor proved for even B; the finite evidence suggests actual optimal density-rate 1/2, but unknown here.

Kneser source: Matt DeVos, https://arxiv.org/abs/1303.3539 . No external priority claim.

Exact finite DP tests all nonempty alphabets in even radices 2..16, all four reachable signed-state sets, d=1..12. It confirms the theorem and the stronger observed (not proved generally) first-clear max ceil(B/4), and finite product max B*M^(d-1)*(B*ceil(B/4)/M²)^floor((d-1)/2). This formula is integer for these cases; checked using rational arithmetic. No claim beyond tested B,d for this stronger formula.
