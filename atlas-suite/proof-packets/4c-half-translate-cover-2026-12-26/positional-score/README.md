# Universal-fibre obstruction for low-range positional additive features

26 December 2026 UTC, private mathematical research. This is a finite constructive counterexample theorem, not an unrestricted 4c bound and not a claim that a particular selected high-mass fibre is contaminated.

## The exact 4-digit additive rectangle

Let B≥2 be even and S ⊂ {0,...,B−1}, |S|>B/2. The disjoint antipodal pairs {a,a+B/2} force S to contain one pair a,b=a+B/2. The disjoint adjacent pairs {0,1},{2,3},... force an adjacent pair u,v=u+1. They may overlap. Read digits least significant first and define four words:

  X=(b,u,a,v), Y=(a,v,b,u), Z=(b,v,a,u), W=(a,u,b,v).

All four have identical complete histograms. Set R_B=(B³−B)/2>0. Their positional values satisfy X−Y=Y−Z= W−X=R_B. In order Z,Y,X,W they form a genuine four-term arithmetic progression. The triple (X,Y,Z) has second differences (B,−1,−B,1), i.e. actual signed carries (0,1,0,−1,0), and (Y,X,W) reverses those carries. Both reset at their boundaries.

Let arbitrary functions f_i:S→H with H any abelian group. On a block of four positions (absolute indices), compare feature sum over X,Y,Z,W. For EACH position separately, X_i+Y_i versus Z_i+W_i are the same multiset of two symbols (not a numeric equation), hence

  F(X)+F(Y)=F(Z)+F(W).

Therefore the two typed AP vectors of differences (F(X)−F(Y), F(Z)−F(Y)) and (F(Y)−F(X), F(W)−F(X)) are exact negatives. This holds for arbitrary position-specific f_i, not merely polynomial or position-independent maps. No ring, order or continuity of H is used.

## Low-image-range theorem (all arbitrary position-dependent additive features)

For n≥4 put m=floor(n/4). Let F(w)=sum_{i=0}^{n−1}f_i(w_i) on S^n, with image size R finite (any finite tuple of additive scores can be combined into H). Suppose

  R² < 2^m.

Place the above template in each of m four-digit blocks, with common padding at the final n−4m digits. Let d_j and e_j be the respective F differences of X and Z from Y in block j. For a subset J of the m blocks consider pair (sum_{j∈J}d_j,sum_{j∈J}e_j). With all-Y baseline, each coordinate equals an actual score difference of some word in S^n from that baseline, hence has at most R values, and the pair image at most R². By strict pigeonhole, two distinct subsets J,K give the same pair. Let ε_j=1_J(j)−1_K(j); this nonzero ternary vector has zero d and e sum. In each ε=+1 use (X,Y,Z); in ε=−1 use (Y,X,W); in ε=0 put the same arbitrary filler word at all three positions. The summed F differences vanish. Every block has actual ordinary AP equality and boundary carry zero, so full positional integers form an AP. Its first endpoint-minus-middle difference is R_B sum ε_j B^{4j}, nonzero: the last nonzero geometric term strictly exceeds the sum of all lower absolute terms. Thus endpoints distinct. Padding makes the AP exact at the desired length n.

Every block also preserves complete digit histogram, so ALL position-independent histogram-dependent features, even nonlinear functions of the histogram with arbitrary codomain, match simultaneously across this AP. Those features do not count toward R. In particular an arbitrary common squared-norm score plus any extra position-dependent additive features with total image R<2^{floor(n/4)/2} have at least one contaminated joint-score fibre. If log R=o(n), every sufficiently large length meets the condition. Contrapositive: universal safety of all complete fibres above half support demands extra image entropy ≥floor(n/4)/2 bits.

This is an existence theorem for a bad fibre; it DOES NOT bound size or identify density of bad fibres, nor upper-bound the best selected single clean fibre. It does not rule out nonadditive order/transition features, arbitrary proper subfibres, or different per-position alphabets without a common trade. Scope includes losses from subgroup or modular weights: no assumption H torsion-free.

## Independent Prouhet polynomial weighting theorem (no restriction on image size)

Choose a positive integer period q and a block spacing L≥4 divisible by q, with common filler in the remaining L−4 places. Let k≥0, m=2^(k+1), ε_j=(−1)^popcount(j). The polynomial identity

  sum_{j=0}^{m−1} ε_j t^j = product_{r=0}^{k}(1−t^{2^r})

has a zero of multiplicity k+1 at t=1. Thus sum ε_j j^h=0 for each 0≤h≤k (differentiate to obtain falling factorials, transform to powers). Equivalently repeated finite differences annihilate degree≤k. For each offset i in a block, the map of block index j to any polynomial P(Lj+i) of degree≤k has vanishing signed sum. Since L divisible by q, its index modulo q is independent of j. Hence the same signed AP construction has equal scores for all features

  sum_{i=0}^{n−1} P(i) g_{i mod q}(w_i),

with arbitrary maps g and polynomials P of degree ≤k. For real/vector-valued scores use the usual scalar multiplication; for abelian-group scores allow integer-valued polynomial weights (their total signed integer sum is exactly zero). No image entropy bound is needed, and all such features are matched simultaneously. All histogram features also match. The obstruction exists at length L*2^(k+1) and all longer lengths by common padding. In particular noncyclic moment weights of any fixed degree fail universal protection, and degree growing with n is covered when this stated length fits. This is not a general claim about arbitrary prefix nonlinear states.

## Why nonadditive block features are a real escape

The obstruction uses an exact rectangle identity for coordinate-additive maps. In the four actual block states Z,Y,X,W (an arithmetic progression), a block-value score taking values 0,1,4,9 is strictly convex and does not satisfy the required rectangle identity: F(X)+F(Y)=5 whereas F(Z)+F(W)=9. Thus arbitrary block-dependent scoring is outside the proof, even if its image is small. On this particular product of four-state reset words, a common sum of squared block ranks gives a polynomial-range score whose fibres exclude every coordinatewise progression in those block symbols. This alone supplies no high-density integer construction; actual cross-block carries, enlarging alphabet and true all-N rate must be addressed. It identifies a concrete target for future score-aware correlated construction rather than claiming closure.

## Reproduce

Python exact replay checks signed integer APs, arbitrary per-position random integer feature values, subset-sum collision construction and Prouhet moment identities, including periodic feature groups; negative controls reject deliberately incorrect sign schedules. The finite theorem follows from the proofs above, not statistical sampling. No Lean compilation performed in this packet (preserving serial C07 resources).
