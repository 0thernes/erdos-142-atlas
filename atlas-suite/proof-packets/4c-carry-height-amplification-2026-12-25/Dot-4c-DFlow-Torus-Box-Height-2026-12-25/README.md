# Fixed-dimensional torus-height transfer and affine-circle obstruction
25 December 2026 UTC. Scoped research note.

Primary Gu fixed-d transfer proof (Lemma 3 and Section 7):
https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant/PROOF.md
Exact restatement: bounded nonnegative F on K⊂T^d, D_Y(h)≥0
on retained APs, endpoint step sublevel measure ≤C v^(d/2).
Fix d,K,constants; take j-fold products and random affine line
nθ+ξ. Same-layer AP probability ≤μ^j 2^-j/N with width
η=.5(2C)^(-2/d)N^(-2/(dj)); delete one per monochromatic AP
leaves ≥N μ^j/2 in expectation; divide into ≤1+jH/η bins.
For all N optimizing j≈sqrt(2 log2 N/(d log2(1/μ))) gives
C4c≤sqrt(8 log2(1/μ)/d). No strict positive difference at every
nonzero step required; finite degeneracies permitted by volume.

If F is piecewise quadratic with uniformly positive definite
Hessians on finitely many convex polytopes, then for fixed Y,
endpoint branch pair and torus wrap, admissible h form convex
chart domains and D(h) strongly convex. Nonnegative D forces
each sublevel diameter O(sqrt(v)), hence uniform volume O(v^(d/2)).
Diagonal per-box quadratic certificate min separates by coordinate
polygons; exact vertices/edge stationary/interior stationary.
Cross Hessian couples polygons and requires exact product-face
minimization, not just vertex tests.

Exact theorem: ANY bounded Gu-height block μ≤1/2 absolute:
for each Y, endpoint-step set measure≥2μ−1; choose F(Y) near sup,
all differences≤2(sup−F(Y)), small-sublevel bound contradicts
μ>.5. NOT per-dimension root-density bound. For piecewise
positive-definite quadratic on finite polytopes, any rational
affine circle restriction inherits nonnegative AP height and
piecewise strong convexity, so its parameter measure ≤1/2.
Equal q-grid trimmed boxes: every modular line of direction
v∈{-1,0,1}^d{0} traverses each selected box for param duration
(1-2η)/q. Therefore line occupancy≤q/[2(1−2η)].
For q=3 ANY two distinct box categories connected by one such
circle, so if η<1/8 their two visits give measure>.5: at most
ONE selected box in any dimension. Exact obstruction, not LP
diagnostic. Does not extrapolate to arbitrary slanted boxes,
arbitrary measurable slice heights, or global C4c.

Exploratory diagonal/cross Hessian box LPs found no positive
candidate above target (q3 exact obstruction; q4/d2 sampled
hundreds of classes under several trims, q3/d3 samples);
no broad infeasibility claim. Representative q4 rational dual
recovery not completed; diagnostic scripts excluded from manifest.

Evidence: AMS proof clean, exact 33033 q3 pair alignments,
528528 trimmed circle visit controls, 17420 general direction
controls, 2000 quadratic midpoint identities, 60 transfer budget
controls. Three Lean scalar arithmetic lemmas standard axioms only,
compile and independent fresh checker exit0 (persisted receipt).
No full Lean transfer or geometric theorem.
No new unrestricted bound, no priority claim.
