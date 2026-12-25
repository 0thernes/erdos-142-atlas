# Gaussian factored carry model and exact geometric gates
25 December 2026 UTC. Scoped research note.

## Matrix algebra and measure
Gaussian A=[[1,-1],[1,1]], C=[[1,1],[-1,1]], CA=AC=2I,
detA=detC=2. Eisenstein E=[[1,-1],[1,2]], det3.
Every nonsingular integer torus endomorphism preserves normalized
Haar by onto homomorphism; tail pullback pays no determinant factor.
With midpoint high Y'=τ1−AY, endpoints identity, original AP gives
X+Z+CY'=Cτ1 exactly; a subsequent map Y''=τ2+C Y'
completes scalar −2I. No invalid cancellation on torus covers.
Equal-coefficient child sum using low L and high H forces H=−2L
because substituting Z=2Y−X leaves (2L+H)Y. Determinant ratio
2^k; Eisenstein det3 cannot factor scalar2I (integer complement
would have determinant4/3). Gaussian factorization alone no gain:
any acceptance/height depending only on CY' is exactly scalar
−2I after translation. Intermediate step must distinguish
points across C-fibres to change geometry.

## Complete factorized model, no gain
Root w∈(0,3/4), low w<1/2 raw tail P=(0,a)×(0,1/2),
high w>1/2 use Y'=−AY∈Q=C^-1(R), R=(0,1−2a)×(0,1/2),
a rational in [1/4,1/2), e.g. 2/5.
Negative root carry forces low endpoints/high midpoint;
mixed relation X+Z+CY'=0 impossible by first-coordinate
sum strictly between0 and1. Trim root/tail seams, use root
squared height + sufficiently small rational tail weight.
Ordinary same-branch tail APs are real APs in P or R,
positive root carry/mixed branch has strict root height margin.
Hence Gu fixed-dimensional nonnegative height and step-volume
O(v^(3/2)) proof works, including possible torsion degeneracies.
Haar volume .5*(a/2)+.25*((1−2a)/2)=1/8, exactly classical
coefficient 2sqrt2, no gain. Any same stripe trap with
strongly convex slice heights has same cancellation.

Stronger specific obstruction: low tail no positive-measure
half-translate overlap (e.g. a single positive definite global
quadratic on open low tail) implies doubling image measure4μ_L.
Mixed sum exclusion K_L+K_L+C K_H missing target forces
4μ_L+μ_H≤1 (Haar image measure≥μ_H).
High block with Gu small-defect height has μ_H≤1/2 absolute
by supremum argument. Root .5μ_L+.25μ_H≤3/16 (.1875),
cube root below current lambda .5805. Quantitative extension: doubling multiplicity excess Δ=4μL−μ(2K_L) forces root volume≤3/16+Δ/8, so to beat rate29/50 requires Δ>1903/31250 and some nonzero half-shift overlap>1903/187500 with equal heights. Piecewise height low tails with torsion degeneracy remain outside the zero-overlap bound.

## Concrete EHPS low-tail exact test
Primary Elsholtz–Hunter–Proske–Sauermann arXiv:2406.12290v1
Definition4.1 https://arxiv.org/html/2406.12290v1.
For eps=1/1000 or 1/100 use the three published rational
polygon domains. Exact convex Minkowski sum hulls; strict
containment of complete 32-grid cells in translated sum polygons
certifies sumset coverage ≥977/1024 for both. Exact low
volumes 3493009/12000000, 34309/120000 respectively.
Mixed target exclusion then forces high volume≤47/1024 and
root volume≤30147197/192000000 or 1186013/7680000 (<.19).
Only these two unchanged EHPS low-tail instances are excluded,
not arbitrary low domains or EHPS modifications.

## Evidence
AMS proof PDF clean. Exact Python 93 finite modular fibre
checks (uniform multiplicities on finite image), 2000 mixed
relation and 2000 factorization controls, 2000 naive equal
sum negative controls; 32846 actual finite root torus AP
checks incl 28954 ordinary tail checks, 3136 exact torsion budget controls on rational grids p10,
12,16,20. Exact EHPS rational hull/strict-cell cover independent
script and witnesses in ehps-cover.json. Lean Gaussian.lean
six finite integer algebra lemmas: factor both orders,
mixed relation, Eisenstein determinant obstruction, stripe trap,
stripe budget; standard axioms only. Build and independent fresh
checker exit0. Not full Lean Haar/torus height/sumset proof.
Source Gu Lemma3, §7 pinned primary
https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant/PROOF.md
No new global 4c bound or priority claim.
