# Carry moment and linear syndrome barrier
25 December 2026 UTC. Originally prepared privately; this packet preserves the verified scope.

Given exact carry c_i and mixed radix B_i, terminal linear digit
checksum weights in any finite abelian H defined by w_0=0,
w_i=B_(i−1)w_(i−1)−p_i obey Δchecksum=sum p_i*c_i.
Thus any linear carry homomorphism into finite H is realizable.
For carries with at most k sign changes ignoring zeros, all power
moments through k cannot vanish unless c=0: put a rational root
between successive nonzero sign-change indices, product sign
aligned with c, so sum c_i P(i)>0. Choose M_r=1+sum i^r,
r=0..k, and p_i=(i^r mod M_r)_r; shared checksum implies exact
zero moments (absolute value bound). Overhead O((k+1)^2 log n).
Fixed homogeneous product graph with reachable/co-reachable SCC
each containing at most one nonzero carry sign has at most
#SCC−1 sign changes; converse mixed-sign SCC gives arbitrary
alternation. Conditional transfer with loss an+o(n), checksum
cost o(n), usual norm fibre 2 log B+O(log n) gives coefficient
2sqrt(2a) if base scales at log2 B≈a n/2, log grid dense.
No successful high-rate input asserted here.

For each exact previously proved pair-cover architecture:
full interval categories, triangular full residue, robust interior,
odd-q hybrid, even-q extreme-pair/singleton hybrid, orient each
choice pair. For any two distinct words in one fixed-boundary
product clique, the explicitly constructed ACTUAL AP carry vector
equals J(u(W)−u(V)), where J inserts coordinates with fixed
signs, injective. Includes cyclic q2 sign choice by orientation.
Paper treats each architecture separately, using its exact
fine-digit feasibility/perturbation/terminal boundaries.

If bounded k sign changes, a binary clique family cannot shatter
k+2 positions: choose alternating complementary pair choices,
carry signs alternate at forced positions regardless of others.
VC≤k+1; Sauer-Shelah exact binomial bound proved by induction.
Weighted cover multiplies prior density bounds by
sum_{j≤k+1} binomial(m,j), m≤n−1. Subexp if k=o(n).
Half-pair architectures still cost ≥1 bit/digit asymptotically.
Even-q h≥3 hybrid retains weaker previous cover, not half claim.

Stronger: ANY globally carry-separating linear homomorphism L
to H (all actual nonzero carry vectors have nonzero syndrome)
makes u→L(Ju) injective in each clique. Hence factor ≤|H|
instead of binomial. Low entropy carry language variant: fix
reference word; actual pair carries inject family into carry vectors.
For subexponential |H| or carry language size still half entropy
in half-cover cases. Pigeonhole checksum average guarantee
|A|/|H| cannot exceed half-cover density times ambient size after
cancellation (and prior lift/erosion corrections). This is an
upper bound on the naive CERTIFIED AVERAGE EXPRESSION, NOT
an upper bound on actual largest chosen fibre or arbitrary
linear/nonlinear fibre. Does not exclude score-aware corrections
which permit nonzero carries in the syndrome kernel.

Evidence: AMS proof / clean compiled PDF. Exact replay 9832
nonzero sign sequences/root polynomials and moment tests, 8000
mixed radix checksum identities from actual APs, 400 VC,
400 syndrome injection, 400 carry-language injection checks.
Lean 4.36.0 checksum step/mod step and bounded modular zero,
all three standard axioms only, fresh checker exit0.
No full Lean VC/graph theorem. No new global 4c or priority.
Prior dependency manifests:
State Width 0dd336b151a609bb7af457d5bab7ae5c216dd612bb5769b32cfdecaf5d10336b
Stateful Search 512e9a118936699ddf3919248388e43cad1ad5ed9d5d272168f43941b3e02646
Thin Residue d5032b3d73d8e476036c0fc3a31118b7953606793bf3a64e7a5d1c052153fa6a
Hybrid Chunks 338a61055a80a2cc37646fa61fec039c21e093a81e54dfd75430f4025f2bf468
These are prior actual-witness constructions, not proxy assumptions.
