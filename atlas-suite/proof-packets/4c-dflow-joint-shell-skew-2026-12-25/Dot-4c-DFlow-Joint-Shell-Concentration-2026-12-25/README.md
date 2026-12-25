# Joint score-bin obstruction for mixed cyclic radix shells
25 December 2026 UTC. Scoped research component.

## Main theorem
For the previously defined nested mixed radix curvature architecture:
even radices B_i≥16, product P, minimum b, maximum M, affine offsets
arbitrary, P/2≤D<P, positive curvature threshold T, score bin of
width ≤T, selected A within K_T, along P→infinity and b→infinity,
liminf log2(P/|A|)/sqrt(log2 D) ≥ **2.016**, when A is nonempty.
This is a strictly stronger necessary architecture loss than the
previous floor 2. It is not a global bound on Erdős #142, nor
on every possible periodic integer construction, and coefficient
2.016 is not known attained. The prior explicit construction
still gives 2sqrt(2), so architecture gap remains 2.016 to 2sqrt(2).

## Proof structure
If three consecutive radices ≥M^(19/20), fix all but the second
and third digits. Their score is one full-frequency cosine for
each plus perturbations from slower phases and a cross shift.
Derivative and Hessian differences from separable main cosines
are O(M^(-19/20)), uniformly in m, b≥16, offsets and fixed digits.
Use delta=M^(-2/17). The selected phase masks guarantee the
main cosine ≥-o(delta). Boundary points (main cosine <2delta or
absolute sine <2delta) have O(M delta) possibilities by independent
phase arcs and the earlier uniform 50-choice one-digit result.
On good points, both derivative and concavity yield concentration:
- occupy O(1/(delta ell)) cells of side
  ell ~ c delta^(1/3) M^(-2/3), by vertical slice preimages
  of the broadened score bin;
- Taylor normal displacement bounds triangle area by
  O(ell(W+ell^2)/delta), strictly below 1/(2M^2) for
  small c and W<14/M^2. Integer determinant forces collinearity;
- negative Hessian at least delta in magnitude implies
  O(delta^(-1/2)) grid points per occupied cell by strong concavity.
Thus O(M delta + M^(2/3)delta^(-11/6))=O(M^(15/17))
joint pairs. Fix both selected digits to zero, relax all
other masks and count remaining digits triangularly:
|A|/P ≤ C M^(-173/170) (1/2+8/b)^(m-2).

If normalized loss were below 2.016, prior one-digit bound gives
x+y≤2.016 in the limit, with x=m/sqrt(log2P), y=log2M/sqrt(log2P),
xy≥1. Fraction low radices <M^(19/20) is at most
20(1-1/(xy)) ≤20[1-1/(126/125)^2]<1/3.
A run of three consecutive large radices must exist asymptotically.
Two-digit estimate then forces normalized loss ≥
2sqrt(173/170)>2.016, a contradiction. All thresholds rational
after squaring; details in AMS paper.

## Evidence and limitations
Analytic theorem in paper.tex, Tectonic compiled paper.pdf.
Exact replay using rational/integer arithmetic and prior bound
cosine helper source pinned by SHA-256:
5 scalar controls, 100 explicit power-law area budgets,
2000 determinant tests and one equality-threshold negative
control; 12632 exact no-three-run binary patterns; 125760
two-digit phase identities; 116 exact interval outer-enclosure
score-bin controls with observed maximum 9 pairs. Small finite
controls do not prove the asymptotic count or its constants.
Lean ScalarChecks.lean certifies FOUR elementary rational
cross-multiplication/exponent identities only; it is not a
formalization of the analytic theorem. All four axiom-free; independent fresh leanchecker exit0. No novelty claim.

Dependency (read-only sibling packet):
Dot-4c-DFlow-Special-Line-Radix-2026-12-25
SHA256SUMS b1daf5969901b0d601352a475136df88699dbf67c0aa9ca3f439fb108c0a1caf
verify.py SHA256 9520004507921ec769e50e552549ba9376db9c1e3a224de48930eea13bc18056
For public replay, run verify.py in this packet directory. It resolves the previously published helper through the adjacent 4c-dflow-exceptional-taxonomy-2026-12-25 group, verifying its normalized public SHA-256 30dd0affcedb6bcba31ae84f6d8ebee9983aadc15d9b199d4b52e495f821dbff. The original private source pin is retained above. Only helper definitions are reused.
