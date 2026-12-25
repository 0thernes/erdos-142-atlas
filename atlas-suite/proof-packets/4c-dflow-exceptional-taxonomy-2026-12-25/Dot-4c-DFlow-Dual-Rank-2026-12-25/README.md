# Dual-rank exceptional orbit obstruction
25 December 2026 UTC. Private research, no public or atlas edits.
Full exact analytic proof: paper.tex / paper.pdf. No priority claim.

## Main result
For p prime, (p−1)/2≤D<p, nonzero a∈F_p^k, normalized harmonic
frequency rows generating Z^k, m polynomial in k, max row ℓ1 norm
L1 polynomial in k, and log D≥c k² as k→∞:
any deterministic direction in the original global curvature-region
and score-width gate has
 log₂((2m+T)/(ρ T)) ≥ (2√2−o(1))sqrt(log₂D)
when the region is nonempty. Here ρ is its global phase density,
T its strict curvature threshold. Thus the earlier average
pigeonhole lower guarantee ρ T/(2m+T) cannot deliver strict sub2.
It is not a global lower bound for C4c, does not upper-bound the
densest individual exceptional affine line, and does not exclude
a selected bin larger than the average or arbitrary altered
selection. Also p≫D is NOT covered: orbit Fourier averaging is
over full period and symmetry puts hits in j≤D only for
D≥(p−1)/2. Nonpolynomial harmonic rows/different dimensions or
construction rules also remain open.

## Proof machinery
Compact Fourier bump: r0=2k+2 even, A0=r0/η, R=ceil(12 A0²).
Use r0-fold convolution of normalized centered interval
[−η/r0,η/r0]. Its Fourier coefficients nonnegative with mean 1,
total ℓ1≤6A0, tensor tail beyond sup-norm R≤
2kA0(6A0)^(k−1)(A0/R)^(2k+1)<1.
Let S={n∈Z^k: n·a=0 mod p, ||n||∞≤R}.
Every half-period in H=annihilator_mod2(S) is η-hit by the full
orbit; the nonzero half-periods are hit by j≤D via symmetry.
This proves polynomial-height dual characters from missed boxes,
not just a numerical exception.

Let r=rank_Q(S), s=k−r and r2=rank_F2(S mod2), s2=k−r2≥s.
Pick independent rows M and invertible r×r pivot minor B.
For side-1/q grid, t=(z+u)/q, Mt integral implies Mu integral
and Mz≡−Mu mod q. Number RHS ≤∏_i(1+||M_i||1).
Fix nonpivot coordinates; kernel of B mod q injects into
Z^r/B Z^r by x→Bx/q mod B Z^r, hence each pivot fiber ≤|det B|.
Number occupied cells≤C q^s where
 C=|det B|∏_i(1+||M_i||1)≤r!R^r(kR+1)^r.
Includes r=0, C=1. If r=k then det M≠0 but p|det M, impossible
as p≫k!R^k in the asymptotic regime, so s≥1. Choose
q=floor((D/C)^(1/s)), pigeonhole D+1 orbit points, obtain
T/m≤π² L1²/q². Effective short-return dimension reduced.

Use half-period sign symmetry only on H: distinct signs
indexed by H, a.s. unique maximum, uniform over H.
For ε-approximate maxima contract all phases by
1−sqrt(ε/2), mapping to exact maxima. Discrete grid jitter
gives ρ≤2^(-s2)*(1−sqrt(ε/2))^(−m),
 ε=2π²mL1²η²+2πm/p.
For m≤k^a,L1≤k^b set η=k^(−b−2a−2), so m√ε=o(1)
and log C=O(k log k)=o(log D). Thus loss ≥
s+2(log₂D−log₂C)/s−O(log k)−o(1) ≥(2√2−o(1))sqrt(log₂D).
This makes the engineered exceptional-orbit tradeoff precise:
suppressed half-periods cost effective return dimension.

## Prior local source pins (read-only)
Dot-4c-DFlow-Trig-Masks-2026-12-25/README.md
 SHA256 54bfbe9b70cce38920725c2984ba703c94b4eea980225048aad9b343af210958.
Dot-4c-DFlow-HalfPeriod-Symmetry-2026-12-25/README.md
 SHA256 b7ab399ddb37921a5e426f5c49149a20faf9737f51c0bc75e7097e09572ae4b7.
Dot-4c-DFlow-Direction-Transfer-2026-12-25/README.md
 SHA256 4cabbad71b01935be2f862f5fce1c5d1bbc98e1005241786d6c3fc89b845561f.
Those earlier packets prove random-direction/half-period coverage
conditional barriers; this proof treats deterministic exceptional
directions in the stated regime via short dual rank.

## Evidence
verify.py exact Fraction/integer replay: 240 Fourier-tail bounds,
p101 a=(1,1) explicit missed half-period control; 1800 finite
grid counts, 1800 actual pivot-fiber checks, 57000 exact modular
cell identities (including nondiagonal pivot matrices), 1096
rank/determinant controls. Tests are not the analytic proof.
No Lean claim; all proofs are elementary Fourier/convolution,
integer determinant index and geometric-grid pigeonhole reasoning.
AMS-LaTeX Tectonic compiled final PDF. No new 4c numerical result.
