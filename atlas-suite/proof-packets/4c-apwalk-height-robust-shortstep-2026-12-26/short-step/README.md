# Short-step AP-walk height to full compact height (exact bridge)

Let A be a finite nonempty integer subset of [0,N-1], D≥1.
Suppose h:A→{0,...,H} is an integer strict midpoint height for proper
APs of positive difference d≤D only. Equivalently, its range can be
controlled by the adaptive AP-walk lifetime with only steps d≤D
available, via the same finite Bellman proof as the AP-walk height
packet (terminals have no eligible short AP).

Define
    c=(H+1)/(D+1)^2,
    F(x)=floor(3[h(x)+c x²]).
For small-step AP x,y,z, d≤D, the unrounded scaled defect is
≥3 because the h defect ≥1 and quadratic defect 2c d²≥0.
For d≥D+1, h defect ≥-2H, while quadratic defect ≥2(H+1),
so scaled defect ≥6. Flooring introduces a defect error >-2
(two endpoint errors each in (-1,0], midpoint appears with -2).
Consequently F has positive integer midpoint defect on *every*
proper AP in A. Its range is at most
    3H+3(H+1)((N-1)/(D+1))²
rounded down (or +1 for an outward safe bound).

Thus any actual-value A with dense short-step APs but a low-range
strict short-step height can be a full-height construction alphabet.
For fixed K, if A_B⊂[0,B^K-1], |A_B|≥delta B^K,
D_B≥B^{t-o(1)}, short-step lifetime U_B≤B^{s+o(1)},
with 0≤t≤K and s≥0, then full height range
≤B^{s+2(K-t)+o(1)}. The prior block transfer with half-range
radix guard 2B^K yields the all-N coefficient
    C ≤ 2 sqrt(log2(2/delta) * [s+2(K-t)]/K)
under uniform admissible-base coverage. This is a conditional
design inequality, not an achieved coefficient.

## Exact periodic link (D-flow)
Suppose a periodic subset A of Z of period p>D has density delta,
and a period-p integer height h of range H with strict defect on
every positive-step AP in A whose d≤D. Select its largest height
fiber in a full period; its periodic extension has no step≤D AP
and density ≥delta/(H+1). Hence beta_3(D)≥delta/(H+1) directly.
If the short-step AP walk on period residues is transient and avoids
degenerate d=0 mod p (p>D), the same Bellman height construction
applies when maximal expected lifetime is finite; if a nonempty set of nonterminal residues admits a choice at each residue with BOTH endpoints remaining in that set,
finite height cannot exist (positive drift contradiction). A mere directed cycle with a chance of exit does not imply this.
This direction interpolates no-short-AP witnesses (H=0) and
nontrivial short-step geometry. It is not a stronger bound by itself:
one still needs an explicit dense alphabet/policy bound with the
specified low short-walk lifetime. No global result is claimed.

Exact controls enumerate test alphabets whose local interval-score
heights satisfy the hypothesis, then check every actual AP and full
height defect using rational/integer arithmetic; these are finite
controls, not asymptotic examples or records.
