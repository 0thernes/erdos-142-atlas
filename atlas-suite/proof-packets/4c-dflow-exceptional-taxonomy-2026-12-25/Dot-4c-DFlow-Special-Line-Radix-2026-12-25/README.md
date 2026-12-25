# Exceptional-line concentration in nested mixed-radix cyclic shells
25 December 2026 UTC. Private proof packet. No public or atlas edits.

## Exact scoped theorem
Even integer radices B_i≥16, b=min B_i, M=max B_i, P=product B_i,
a_i=product of earlier radices, Q_i=P/a_i, Q_(m+1)=1.
Allow arbitrary real affine offsets, P/2≤D<P, and score
F(t)=sum_i cos(2pi(x_i+t/Q_i)).
K_T comprises t for which C_j=sum_i sin^2(pi j/Q_i) cos(phase_i)
≥T>0 for every 1≤j≤D. Every subset within a common score
interval of width≤T is D-safe on the PERIODIC integer line,
including wraparound and j=P/2 (coincident residues but distinct
integer positions).

For EVERY affine line and EVERY bin: density ≤
50/M * (1/2+5/b)^(m-1).
As b→infinity and P→infinity with P/2≤D<P, this implies loss
≥ (2-o(1))*sqrt(log2 D). This is uniform on all offsets, not
an average extraction argument. The architecture therefore
cannot certify strict sub2 by special-line/bin selection.

Proof uses exact mixed-radix half-period mask j=Q_i/2, geometric
tail ≤pi^2/[4(b^2-1)], largest radix i with step Q_(i+1),
T≤4pi^2/(3M^2). In the i-th digit fibre, one full-frequency
cosine plus geometrically slower terms has derivative or
second derivative bounded below on ≤10 monotone pieces; a
width-T interval has ≤50 digit choices. Fix this digit to zero;
lower-coordinate cosine perturbation ≤2pi/b, relax all
other masks to -8/b, and count triangularly. AM-GM closes
the bound uniformly for arbitrarily mixed radices.

## Constructive lower benchmark is separate
The same architecture gives an explicit D-safe periodic word at
density ≥ (1/2-1/(2m)-1/b)^m / (1+m^2 M^2/4), for m≥2 and
positive base, using strict coordinate masks ≥1/m and one
score bin of width T=4/(mM^2). For each nonzero j<P use the
largest i with Q_i not dividing j, so Q_(i+1) divides j and
weight_i≥4/B_i^2. Triangular digit counting applies to
every offset, then choose a largest score bin.
Equal B>>m, log2 B comparable with m, gives sufficient loss
m+2 log2 B+O(log m), classical coefficient 2sqrt(2).
The necessary method loss m+log2 B is NOT known attained.
No strict sub2 or new global 4c bound. Composite periods are
allowed for the periodic integer word; the prior prime-direction
theorem is not being invoked. Generic prime directions, p>>D,
nonlinear scores, other selection/alteration, and unrestricted
extremal sets remain outside this theorem.

## Evidence
paper.tex is the analytic AMS-LaTeX proof; paper.pdf compiled
Tectonic exit0. Independent exact rational/integer Python replay
certifies pi enclosure by Machin identity and alternating atan
series, encloses cosine by degree24 Taylor with rigorously bounded
remainder plus pi jitter, then rounds intervals outward.
11712 radix bijections, 30 mask-step coordinate identities,
12 short-return coordinate identities, 11707 nonzero-step
coverage controls, 1184 conditional digit fibre interval
upper bounds (observed maximum 3), 10 all-offset mask/bin
outer-envelope controls, 183 strict-mask points, six actual
cyclic words with 2496 AP centre/step checks, all passed.
Tests are finite controls, not a substitute for the proof.
No Lean claim. No priority claim.

Prior local analytic work read-only:
- Dot-4c-DFlow-Trig-Masks-2026-12-25/README.md
  SHA256 54bfbe9b70cce38920725c2984ba703c94b4eea980225048aad9b343af210958
- Dot-4c-DFlow-Dual-Rank-2026-12-25/README.md
  manifest SHA256 78ad0fc319074ae783c61d3f697adb8be8c4afab08af16f6e9fbd8908abe04ce
The latter addresses global average extraction for deterministic
prime directions. This packet uses a different nested composite
cyclic architecture and bounds special lines themselves.
