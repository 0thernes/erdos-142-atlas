# Literal C07 spectral and finite-root-block barrier

26 December 2026 UTC. Exact mathematical proof and finite rational
certificate, not new Lean compilation, global 4c lower bound or record.

The actual Tower8/C07 physical operator satisfies a common positive
supersolution inequality V W ≤ rho W for rho=2937/5000=.5874, on
ALL valid source states (in particular reachable). W is the literal positive
step array weights.json (8192 coordinate bins, two current state classes).
The exact max upper-row ratio is
1380730890608900560861529/2350709643111283660800000
= .5873676890104697... < rho. This is not an estimated spectral radius:
the rational positive test proves a valid upper estimate.

Scope survives arbitrary nonstationary operators with the SAME physical
interval containment, low/high child-class behavior, weights 1/2 and 1/4,
and coordinate-domain invariance. The exact source z and memory enclosures
are wider than the real reachable geometry, so no reachability sampling
assumption. Mixed bins take the max of two separately class-specific
upper integrations; not sum and not a row with a mismatched child class.

Importantly the terminal is 1/3 and actual root class=0,x=0. The first
iterate satisfies U(1/3)≤a W, where
a=1191809231/3391634730813000000 and
a W(root)=111605822957468623/484519247259000000<rho^2.
For d≥1, V^d(1/3)(root)≤a rho^(d-1) W(root)<rho^(d+1), and d=0
is 1/3<rho. Literal Tonelli recurrence gives the actual tower volume.
Thus every original finite root block has normalized volume rate <rho,
not just asymptotically; independent products also satisfy this bound.
The standard block-volume transfer coefficient is above
sqrt(8 log_2(1/rho))≈2.478039272. Exact rho^2<1/2 excludes sub2
within the stated transfer architecture, not in general.

The full AMS-LaTeX proof in paper.tex derives the upper endpoints directly
from literal source ordinary low and pre/mark physical intervals, handling
both empty and clipped intervals, full marked plateau, and bin mixing.
Root-generated reachability preserves the actual coordinate domain.

New positive operators S_i measured against W must have average weighted
excess at least target rate-rho (limsup), if S_i W ≤
(rho+epsilon_i)W uniformly. For sub2 the threshold is >0.1197 per level;
just improving certificate values or profile weights, or taking subsets
of unchanged windows, cannot do this. Actual changes to geometry/child
classes/weights/transfer are necessary. This is necessary, not sufficient
for progressions to be excluded or a lower construction to exist.

## Reproduce and limitations

Run py -3.12 -B verify.py --compare result.json.
Exact Fraction arithmetic checks all 16384 rows, 16533 possible envelopes,
first-step terminal bound, minimum positive slack, 21690 rational endpoint
regressions, and, with --audit-root supplied, immutable actual source member hashes. Negative test lowering
rho by 1/10000 fails. Analytic containment proof covers the continuum;
regression controls are supplementary. No NumPy or floating arithmetic
used for proof decisions. The approximate proposal method is not included or required; weights.json is the original user-created exact positive test certificate.
The paper's approximate coefficient is orientation only.
The earlier broader 13/20 ceiling is replaced only for the more tightly
specified literal enclosure, not all related operators.

All source and archive hashes appear in result.json. Proof of underlying
geometry is reused from source Lean modules (not freshly recompiled here).
The new step-function proof is mathematical/computational, not a Lean
proof term. The finite scope requires original root and terminal 1/3;
other terminal functions bounded uniformly retain the asymptotic ceiling
but not necessarily the finite bound.
No new global record is asserted.
