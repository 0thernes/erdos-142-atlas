# Signed Gu–Lewis two-branch affine upper envelope
25 December 2026 UTC. Private audit; no public or atlas changes.
Read paper.tex / paper.pdf for the exact proof and admissibility.

## Theorem and scope
Common coordinate domain I=[−1/2,5/6], arbitrary auxiliary states.
Put A=k−2v−1/3, L=max(0,min(1/2,1/2+v)), H=max(0,min(1/4,v)).
Direct child density 1/2 on [A,A+2L], reflected child density 1/4
on [−2A−4H,−2A]. Require every positive-length child interval in I.
Common envelopes:
- x≥0: k≤(119/100)x+1/125, v≤(17/25)x+11/1000.
- x≤0: k≤(113/100)x+1/125, v≤(129/200)x+11/1000.
No lower envelope needed; branches may be empty.
For W(x)=1+x, exact integral R W ≤ (13/20) W(x) uniformly.
W lies in [1/2,11/6]. Positivity gives the same asymptotic upper rate
for any nonstationary product of such rows preserving the domain,
even with independent branch/coordinate/history-specific auxiliary
choices. This is not a geometric construction or guarantee of
carry safety for arbitrary modifications.

Actual pinned Gu and Lewis volume windows fit this class; source
constants and direct coordinate-box proof are in paper.tex.
The Gu implementation's auxiliary validity is already supplied by
its named validState_child_low_closed / high_closed theorems.
Lewis primary manuscript states the tier/reachable-state bounds.
No claim of fresh full geometry verification of either external system.
The earlier 17/25 ceiling in the user's two-regime Joint.tex applies
to a different larger class. This proof gives 13/20 under the explicit
common parameter window.

Exact positive partial-branch deficit:
(867/1250)x²−(58679/150000)x+82901/1500000,
discriminant −271319/900000000, global minimum
271319/2496960000 >0. Other branch inequalities use exact rationals.
The resulting rate ceiling 0.65 is below the required 1/sqrt(2);
in standard C=sqrt(8 log2(1/lambda)) conversion the architecture
floor is 2.2297773462770136. This is NOT a lower bound on the true
4c constant. Lower rates around .580518345 and .580518528 are
compatible. Sub2 needs a change in at least one of the specified
branch relation, masses/Jacobians, parameter/domain constraints or
the volume-transfer architecture. No new lower construction is claimed.

## Primary/source pins
- L canonical erdos142-row-memory-behrend-2505332611/lean/RowMemoryBehrend/
  Params.lean (SHA256 8b0cd225c9bcd23c0b31f59dc1777f5d6851a9dc4bca83ed9ebfa7f109e4ff47),
  RowTowerGeom.lean (5ce979057829eb0271eb6e52350c6d0e090f5432fe257c1a0f7d3bc2aec8d100),
  RowTowerVol.lean (8630dc176523a37931db38ece769fe6fe4831b424b02210aee790417e27fdf64).
  Gu upstream https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant.
- L audit Dot-4c-StageAdapter-2026-12-24/Lewis-interpolation-source.tex
  SHA256 89978e7fd2bf5c610d15df242c08b042c016f3f329570d826127d93154646992,
  primary source https://github.com/ZachL111/erdos-142/blob/a350ec365015d2944a40b49c3355adce3b1f9396/tower-interpolation/main.tex.
  Earlier receipt pins Git blob 06106bb2c21b536d8bd77c870abd0354161234e3.
  Actual Lewis g=−63737856/374882167 (slightly less than −.17).
  Combined slope bounds use exact g, not rounded approximation.
- Existing own two-regime paper rates/Joint.tex in
  erdos-142-behrend-4c-record-v3/studies/two-regime; different 17/25
  two-valued ceiling preserved, no priority claim.

## Reproducibility and limitations
verify.py independently checks source digests and exact Fraction
arithmetic on 20,000 Gu closed-box rows, 20,000 Lewis rows (6092
marked/plateau), 10,000 arbitrary relaxation rows, and 10,001 exact
scalar grid checks. It integrates W directly and compares the closed
forms; source child intervals are checked on all sampled rows.
The all-state analytic proof in paper.tex covers arbitrary real
values and branch truncations; samples are not the proof.
RowEnvelope.lean checks eight named scalar results (three axiom-free
cross-multiplied parameter/case comparisons; others standard only).
No claim that the entire integral or domain induction is Lean-checked.
AMS-LaTeX compiled Tectonic; no overfull boxes.
Replay Python 3.12 verify.py; Lean4.36.0 -o RowEnvelope.olean
RowEnvelope.lean, then with this directory LEAN_PATH:
leanchecker +leanprover/lean4:v4.36.0 --fresh RowEnvelope.
