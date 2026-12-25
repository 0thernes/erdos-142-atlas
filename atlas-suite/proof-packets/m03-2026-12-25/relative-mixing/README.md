# M03 relative quadratic-cell mixing

working note, 25 Dec 2026. The known Green–Tao quadratic-factor framework is credited. No priority or new r4 asymptotic claim.

New explicit interface: on F5^n, Q=(Q0,Q1) with m quadratic coordinates, W=Q0^-1(c) with d0 coordinates. High-rank condition R>=6m+4 gives pointwise relative error <=1/25 for one and three labels. The exact weighted label collision model a−3b=d−3c is a sum of squares, so weighted model ≥ mean^4. For Q-measurable f supported on W, Λ4(f)/Λ4(1_W)≥(2/3)α^4. For arbitrary A⊂W, conditional mean f=E(1_A|Q), U3 residual <= α^4*5^-3d0/25 suffices for half α^4; proper AP when 5^(n-2d0)>3/α³. Not claimed for mere high-rank-filter spread. The U3 budget is an actual hypothesis. Finite field not integer.

Rank-spectrum sum of 5^(-rank(B)/2) instead of worst-case rank. In disjoint-block pencils, symmetric 2x2 coefficient ranks in F5 occur 1/24/100 times. Relative error <=(1+24*5^-t+100*5^-2t)^m−1 for rank>=2t per quadratic block, exact at zero triple for hyperbolic blocks. Split examples m=16 need rank 12 per block (ambient >=192) versus generic sufficient rank 100 per block (ambient >=1600 in split class). No arbitrary-pencil improvement claimed. Replay: all 625 hyperbolic pair inputs, 8 exact convolution powers (sharp error), 242 nonzero single-label weighted profiles, 256 two-label weighted profiles. This analytic model supplies a scoped relative mixing condition, not a global proof of M03.

Lean 4.36.0: 22 named reports; standard only; fresh kernel pass. Source imports Wave8Apex.Core from pinned 0thernes commit 6cce9ab00295e10af274169f1ddad9408330c025. Copy included. The existing same-atom theorem at lines 2238–2246 in the pinned GreenTaoF5QuadraticFactors file is included as a crosswalk, not a newly rebuilt external theorem. The analytic Gauss/block rank transfer, residual GVN argument and proper AP condition are presented in PDF rather than claimed as end-to-end Lean.

Reproduce:
```powershell
$env:LEAN_PATH=(Get-Location).Path
elan run leanprover/lean4:v4.36.0 lean -o Wave8Apex/Core.olean Wave8Apex/Core.lean
elan run leanprover/lean4:v4.36.0 lean -o RelativeMixing.olean RelativeMixing.lean
elan run leanprover/lean4:v4.36.0 leanchecker --fresh RelativeMixing
py -3.12 -X utf8 replay.py
tectonic --keep-logs M03-Relative-Mixing.tex
```

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
