# Multi-Band Constant-Weight Prefix Lifts (`k = 5, 6, 7, 8`)

Breaks the two-interval `3/5 = 0.600000` density barrier of `lab/scale_stability/FiveTerms.tex` (`C_5 = 5.419596929...`) using gapped multi-band half-circle splitting and asymmetric zero-column-sum integer Farkas obstructions.

## New World-Record Explicit Lower Bounds

| $k$ | Bands on $\mathbb{R}/\mathbb{Z}$ | Density $\rho_{\mathrm{out}}$ | Weight Factor | Binary $C_k$ | Prior Record |
|---:|---|---:|---:|---:|---:|
| $5, 6$ | $[3/14, 13/28) \cup [10/21, 1/2) \cup [9/14, 41/42)$ | **$17/28 = 0.60714286$** | $(d+1)^2$ | **$5.3774170$** | $5.4195969$ |
| $7$ | $[1/12, 19/48) \cup [1/2, 5/6)$ | **$31/48 = 0.64583333$** | $d+1$ | **$5.1456556$** | $5.4195969$ / $6.0$ |
| $8$ | $[1/12, 19/48) \cup [1/2, 5/6)$ | **$31/48 = 0.64583333$** | **$1$ (unconditional!)** | **$5.1456556$** | $5.4195969$ / $6.0$ |

## Machine-Checked Lean 4.35.0 Suite (Zero Mathlib, Zero `sorry`)

- `ThreeBandFive.lean` — Three-band `17/28` local lift, two-weight prefix lift, odd base `q = 84s + 1` (`51s - 3` complete cells).
- `TwoBandSevenEight.lean` — Two-band `31/48` local lift for 7-APs (constant weight) and unconditional carry-free lift for 8-APs (`q = 48s + 1`, `31s - 2` complete cells).
- `MultibandBound.lean` — End-to-end exact finite interval-extremum bounds `three_band_five_bound`, `two_band_seven_bound`, `two_band_eight_bound`. All axioms strictly `[propext, Classical.choice, Quot.sound]`, independently re-checked via `leanchecker --fresh`.
- `check_multiband.py` — Independent standard-library exact-`Fraction` oracle verifying all circle rows and $39{,}176$ base-$85$ $5$-APs, $2{,}244$ base-$49$ $7$-APs, and $2{,}520$ unconditional base-$49$ $8$-APs.
- `MultiBandLifts.tex` / `MultiBandLifts.pdf` — Publication-ready 4-page AMS-LaTeX preprint.

**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · ORCID `0009-0006-8168-9648`.
*Honest scope:* Improves explicit lower bounds for $r_5(N), r_6(N), r_7(N), r_8(N)$; the asymptotic formula sought in Erdős Problem #142 remains open. Not peer reviewed.
