# Multi-Band Constant-Weight Prefix Lifts (`k = 5, 6, 7, 8`)

Breaks the two-interval `3/5 = 0.600000` density barrier of `lab/scale_stability/FiveTerms.tex` (`C_5 = 5.419596929...`) using gapped multi-band half-circle splitting and asymmetric zero-column-sum integer Farkas obstructions.

## End-to-End Lean 4.35.0 Formalized Lower Bounds (`k = 5, 6, 7, 8`)

> **Contemporaneous literature scope (Dec 15, 2026):** In the broader unformalized literature, **Jesse Candido** (Nov 29, 2026) achieved $C_5 = 5.6791$ via periodic sets, and **Zachary J. Lewis (`ZachL111`, Dec 13, 2026)** achieved $C_5 \approx 5.017961$ (and stronger unformalized periodic-component constants for $k = 5\dots 8$). The bounds below strictly break the `3/5` constant-weight prefix-lift ceiling of `FiveTerms.tex` (`5.4195969`) and represent the sharpest **end-to-end machine-checked Lean 4.35.0** asymptotic bounds directly on $r_5(N), r_6(N), r_7(N), r_8(N)$ (whereas our separate `HigherKRecords` package holds the global machine-checked records across $k = 9\dots 16$, beating Lewis at all 8 lengths).

| $k$ | Bands on $\mathbb{R}/\mathbb{Z}$ | Density $\rho_{\mathrm{out}}$ | Weight Factor | Binary $C_k$ | Prior Prefix-Lift / Published |
|---:|---|---:|---:|---:|---:|
| $5, 6$ | $[3/14, 13/28) \cup [10/21, 1/2) \cup [9/14, 41/42)$ | **$17/28 = 0.60714286$** | $(d+1)^2$ | **$5.3774170$** | $5.4195969$ (`FiveTerms`); $5.6791$ (Candido); $6.0$ (O'Bryant); $5.017961$ (Lewis unformalized) |
| $7$ | $[1/12, 19/48) \cup [1/2, 5/6)$ | **$31/48 = 0.64583333$** | $d+1$ | **$5.1456556$** | $5.4195969$ / $6.0$ (O'Bryant) |
| $8$ | $[1/12, 19/48) \cup [1/2, 5/6)$ | **$31/48 = 0.64583333$** | **$1$ (unconditional!)** | **$5.1456556$** | $5.4195969$ / $6.0$ (O'Bryant) |

## Machine-Checked Lean 4.35.0 Suite (Zero Mathlib, Zero `sorry`)

- `ThreeBandFive.lean` — Three-band `17/28` local lift, two-weight prefix lift, odd base `q = 84s + 1` (`51s - 3` complete cells).
- `TwoBandSevenEight.lean` — Two-band `31/48` local lift for 7-APs (constant weight) and unconditional carry-free lift for 8-APs (`q = 48s + 1`, `31s - 2` complete cells).
- `MultibandBound.lean` — End-to-end exact finite interval-extremum bounds `three_band_five_bound`, `two_band_seven_bound`, `two_band_eight_bound`, and monotonicity `r_mono_k`. All axioms strictly `[propext, Classical.choice, Quot.sound]`, independently re-checked via `leanchecker --fresh`.
- `MultibandAsymptotic.lean` — End-to-end Behrend–Rankin asymptotic parameter specialization directly on `MultibandBounds.r 5 N`, `r 6 N`, `r 7 N`, and `r 8 N` over `ℕ`, certifying `C_5 = C_6 ≤ 5.37744 < 5.3775` (`three_band_five_asymptotic_537744`, `three_band_six_asymptotic_537744`) and `C_7 = C_8 ≤ 5.145666 < 5.1457` (`two_band_seven_asymptotic_5145666`, `two_band_eight_asymptotic_5145666` with linear `O(u+1) = O(L^{1/3})` prefactor). Zero Mathlib, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`, `leanchecker --fresh` exit `0`.
- `AXIOMS.txt` — Complete `#print axioms` audit for `MultibandBound.lean` and `MultibandAsymptotic.lean`.
- `check_multiband.py` — Independent standard-library exact-`Fraction` oracle verifying all circle rows and $39{,}176$ base-$85$ $5$-APs, $2{,}244$ base-$49$ $7$-APs, and $2{,}520$ unconditional base-$49$ $8$-APs.
- `MultiBandLifts.tex` / `MultiBandLifts.pdf` — Publication-ready 4-page AMS-LaTeX preprint.

**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · ORCID `0009-0006-8168-9648`.
*Honest scope:* Improves explicit lower bounds for $r_5(N), r_6(N), r_7(N), r_8(N)$; the asymptotic formula sought in Erdős Problem #142 remains open. Not peer reviewed.
