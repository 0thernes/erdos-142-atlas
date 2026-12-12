# Roadmap 9 · Five side stages for the Behrend constant

**11 December 2026 · Erdős #142 remains open · priority unverified**

[Read the paper](depth-five.pdf) · [LaTeX](depth-five.tex) · [Exact checker](verify.py) · [Witness](profile.txt.xz) · [Replay output](replay.txt) · [Lean dependencies](axioms.txt)

The [4c table](https://teorth.github.io/optimizationproblems/constants/4c.html) records an upper bound on a coefficient in a lower bound for the number of points avoiding three-term progressions. Larger tower growth rates give smaller coefficients. These are comparisons of certificates. They cannot rank the optimal values at different depths.

| Construction | Growth rate certified from below | Base-two coefficient ceiling | Evidence |
| --- | ---: | ---: | --- |
| [Alexander LaVerdi](https://github.com/alexanderlvdi/baku-verified-results/blob/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857/PROOF_COMPLETE.md), depth two | 0.56029258 | 2.5857265253 | reported, provisional |
| [Reid Ryo Kawane v4](https://doi.org/10.5281/zenodo.25081227), depth four | 0.56030279 | 2.5856858564 | reported, provisional, [outside review](https://www.erdosproblemaday.com/submission/rcdd3p) |
| [Parallel 0thernes six-stage refinement](https://github.com/0thernes/erdos-142-atlas/tree/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c) | 0.5603029834 | 2.585685086003 | computer-assisted for the operator, conditional for integers |
| **This five-stage profile** | **0.5603029833** | **2.585685086402** | computer-assisted for the operator, conditional for integers |

The exact gain over Kawane's published rate is 1933 units of 10⁻¹⁰. The [two-sided comparison](COMPARISON.md) places the growth rate of these particular five-stage cuts between 0.560302983300 and 0.560302983399. The team's refined six-stage lower witness exceeds the latter by at least 10⁻¹². This updates the earlier comparison to the coarser 0.560302983 witness. The best parameters at each depth remain unknown.

## Evidence and remaining gap

**D5B1 · computer-assisted · Everything · gap · accepted for the specified recurrence.** Six rational cuts and a positive, piecewise affine profile satisfy both inequalities in Theorem 1. The checker bounds the variation of the output derivative on the entire image of each of 294,912 cells. The two one-sided traces at 1/4 are distinct. It splits the notch integral at the change in the lower limit, bounds the derivative's Lipschitz constant on each piece, and rounds down. The minimum main margin exceeds 4.29 × 10⁻¹³. The side margin is at least 25377 × 10⁻¹⁵ after subtracting the sixth power of the target rate.

**D5B2 · derived · Everything · gap · open for end-to-end verification.** With the geometric and potential lifts in [Elsholtz–Roth](https://arxiv.org/abs/2611.40206v1) and LaVerdi's B, P, N2 and NP2, the profile would give

$$
r_3(N)\ge N\,2^{-(C+o(1))\sqrt{\log_2 N}},\quad
C=\sqrt{8\log_2(1/\lambda)}<2.585685086402,
\quad C\sqrt{\ln 2}<2.152724041685.
$$

The exponent stays at 1/2. The paper gives the initialization, induction and order of limits. External geometry and the analytic transfer have no end-to-end Lean verification here. The next independent check should examine the notch potential on mixed triples and the volume lost by thinning. In NP2 case 2 the first numerical comparison is equality. The final comparison is still strict.

## Reproduce from this directory

```sh
python -I verify.py
python -B test_certificate.py
lean -DwarningAsError=true Secant.lean
lean -DwarningAsError=true Seeds.lean
lean -DwarningAsError=true Arithmetic.lean
```

The first two commands use Python 3.9+ with the standard library. The seven tests include a tampered vertex, an inflated rate, removal of the notch, and incorrect last decimals. The Lean 4.35.0 files import Std. The five secant results handle rational slopes, the eight seed results handle midpoint arithmetic and coordinate lists, and the three arithmetic checks cover the six cuts, relative rates and the margin from two stated integral floors. [All 16 axiom reports](axioms.txt) are included. None of the Lean files reads the profile or checks real integrals.

A second implementation, [alternate.cjs](alternate.cjs), checks the same growth rate with Node.js BigInt. It uses the range of input values in place of total variation and one midpoint mesh with an explicit allowance for the corner. It was written after inspecting the Python implementation. It checks the operator only. It found the same minimum main numerator and a side surplus of at least 25415 × 10⁻¹⁵ with its own error allowance.

```sh
python -c "import lzma,pathlib; pathlib.Path('profile.txt').open('xb').write(lzma.open('profile.txt.xz').read())"
node alternate.cjs profile.txt
```

Optional discovery with NumPy uses `python -B generate.py candidate.txt.xz` followed by `python -I verify.py candidate.txt.xz`. The generator starts at the fixed cuts and checks the result before saving it. Numerical searches can produce different profiles. The compressed witness is the input to the published calculation.

| SHA-256 input or output | Digest |
| --- | --- |
| profile.txt.xz | `c58016f098854532875a69b6c96ed15a686ec40261afae516698646e57bfd089` |
| profile.txt with LF | `0f14ff4769c627b122acfd8a842cf44ef552f904e9011409308666db3b594aba` |
| replay.txt with LF | `1ea9f7c88afe79d4446e4c62e8fa7c7ac7b1dbd86453968891531513c6dc42dc` |

## Source reconciliation

The December 0.24.3 PDF and the interactive lab are snapshots. The Atlas's Paper 15 and claim MS23B1 document the distinct conditional natural-log ceiling 2.15549. That derivation uses the three-species enclosure, whose quoted upper endpoint 0.559714 falls below LaVerdi's 0.56029258. Improving precision on that enclosure alone cannot reach the later target if the enclosure controls the intended growth. The supplied lab also misprints two base-two conversions. The exact expressions give 2.666539 for EHPS and 2.665303 for 555tery, as listed in the 4c table. Keep the original files as dated evidence.

**Credit.** Alexander Stephen Donahue's collaborative Erdős #142 project, with OpenAI Codex agents, 2026. The five-stage parameters, profile and checks here build on the tower, notch and linear-certificate methods cited above. The parallel depth-six work has a separate implementation. No third-party endorsement, formal solution of #142 or journal review is claimed.
