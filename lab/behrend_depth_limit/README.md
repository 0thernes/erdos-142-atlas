# How much can more Behrend stages buy?

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Read the paper](joint.pdf) · [LaTeX](joint.tex) · [Lean verification log](replay.txt) · [Research audit of roadmap items 8–28](LANES.md) · [Content identifiers](IDENTIFIERS.md)

**The central result concerns the continuous optimization used for Behrend lower bounds.** Every stage may have a different affine cut. The final cut uses the apex notch. The paper defines the full parameter ranges, including the boundary, and floors the optimized rate at 14/25.

## Three claims and their limits

| ID and status | Claim | Evidence |
|---|---|---|
| BDL1 · gap · proof-checked | For continuous nonnegative branch profiles the doubled homogeneous kernel contracts the common norm $G+c(L+A)$ for all cuts exactly when $c\ge5/4$. | [Integral comparison](Area.lean), [kernel rows](Rows.lean), [sharp example](Sharp.lean), [iteration](Contraction.lean), [existence](Total.lean), [upper and lower products](Upper.lean). The extension to signed measurable profiles and the joint spectral radius $1/2$ are in Theorem 2.1. |
| BDL2 · gap · paper-only | With $\Lambda_K$ optimized over all depth-$K$ schedules and main subsolutions, $0\le\Lambda_\infty-\Lambda_K\le (125/84)(25/28)^K$. The all-depth optimum equals a clipped crossing of the limiting maximum score started from zero. | Theorem 2.3. [Limit.lean](Limit.lean) proves the scalar depth estimate and convergence from the eight finite-score hypotheses in Tower.Depth.Estimates. The paper proves that the affine model supplies these hypotheses. |
| BDL3 · gap · paper-only | Replacing the two cut domains by finite nets of radius $D$ in the sum metric adds at most $29D$ to the rate error. A finite approximation algorithm follows. | Theorem 5.1. [Mesh.lean](Mesh.lean) checks the propagation of the supplied one-step perturbation bounds and the scalar crossing estimate. The endpoint analysis and finite integration procedure are in the paper. |

The low and high absolute branch averages are $A$ and $G$. The low essential supremum is $L$. The witness $\beta=1/6,\ t=1/8$ on the low indicator has output minus input weight $(5/36)(5/4-c)$. The high indicator is fixed by the doubled kernel at $\beta=t=1/8$. These are exact obstructions to improving the weight within this family or the asymptotic contraction factor over these cuts.

| Tolerance | First depth where the proved upper estimate falls below it |
|---|---:|
| $10^{-6}$ | 126 |
| $10^{-8}$ | 167 |
| $10^{-12}$ | 248 |
| $10^{-15}$ | 309 |
| $10^{-30}$ | 614 |

The table controls the loss from optimizing at finite depth. It does **not** assert that a particular search found the optimum, that any depth is necessary, or that these are the digits of an evaluated constant. The finite search can be exponential in depth. No improved numerical record is claimed here.

This extends the [fixed four-, five- and six-stage comparison](https://github.com/0thernes/erdos-142-atlas/blob/b1cc50086c6cea587d440b60b73226170f0e7d9e/lab/behrend_depth5/COMPARISON.md). The original tower, affine notch and depth generalization are due to [Elsholtz and Roth](https://arxiv.org/abs/2611.40206v1), [LaVerdi](https://github.com/alexanderlvdi/baku-verified-results/blob/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857/PROOF_COMPLETE.md) and [Kawane](https://doi.org/10.5281/zenodo.25081227). Transfer to integer sets still requires the geometric and potential hypotheses. This does not resolve [Erdős #142](https://www.erdosproblems.com/142), change the square-root exponent or give an upper bound for $r_3(N)$.

## Reproduce the evidence

[DepthLimit.lean](DepthLimit.lean) combines the eight modules in one file and prints the theorem dependencies. The [verification log](replay.txt) records this standalone build. Run the following commands from this directory. The first uses only Python 3.12 and the standard library. The second requires Lean 4.35.0 and a prebuilt Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679 on LEAN_PATH. Set LEAN_BIN to the absolute Lean executable if needed. The third uses Tectonic.

~~~text
python -I -B check.py
python -I -B replay.py
tectonic joint.tex
~~~

The Python check integrates clipped indicator rows on 3,577 rational cuts and checks the witnesses and thresholds exactly. The replay compiles all eight modules in order in a temporary output directory and inspects every named theorem with Lean's axiom printer. The accepted dependencies are propext, Classical.choice and Quot.sound. Do not infer an end-to-end formalization of the paper from this check.

This AI-assisted research draft awaits independent review. Priority is unverified. The [earlier Dossier release](https://doi.org/10.5281/zenodo.24851292) is background and does not archive these files.
