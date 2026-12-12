# One-sided interpolation for a two-state progression-free construction

**Study 1.0.0 · 12 December 2026 · computer-assisted · review pending**

[Four-page paper](margin.pdf) · [LaTeX](margin.tex) · [Lean 4](Margin.lean) · [Full replay](replay.txt) · [Checksums](SHA256SUMS) · [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6)

For the **same** displacement, parameters and grid published by Danil Pokulevskii (555tery), the one-sided interpolation error needs an allowance of only 2. The original proof uses 20. With exact integration, the minimum of $(Tf-2)/f$ is strictly greater than **0.58050964981133**. This is a subeigenvalue bound for a specific positive operator.

Assuming the fixed-depth geometric transfer, the corresponding conclusion for the integer problem is

$$\limsup_{N\to\infty}\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}\le\sqrt{8\log_2(10^{14}/58050964981133)}<2.505367111909.$$

A smaller coefficient improves the lower estimate for progression-free sets. The change from the reported bound is about $7.86\times10^{-8}$ in the base-two coefficient. The exponent stays at $1/2$. No optimality, priority, logarithmic prefactor or asymptotic equivalent is claimed. Erdős #142 remains open.

## How the checks fit together

| Step | Evidence | Scope |
|---|---|---|
| Public baseline | [Pinned package](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) and [Atlas replay](https://github.com/0thernes/erdos-142-atlas/tree/22761ad793fe50fea969b69373eda9d3f25d2b8a/lab/behrend_issue6_exact) | Regenerated the grid in seven iterations. The source checker passed with minimum integer margin 4 after the 20-unit allowance. |
| Signed curvature | [curvature.py](curvature.py) and the lemma in Section 3 | Checks the slope signs across all rows and bounds the chord excess separately on three regions. The bound uses the negative contribution from each lower endpoint. |
| Exact arithmetic | [nodes.py](nodes.py) | Reconstructs the endpoint polynomials from strip corners, integrates without rounding and minimizes the corrected **ratio** over 4,227,201 grid nodes. |
| Independent cross-check | [spot_check.py](spot_check.py) | Integrates directly by rational trapezoids at the five strip minima. |
| Scalar proof | [Margin.lean](Margin.lean) | Checks the implications of the recorded integer comparisons, including the rational bounds used for the two displayed units. |
| Logarithms | [coefficient_bounds.py](coefficient_bounds.py) | Uses 40 rational terms, a geometric tail and integer square roots. Lean separately checks 14-term rational comparisons. |
| Geometry and integer sets | [Transfer review](https://github.com/0thernes/erdos-142-atlas/tree/c94c01bd081488fee1f607f4fe1169db1a5713dd/lab/reflection_transfer) and Section 4 | Paper argument. The corollary explicitly assumes bounded measurable potentials and the volume recursion. |

The exact minimum occurs at zero-based $(i,j)=(17,104)$ with $f=1177566160$. Its value is

$$\frac{21126102518946441709969147735519403}{36392336502610193142178119680000000}.$$

There is no conflict with the earlier minimum **additive** slack at $(4,123)$. That computation subtracts 20 and a fixed multiple of $f$. The new objective subtracts 2 and divides by the variable $f$.

## Reproduce

Use Python 3.10 or newer without `-O` and the toolchain pinned in [lean-toolchain](lean-toolchain). Obtain `new_witness.bin` from the [pinned public source](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) by running `sh reproduce.sh` in that directory, or use the [Dossier's separate reconstruction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1ea3a5135bbe864f0689603f14ccd437d51b00de/lab/issue6_review) and pass its `witness.bin` to the verifier. The witness is an external input of 33,817,608 bytes. Its required SHA-256 is `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`.

```sh
python verify.py /path/to/new_witness.bin
```

The command checks the input digest, package files, Lean declarations, slopes, nodal comparisons, independent spot checks and coefficient intervals. Each Python checker can also run on its own. The mathematical checks require no network after obtaining the grid and toolchain. For a paper rebuild, run `tectonic margin.tex` in a separate copy to preserve the recorded PDF digest.

For the baseline replay on Windows, the installed MinGW build lacked the upstream UBSan library. The successful run used unmodified sources compiled with `g++ -O2 -std=c++17 -static -fno-tree-vectorize`. A preliminary build with `-ftrapv` crashed. We make no sanitizer claim. The new integral computation uses arbitrary-precision Python integers and checks the input digest before evaluating any node.

## Attribution and comparisons

- [Deldor14](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) supplied the two-state construction, reflected successor, height method and displacement framework. The reported rate 0.580509532383 belongs to that parameter choice.
- [Pokulevskii](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) supplied the displacement parameters, witness and original certification. The [intermediate step 57](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) is historical. Its archived computation was not replayed here.
- [The cone-tower Lean statement](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) uses 0.58002. The [manuscript](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) reports 0.580036 with a different check. These are reported inputs. We recomputed coefficient conversions only.
- The Atlas multispecies rate 0.559472 concerns another recurrence. The reflected child retains a second state coordinate. A ceiling proved for the affine recurrence does not constrain these states. Two lower certificates alone cannot order the true optima.
- This AI-assisted study contributes the signed interpolation bound and the corrected-ratio calculation. The finite data and calculus remain outside Lean. The integer implication awaits external review.
