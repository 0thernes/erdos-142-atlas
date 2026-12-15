# Independent review of Atlas issue 6

[Original request](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) · [Review PDF](Reflection.pdf) · [LaTeX](Reflection.tex) · [Node replay](review6.mjs) · [Transcript](review6.jsonl) · [Lean arithmetic](Allowance.lean)

Deldor14 developed the two-state reflection construction and height argument. Danil Pokulevskii (555tery) supplied the displacement, grid, witness and original certificate in [revision 091d255a21a6](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367). The review reconstructs that witness directly from a constant array using independent code. No external executable or downloaded binary witness is required.

## Comparison with concurrent work

The [exact-endpoint replay](../behrend_issue6_exact/README.md) uses a different rounding convention. The [one-sided interpolation study](../one_sided/README.md) and the [Dossier signed curvature calculation](https://github.com/0thernes/erdos-142-frontier-dossier/tree/07848bbf6d5ba3c175f3f4b860ee3f0d314ffc80/lab/two_sided_tower) obtain stronger numerical rates. The calculation below is an independent check. The main additional argument is a bound on the height as depth increases, which yields the quantitative remainder in [Reflection.pdf](Reflection.pdf). Compare the [fixed-depth geometry review](../reflection_transfer/README.md).

## What reproduced

On a little-endian machine with Node.js, run `node review6.mjs` and compare its output with `review6.jsonl`. Use `lean +leanprover/lean4:v4.35.0 -DwarningAsError=true Allowance.lean` for the arithmetic lemmas. Passes 0 through 6 generate the witness. Pass 7 checks it. The early negative margins are expected.

The unsigned 64-bit little-endian witness has SHA-256 `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`. The minimum value is 1,169,628,590 and the maximum is 10,000,000,000. All 4,227,201 final nodal inequalities pass with minimum slack 4 at the submitted rate and allowance 20.

| Test | Rate λ | Strict upper endpoint for 2√(2 log₂(1/λ)) |
| --- | ---: | ---: |
| Submitted rate | 0.580509630000 | 2.5053671905165 |
| Same allowance, minimum rounded ratio | 0.580509634243 | 2.5053671736809 |
| One ceiling, allowance 18 | 0.580509635952 | 2.5053671668999 |

The last column comes from 48 positive terms of the logarithm series with directed integer rounding, a geometric tail estimate and integer comparisons of squares. Smaller coefficients give stronger lower bounds. These decimals concern a **leading coefficient**. They do not give a finite inequality with the remainder removed.

## What the proof uses

The mesh constants are 15,832,645,632 and 15,441,088. The two pure derivative bounds in the [paper](Reflection.pdf) imply a sum of interpolation errors strictly between 17 and 18 for the stated majorant. Adding before rounding saves two units. The program minimizes the rounded ratio over every node, avoiding an inference from slack alone. The slope arithmetic and the implication from a node test to the cleared inequality are **proof-checked**. The array and logarithm calculations are **computer-assisted**. The interpolation, volume, weighted norm, geometry and transfer are **paper-only**.

The direction can be selected before the translate. A union bound excludes each small endpoint difference at modulus 2^d, and averaging then supplies a translate. Binning the finite list avoids an extra factor of two from deletion. The weighted state norm controls the growth of the height as depth increases. Neither argument supplies a logarithmic prefactor.

This review concerns a folded cost in a separate construction. The [one-sided tower](OneGap.pdf) uses actual representatives. An independent audit of the analytic steps and of the implementation remains welcome. Priority is unverified. Erdős #142 remains open.
