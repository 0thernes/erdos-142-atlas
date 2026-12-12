# How much volume can this reflection-doubling tower supply?

**12 December 2026 · computer-assisted · Erdős #142 remains open.**

[Paper](Envelope.pdf) · [TeX](Envelope.tex) · [Standalone Lean](Certificate.lean) · [Replay](verified.txt) · [Independent replay](independent.txt) · [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6)

For [Deldor14's construction](https://github.com/Deldor14/open-math-agents/tree/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window) with [Danil Pokulevskii's fixed parameters and witness](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367), write $V_d$ for the untrimmed depth-$d$ volume. Our comparison gives

$$
0.58050965794\le \sup_{d\ge 1} V_d(0)^{1/d}\le 0.58050965873.
$$

The interval has width $7.9\cdot10^{-10}$. Two step functions correct the same witness in opposite directions. The upper test uses a separate depth-three estimate to cover even short blocks. Different displacements, other constructions and the unrestricted maximum on the integers are outside the upper bound.

The lower volume bound and the paper's integer argument give a candidate $C_{4c}<2.50536707966$ in the [base-two convention](https://teorth.github.io/optimizationproblems/constants/4c.html), or a natural-log coefficient below 2.08585491482. This is a small change to the expression in [the original report](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305). [Deldor14's reply](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7586641111) already explains the global reduction of the interpolation allowance from 20 to 18. See the [earlier arithmetic and transfer review](Review.md) for the comparison before the step corrections. No priority or global optimality claim is made.

## What the checks establish

| Evidence | Scope |
|---|---|
| [Lean dependency report](axioms.txt) | The kernel checks the integer table, positive shifts of the baseline, contiguous coverage and the depth-three comparison. `volume` and `allDepths` need pointwise enclosures and the stated operator laws. At the right boundary use the final closed band. |
| [Primary calculation](verify.py) | Rebuilds the 514 rows from all 4,227,201 nodes via [exact quadrature](mass.py) and [signed interpolation and shift bounds](dual.py). Compares every field with the Lean input. |
| [Independent calculation](independent_dual.py) | Reads only the witness and Lean table. Recomputes the residual, step images and depth-three bounds with separate arithmetic. |
| [Paper](Envelope.pdf) | The continuous enclosures, geometric reduction, height and integer transfer use mathematical arguments outside Lean. This is an unrefereed AI-assisted research note. |

## Offline replay

Run from this directory with Python 3.10 or newer and Lean 4.35.0. The first two commands need no witness. The generator writes a new 33,817,608-byte file and refuses to overwrite one. If a matching file is present, skip that command.

```sh
python -B test_check.py
lean -s65536 -j1 -DwarningAsError=true Certificate.lean
python -B generate.py
python -I -B check.py new_witness.bin
python -B verify.py new_witness.bin
python -I -B independent_dual.py new_witness.bin Certificate.lean
```

The witness SHA-256 is `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`. The minimum scaled integer margins are 516466427582 and 1079020593111. Decimal brackets in the logs enclose explicit functions of the two rates. They give no lower bound on the optimal Behrend coefficient.
