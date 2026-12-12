# Exact endpoint integration for a two-state Behrend tower

**Alexander Stephen Donahue** · 12 December 2026 · [Paper](Strips.pdf) · [LaTeX](Strips.tex) · [Lean](Strips.lean) · [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6)

**Result.** The fixed integer witness published by Danil Pokulevskii (555tery) gives a certified subeigenvalue strictly above $0.580509644353653$ by exact endpoint integration and strip-dependent interpolation error bounds. The least certified ratio occurs at $(i,j)=(4,123)$, with indices starting at zero. The number $2\sqrt{2\log_2(1/\lambda)}$ is strictly below **2.505367133564** for the exact ratio in [the transcript](strips.log.txt). Its interpretation as an upper bound on the leading coefficient for integers is conditional on the geometry, height and transfer argument. This is an unrefereed, AI-assisted computation. No priority or optimality claim is made.

## Evidence for the comparison

Throughout this note the base-two convention is $r_3(N)\ge N2^{-(C+o(1))\sqrt{\log_2 N}}$. The coefficient for natural logarithms is $C\sqrt{\ln 2}$. Lower coefficients give larger progression-free sets.

| Source | What was checked here |
|---|---|
| [dhrstrijker, Statements.lean](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) and [paper](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) | The source gives a Lean statement with 2.50735 and a separate numerical comparison below 2.50725. Source inspection only in this study. |
| [Deldor14, displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) | The reported growth lower endpoint is 0.580509532383. Credit for the two-state construction, reflected successor and [height argument](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md) belongs to Deldor14. |
| [Pokulevskii’s public refinement](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) | The public 0.58050963 witness supersedes the earlier 0.58050957 proposal for this comparison. The [source replay](upstream.txt) recovered the published hash and checked 4,227,201 nodes with allowance 20, minimum margin 4 and zero failures. |
| [Deldor14’s follow-up](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7586641111) | The same witness with a global allowance of 18 was reported to give $679229575/1170057365$ and a comparison below 2.505367167. The Lean comparison here places our lower endpoint strictly above that fraction. |
| [Independent exact integration](strip_nodes.py) | The script reads the witness alone. It reconstructs both integrals without inward endpoint rounding or separate integral floors. The local budgets use exact slopes in each of five strips and the larger adjacent budget on a strip boundary. |

The [Atlas multi-species study](../v023_multispecies_chain/README.md) uses a different operator with three species. Its spectral comparison and the two-state displacement calculation cannot exchange eigenfunctions. Both require a construction with the asserted volume growth, a potential controlling midpoint defects at each fixed depth, and a passage to large integer intervals. [Pokulevskii’s proof](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) gives proposed arguments for these steps. Reproducing the nodal inequalities does not prove those implications.

## Replay

From this directory use Python 3.12, Git and GNU C++ with support for 128-bit integers. To reproduce the upstream generator on Linux use a fresh destination.

~~~sh
git clone --no-checkout https://github.com/555tery/quandle-orbit-series.git witness-src
git -C witness-src checkout 091d255a21a654eb91e83e3b72af43c7ea3cafca -- behrend-constant-2505367
sh witness-src/behrend-constant-2505367/reproduce.sh
python exact_nodes.py witness-src/behrend-constant-2505367/new_witness.bin
python strip_nodes.py witness-src/behrend-constant-2505367/new_witness.bin
~~~

For [the recorded source replay](upstream.txt), the two upstream Python programs and two C++ programs ran locally with MinGW using -O3 -std=c++17 -static. This run used no undefined-behaviour sanitizer. The separate Python programs use arbitrary-precision integers. They require the witness SHA-256 e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2. [The first check](exact7.txt) holds the original allowance fixed. [The second](strips.log.txt) changes the allowance, minimizes the ratio and verifies the decimal comparison by rational logarithm bounds.

For Lean use the [same Mathlib checkout](../torus7/README.md) as the grid proof. Pin Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679 and Lean to 4.35.0. In that checkout, run the following command with the absolute path to this file.

~~~sh
lake env lean -DwarningAsError=true /path/to/lab/strip6/Strips.lean
~~~

[The dependency report](lean.txt) covers the weighted chord implication and exact fraction comparisons. The curvature estimates are proved in the paper. Python checks the finite minimum. A full Lean formalization of the operator bound and the transfer to integers remains open.
