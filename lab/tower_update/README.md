# Comparing reflection-doubling bounds for triples

12 December 2026 · [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) · [10 December update](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305)

The latest parameter refinement by Danil Pokulevskii (555tery) reports growth at least $0.58050963$. If the spectral certificate and transfer both hold, this gives a base-two coefficient below $2.5053671906$. This claim is unreviewed. The arithmetic conversion is reproducible here. The full underlying theorem has not been independently checked here.

The five external inputs are listed under CONE6A, CONE6B, DELD6, POK57 and POK61 in the [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv). POK61 and TSD4C describe the same reported rate. The [one-sided study](https://github.com/0thernes/erdos-142-atlas/tree/a4f29df99679680709e3c37f0574bd0bee39430c/lab/one_sided) (OS6B) is a separate refinement. The six-row comparison below tracks the external updates and the earlier MS23B1 baseline.

## Common scale

Write $r_3(N)\ge N\,2^{-(C_2+o(1))\sqrt{\log_2 N}}$. For the growth input $\lambda$ in this normalization the corresponding coefficients are

$$C_2=\sqrt{8\log_2(1/\lambda)},\qquad C_e=C_2\sqrt{\ln 2}=\sqrt{8\ln(1/\lambda)}.$$

The decimal columns give strict upper bounds from these inputs, conditional on their validity and the applicable transfer. A smaller coefficient gives a stronger asymptotic lower bound.

| Source | Growth input | $C_2$ below | $C_e$ below | What the evidence supports |
|---|---:|---:|---:|---|
| [Atlas MS23B1](../../lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) | 0.559472 | 2.58900 | 2.15549 | Lean-checked spectral comparison for three species. Interval transfer conditional. |
| [dhrstrijker, Lean statement](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) | 0.58002 | 2.50735 | 2.087473 | The external source states the eventual interval inequality with coefficient 2.50735. Its Lean dependency chain was not rebuilt here. |
| [dhrstrijker, manuscript](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) | 0.580036 | 2.50725 | 2.087420 | Reported tighter Python certificate, separate from the Lean statement. |
| [Deldor14, two-state displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) | 0.580509532383 | 2.50536759 | 2.08585534 | Reported spectral enclosure for a fixed operator. Credit Deldor14 for the geometry, reflected successor and height argument. |
| [555tery, step 57](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) | 0.58050957 | 2.50536743 | 2.08585521 | Earlier conditional parameter choice. Retained to distinguish the two numerical claims. |
| [555tery, updated package](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) | 0.58050963 | 2.5053671906 | 2.0858550072 | Public, AI-assisted displacement refinement. The authors report 4,227,201 nodal inequalities and an interpolation correction. Independent review and Lean formalization remain open. |

The earlier $0.58050957$ lies inside the cited fixed-operator enclosure $[0.580509532383,0.580509588166]$. The updated lower endpoint exceeds its upper endpoint by $0.000000041834$. That comparison concerns particular parameter choices. It establishes no optimum over the family and no priority claim.

## Independent checks and remaining obligations

The [Atlas grid replay](https://github.com/0thernes/erdos-142-atlas/tree/22761ad793fe50fea969b69373eda9d3f25d2b8a/lab/behrend_issue6_exact) and the [Dossier implementation](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1ea3a5135bbe864f0689603f14ccd437d51b00de/lab/issue6_review) both pass the 4,227,201 finite inequalities. The [reflection analysis](https://github.com/0thernes/erdos-142-atlas/tree/c94c01bd081488fee1f607f4fe1169db1a5713dd/lab/reflection_transfer) treats the passage to integers conditionally. The crucial remaining check is that the continuous operator and its error estimates justify applying the discrete certificate.

The following list distinguishes the steps of the argument. The finite nodal computation in step 2 has been reproduced.

MS23B1 separates the carrier, shaping and volume operators. The two-state approach instead passes a reflected coordinate into the successor state. Numerical coefficients can be compared on a common scale. Their geometric hypotheses require separate proofs.

1. Check the geometry on each branch and at each seam. Prove that the reflected successor and height rule prevent a forbidden midpoint at every depth.
2. Reproduce the full witness and verify positivity, the area weights and every nodal inequality. Bound interpolation error between nodes with the correct signs and rounding.
3. Prove the finite-depth lattice count, control discretization and boundary losses, and justify the choice of depth and dimension as $N$ grows. This is where operator growth must yield an actual set of integers. The Atlas separates these obligations in its [transfer audit](../../lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md).

## Local replay

Run `python -B verify.py` in this folder with Python 3.10 or later. [The script](verify.py) brackets the logarithms with rational series and an explicit geometric tail, then bounds square roots by integer arithmetic. It checks strip endpoints, continuity at the knots, grid alignment and specified slope inequalities for the updated parameters. [Saved output](results.txt) gives both coefficient enclosures to twelve decimal places. The script does not run the full nodal checker, verify all interpolation estimates, or prove the integer transfer.

The [unrestricted Erdős problem](https://www.erdosproblems.com/142) still asks for an asymptotic equivalent. These are lower-bound studies. This comparison and its local checks were prepared with OpenAI Codex assistance.
