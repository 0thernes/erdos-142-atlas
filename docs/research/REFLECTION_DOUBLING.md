# Reflection-doubling towers and the Behrend coefficient

**12 December 2026 · [Atlas issue #6](https://github.com/0thernes/erdos-142-atlas/issues/6) · [Counting edition register](https://github.com/0thernes/erdos-142-atlas/blob/counting-v1.0.0/BOUND_ZOO.csv) · [Live register](../../BOUND_ZOO.csv)**

Two calculations agree on the newest public witness. The [author's checker](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/replay.cpp) and an [Atlas implementation](../../scripts/check_reflection_certificate.py) each pass all 4,227,201 nodes. **The finite check is computer-assisted.** The asymptotic integer bound remains **reported** pending independent review of the analytic argument. No priority, optimality or peer-review claim follows. Erdős #142 remains open.

## Counting edition identifiers and later checks

Rows RD6B1 through RD6B5 below refer to the [pinned counting study](https://github.com/0thernes/erdos-142-atlas/releases/tag/counting-v1.0.0). The live register uses its own identifiers, including DELD6, POK57 and POK61. The negative control below keeps the original allowance of 20. The [one-sided analysis](../../lab/one_sided/README.md) uses allowance 2, so the failure at the original allowance does not contradict the improved rate. See also the [two-sided operator comparison](https://github.com/0thernes/erdos-142-atlas/tree/24afb98f3206b024753fc018ef7c3d942b089547/lab/two_sided_tower). The reported application to integers remains conditional.

## Reading the register

Use [constant 4c](https://teorth.github.io/optimizationproblems/constants/4c.html), the limsup of $\log_2(N/r_3(N))/\sqrt{\log_2 N}$. A smaller upper bound on $C_{4c}$ gives a stronger lower bound on $r_3(N)$. The natural-log coefficient is $C_{4c}\sqrt{\ln 2}$. Where the geometric transfer applies, a lower growth rate $\lambda$ gives $C_{4c}\le 2\sqrt{2\log_2(1/\lambda)}$. None of these comparisons changes the square-root exponent.

| Register | Source and result | Evidence examined here |
| --- | --- | --- |
| RD6B1 | Dylan Strijker, [Lean statements](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L92). Eventual base-2 coefficient 2.50735 on the integers. | **reported**. The statement includes the finite set, size and 3-AP exclusion. No local Lean rebuild for this entry. |
| RD6B2 | Strijker, [manuscript](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex#L46-L58). The same operator at 0.580036 gives the reported $C_3<2.50725$. | **reported**. The paper attributes this refinement to its Python certificate, separate from the preceding Lean statement. |
| RD6B3 | Deldor14, [two-state displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md). Growth interval [0.580509532383, 0.580509588166]. Natural coefficient 2.08585534, about 2.50536759 in base 2. | **reported**. The source also claims a logarithmic prefactor. The later leading-coefficient comparison below does not include it. |
| RD6B4 | Danil Pokulevskii (555tery), [step 57](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402), 9 December. Growth 0.58050957 would give a base-2 bound of approximately 2.50536742858657. | **unverified** historical candidate. The log describes a separate 2,129,985-node archive. The newer package checks different parameters. |
| RD6B5 | Pokulevskii, [10 December update](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) and [public package](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367). Growth 0.58050963 and proposed $C_{4c}<2.5053671906$. | **reported** for the integer claim. **computer-assisted** for the finite certificate and strict logarithm comparison below. |

Deldor14 developed the two-state geometry, reflected successor and height argument. Pokulevskii credits this work and describes the displacement refinement, certification and probabilistic transfer in the [attribution note](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/ATTRIBUTION.md). The source discloses AI assistance. Row B050 concerns a different, earlier construction.

The step 57 rate lies inside Deldor14's interval. The newer lower endpoint exceeds the reported upper endpoint for **that specific displacement** by 0.000000041834. This comparison leaves the optimum of the family unknown. The [branch-history experiment](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558850087) and [signed-relation recursion](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7559065838) address finite-depth feasibility without a further asymptotic bound.

## Reproduce the finite check

From the pinned public package directory on little-endian 64-bit Linux with Python 3.9+ and GCC supporting signed 128-bit integers and UBSan, run the following with `ATLAS` set to the absolute path of this checkout.

```sh
sh reproduce.sh
python3 "$ATLAS/scripts/check_reflection_certificate.py" new_witness.bin
```

The generator writes a 33,817,608-byte witness whose SHA-256 is `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`. The Atlas checker reads only this witness. It recomputes the endpoints, strip corners and curvature bounds directly from the rational parameters. The calculation uses Python integers and fractions. For each column the two endpoint rows determine a common denominator for all 129 evaluations. The code integrates the linear interpolants at the **exact** endpoints and rounds down once after adding both branches. The original implementation rounds the endpoints inward on a microgrid and rounds the two weighted integrals down separately.

| Quantity | Source replay | Atlas replay |
| --- | ---: | ---: |
| Grid size | 32,769 × 129 | 32,769 × 129 |
| Coordinate slope bounds | 15,832,645,632 and 15,441,088 | 15,832,645,632 and 15,441,088 |
| Interpolation allowance | 20 | 20 |
| Minimum integer margin | 4 | 4 |
| Nodes failing at 0.58050963 | 0 | 0 |

The Atlas negative control raises the rate to 0.58050964 with the same allowance. The sufficient node test then fails at 157,017 nodes. This tests sensitivity of this certificate only. Both checks use rational log enclosures to test the strict decimal bound. See the [replay output](REFLECTION_REPLAY.txt).

## How the independent reviews fit together

The [parallel Atlas calculation](../../lab/behrend_issue6_exact/README.md) and [Dossier replay](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1ea3a5135bbe864f0689603f14ccd437d51b00de/lab/issue6_review) give additional implementations. The [geometric review](../../lab/reflection_transfer/README.md) derives the height and the passage to integers conditional on the continuous subeigenfunction inequality. Its [strip calculations](../../lab/reflection_transfer/check_reflection_geometry.py) and [coefficient enclosures](../../lab/reflection_transfer/check_reflection_constants.py) use exact rationals. The nodal checks alone do not establish the full continuous argument.

## What still needs mathematical review

The [proof text](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) supplies the following steps beyond the checker.

1. **Interpolation.** The piecewise bilinear witness uses child row indices $56+i/512$ and $128-2i/512$. Integer crossings occur at grid boundaries. Pure coordinate derivative bounds, followed by successive chord interpolation, must carry the nodal inequalities to every state.
2. **Geometry.** The two-state operator integrates direct and reflected children with second coordinates $s$ and $-2s$. At fixed depth, trimming the row windows and separating first carries or seam crossings must yield a bounded height with a positive defect controlling squared torus distances at modulus $2^d$. The target-sum exclusion and the exceptional branch cases are essential here.
3. **Integers.** The proposed random affine embedding uses two independent Haar parameters. Distinct endpoint images are pairwise independent because the integer map with determinant equal to their nonzero difference is surjective on the torus. The monochromatic progression estimate uses this endpoint pair, without assuming that all three images are independent. One must keep depth and trimming fixed while optimizing product multiplicity as $N$ grows, then remove trimming and increase depth.

**Comparison with MS23B1.** The [Atlas multi-species tower](../../lean/MultiSpeciesReducibleTower.lean) separates carrier, shaping and free-volume species. Its 2,106 Bernstein subcells support the spectral calculation at 0.559472. The [transfer audit](../../lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) distinguishes general rational potential discretization from the remaining higher-floor potentials, sharp counts, spectral-to-volume passage and asymptotic optimization. Its natural-log figure below 2.15549 is conditional. Pokulevskii's proposed Haar argument avoids counting lattice points in a fixed block, but requires a measurable positive-volume block and a suitable bounded potential for that block. A verified spectral inequality in one construction cannot supply the geometric hypotheses of the other.
