# Reflection-doubling bounds for three-term progressions

**Review of [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) · 12 December 2026.** The step 61 certificate passed two local computations. The infinite construction has a written argument and a [separate mathematical review](../reflection_transfer/README.md) and [curvature audit](geometry.md). We keep the full interval estimate at **reported**. Neither the replay nor the review constitutes a Lean proof of that estimate. Erdős #142 remains open.

Write $C$ for the limsup of $\log_2(N/r_3(N))/\sqrt{\log_2 N}$. Smaller upper bounds on $C$ give larger eventual constructions. The natural-log coefficient is $C\sqrt{\ln 2}$. A growth rate $\lambda$ in the volume argument gives $C\le 2\sqrt{2\log_2(1/\lambda)}$ once the geometry and the integer transfer hold. See the [4c convention](https://teorth.github.io/optimizationproblems/constants/4c.html). The entries below compare evidence. Inclusion here does not imply catalogue acceptance, priority or a global optimum.

| ID | Source and construction | Base-2 coefficient | Evidence reviewed here |
|---|---|---|---|
| B050 | [Pokulevskii, area 73/250](../../seats/astra-constant-replay.md) | $2\sqrt{\log_2(250/73)}$ | Earlier local Lean replay. Its proof applies to that block. |
| MS23B1 | [Atlas, three species](../../lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) | $<2.58900$ conditional | Lean spectral enclosure at 0.559472. See the transfer obligations below. |
| CONE6A | [dhrstrijker, stated Lean theorem](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) | $2.50735$ | Inspected the eventual integer statement. No local rebuild of that project. |
| CONE6B | [dhrstrijker, manuscript](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex#L49-L57) | $<2.50725$ | The manuscript also applies the operator at 0.580036 to three terms. The stronger figure uses a separate Python certificate. |
| DELD6 | [Deldor14, two-state displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) | $\approx 2.50536758$ | Reported lower endpoint 0.580509532383. The source rounds down to 0.580509532000 for its logarithm test. |
| POK61 | [Danil Pokulevskii (555tery), step 61](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) | $\le 2\sqrt{2\log_2(10^8/58050963)} < 2.5053671906$ | Regenerated witness, two full nodal checks, exact log comparison and prose review. Natural coefficient $\approx2.08585500711$. |

Deldor14 developed the two-state geometry, reflected successor and height method. Pokulevskii refined the displacement and supplied the certificate. The [earlier step 57](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) reported 0.58050957. We retain that figure as provenance only. The [public follow-up](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) supplies a stronger reproducible certificate. The gain over the earlier Deldor14 lower endpoint is 0.000000097617 in growth rate. Neither parameter family has thereby been optimized.

## How this compares with later checks

POK61 and TSD4C describe the **same** reported displacement. We count one witness. The [one-sided calculation](../one_sided/README.md) uses a smaller allowance. In particular, failure at 0.58050964 with an allowance of 20 is compatible with success at that rate after sharpening the interpolation bound. The [other exact replay](../behrend_issue6_exact/README.md) independently located the same minimum.

## What transfers to integers

For the Atlas three-species construction, positivity and the spectral inequality give a rate for an operator. The [statement audit](../../lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) lists what is still required to obtain a large set of integers. For the two-state construction the [pinned argument](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) uses a different route. At each fixed depth the trimmed tower has a height that controls endpoint separation modulo a power of two. A random affine map sends distinct integers to pairwise independent torus points. One can count close endpoint pairs before choosing a height bin. The [geometric review](../reflection_transfer/README.md) explains the carry cases, why the modulus is harmless, and why fixing the depth before increasing $N$ matters. No such height has been furnished here for MS23B1.

## Reproduce the numerical review

Use a little-endian 64-bit system with Python 3.10+ and a C++17 compiler supporting signed 128-bit integers. In a clean checkout of [the pinned external source](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367), inspect the source and run the following from its package directory. Set `ATLAS` to the absolute path of this repository. The independent checker reads only the witness.

```sh
python3 parameters.py
g++ -O3 -std=c++17 -fsanitize=undefined -fsanitize-undefined-trap-on-error generate_exact.cpp -o generate_exact
./generate_exact
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 -fsanitize=undefined -fsanitize-undefined-trap-on-error replay.cpp -o replay
./replay
python3 log_bound.py
python3 "$ATLAS/lab/reflection_doubling/audit6.py" new_witness.bin
python3 "$ATLAS/lab/reflection_doubling/audit6_spot.py" new_witness.bin
```

Our run used GCC 16.1.0 on Windows x86-64, also linking statically. The SHA-256 of the 33,817,608-byte integer array is `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`. The supplied checker rounds integration intervals inward and rounds down each contribution. After subtracting 20 units of interpolation error it reported minimum margin 4 and zero failures over 32,769 × 129 nodes. The rational series comparison passed for the strict decimal above.

The [independent Python checker](audit6.py) reconstructs the endpoints from strip corners and integrates the interpolant at the exact rational endpoints, without inward rounding or either integral floor. It found minimum $Tf-20-\lambda f$ of approximately 5.21816208 at zero-based node $(4,123)$, consistent with the integer margin above. At $\lambda=58050964/10^8$ the same test fails at 145,134 nodes.

A [direct sum of 5,521 trapezoids](audit6_spot.py) at the minimum gives the same rational slack. The [local run record](replay.txt) gives the inputs and outcomes. A negative result at a larger test rate only limits this witness and proof allowance. It supplies no upper bound on the operator's spectral radius.
