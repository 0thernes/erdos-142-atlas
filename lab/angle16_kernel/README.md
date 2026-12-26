# Strict cyclic Lasserre gaps at 23 and 29

[Eight-page paper](CyclicGaps.pdf) · [TeX with every table](CyclicGaps.tex) · [Order 23](Gap23.lean) · [Order 29](Gap29.lean) · [Interval result](../angle16/README.md)

**Both strict separations have closed kernel proofs.** For each prime the level-three bound holds for every feasible positive moment functional. The level-two value is attained by an explicit feasible functional. The two columns bound different optimization problems.

| Cyclic order | Integer maximum | $L_3^+$ at most | $L_2^+$ at least | Guaranteed $L_2^+-L_3^+$ |
|---:|---:|---:|---:|---:|
| 23 | 6 | 94875586135 / 13750022385 | 69208495 / 10000000 | > 0.0208181 |
| 29 | 8 | 146822797541 / 17499266953 | 84286180 / 10000000 | > 0.0383924 |

The model uses Boolean products, zero moments on sets containing a nonconstant three-term progression, positivity on all squares up to the specified level, and moment bounds between zero and the normalization. There are no symmetry assumptions on the input. The level-three argument uses nonnegativity of some degree-four and degree-five moments.

**Correction to the spectral summaries.** The integer maximum equals the **floor** of the second relaxation at these two orders. The unrounded optimum is strictly larger. The [transfer theorem](Transfer.lean) maps every feasible positive mask functional to a feasible signed list functional. [Floor23](Floor23.lean) and [Floor29](Floor29.lean) combine the new primals with the [earlier spectral certificates](../neon_spectral_sos/lean/NeonSpectralSos/). They put both level-two optima strictly between 6 and 7 at order 23, and strictly between 8 and 9 at order 29. The order-41 result concerns a gap that survives rounding down.

The [original executable dual](../angle16/CYCLIC.md) gives the sharper values 6.025724 and 8.010331. The new proof uses the [two anchored squares](../angle16/ANCHORS.md) and a third square in the objective. It leaves the older executable acceptance tests separate. The [interval proof](../angle16/Angle16Interval.lean) gives the minimal length eight without any cyclic transfer. None of these results computes an exact cyclic relaxation optimum or resolves the asymptotic Erdős problem.

## What this says about larger intervals

Checking only sets of at most $M$ sites has a precise limit. On each such set of size $k$, give every singleton probability $1/M$ and the empty set probability $1-k/M$. These laws agree on intersections and only select progression-free sets. They still allow expected size $n/M$. For fixed $M$ that grows linearly in $n$. The global square $(1-\sum_{i=1}^n x_i)^2$ has value $1-n/M$ on those same moments and rejects them once $n>M$.

[LocalLimit.lean](LocalLimit.lean) proves the common witness, the lower limit for a local bound, and the failed global square at integer scale. This obstruction concerns **bounded-size local laws**. It does not rule out global sum-of-squares arguments. Run `python -I -B check_local.py` for the three separate axiom reports and fresh kernel replay.

## How to check the result

Use Python 3.10 or later in this directory. No Python packages are required. The first command works with just two files, [tables.py](tables.py) and [tables.json](tables.json).

```sh
python -I -B tables.py
python -I -B check_tables.py
python -I -B replay.py --arithmetic-only
```

1. Reconstruct the moments from 45 orbit representatives, build new triangular factors by integer square roots and floor division, and expand all 48,841 and 133,225 ordered products of the two anchored squares. The table check does not use the stored Gram factors.
2. Compare the 119 rows with the paper source and all expanded data with the original inputs. Reject ten deliberate changes, including false moments and a failed pivot.
3. Recompute the original Gram residuals by ordinary dot products and test the original anchored coefficients. Reject six changes per order and regenerate all sixteen data and proof modules byte for byte after LF normalization. This command skips Lean.

For a complete replay install Lean 4.35.0 including `leanchecker`. No Mathlib checkout or extra proof dependency is needed beyond the supplied Atlas sources.

```sh
python -I -B -X utf8 replay.py
# To run just one order
python -I -B -X utf8 replay.py --prime 29
```

Allow time for full matrix checks. The two orders run sequentially by default. Each build starts in a fresh temporary directory, compiles 23 modules, checks 11 axiom reports and eight kernel negative controls, then runs `leanchecker --fresh` on the combined import graph. This last pass replays declarations with Lean's kernel. It is a second check with the same kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

| Step | Evidence | What is checked |
|---|---|---|
| Original models | [Cyclic theory](../../lean/Lasserre3Theory.lean), [primal](../angle16/Angle16Primal.lean), [gap](../angle16/Angle16Cyclic.lean) | Positive integer normalization, progressions, squares, exact objective |
| Lower | [PackedDot](PackedDot.lean), [generator](generate_lower.py) | 31-bit biased digits, exact dot products in base $2^{80}$, all 277 and 436 dominance inequalities, support coverage and distinctness |
| Upper | [Anchor](Anchor.lean), [generator](generate_upper.py) | Three weighted squares, orbit rotation and 6,125 or 23,305 individual product witnesses |
| Endpoints | [Audit23](Audit23.lean), [Audit29](Audit29.lean) | Closed gaps, list transfer and rounding theorems with their dependencies |
| Robustness | [Controls23](Controls23.lean), [Controls29](Controls29.lean) | Wrong forward or reverse digits, totals, trace, orbit sum, cycle, bound and objective |

The Lean statements use integers with positive common denominators. The paper gives the real argument, including rational approximation for the signed level-two upper bound. The original search and earlier numerical evidence are documented in [the first Angle 16 study](../angle16/). The [file digests](SHA256SUMS) include the shared source dependencies. Source text is checked with LF line endings. Use `tectonic --untrusted CyclicGaps.tex` in a separate build directory to compile the paper.
