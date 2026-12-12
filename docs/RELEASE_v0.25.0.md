# Erdős #142 Atlas v0.25.0 · Saturation, interval growth and dyadic density losses

**Four companion papers.** See the [strictness theorem](../lab/strict_cube/README.md), [missing fibres](../lab/fibre_growth/README.md), [window deficits](../lab/period_transfer/README.md) and [finite witnesses](../lab/finite_windows/README.md). The [comparison for issue 6](../lab/tower_update/README.md) traces five reported bounds and distinguishes finite checks from the remaining analytic questions.

12 December 2026 · AI-assisted research · Unrefereed working papers

**Erdős #142 remains open.** The problem asks for an asymptotic formula for the maximum size of a subset of an interval of length N containing no k-term arithmetic progression. This release studies both that maximum and the smaller sets that cannot accept another point.

## How small can a maximal set be?

**Proof-checked.** Write m for the size of any inclusion-maximal k-AP-free subset of the interval. The [one-offset proof](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/One.lean) gives the following lower bounds.

| Progression length | Lower bound on m |
| --- | --- |
| k ≥ 20 | N^(7/12) |
| k ≥ 44 | N^(24/41) |
| k ≥ 92 | N^(41/70) |

These are the first three stages of one infinite family. The [saturation paper](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/Slots.pdf) also gives bounds with additional terms starting at k = 12. The [proof guide](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/README.md) lists all three families, their hypotheses and the tests.

## What happens when the interval doubles?

**Proof-checked.** The [interval growth theorem](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/interval_growth/IntervalGrowth.lean) gives 137 rₖ(2N) ≥ 160 rₖ(N) for k ≥ 3. The [split estimates](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/dyadic_splits/README.md) relate the losses from splitting intervals to the change in density over a block of scales. A [triangular weighting criterion](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/triangle_criterion/README.md) gives an equivalent formulation of asymptotically lossless doubling. Proving that the criterion holds remains open.

**Proof-checked finite implication.** Under an explicit inequality on progression counts, the [finite inverse theorem](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/Product.lean) detects a nearby decrease in the loss of density between successive doublings.

**Paper-only application.** The [counting paper](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/Windows.pdf) applies the criterion to the number of progression-free subsets. The argument uses external estimates and a container argument. The decay rate needed for the sharp counting conclusion remains open.

## External bounds and verification

The [review of the two-state transfer](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/reflection_transfer/README.md) gives explicit height estimates and an alternative way to count exceptional progressions. The review assumes a continuous operator inequality. [Issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) tracks the underlying claim by 555tery using Deldor14’s geometry. [Issue 9](https://github.com/0thernes/erdos-142-atlas/issues/9) tracks the pointwise question behind the dyadic estimates.

## Reproduce and inspect

Start with the [replay instructions](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/README.md) and [axiom reports](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/axioms.txt) for the saturation and density-loss package. The [evidence review for items 8–28](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/lab/scale_windows/AUDIT.md) separates Lean results, finite computations and remaining gaps. The [changelog](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/CHANGELOG.md) covers further work on counting, cutoff densities, constructions and relaxations.

The [five-paper series](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/papers/suite/README.md) retains its own edition history. Cite this repository snapshot using [CITATION.cff](https://github.com/0thernes/erdos-142-atlas/blob/v0.25.0/CITATION.cff).

[Compare v0.24.2 with v0.25.0](https://github.com/0thernes/erdos-142-atlas/compare/v0.24.2...v0.25.0)
