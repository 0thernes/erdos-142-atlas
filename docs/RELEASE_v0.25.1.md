# Erdős #142 Atlas v0.25.1

12 December 2026 · Source edition · AI-assisted research · Unrefereed

**Erdős #142 remains open.** This edition records progress on interval growth and a fixed construction for three-term progressions. The geometric transfer in the construction is conditional. The finite comparisons in the interval studies have a separate Lean verification.

[Changelog](../CHANGELOG.md) · [Previous edition](RELEASE_v0.25.0.md) · [Published releases](https://github.com/0thernes/erdos-142-atlas/releases)

## Changes recorded for this edition

- **One-sided interpolation · 12 December 2026 · computer-assisted.** [Exact integration at 4,227,201 nodes](../lab/one_sided/README.md) raises the certified rate for the fixed 555tery witness in Deldor14’s construction to 0.58050964981133. The [paper](../lab/one_sided/margin.pdf) bounds the interpolation allowance by 2. Under the geometric transfer the base-two coefficient is below 2.505367111909. [Lean](../lab/one_sided/Margin.lean) checks the scalar arithmetic. External review is pending and Erdős #142 remains open.
- [Triangular weights](../lab/triangle_criterion/README.md) give a finite inverse for interval doubling, a summable excess bound and a joint counting criterion. Both studies now have a [continuous replay](../.github/workflows/triangle-and-interpolation.yml).

## Reproduce the interval comparisons

The [SP-34 supplement](https://github.com/0thernes/erdos-142-atlas/releases/tag/sp34-v1.0.0) records a separate, pinned proof package. Its [guide](../lab/SP34.md) states each hypothesis. The [combined theorem](../lab/growth_bridge/GrowthBridge.lean) compares three models of the extremal function. From a checkout containing the supplement, run the following commands with Lean 4.35.0 and Python 3.10 or newer.

~~~sh
python -B lab/growth_bridge/replay.py
python -B scripts/check_sp34.py
~~~

The sharp doubling factor for triples is tracked in [issue 7](https://github.com/0thernes/erdos-142-atlas/issues/7). The [external construction discussion](https://github.com/0thernes/erdos-142-atlas/issues/6) concerns a different question.
