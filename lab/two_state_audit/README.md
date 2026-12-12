# A two-sided growth enclosure for a fixed two-state Behrend operator

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub 0thernes](https://github.com/0thernes)

**12 December 2026 · study v1.0.0 · computer-assisted · gap**
[Paper](Enclosure.pdf) · [LaTeX](Enclosure.tex) · [Independent checker](independent.py) · [Exact outputs](checks.txt) · [Lean](TwoState.lean) · [Axiom reports](axioms.txt) · [Analytic review](review.md) · [Comparison with earlier claims](comparison.md)

## What changed

[Atlas issue #6](https://github.com/0thernes/erdos-142-atlas/issues/6) concerns [Deldor14’s two-state geometry](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md). [555tery’s step 61](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) gives a displacement refinement with reported rate at least 0.58050963. We kept the parameters, witness and 20-unit interpolation allowance. We recomputed the endpoints and both integrals as exact rationals and evaluated both sides of the inequality. The calculation gives the fixed operator a growth rate in

**[0.580509634454, 0.580509669844].**

The lower comparison improves the certified rate by 0.000000004454. The interval width is 0.000000035390. This is an enclosure for one operator. Overlap with an enclosure for a different choice of parameters cannot settle which has the larger true rate.

| Claim | Status | Evidence and limits |
|---|---|---|
| Source replay | computer-assisted | Same witness digest, 4,227,201 checks, integer minimum margin 4, zero failures. [Receipt](source-replay.txt) |
| Two-sided node test | computer-assisted | Arbitrary-precision Python, no rounded endpoint table. The extreme corrected ratios occur at (4,123) and (5,78). [Output](checks.txt) |
| Passage from nodal hypotheses to powers | proof-checked | Lean proves `TwoState.enclosure` for a monotone operator preserving an admissible class, with homogeneity on the witness ray and explicit interpolation assumptions. Use continuous functions for the intended class. The calculus estimate is in the paper. |
| Logarithmic conversion | proof-checked | `TwoState.coefficient` checks √(8 log₂(1/0.580509634454)) < 2.505367173 without a numerical premise. |
| Integer bound | derived, conditional | Using the fixed-depth geometry and probabilistic transfer of 555tery gives C₄c < 2.505367173. The geometry and transfer are outside these kernel checks. [Review](review.md) |

The [affine volume ceiling](../affine_ceiling/README.md) is for a different operator. The two-state update here has second coordinate s or −2s. The [earlier 73/250 block](https://github.com/0thernes/erdos-142-atlas/blob/main/seats/astra-constant-replay.md) is a historical result. No priority, leaderboard placement or solution of Erdős #142 is claimed.

## Reproduce the checks

Obtain the public [pinned source](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) at revision `091d255a21a654eb91e83e3b72af43c7ea3cafca`. Review and run its `reproduce.sh` in that directory on a system with Python 3 and GNU C++17. The local Windows variant used here is recorded in [source-replay.txt](source-replay.txt). Then, from this directory, run

```text
python -B independent.py /path/to/new_witness.bin
python -B replay.py /path/to/.lake/packages --lean /path/to/lean
tectonic Enclosure.tex
```

The checker requires Python 3.10 or later and the SHA-256 pinned witness. Only the witness bytes are read from the source package. The checker recomputes the corner and derivative bounds, piecewise bilinear integrals and all nodal ratios. It rejects disabled assertions, malformed input and a failed enclosure. Use Lean 4.35.0 and a built Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679` with dependencies. All four axiom reports use only propext, Classical.choice and Quot.sound.

This unrefereed study used AI assistance. Deldor14 and 555tery are credited for their source work.
