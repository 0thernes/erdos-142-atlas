# One infinite set and two intervals of one optimizer

**SP-46 · gap · Study 1.0.0 · 17 December 2026**

[Paper](Prefix.pdf) · [LaTeX](Prefix.tex) · [Lean conclusions](Limits.lean) · [Replay log](replay.txt) · [Resolved question](https://github.com/0thernes/erdos-142-atlas/issues/8)

Write $r(n)=r_3(n)$ for the finite maximum on $[0,n)$ and $A(n)$ for the number of points of $A$ below $n$. A single optimizer on $[0,9m)$ supplies the new points in $[2m,3m)$ and $[6m,11m)$. The two groups can interact, but all their points come from one translate of a progression-free set.

| Result | Evidence | What remains |
|---|---|---|
| For one infinite free set the ordinary liminf is at least $1/4$. For every positive $\varepsilon$, the lengths below $4/15-\varepsilon$ have logarithmic density zero for that same set. | **proof-checked** construction and rational quarter estimate in `Burst.quarter`. **derived** logarithmic estimate in Theorem 1 using Behrend. | An infinite exceptional sequence can affect the ordinary liminf. |
| If $100r(9m)\ge899r(m)$ eventually, some infinite free set satisfies $800A(n)\ge203r(n)$ eventually. | **proof-checked** in `Burst.conditional`. | The hypothesis has not been established. |
| The same conclusion follows if $3200r(2m)\ge6399r(m)$ eventually. | **proof-checked** in `Burst.dyadic`. | The all-length doubling limit in [Atlas issue 9](https://github.com/0thernes/erdos-142-atlas/issues/9) for triples would suffice. |

The first statement uses a decision rule whose tolerance tends to zero. The conditional result uses a fixed tolerance. The two conclusions can involve different sets.

**SP-46 · issue · proof-checked.** The later [strict quarter proof](../strict_quarter/README.md) establishes a smaller unconditional gain at every prefix. The $203/800$ estimate above remains conditional. The [released paper](https://github.com/0thernes/erdos-142-atlas/releases/tag/paired-prefixes-translated-gaps-v1.0.0) records the state on 17 December. Full divergence at a prescribed adjacent index and the fixed-length equivalent remain open.

## Reproduction

Run the following in the study directory with Python 3.9 or later, Lean 4.35.0 and Tectonic on PATH. The proof uses the Lean standard library. The optional environment variable `LEAN_EXE` selects a particular Lean executable.

```text
python -B replay.py
tectonic Prefix.tex
```

The script rebuilds five modules in a fresh directory with warnings as errors. It checks 14 printed dependency lists against the standard logical foundations. The dependency file [Uniform.lean](https://github.com/0thernes/erdos-142-atlas/blob/8498bff6216052112e8fa0d1671a5a2851ab3dda/lab/prefix_profiles/Uniform.lean) is included unchanged for portability. [Burst.lean](Burst.lean) proves the geometry, [Cuts.lean](Cuts.lean) treats internal cuts and [Infinite.lean](Infinite.lean) takes the nested union.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted and unrefereed. No priority claim.
