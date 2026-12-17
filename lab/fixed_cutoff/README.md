# Fixed steps and long arithmetic progressions

[Paper](FixedCutoff.pdf) · [TeX source](FixedCutoff.tex) · [Lean proof](FixedCutoff.lean) · [Independent enumeration](probe.py) · [Verification record](verification.txt)

**17 December 2026 · bounded-difference variant · proof-checked integer estimates.**
Erdős #142 remains open. This manuscript is unrefereed. Priority is unverified.

In a word of length N forbid occupied k-term progressions of every step
from 1 through D. Let q be the largest integer at most k coprime to all
those steps. Choose R between 1 and D so that every integer strictly
above q through k has a divisor between 2 and R.

If **(R + 2)(k − q + t) ≤ k** for an integer t ≥ 0, the limiting maximum
density is **1 − 1/q**. For t positive the periodic maximizing words
all have equally spaced holes. For example, k = 15 and 3 ≤ D ≤ 12
give density 12/13 with R = 3 and t = 1. Every fixed D qualifies with
t = 1 once k ≥ (D + 2) lcm(1,…,D). This is a sufficient threshold.

The argument uses an interior collision of hole residues modulo a divisor
of a long gap. Between the two flanking holes the span can then be at
most d k. A maximum of two consecutive adjusted hole positions lets
the proof switch divisors without assuming a pattern of gaps.

| Evidence | Status and scope |
|---|---|
| `finiteWords`, `extension` | proof-checked uniform upper and lower inequalities on finite Boolean words |
| `periodic`, `rigidity`, `eventual` | proof-checked cost of long gaps, equality and threshold |
| `fifteen`, `outside` | proof-checked parameters for length 15 and counterexample outside the criterion at length 10 |
| Formula for the real limiting density | derived by maximizing the finite inequalities and taking the limit in the paper |
| [Probe](probe.py) | verified finite test of periodic words up to period 15, anchored at a hole. Each case is a word, length k and cutoff D. Rotations can give different cases. |

The [earlier Atlas module](../../lean/CutoffUniversalCompositeLaws.lean)
supplies the modular proof pattern and the length-10 example.
[Raff and Zeilberger](https://arxiv.org/abs/0907.2831v2) established
rationality for fixed k and D. The [exceptional cutoffs study](../exceptional_cutoffs/)
examines growing D with fixed k.

## Replay

Use Lean 4.35.0 with its bundled Std library, Python 3.10 or newer with
assertions enabled and Tectonic for the optional typesetting step.
From this directory run

```text
lean -j1 -DwarningAsError=true FixedCutoff.lean
python -B probe.py
tectonic FixedCutoff.tex
```

The ten axiom reports use subsets of propext, Classical.choice and
Quot.sound. The independent test compares the period and gap penalties
with the integer bound. It also checks the period-23 witness at steps
1 through 3 and its failure at step 4. See the [record](verification.txt)
for expected counts.
