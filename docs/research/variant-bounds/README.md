# When is the progression-free defect positive?

[Two-page correction](Threshold.pdf) · [LaTeX source](Threshold.tex) · [Lean proof](Threshold.lean) · [Replay](replay.py)

For $k\ge2$ and $N\ge1$, the extremal size $r_k(N)$ on $\{1,\ldots,N\}$ satisfies

$$1\le r_k(N)\le N,\qquad \log(N/r_k(N))>0\quad\Longleftrightarrow\quad k\le N.$$

The [historical draft](https://github.com/0thernes/erdos-142-atlas/blob/3a25d2384a19d65ab5dbe3529eab4574aba89cd1/erdos142-opus-computation/lean_drafts/FV142Variants.lean#L19-L21) assumes $k\ge3$ and $N\ge3$ suffice. At $k=4$ and $N=3$ the whole interval is admissible, so $r_4(3)=3$. Taking a second logarithm would require evaluating $\log 0$. For fixed $k\ge3$ the correction excludes only a finite initial segment from the real-valued expression for the exponent of saving.

## What to check

The [bridge](../../../erdos142-opus-computation/lean_drafts/FV142BridgeB.lean) defines the extremal function and proves the equivalence with positive-step avoidance at $k\ge2$. The new file imports that bridge directly. Its four declarations are in namespace `ExactThree`.

| Declaration | Claim |
| --- | --- |
| `maxCard_lt_self_iff` | Strict saving holds exactly at $N\ge k$, including a check of the empty interval. |
| `one_le_maxCard` | A singleton gives a positive denominator at every $N\ge1$. |
| `defect_pos_iff` | The logarithmic defect is positive exactly at $N\ge k$ for $N\ge1$. |
| `four_three` | The counterexample has exact maximum size three. |

These results concern a finite domain condition. They do not evaluate a limiting exponent or solve Erdős #142. The separate [Grok proof of the three-term power-law exclusion](../../../grok-dossier/lean-ci/proofs/GrokFV142Variants.lean) addresses a different assertion. This correction preserves the historical draft and its proof obligations.

## Replay

Use the [Atlas Lake project](../../../grok-dossier/lean-ci/) and its committed manifest. The pins are Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Start at the Atlas root with elan and Python 3.12 available. The first run may fetch dependencies and the Mathlib cache.

```sh
cd grok-dossier/lean-ci
lake exe cache get
lake env python -B ../../docs/research/variant-bounds/replay.py
```

The runner checks the manifest’s Mathlib revision, the compiler version and the bridge source digest. It compiles both files in a fresh temporary directory with warnings as errors. It requires eleven bridge reports and all four correction reports, each with the exact named dependencies `propext`, `Classical.choice` and `Quot.sound`. Three negative controls must reject a missing declaration, a duplicate and an added `sorryAx`. A successful run checks the selected sources with the local Lean installation. It does not authenticate external cache files or supply an independent kernel replay.

Build the paper separately within this directory with `tectonic Threshold.tex`. This is an AI-assisted, unrefereed correction to the formal variants commentary. The paper cites the preserved revision and makes no novelty claim.
