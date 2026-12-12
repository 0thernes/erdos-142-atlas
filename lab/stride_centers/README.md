# Exposed coefficients and local limits for progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Paper](Exposed.pdf) · [LaTeX](Exposed.tex) · [Finite Lean theorem](Center.lean) · [Replay](replay.py) · [Dependency report](axioms.txt) · [Exact evidence](evidence.json) · [Findings](FINDINGS.tsv) · [Review of all 21 topics](CAMPAIGN.md)

For fixed progression length $h$, let $t_j$ count the allowed subsets of size $j$ and $r$ be their maximum size. A center $k$ is exposed when

$$t_k^{j-i}>t_i^{j-k}t_j^{k-i}\quad\text{for every }0\le i<k<j\le r.$$

This means some positive choice of activity makes $k$ the unique most probable size. It tests unequal endpoint distances as well as every symmetric stride. The [earlier paper](../adjacent_coefficients/README.md) bounded the largest failing stride. Here we count centers that fail any of these comparisons.

| Evidence | Result | Boundary |
|---|---|---|
| proof-checked | Under the explicit finite certificate, at most $(64h+12)B$ centers fail. Lean derives the drop bound, controls all intervals and proves the global comparison. | The certificate supplies leaf incidences, per-set blocking, a two-sided extension estimate and early binomial comparisons. |
| paper-only | For fixed $h\ge3$, at logarithmic density one in lengths and jump ranks the exceptional count is $O_h(r(\log\log n)^2/\sqrt{\log n})$. | The written argument constructs the partition, verifies the inputs and averages the scale errors. |
| proof-checked | The rational-activity variance inequality includes a lower-tail error. Complete multipartite coefficient rows have distinct failure thresholds of 16, 24 and 28 pairs at center 3. | See [Variance](Variance.lean) and [Examples](Examples.lean). Interpreting the coefficient formula on graphs is a counting argument. |
| paper-only | Sharp upper point-mass and lower variance estimates hold uniformly for activities in compact positive intervals at typical lengths. A local Gaussian limit holds for almost every fixed activity at typical lengths. | The local limit at exactly activity 1 is open here. The center in the limit is a mode or the mean. |
| computer-assisted | Of 53,295 chords through $n=80$ for triples, nine fail strictness, at six centers. All six also have a unit failure. | This reuses [recorded rows](../interval_shape/Rows.lean). See [their enumeration scope](../interval_shape/README.md). |

This is an unrefereed research manuscript. It gives no all-length asymptotic formula for $r_h(n)$, proof of universal unimodality, priority claim or resolution of [Erdős #142](https://www.erdosproblems.com/142). OpenAI Codex assisted with derivation, formalization, checks and drafting.

## Reproduction

Use Python 3.9 or later, the Lean toolchain in [lean-toolchain](lean-toolchain) via Elan, and Tectonic or pdfLaTeX. All Lean imports use Init or local files. Run in this directory.

```sh
python -B replay.py
python -B verify.py
tectonic Exposed.tex
```

The first command compiles the twelve modules and a single-file edition in a clean temporary directory. It compares the 46 named dependency reports with the recorded lists. To keep a verified standalone file, supply an unused path with `python -B replay.py --bundle Standalone.lean`. No custom axioms or unchecked computation are needed. The second command requires the SHA-256 pinned row file. Use `--rows PATH` if the sibling folder is elsewhere. It also exhausts 17,408 small hypergraphs at three query depths and checks both mixture inequalities. All counts and comparisons are exact. PDF metadata can vary by build.

## How the proof fits together

1. [Leaf](Leaf.lean) counts predecessor incidences. [Mixture](Mixture.lean) combines leaves without dividing by empty levels. [Down](Down.lean) bounds the total effect of blocked sites on a single step.
2. [Maximal](Maximal.lean), [Stride](Stride.lean) and [Variation](Variation.lean) control increases of the shifted extension counts. [Prefix](Prefix.lean) handles the initial segment. [Exposed](Exposed.lean) rules out every chord at a light center away from that segment.
3. [Local](Local.lean) controls changes on all intervals through a typical index. [Variance](Variance.lean) obtains the covariance inequality from integer tilted weights. [Center](Center.lean) connects these statements to a single certificate. Its four exports are the main finite results.

The manuscript is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The external row file retains its original OEIS attribution and CC BY-SA 4.0 terms.
