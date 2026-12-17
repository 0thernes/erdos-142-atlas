# The sharp deletion factor for triples

[Manuscript](Sharp.pdf) · [LaTeX](Sharp.tex) · [Exact tests](check_blocks.py) · [Lean replay](replay.py) · [Question 16](https://github.com/0thernes/erdos-142-atlas/issues/16)

**Counting v1.2.0 · 17 December 2026 · Alexander Stephen Donahue**

Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). Unrefereed. Priority is unverified.

## What the manuscript proves

**Paper-only.** The answer to question 16 is **no**. Let $I$ count independent sets of a finite family of distinct triples on $v$ points. Write $\tau$ for the fewest points meeting all triples and $t$ for the fewest deletions leaving disjoint triples. Deleting a point discards each incident triple. The manuscript proves

$$
I\ \le\ 2^v(7/8)^\tau(304/343)^{t/2}.
$$

The factor per deletion is $\sqrt{304/343}\approx0.94143368$. The [earlier real bound](../entropy_distance/RealEndpoint.lean) gives $(2+\sqrt{22})/7\approx0.95577368$ and remains the exact threshold of its branching test. Here branching handles points of degree at least three. A maximum matching of the triples, chosen to favor pairs sharing two points, reduces the other cases to local comparisons and repeated Cauchy–Schwarz.

**Equality, paper-only.** Up to relabeling and disjoint union, the components are isolated points, isolated triples and the five triples below. Consecutive intersections, including the last with the first, have sizes $1,2,1,2,1$.

$$
(0,9,18),\quad (0,1,2),\quad (1,2,3),\quad (3,7,11),\quad (7,9,11).
$$

These are exactly the progressions in the eight displayed integers. The [Lean witness](../entropy_distance/CycleWitness.lean) checks $I=152$, $\tau=3$ and $t=2$. This forces the same sharp factor on integer hosts.

## What Lean checks

| Scope | Source | Status |
| --- | --- | --- |
| For maximum point degree two and a partition of the triples into $b$ intersecting pairs, $(I/2^v)^2\le(43/64)^b$ | [Perfect](Perfect.lean) | proof-checked under the stated combinatorial assumptions |
| Reduction from rank at most three to uniform triples of maximum point degree at most two | [HighDegree](HighDegree.lean) | proof-checked implication |
| Existence, matching exchanges, cardinality estimates and the reduction to a matched count | [Matching](Matching.lean), [CoverMatching](CoverMatching.lean) | proof-checked |
| Product inequality for variables occurring at most twice and integration of private sites | [Finner](Finner.lean), [Average](Average.lean) | proof-checked |
| Replacement of disjoint groups when specified zero events are dominated | [Masks](Masks.lean) | proof-checked |
| Rational local comparisons and ordinary second moments | [Ports](Ports.lean) | proof-checked |
| Multiplication of the local estimates and the final inequality given the decomposition | [Accounting](Accounting.lean) | proof-checked implication |

**Formal gap.** The theorem `E1.Accounting.independent_of_stage` takes `StageExists` as an explicit hypothesis. The paper constructs the data by classifying unmatched nodes, eliminating exceptional pieces and identifying the ordinary factors. Lean still needs the general construction, including `extract`, `ports` and `rows`. The equality classification also remains paper-only. Checking the axiom list of the implication cannot discharge its hypothesis.

## Consequences and limits

For the [all-length comparison](../entropy_distance/distance.pdf), the weight on the best host of maximum degree one increases from about 0.06126 to 0.08009. This helps when that host estimate is smaller than the cover-based estimate. The penalty vanishes on a disjoint family. The all-length ratio $\log_2 I_k(N)/r_k(N)\to1$ and the asymptotic formula for $r_k(N)$ in [Erdős #142](https://www.erdosproblems.com/142) remain open.

## Reproduce the evidence

Keep the sibling studies [entropy_e1](../entropy_e1) and [entropy_distance](../entropy_distance). From this directory use Python 3.10 or later, Lean 4.35.0 and matching Mathlib, with Lean and leanchecker on PATH and the built dependency directories on LEAN_PATH.

```text
python -B check_blocks.py
python -B check_blocks.py --table
python -B replay.py
tectonic Sharp.tex
```

The independent Python program checks 45 single-link and six double-link cases with fractions and enumerates all 256 subsets of the witness. It includes the slightly relaxed output probabilities used in the paper. The Lean runner compiles each source in a fresh directory and invokes leanchecker on each module. The earlier [interval scan](../entropy_distance/verify.py) is separate finite evidence.
