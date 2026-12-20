# The sharp deletion factor for triples

## Counting v1.3.0 · Unmatched triples · 20 December 2026

[Supplement](Unmatched.pdf) · [LaTeX](Unmatched.tex) · [Exact checks](unmatched-checks.txt) · [Lean transcript](unmatched-replay.txt) · [Open formalization](https://github.com/0thernes/erdos-142-atlas/issues/19)

**Proof-checked.** Suppose each point belongs to at most two triples. Pair intersecting triples, maximizing the number $b$ of pairs and then the number sharing two points. Let $u$ count the unpaired triples. The proof [removes unpaired triples](Unmatched.lean), [computes each second moment](BiasedPair.lean) and [counts the original independent subsets](Residual.lean). Writing $I$ for the count on $v$ points gives

$$
(I/2^v)^2 \le (7/8)^{2u}\prod_{e\in M} H_e .
$$

The table in the supplement assigns a moment $H_e$ and a charge $c_e$ to each pair using its intersection size and the number of points shared with unmatched triples on each side. [Credit.lean](Credit.lean) proves the sharp deletion bound below if $\sum_e c_e\le4b$. This implication does not assume `StageExists`. The product inequality needs no charge budget.

**Computer-assisted examples.** The [enumerator](verify_unmatched.py) checks all 13 ordered rows and every subset of three integer hosts. The ten-point host has 581 independent subsets and costs 5 of 8. The eight-point equality example has 152 and costs 10 of 8. It shows why this sufficient condition cannot settle the full theorem. The general decomposition and equality classification remain paper-only.

## Original study · Counting v1.2.0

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

### Clean replay of the published ZIP · 20 December 2026

**Verified.** Starting with the [Counting v1.3.0 archive](https://github.com/0thernes/erdos-142-atlas/releases/download/counting-v1.3.0/Erdos-142-Counting-v1.3.0.zip) and no study object files, a single run compiled all 16 Lean modules with warnings treated as errors and replayed each with leanchecker. The [complete transcript](full-replay.txt) contains 51 explicit axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` occur in those reports. The [run record](replay-record.json) includes the ZIP digest, source hashes, Lean version and [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Mathlib and its dependencies were prebuilt. The earlier [supplement log](unmatched-replay.txt) records the four-module run.

**Reading the formal statement.** In `Credit.sharp_count` the Lean parameter `t` is a lower bound on the paper's transversal number $\tau$, while `m` is a lower bound on the paper's deletion distance $t$. The theorem requires the degree bound, preferred matching and charge budget. The general result in `Accounting.lean` still requires `StageExists`. Kernel replay verifies these implications with their stated hypotheses.

**Manuscripts.** Rebuilding both sources with Tectonic 0.17.0 in cached mode reproduced the extracted text, links and 100 dpi pixel samples of all nine published pages. The [comparison](paper-rebuild.json) includes hashes for each page, source and PDF. PDF bytes may differ across builds.

### Check the records in this checkout

With Python 3.10 or later, run `python -B audit_replay.py`. It compares all 16 source hashes, checks the recorded statements and dependencies, reruns the exact rational tests and rejects six damaged transcripts. This is a consistency test. The released ZIP predates these additional records. To perform an independent kernel replay, use the commands below. Save fresh output from `replay.py` to a UTF-8 file and pass it to `python -B audit_replay.py --log path/to/output.txt` to compare the results. A matching log alone cannot establish who ran the compiler.

### Rebuild the proofs and papers

Keep the sibling studies [entropy_e1](../entropy_e1) and [entropy_distance](../entropy_distance). From this directory use Python 3.10 or later, Lean 4.35.0 and matching Mathlib, with Lean and leanchecker on PATH and the built dependency directories on LEAN_PATH.

```text
python -B check_blocks.py
python -B check_blocks.py --table
python -B verify_unmatched.py
python -B replay.py
tectonic Sharp.tex
tectonic Unmatched.tex
```

The independent Python program checks 45 single-link and six double-link cases with fractions and enumerates all 256 subsets of the witness. It includes the slightly relaxed output probabilities used in the paper. The Lean runner compiles each source in a fresh directory and invokes leanchecker on each module. The earlier [interval scan](../entropy_distance/verify.py) is separate finite evidence.
