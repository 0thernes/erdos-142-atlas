# Uniform dilation bounds for progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Paper](Doubling.pdf) · [LaTeX](Doubling.tex) · [Lean proof](Doubling.lean) · [Replay output](checks.txt) · [21-target research audit](coverage8-28.md)

## What the bound answers

Let $r_k(N)$ be the largest size of a subset of $N$ consecutive integers with no arithmetic progression of length $k$ and positive step. The Atlas [SP-34 question](https://github.com/0thernes/erdos-142-atlas/blob/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md#L975) asks whether the lower limit of $r_3(2N)/r_3(N)$ exceeds one.

**Yes.** For every $k\ge3$ and positive $N$, the ratio is at least $15/14$. In fact $777N\le391X$ suffices for $15r_k(N)\le14r_k(X)$. This answers the fixed dilation question recorded as E142-G-0601. The original wording about a Matuszewska index is a separate issue, E142-G-0030. The best constant, convergence to two and [Erdős #142](https://www.erdosproblems.com/142) remain open here.

## Seven finite bounds

Every row holds for all integer $N,X\ge0$. Apply the ratio statement only for $N>0$. Rows for different thresholds can apply together.

| Minimum k | Sufficient condition | Lower bound for $r_k(X)/r_k(N)$ | Lean theorem |
|---:|---|---:|---|
| 3 | 525 N ≤ 271 X | 42/41 | `near` |
| 3 | 777 N ≤ 391 X | 15/14 | `dilation` |
| 4 | 15 N ≤ 8 X | 6/5 | `dilation4` |
| 5 | 15 N ≤ 8 X | 4/3 | `dilation5` |
| 5 | 45 N ≤ 23 X | 10/7 | `growth5` |
| 7 | 35 N ≤ 19 X | 3/2 | `dilation7` |
| 7 | 91 N ≤ 46 X | 18/11 | `growth7` |

The proof uses digit sets with two properties. A surviving progression must have step divisible by the modulus. Every initial part of a digit set contains at least its proportional share. For $X=mq+j$ there are two cases. If the maximum stays constant at $q+1$, use that longer interval for free. If it increases, every optimum contains the final point. Lifting that point supplies at least $j/m$ of a full block. This gives a comparison without a rounding loss. The moduli 3, 7 and 37 cover $391/777$ of the interval at a total cost of $14/15$ of its maximum.

## Reproduce

Run from this directory with the [pinned toolchain](lean-toolchain) and Python 3.9 or later.

```sh
lean -DwarningAsError=true Doubling.lean
python -B verify.py
tectonic Doubling.tex
```

Lean constructs the extremum from interval subsets. It checks positivity, all seven integer bounds and the doubling specialization. The nine axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The ratio and limit-inferior conclusions follow by ordinary division. The paper also explains a cyclic rotation argument and the general summation lemma. Lean uses the explicit sets and the required finite instances. [Python](verify.py) independently checks nine cyclic sets, every prefix, short lifts and 2,076 comparisons using 4,194,304 subset tests. These small cases do not enter the proof.

## Provenance and scope

A parallel project proof, `ScaleGrowth.doubling` in `Growth.lean`, uses full blocks of moduli 3, 7 and 37 for $N\ge221$. The paper records the overlap and the related moduli 25 and 9. The present proof removes the lower threshold by controlling the last block. The 13-residue construction gives the last row above. This manuscript received AI assistance. No independent peer review, global priority or optimality is claimed.

The supplementary [research audit](coverage8-28.md) is pinned to earlier Git revisions. It distinguishes reused evidence, exact finite work, conditional conclusions and open questions for targets 8–28. The [findings](FINDINGS.tsv) record the change to SP-34.

The Lean source has intrinsic content identifier `swh:1:cnt:7d1896987919f9d46eb565a9c385e29677606b1e` with LF line endings. [SWHIDs](https://www.swhid.org/faq/) identify content independently of archival status. The [Dossier v2.1.2 DOI](https://doi.org/10.5281/zenodo.24851292) refers only to the earlier Dossier release.
