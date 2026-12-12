# Sharp density variation for progression-free sets as the progression length grows

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Revised paper](GrowthII.pdf) · [LaTeX](GrowthII.tex) · [Companion section](Adjacent.tex) · [Lean statements](Sharp.lean) · [Replay instructions](BUILD.md) · [Printed dependencies](axioms.txt)

## What is proved

**Proof-checked · problem · 12 December 2026.** Let $r_k(n)$ be the maximum size of a subset of $n$ consecutive integers containing no nonconstant arithmetic progression of length $k$. Write $\delta_k(n)=r_k(n)/n$. For every fixed real $C>1$,

$$
\lim_{k\to\infty} k\sup_{N,X\ge1,\ X\le CN}
\left(\frac{\delta_k(N)}{\delta_k(X)}-1\right)=1.
$$

For doubling, with the same $k$ at both lengths,

$$
\lim_{k\to\infty} k\sup_{n\ge1}
\left(1-\frac{r_k(2n)}{2r_k(n)}\right)=1,
\qquad
\inf_{n\ge1}\frac{r_k(2n)}{r_k(n)}
=2-\frac{2}{k}+o(1/k).
$$

All interval lengths are positive integers. The lower witnesses are the pair $N=k-1,X=k$ and the doubling of $n=\lceil k/2\rceil$. The main difficulty is the upper bound simultaneously over all lengths. Two prime moduli give a fine enough choice of block sizes. The last block can be incomplete.

## How the proof fits together

| File | Role |
| --- | --- |
| [Growth.lean](../scale_growth/Growth.lean) | Actual maximum, cyclic lifting and lower witnesses |
| [Mesh.lean](../scale_growth/Mesh.lean) | Two-prime comparison, including partial blocks, and the estimate under `Supply` |
| [Intervals.lean](Intervals.lean) | Derives `Supply` from eventual primes in intervals $(dy,(d+1)y]$ for each fixed positive integer $d$ |
| [Deliver.lean](Deliver.lean) | Proves the interval hypothesis from [the PNT+ formalization](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/a4fb6989b07e9c76b511807ae93e33e25b820e9b/PrimeNumberTheoremAnd/Consequences.lean) |
| [Limits.lean](Limits.lean) | Real suprema and infimum, nonemptiness, boundedness, positive denominators and limit arguments |
| [Sharp.lean](Sharp.lean) | Discharges the prime hypothesis in `sharp_windows`, `sharp_doubling` and `sharp_infimum` |

The [earlier paper](../scale_growth/Growth.pdf) left the prime input and real limits on paper. This revision supplies those proofs in Lean 4.35.0. The original [audit of angles 8–28](../scale_growth/ROADMAP_08_28.md) records what was known at its pinned revisions.

The [replay script](replay.py) checks dependency versions, builds the relevant sources and audits the five central axiom reports. The pinned upstream Wiener file has two admitted auxiliary statements, `prelim_decay_2` and `prelim_decay_3`. Neither contributes to the prime theorem or the conclusions here. The [reports](axioms.txt) contain only propositional extensionality, classical choice and quotient soundness. The original standalone checks and the additional Mathlib build are separate.

**Open · gap.** The limit here varies $k$. At a fixed $k$, even convergence of the doubling ratio to two remains open in this study. The adjacent-ratio section retains its [original proof scope](../scale_growth/README.md). The [five-block study](../five_blocks/README.md) gives uniform positive growth at fixed lengths. None of these statements settles the asymptotic formula in [Erdős #142](https://www.erdosproblems.com/142).

AI assistance was used for mathematics, formalization, testing and writing. This research preprint makes no claim of priority or peer review.
