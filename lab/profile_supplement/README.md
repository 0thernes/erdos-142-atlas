# The least future gap between adjacent progression-free maxima

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Supplement (PDF)](Supplement.pdf) · [LaTeX](Supplement.tex) · [Lean transcript](verification.txt) · [SHA-256 and content identifiers](IDENTIFIERS.txt)

This verification supplement connects the [joint profiles preprint](https://doi.org/10.5281/zenodo.25120777) with the separate [SP-35 argument](../adjacent_persistence/README.md). It was written after the preprint was deposited. Its source is identified by the Git revision and content identifiers. The [version DOI](https://doi.org/10.5281/zenodo.25120777) and [concept DOI](https://doi.org/10.5281/zenodo.25120776) refer to the original preprint.

## Pointwise comparison

Let $r_k(n)$ be the maximal size of a $k$-term progression-free set in an interval of $n$ integers. For each fixed $k\ge3$ define the smallest gap from length $n$ onward by

$$
M_k(n)=\min_{N\ge n}\big(r_{k+1}(N)-r_k(N)\big).
$$

**Proof-checked.** For every $n\ge1$,

$$
r_k(n)\le r_{k+1}(n)-M_k(n)\le r_k(2n-1)\le2r_k(n).
$$

Consequently $r_k(n)/r_{k+1}(n)$ tends to zero on a set precisely when $M_k(n)/r_{k+1}(n)$ tends to one there. The lower bound uses the competitor $N=n$. The upper bound extends the SP-35 buffered transfer to $n\le N<2n-1$ by monotonicity.

**Derived.** For one fixed $3\le j\le4096$ and some $c>0$, there are arbitrarily late power intervals of witnesses $n$ for which every $N\ge n$ satisfies

$$
r_{j+1}(N)-r_j(N)\ \ge\ \big(1-2\exp(-c(\log n)^{1/12})\big)r_{j+1}(n).
$$

The right side uses the witness length $n$. This yields divergence of the gap on all lengths for that same index. It leaves the full ratio limit and Erdős #142 open. SP-35 already derives existence of an index with divergence. The contribution here is a two-sided comparison and formal connection to the fixed indices selected in the profile theorem.

## Replay

Run `python -B replay.py` from this directory with Python 3.10 or newer and elan with Lean 4.35.0. The script uses sibling sources from [adjacent_windows](../adjacent_windows/Windows.lean), [adjacent_persistence](../adjacent_persistence/Gap.lean) and [power_profiles](../power_profiles/README.md).

* [Representation.lean](Representation.lean) proves that list and Boolean-prefix optima agree for every interval.
* [Future.lean](Future.lean) constructs the minimum and proves the comparison and integer certificates.
* [CommonGap.lean](CommonGap.lean) selects one fixed index per input band and derives permanent divergence from explicit integer endpoint hypotheses.
* [Frequency.lean](Frequency.lean) proves the recurrent fixed-label and rational frequency steps of the original paper. The normalized count bound has an additive error independent of the cutoff.

All eleven modules are rebuilt with warnings as errors and checked with `leanchecker`. Finite tests cover transfers through 18 sites and all qualifying three-label schedules of length five. The real-variable estimates and the passage from frequency to weighted density are paper arguments. This AI-assisted supplement is unrefereed. No priority claim is made.
