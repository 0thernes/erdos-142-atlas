# Sharp density variation for progression-free sets as the progression length grows

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Paper](Growth.pdf) · [LaTeX](Growth.tex) · [Companion section](Adjacent.tex) · [Lean proof](Growth.lean) · [Roadmap items 8–28](ROADMAP_08_28.md)

## Sharp loss as the progression length grows

**Derived · problem · 12 December 2026.** Put $\delta_k(n)=r_k(n)/n$. For fixed $C>1$, the [paper](Growth.pdf) establishes

$$
\sup_{N,X\ge1,\ X\le CN}\left(\frac{\delta_k(N)}{\delta_k(X)}-1\right)\sim\frac1k,\qquad
\inf_{n\ge1}\frac{r_k(2n)}{r_k(n)}=2-\frac2k+o(1/k)
\qquad(k\to\infty).
$$

The supremum ranges over integer lengths and includes $N=k-1$, $X=k$. This pair already forces the leading constant one. At doubling, take $n=\lceil k/2\rceil$. The full short interval is admissible, while at least one of the doubled interval's sites must be lost.

**Proof-checked · gap.** For primes $q<p\le k$ and $0<X\le(p-q)N$, [Mesh.lean](Mesh.lean) proves

$$
(q-1)pXr_k(N)\le(pqN+(p-q)X)r_k(X).
$$

Replace blocks of relative length $1/p$ by blocks of relative length $1/q$ until their lengths sum to at least $N/X$. The excess is at most $(p-q)/(pq)$. A partial final block avoids integer rounding losses. The theorem `ScaleGrowth.compare` needs no assumption on the distribution of primes. The theorem `uniform_windows` proves the uniform estimate under the explicit prime hypothesis `Supply`. The paper derives that hypothesis from the prime number theorem and takes the limits. This leaves the fixed-$k$ asymptotic in [Erdős #142](https://www.erdosproblems.com/142) open.

## SP-34 and parallel results

The [companion proof](https://github.com/0thernes/erdos-142-frontier-dossier/tree/a582a1f60e68e3a707a20347ad1dcc90c844e20e/lab/uniform_doubling) removes the rounding thresholds below. It supplied the partial-block argument for the two-prime comparison. The [interval growth study](https://github.com/0thernes/erdos-142-atlas/tree/1e074cc720567a8f6304b9e83bd6b4cb2272246d/lab/interval_growth) proves the stronger uniform factor $160/137$ at doubling for all $k\ge3$ and $n\ge1$. The table records exactly what the separate full-block proof in this directory checks.

**Proof-checked · problem · 12 December 2026.** Let $r_k(n)$ be the maximum size of a subset of $n$ consecutive integers containing no nonconstant $k$-term arithmetic progression. The [original SP-34 question](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md#L975) and the historical entry E142-G-0601 ask whether the lower limit of the doubling ratio for triples exceeds one. It is at least $15/14$. The following bounds hold at every length in the indicated ranges.

| Progression length | Interval length | Lower bound for $r_k(2n)/r_k(n)$ | Lean declaration |
| --- | --- | --- | --- |
| $k\ge3$ | $n\ge221$ | $15/14$ | `ScaleGrowth.doubling` |
| $k\ge4$ | $n\ge8$ | $6/5$ | `ScaleGrowth.doubling_four` |
| $k\ge5$ | $n\ge68$ | $10/7$ | `ScaleGrowth.doubling_five` |

The proof uses three cyclic sets of sizes 2, 3 and 10 at moduli 3, 7 and 37. At length $2n$ each gives an independent construction by attaching its residues to every point of a shorter extremizer. The three shorter intervals together cover $n$ sites for $n\ge221$. Each of their maxima costs at most the long maximum divided by the corresponding set size. The sum of those fractions is $1/2+1/3+1/10=14/15$. At $n=220$ these particular intervals cover only 219 sites. This is a limitation of the cover.

**Proof-checked · gap.** The theorem `ScaleGrowth.dilation` gives $42r_k(n)\le41r_k(m)$ for $k\ge3$ whenever $525(n+2)\le271m$. Thus any fixed dilation strictly above $525/271$ gives an eventual gain of at least $42/41$.

## What changes as the progression length grows

**Proof-checked · gap.** For every odd prime $p\le k$ and all $n\ge1$, $(p+1)r_k(2n)\ge2(p-1)r_k(n)$. The proof includes intervals shorter than $p$. At $n=\lceil k/2\rceil$ the smaller interval can be full while at least one point must be lost in the larger one. Lean checks both statements.

**Derived.** Using Bertrand’s postulate on paper gives

$$
\frac1{k+1}\le\sup_{n\ge1}\left(1-\frac{r_k(2n)}{2r_k(n)}\right)\le\frac4{k+2}.
$$

In particular, the worst loss is of order $1/k$. The two intervals in the ratio always use the same progression length.

**Paper-only · gap.** The [adjacent-ratio argument](Adjacent.tex) strengthens the [earlier long-window result](https://github.com/0thernes/erdos-142-atlas/tree/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/lab/adjacent_windows). Under the stated endpoint estimates, either one fixed adjacent ratio is eventually exponentially small in its defect, or two fixed ratios become small simultaneously on a set of positive upper density weighted by $1/(n\log n)$. [Adjacent.lean](Adjacent.lean) checks the finite first-passage argument. The real asymptotic estimates and the selection of a subsequence are proved on paper.

**Open.** No bound here forces the ratio to tend to two. The identification of an explicit asymptotic equivalent in [Erdős #142](https://www.erdosproblems.com/142) remains open. No claim of priority or peer review is made. The proofs and text were developed with Codex assistance. The historical counts in the earlier Dossier apply to its original proof collection.

## Reproduce

Use Lean 4.35.0 and Python 3.10 or later in this directory. The verifier uses the standard library and creates a temporary build directory beside the sources.

~~~text
python verify.py
python verify_audit.py /path/to/erdos-142-atlas /path/to/erdos-142-frontier-dossier
tectonic Growth.tex
~~~

The first command checks 2,092 modular start and step pairs, 1,088 explicit lifts and four coverage thresholds. It then compiles all three Lean files with warnings treated as errors, checks the printed axiom reports and replays all three modules with `leanchecker`. Use `--lean PATH` for a particular Lean binary. The `--arithmetic-only` option skips formal verification.

The second command needs local Git objects for the two revisions named in the audit. It checks 21 consecutive items, 30 pinned evidence files and selected arithmetic, including the fair and biased sampling factors for item 26. The earlier 21 investigations include partial results, conditional arguments and refutations as well as proved finite claims. The third command needs both TeX files in this directory.
