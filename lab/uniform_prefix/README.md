# One infinite set for all finite progression-free optima

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Preprint](Paper.pdf) · [LaTeX](Paper.tex) · [Main Lean theorem](UniformPrefix.lean) · [Kernel replay](axioms.txt) · [Finite checks](finite.txt) · [Study identifiers](IDENTIFIERS.md)

**12 December 2026 · Unrefereed research.** For an interval of length $N$, write $r_k(N)$ for the largest size of a set containing no nonconstant arithmetic progression of $k$ terms. A single infinite set must keep each earlier choice as $N$ grows. How much does that cost?

## What one set can achieve

**UP1 · gap · proof-checked.** For each $k\ge6$ there is one infinite $k$-free set $A$ such that for every prime $5\le p<k$, putting $P=p-1$,

$$
1-\frac{|A\cap [0,N)|}{r_k(N)}\le\frac4P+\frac8{P^2}
\qquad (N\ge1).
$$

At powers of two the upper bound is $2/P$. The estimate for general $N$ is informative when $p\ge7$. For example, at $k=102$ take $p=101$. One infinite set then attains at least 95.92% of the true optimum at every length. The proof [moves each cut to a shorter block](Tracking.lean), preventing an error proportional to the full length when a new block has barely begun.

**UP2 · gap · proof-checked.** When $k=6t+3$ with $t\ge1$, the best possible worst relative loss on the two prefixes $2k-1$ and $3k-1$ is exactly $1/(3k-4)$. [Two exact maxima and the obstruction](Obstruction.lean) · [Attaining finite witness](Attain.lean). The extension to an infinite set is proved on paper.

| Forbidden length | Short prefix | Short maximum | Longer prefix | Longer maximum | Best longer count if the short maximum is kept |
|---:|---:|---:|---:|---:|---:|
| 9 | 17 | 16 | 26 | 23 | 22 |
| 15 | 29 | 28 | 44 | 41 | 40 |
| 21 | 41 | 40 | 62 | 59 | 58 |

**UP3 · gap · derived.** Let $D_k$ be the infimum over infinite $k$-free sets of their worst relative loss over every positive prefix. Using the prime number theorem,

$$
\frac13\le\limsup_{k\to\infty} kD_k\le4.
$$

For sets with the prescribed dyadic gaps the leading upper constant four is optimal. [Sharp.lean](Sharp.lean) verifies the finite comparison. The paper uses Behrend's lower bound for the limiting argument. The obstruction at two early prefixes does not bound the loss at arbitrarily late prefixes. The sharp unrestricted constant, the optimal liminf for triples and the fixed-$k$ equivalent in [Erdős #142](https://www.erdosproblems.com/142) are open here.

## Reproduce

Use Python 3.10 or newer with Lean 4.35.0 and its accompanying leanchecker. The nine modules use the standard library. Run the first command in this directory and the second in a copy if the distributed PDF bytes should be preserved.

~~~sh
python -B replay.py
tectonic Paper.tex
~~~

The [runner](replay.py) checks the independent [integer enumeration](check.py), rebuilds each source with warnings as errors in an empty temporary directory, runs leanchecker on each module and compares the printed dependency reports. Allowed foundational dependencies are propext, Classical.choice and Quot.sound. The scripts use no search results as Lean premises. This package is separate from the legacy proof counts in either repository.

The [three-term prefix study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/c3a1a45/lab/prefix_profiles) motivated this question. Growth.lean and Mesh.lean are reused from [the prime comparison study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/903a284/lab/scale_growth). [The earlier dyadic study](https://github.com/0thernes/erdos-142-atlas/tree/b88571a/lab/dyadic_regularity) controls the variation of the finite maxima at typical scales. This paper instead selects a single nested sequence of witnesses. ChatGPT and Codex agents assisted with the research, formal proofs, tests and manuscript. Priority and independent peer review are unestablished.
