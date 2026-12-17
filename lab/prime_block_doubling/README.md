# Uniform doubling by separated prime blocks

**Version 1.0.0 · 17 December 2026**
Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](PrimeBlocks.pdf) · [LaTeX](PrimeBlocks.tex) · [Lean](PrimeBlocks.lean) · [Replay](check_prime_blocks.py) · [SP-34](../SP34.md)

How much does doubling an interval increase the size of its largest progression-free set? Write $r_k(N)$ for the largest number of integers one can select in $[0,N)$ while avoiding $k$ terms in arithmetic progression with positive step. Each bound below applies to every positive integer $N$. Take the strongest applicable row.

| Range | Lower bound for $r_k(2N)/r_k(N)$ | Evidence |
|---|---|---|
| $k\ge6$ | $(1+\sqrt5)/2$ | **proof-checked** · `golden` proves the squared integer inequality |
| $k\ge7$ | $5/3$ | **proof-checked** · `seven` |
| $k\ge8$ | $12/7$ | **proof-checked** · `eight` |
| Prime $p\le k-1$ | $2-2/p$ | **proof-checked** · `onePrime`, with $c=p-1$ |
| Prime $p=k\ge3$ | $2-2/(p-1)$ | **proof-checked** · `onePrime`, with $c=p-2$ |
| $k\ge9$ | $2-2/(k-5)$ | **derived** · `threePrimes` plus [Helfgott](https://arxiv.org/abs/1312.7748) |

For the last row Lean checks the implication from a representation of $k-3$ or $k-2$ by three primes. The theorem `uniform` explicitly assumes the ternary Goldbach theorem. Its number-theoretic proof is external. The estimate improves on $12/7$ for $k>12$. Paired with the upper obstruction at $N=\lceil k/2\rceil$, it places the infimum over $N$ within $12/((k-5)(k+1))$ of that ceiling. See the [previous binary-tree proof](../uniform_doubling_k/README.md) for the first-order comparison.

The first row uses a separate induction. Put $q=\lfloor N/3\rfloor$. Across a gap of length $q$, a progression has step at least $q+1$. At most three terms fit in a block of length $N$ and two in a block of length $N-q$. This lets the proof reuse the doubling inequality at the shorter scale $q$.

## Reproduce the checks

With Python 3.10 or later, elan and Lean 4.35.0 installed, run from the repository root

~~~sh
python -B lab/prime_block_doubling/check_prime_blocks.py
~~~

The script checks 130 small pairs by exhaustive subset search and 248 prime representations by finite enumeration. It then authenticates the [existing Lean dependency](../uniform_variation/UniformVariation.lean), compiles both modules in a temporary directory with warnings treated as errors, checks eight dependency reports and invokes `leanchecker` on both modules. The script also works with the dependency next to the proof in the standalone package. A clean run needs no Mathlib checkout.

## Scope

**Gap · priority unverified.** Exact optimality at six and the second-order coefficient as $k$ grows remain undetermined here. There is no improvement for triples in this argument. [Erdős #142](https://www.erdosproblems.com/142) asks for a fixed-$k$ asymptotic and remains open. AI-assisted preprint without independent peer review.
