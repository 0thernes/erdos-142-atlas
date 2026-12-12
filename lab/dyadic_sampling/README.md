# Sharp dyadic sampling of logarithmic deficits for progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

Research note · 12 December 2026 · Unrefereed · Priority unverified

[Paper](Sampling.pdf) · [LaTeX](Sampling.tex) · [Standalone Lean source](Sampling.lean) · [Axiom reports](axioms.txt) · [Exact checks](certificate.py) · [Roadmap update](roadmap-update.md)

## What the sampled values tell us

Let $r_3(N)$ be the maximum size of a subset of an interval of length $N$ that contains no nontrivial three-term arithmetic progression. Put

$$
G(N)=\frac{\ln(N/r_3(N))}{\sqrt{\log_2 N}},\quad
L=\limsup_{N\to\infty}G(N),\quad L_b=\limsup_{j\to\infty}G(2^{b2^j}).
$$

**Proof-checked.** For every positive integer $b$ the standalone theorem **IntervalSampling.repeated_squaring** gives

$$
\sqrt T\, L\le L_b\le L,\qquad
0.7507322285142 < \sqrt T < 0.7507322285143.
$$

For example, starting at 2 and repeatedly squaring gives 2, 4, 16, 256, 65536 and so on. If $G$ tends to zero on just this sequence, it tends to zero over **all** integer lengths. A positive limsup would be detectable on every such sequence. The proof uses Mathlib’s actual interval extremum, rothNumberNat.

**Open.** Whether $L$ is positive is still unknown. The factor above compares two limsups. It gives no numerical improvement to the [Behrend constant](https://teorth.github.io/optimizationproblems/constants/4c.html), which is $L/\ln 2$. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula for $r_k(N)$.

## Where the constant comes from

Scan binary lengths $2^{-j}$ for $j=1,2,\ldots$. Take a length if its square-root cost keeps the total strictly below 1. The accepted positions start at 1, 4, 10, 13, 22, 27, 32, 36 and 40. The supremum of their partial sums of **lengths** is $T$. The script [certificate.py](certificate.py) generates [256 exact decisions](certificate.json), verifies ten finite covers and checks integer covering costs independently by dynamic programming through 4096.

| Claim | Evidence | Scope |
|---|---|---|
| Overall and sampled limsups, equivalence at zero, rational enclosure | IntervalSampling.repeated_squaring | proof-checked for triples, no outside boundedness hypothesis |
| Optimal universal factor | IntervalSampling.exact_factor and DyadicGreedy.sharp_example | proof-checked for nonnegative nondecreasing subadditive sequences. Sharpness for the actual maximum is open |
| Finite obstruction to a large peak away from phase $T$ | Sharp.localization | proof-checked at each finite depth |
| Simultaneous peaks at the retained offsets if equality holds | Corollary 4.4 | paper-only, conditional on positive equality |
| Integer models with arbitrary exact prefixes and the full padded product, with and without regular variation | Section 5 | paper-only, abstract models |
| Extension to fixed $k>3$ | Lemma 2.1 and Theorem 1.1 | paper-only |

The numerical enclosure also follows in Lean from the 44-digit prefix. No numeric script supplies a premise to the kernel. The example for sharpness in Lean uses discrete pieces of lengths $b2^j$ with $j\ge0$. Section 5 uses the corresponding cover on positive real lengths for the additional model arguments.

## Reproduce

Python 3.9 or newer suffices for the finite checks. For the full proof use elan with Lean 4.35.0 and a compiled Mathlib checkout at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory, using a sibling dependency checkout, run

~~~sh
python -B replay.py --finite
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.Tactic.LinearCombination Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring)
python -B replay.py --mathlib ../mathlib4
tectonic Sampling.tex
~~~

The runner checks the [SHA-256 inventory](SHA256SUMS) and [intrinsic content identifiers](SWHIDS.txt). It re-elaborates one source in a temporary directory with warnings promoted to errors, then checks 72 named dependency reports against the saved transcript. The only permitted axioms are propext, Classical.choice and Quot.sound. The replay assumes a trusted Lean installation and matching compiled library dependencies. The finite mode skips Lean. Recompiling the PDF can change its metadata and hash, so do that in a separate copy if preserving the distributed bytes.

This directory is separate from the repositories’ release theorem counts. The identifiers are computed from the exact files under the [SWHID specification](https://www.swhid.org/specification/v1.2/). They do not certify archive ingestion. No DOI is claimed for this note.
