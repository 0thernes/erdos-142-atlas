# Adjacent ratios, persistent gaps and infinite progression-free prefixes

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub 0thernes](https://github.com/0thernes)

Study version 1.0.0 · 12 December 2026 · [Paper](PersistentGap.pdf) · [LaTeX](PersistentGap.tex) · [Standalone Lean](PersistentGap.lean) · [Axiom audit](axioms.txt) · [Exact checks](certificate.json) · [SHA-256](SHA256SUMS) · [Intrinsic identifiers](SWHIDS.txt)

Write $r_k(N)$ for the largest number of points that can be chosen from $[0,N)$ without a nonconstant arithmetic progression of length $k$. The asymptotic formula requested in [Erdős #142](https://www.erdosproblems.com/142) remains open.

## What the proof adds

**A link between SP-35 and SP-46.** If $r_{k+s}(N)-r_k(N)\le C$ at arbitrarily large lengths for fixed $k\ge3$ and $s\ge1$, one infinite $k$-free set $A$ satisfies the following bound at every integer $t\ge0$.

$$
|A\cap[0,t)|+C\ \ge\ r_{k+s}\left(\left\lceil\frac{st}{s+1}\right\rceil\right).
$$

In particular, either the gap between lengths three and four tends to infinity or some infinite three-free set tracks at least half of the finite maximum in the limit inferior. Which alternative holds is open. The [prefix study](../prefix_profiles/README.md) achieves a quarter without an assumption. The buffer of $\lfloor(L-1)/s\rfloor$ empty sites used in the proof is shortest possible for arbitrary admissible blocks. Optimal blocks might admit other constructions.

**A quantitative comparison with a delay.** Let $K=a+d$ with $a\ge3$, $d\ge1$. For each $L$ one index $a\le j<K$ works throughout the stated tail.

$$
d\big(r_{j+1}(N)-r_j(N)\big)\ \ge\ r_K(L)-r_a(2^d L)
\qquad\text{whenever }N\ge2^{K-1-j}L.
$$

For $a=3$ and $K=4097$ this gives one fixed index with a guaranteed fraction approaching $1/4094$ of $r_{4097}(L)$ at arbitrarily late witnesses. Its starting length may be as late as $2^{4093}L$. The [parallel SP-35 proof](../adjacent_persistence/README.md) obtains an earlier start and a smaller fraction. The identity of any such index remains open.

**Ratio criterion and lower construction.** An unbounded adjacent ratio is equivalent to arbitrarily late $L$ with the entire later gap at least $(1-\varepsilon)r_{k+1}(L)$ for every prescribed $\varepsilon>0$. The [related comparison](https://github.com/0thernes/erdos-142-frontier-dossier/tree/4f970d437f958778b02d3eefa665bd441f723370/lab/profile_supplement) also gives the key sandwich. The present file proves a Rankin-type lower bound at all sufficiently large lengths for every $k>4096$. The construction uses finite differences, averaging over admissible squared norms, padded digits, twelve degree reductions and an interval cover.

## Verification scope

| Lean declaration | What is checked |
| --- | --- |
| Splice.long_infinite, Splice.long_gap_or_profile | Simultaneous infinite prefix bounds and the alternative with divergence for each pair |
| Splice.sharp_buffer | Explicit failures for all smaller buffers |
| Splice.telescope, Splice.fixed_scale_bound | Finite chain and selection under an endpoint ratio hypothesis |
| Splice.tail_iff | Equivalence using integer tolerances and positive witness lengths |
| Rankin.at_length, Rankin.lower | Explicit finite lower estimate and eventual exponent $1/13$ without external estimates |
| Rankin.sp35 | One fixed index from 3 through 4096, assuming the published triple upper estimate with exponent $1/12$ |
| Splice.r_three_eq_rothNumberNat | Exact agreement with Mathlib's interval definition for triples |

The paper uses the [Kelley–Meka estimate as stated by Bloom and Sisask, Theorem 1](https://arxiv.org/pdf/2302.07211). The standalone Lean file makes this input explicit. The earlier two-input version Splice.sp35 is retained for comparison. [O’Bryant, Corollary 1](https://arxiv.org/pdf/0811.3057#page=2) supplies the classical long-progression bound. The paper's optional reduction to $k\le64$ uses [Raghavan, Theorem 1.4](https://arxiv.org/pdf/2603.27045v3#page=2). The file checks the integer statements underlying the limit reformulations in the text.

## Reproduce

Use Python 3.9 or newer, Elan with Lean 4.35.0, and a compiled, clean [Mathlib checkout at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). From this directory run

~~~text
python -B replay.py --finite
python -B replay.py --mathlib /path/to/mathlib4
tectonic PersistentGap.tex
~~~

The second command includes the first. It compiles a fresh copy with warnings as errors and compares all 57 audited declarations with the transcript. The allowed foundations are propext, Classical.choice and Quot.sound. The finite calculation checks 458,752 mask and forbidden-length pairs, 27,324 optimal prefix cases, 1,262 failures for shorter buffers, and three small digit constructions. None of the 79 short telescopes has positive right side. Those cases check arithmetic only.

Codex assisted in the mathematical research, implementation, tests and manuscript. No priority determination or peer review is claimed. The file identifiers are intrinsic content hashes. Archive availability is a separate question.
