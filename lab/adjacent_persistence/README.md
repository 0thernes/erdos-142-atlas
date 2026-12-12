# Persistent additive gaps between adjacent progression-free maxima

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Paper](Gaps.pdf) · [LaTeX](Gaps.tex) · [Lean replay](replay.txt) · [Finite checks](finite.txt) · [File identifiers](IDENTIFIERS.md)

**SP-35 · derived from published estimates.** There exists a single integer $3\le k\le4096$ such that $r_{k+1}(N)-r_k(N)$ tends to infinity through all positive integers $N$. For every prescribed unbounded set of witness lengths, one fixed index has arbitrarily late witnesses $L$ in that set for which the gap is at least $\lfloor r_{4097}(L)/2^{4095}\rfloor$ simultaneously at every $N\ge2L$. The index can depend on the prescribed set.

## What changes in the earlier argument

The [Opus research dossier](https://github.com/0thernes/erdos-142-atlas/tree/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/research_notes) gives the buffered construction in note 91, SP-06, and asks the existential question in SP-35. Note 26b, IU-G-017, flags bursts of increments. Restrict an optimal $k$-free set to a terminal interval of length $2L-1$. The loss can never exceed $r_k(2L-1)$. Subtracting this cost from the separated-block bound gives the following persistent certificate for $N\ge2L-1$.

$$
r_{k+1}(N)-r_k(N)\ge r_{k+1}(L)-r_k(2L-1)\ge r_{k+1}(L)-2r_k(L).
$$

The [earlier window result](https://github.com/0thernes/erdos-142-atlas/tree/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/lab/adjacent_windows) already supplies a viable endpoint range. The paper gives a direct finite chain and a recurrent index argument. It leaves both the identity of the index and the full multiplicative separation problem open. It gives no asymptotic equivalent for [Erdős #142](https://www.erdosproblems.com/142).

## Verification boundary

* [Gap](Gap.lean) defines finite maxima. [Selection](Selection.lean) proves the finite and recurrent selection steps. [Persistence](Persistence.lean) applies them to these maxima. These three modules use the Lean standard library.
* [Endpoint](Endpoint.lean) compares logarithmic powers. [Consequence](Consequence.lean) contains `Adjacent.sp35`. Its two explicit growth hypotheses are the [Kelley–Meka estimate](https://msp.org/ent/2023/2-1/ent-v2-n1-p02-p.pdf#page=4) and the weakening of [O’Bryant, Corollary 1](https://arxiv.org/pdf/0811.3057#page=2) at length 4097. Lean checks the deduction. The two published theorems are external inputs.
* [Enumeration](check.py) checks the interval construction and includes a failure after decreasing the buffer. The small actual cases did not meet the positive selection threshold. The synthetic vector test checks its arithmetic separately.

Using Python 3.10 or newer and a built, clean checkout of [Mathlib at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679), run the following commands from this directory. Use the actual Lean 4.35.0 binary. The Mathlib cache can be populated with `lake exe cache get` from its checkout.

```text
python -B check.py
python -B replay.py /path/to/mathlib4 --lean /path/to/lean
tectonic Gaps.tex
```

The replay compiles a fresh copy, checks the finite transcript and audits all 24 public theorem declarations. It allows only the standard foundational principles `propext`, `Classical.choice` and `Quot.sound`. Codex assisted substantially in the mathematical deduction, formalization, tests and manuscript. Priority and peer review are unconfirmed. The intrinsic content identifiers do not assert archive availability. No new DOI has been assigned in this package.
