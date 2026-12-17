# Two missing fibres in a product of reducible sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](TwoFibres.pdf) · [TeX](TwoFibres.tex) · [Lean proof](TwoFibres.lean) · [Colouring lemma](MatchingPair.lean) · [Verification](verification.txt) · [Atlas question 13](https://github.com/0thernes/erdos-142-atlas/issues/13)

**Two arbitrary missing values suffice.** A subset of an abelian group is non-midpoint reducible if every nonempty subset contains an element that is no midpoint of two distinct members. Let $G,H,K$ be finite abelian groups of odd order, with $|H|>1$. Let $S,W,V\subseteq G$ and $A\subseteq H$ be reducible. Suppose an additive map $p:G\to K$ misses two distinct values $t,u$ on $S$, with $p(W)\subseteq\{t\}$ and $p(V)\subseteq\{u\}$.

The theorem `StrictProduct.two_missing_fibres` constructs a reducible subset of $G\times H\times H$ of size

$$|S||A|^2+|W|+|V|.$$

Both $2t-u$ and $2u-t$ may occur in $p(S)$. The two reflections define a union of matchings after deleting loops. Colour their union with two colours. At $2t-u$ choose the square that omits zero. Removing the marked points over $t$ first excludes the only mixed pair that could obstruct that removal. Then remove those over $u$.

Let $M(d)$ be the largest reducible size in dimension $d$ over a fixed finite abelian group of odd order $q>1$, with $M(0)=1$. Applying the theorem to maximizing sets gives the written corollary

$$M(d+2e)\ge M(d)M(e)^2+2M(d-a)$$

for $1\le a\le d$, $e\ge1$ and $M(d)\le q^a-2$. Lean verifies the construction, including reducibility and exact cardinality. The paper takes the finite maxima. The unrestricted asymptotic formula in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Verification

Use Python 3.10 or later, elan, Lean 4.35.0, and a compiled [Mathlib 4.35.0 checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Follow the [setup instructions](../strict_cube/README.md). Keep this folder alongside [strict_cube](../strict_cube/) and [fibre_growth](../fibre_growth/). Run from this folder.

~~~sh
python -I -B -X utf8 replay.py /path/to/mathlib4
tectonic TwoFibres.tex
~~~

[The replay](replay.py) compiles all four source modules from scratch in a temporary directory with warnings treated as errors. It inspects theorem dependencies, runs the Lean kernel checker on each module and runs the independent finite tests. For a separate source tree, pass the additional option `--lab /path/to/lab` to locate the two earlier studies.

[The finite tests](check_two.py) examine 4,562 reducible cyclic inputs, including 1,016 with both mixed projections occupied, and 996 cases with two-point marked fibres. For a negative control in $\mathbb Z/5\mathbb Z$, reversing the orientation leaves an irreducible subset of four zero-tail points. The script also runs by itself with Python's standard library.

OpenAI Codex agents derived the argument, wrote the proof and tests, and drafted the paper. The work awaits independent review and priority assessment.
