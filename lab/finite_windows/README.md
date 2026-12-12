# Periodic witnesses from finite window counts

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Paper](Finite.pdf) · [LaTeX](Finite.tex) · [Main theorems](Finite.lean) · [Kernel replay](replay.py) · [Verification record](verification.txt)

Fix $k\ge3$ and $D\ge1$. Set $t=2D+1$, $L=t\lfloor k/2\rfloor+1$, and let $r$ be an integer upper bound for the unrestricted maximum $r_k(t)$. Suppose a binary word of length $n$ avoids all $k$-term progressions with steps $1,\ldots,D$. If its number $m$ of occupied sites satisfies

$$
Lnr+Lt^2+L^2r<Ltm+n,
$$

a block of length $t$ with exactly $r$ ones can be repeated indefinitely while avoiding steps $1,\ldots,2D$. The original word may be nonperiodic. Extend it by zeros before taking windows.

[Density.lean](Density.lean) forces a run of $L$ saturated windows by averaging twice. [Run.lean](Run.lean) turns that run into a periodic witness. [Finite.lean](Finite.lean) gives the prefix test, an integer formulation of limiting attainment, the plateau through $2D$, and strict spacing $2D<E$ between distinct exact cutoffs $D<E$. The paper gives the equivalence with the real limsup condition. The unrestricted asymptotic in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Reproduction

Keep the [window study](../period_transfer/README.md) and [exact cutoff proof](../fibre_growth/README.md) in adjacent directories. Run from this directory with Python 3.10 or newer, elan, Lean 4.35.0 and Tectonic.

~~~sh
python -B replay.py
tectonic Finite.tex
~~~

The script compiles five Lean modules from source with warnings treated as errors, inspects all 22 printed dependency reports and runs the Lean kernel checker for each module. The reported dependencies are limited to `propext` and `Quot.sound`.

OpenAI Codex agents derived and checked the arguments, wrote the Lean proofs and drafted the supplement. Independent review and priority assessment remain pending.
