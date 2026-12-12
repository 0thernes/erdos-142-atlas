# Missing fibres in products of reducible sets

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Paper](Fibres.pdf) · [LaTeX](Fibres.tex) · [Lean replay](replay.py) · [Kernel checks](verification.txt) · [Finite tests](check_fibres.py)

For a finite abelian group $F$ of odd order $q>1$, write $M(d)$ for the maximum size of a non-midpoint reducible set in $F^d$. If $1\le a\le d$ and $M(d)<q^a$, then for every $e\ge1$,

$$
 M(d+2e)\ge M(d)M(e)^2+M(d-a).
$$

Project an input set onto the first $a$ coordinates. An absent value leaves room for an entire reducible set on the remaining coordinates. Reflected projections get opposite shears of the auxiliary square, which rules out two old points with a new midpoint. One old and one new endpoint cannot have a new midpoint either, since that would force the old point into the missing fibre.

The construction generalizes [strict cube growth](../strict_cube/README.md), addressing [Elsholtz and Roth, Remark 7.4](https://arxiv.org/pdf/2611.40206v1#page=26). Given an individual reducible set of size $m<q^a$, one can obtain $m^3+2^{d-a}$ points in dimension $3d$. For example, the eight binary vectors in dimension three over the field of three elements give 514 points in dimension nine. This is a comparison with the chosen input. There is no numerical record claim.

## Formal coverage

| Source | Lean content |
|---|---|
| [MissingFibre.lean](MissingFibre.lean) | The general theorem for any additive projection, any auxiliary alphabet and any reducible subset of a missing fibre. |
| [Box.lean](Box.lean) | Existence of the missing projected value and a binary box of the required cardinality. |
| [Amplify.lean](Amplify.lean) | Exact construction with $m^3+\lvert R\rvert$ or $m^3+2^b$ points in split coordinates, $b=d-a$. |
| [CubeBounds.lean](CubeBounds.lean) | Both strict inequalities $m^{1/d}<(m^3+1)^{1/(3d)}<\rho(F)$ without any projection assumption. |
| [Exact.lean](Exact.lean) | The [window deficit paper](../period_transfer/README.md) with arbitrary periods. Exact attainment forces optimality through twice the cutoff. Distinct exact cutoffs satisfy $2D<E$ when $D<E$. |

Finite maximization and the rate deduction for the amplified construction are written consequences. The exact cutoff theorem is about periodic words. The passage from finite intervals to an optimal periodic density uses the cycle-mean argument in the window paper. The unrestricted asymptotic in [Erdős #142](https://www.erdosproblems.com/142) remains open.

## Reproduction

Keep this folder beside the two original studies. Use the Mathlib checkout and cache instructions in the [cube README](../strict_cube/README.md). Run from this folder with Python 3.12, elan, Lean 4.35.0 and Tectonic.

~~~sh
python -B replay.py ../mathlib4
python -B ../strict_cube/check_cube.py
python -B ../period_transfer/checks.py
tectonic Fibres.tex
~~~

The combined replay checks ten modules and 29 dependency reports, treating warnings as errors. For each tested input the finite checker computes midpoint relations in the actual output and attempts a full removal order. The tests cover all sets of size below $q^a$ for $(q,a,b)=(3,1,1),(5,1,1),(3,1,2)$. For $(3,2,1)$, all sets with at most two points and a reproducible selection of larger sets are included. [Results](fibres.jsonl) give 16,320 inputs, 16,040 reducible, including 6,300 with progressions.

OpenAI Codex agents derived, formalized and tested the arguments and drafted this supplement. Independent review and priority assessment remain pending.
