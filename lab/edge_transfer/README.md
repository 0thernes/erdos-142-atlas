# Sharp localizing degrees for progression-free sets

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Paper](EdgeTransfer.pdf) · [Standalone LaTeX](EdgeTransfer.tex) · [Lean entry point](EdgeTransfer.lean) · [Finite theorem](Frontier.lean) · [Replay](replay.txt) · [21-item evidence audit](Roadmap.md)

## The question

Write $x_i$ for the indicator of a selected site. Every allowed set misses a site of every forbidden $k$-term progression $E$. Thus $\ell_E=k-1-\sum_{i\in E}x_i$ is nonnegative on every allowed set. How much degree does one need to write $\ell_E f^2$ as a sum of squares on this family, uniformly over all tests $f$ of degree at most $t$?

**ET16F1 · proof-checked.** The sharp row degree on sufficiently long intervals is $t+\lceil k/2\rceil$. The row degree bounds the degree of each polynomial before squaring. For triples, this reduces the two extra levels used in the [earlier Fourier manuscript](https://github.com/0thernes/erdos-142-atlas/blob/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/lab/lasserre_fourier/FourierLasserre.tex) to one when $t=r-1$. The lower bound concerns a universal guarantee. Particular witnesses can fare better.

**ET16F2 · proof-checked finite bounds.** Let $b=r_k(N)$, $N\ge k\ge3$. Let $T$ be the largest test degree at which a consecutive edge needs the full degree cost. Then

$$
T+\lceil k/2\rceil\le b\le T+3k+\left\lfloor\frac{2kb^2}{N-k+1}\right\rfloor .
$$

One edge works simultaneously through the lower bound on $T$. Start with a maximum allowed set. Average over possible starts of the edge. An ordered pair from the old set can collide with a site of the edge at only a bounded number of starts. After discarding those collisions and a neighborhood of the edge, the only forbidden progression left is the edge itself. A product of $t$ surviving coordinates then forces a loss of $t$ degrees by taking differences.

**Derived using [Szemerédi’s density theorem](https://doi.org/10.4064/aa-27-1-199-245).** For each fixed $k$, $T/b\to1$ and eventually $0\le N/T-N/b\le2k+o(1)$. Lean proves both implications with $b/N\to0$ explicit. The growth estimate $N/b^2\to0$ is internal. Determining $T$ independently is still open. This comparison neither evaluates $r_k(N)$ asymptotically nor distinguishes the optimum cardinality values of the corresponding moment relaxations. [Erdős #142](https://www.erdosproblems.com/142) remains open.

**ET16F3 · computer-assisted.** [Exact integer tests](verify.py) check eleven signed measures that satisfy positive semidefiniteness and all monomial bounds at the preceding order. Each gives localizer value $-1$ before normalization. [Output](checks.txt) includes negative controls. The general signed-measure argument in Section 5 is paper-only. The formal necessity proof is independent of it.

## Verification map

| Source | What the Lean kernel checks |
|---|---|
| [Degree](Degree.lean), [Obstruction](Obstruction.lean) | Difference calculus and impossibility of a lower-degree certificate |
| [Interp](Interp.lean), [TwoSquares](TwoSquares.lean), [Compose](Compose.lean) | Equispaced interpolation, real polynomial factorization and degree-controlled substitution |
| [Context](Context.lean), [Collision](Collision.lean) | Explicit lengths and the finite bound on deletions |
| [RankBound](RankBound.lean), [Threshold](Threshold.lean) | Interpolation up to rank and exact row degree on an isolated edge |
| [Frontier](Frontier.lean) | The definitions of the actual extrema, attainment and the finite inequalities |
| [Limit](Limit.lean), [EdgeTransfer](EdgeTransfer.lean) | Growth and the ratio theorem given the density hypothesis |
| [Squared](Squared.lean), [Inverse](Inverse.lean), [InverseCutoff](InverseCutoff.lean) | Ternary growth, finite inverse-density estimate and limiting upper bound given the same hypothesis |

The upper interpolation uses [Fawzi, Saunderson and Parrilo](https://arxiv.org/abs/1409.4379). This is an AI-assisted working paper. Priority is unverified and external peer review is outstanding.

## Reproduction

Use Lean 4.35.0 with built Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679 and Python 3.10 or later. From that Mathlib project's root, invoke the following commands with the path to this folder. The runner uses temporary build files and compiles one module at a time. The core libraries of both repositories stay independent of this experiment.

~~~sh
lake env python -B /path/to/edge_transfer/replay.py
cd /path/to/edge_transfer
python -B verify.py
tectonic EdgeTransfer.tex
~~~

The [replay log](replay.txt) records SHA-256 hashes, dependencies and a deliberately false order-one claim rejected by Lean. The manifest SHA256SUMS covers the distributed files. A PDF rebuild can differ in metadata. The paper includes intrinsic Software Heritage content identifiers for the two Lean sources stating the finite sandwich and the conditional ratio. Archive visits, peer review and DOI registration are separate events.
