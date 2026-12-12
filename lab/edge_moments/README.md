# The exact positivity order of an isolated progression witness

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](ExactOrder.pdf) · [LaTeX](ExactOrder.tex) · [Main theorem](ExactOrder.lean) · [Replay log](replay.txt) · [Base paper](../edge_transfer/EdgeTransfer.pdf) · [Roadmap 8–28](../edge_transfer/Roadmap.md)

## What the theorem says

Fix the first $k$ sites of the interval as the forbidden progression $E$. For a test of degree $t$, a single normalized signed functional $L$ satisfies every monomial bound and every linear identity of the admissible sets. Nevertheless,

$$L\!\left(\left(k-1-\sum_{i\in E}x_i\right)x_Y^2\right)<0,\qquad
  \left[\forall g,\ \deg g\le r\implies L(g^2)\ge0\right]
  \iff r<t+\lceil k/2\rceil.$$

Here $Y$ consists of $t$ auxiliary sites, $x_Y$ is their product, and $r$ measures degree before squaring. The same weights work at every smaller order and fail at every larger order, including the threshold itself. For example, $k=3,t=1$ passes the quadratic form test through order two and fails it at order three. The interval bound in [Theorem 1](ExactOrder.pdf) covers all $k\ge3,t\ge0$.

The proof addresses which linear inequalities a moment relaxation enforces. It leaves the optimum cardinality comparison and [Erdős #142](https://www.erdosproblems.com/142) open. The functional is signed. Its existence supplies no large progression-free set.

## Proof map

| Step | Formal source |
|---|---|
| Define weights on all proper slices, including empty contexts | [Weights](Weights.lean) |
| Compute the alternating difference and the value at the missing vertex | [Alternating](Alternating.lean) |
| Control lower slices by Cauchy–Schwarz | [SquareRow](SquareRow.lean) |
| Count the slack exactly by a bijection | [SlackSum](SlackSum.lean) |
| Obtain positive total mass, bounded monomial moments and vanishing | [MomentBounds](MomentBounds.lean) |
| Prove linearity, positivity on squares and unnormalized violation $-1$ | [Separation](Separation.lean) |
| Use the upper SOS certificate to prove failure at the next order | [ExactOrder](ExactOrder.lean) |

The [original study](../edge_transfer/README.md) presented this construction on paper with eleven exact cases. This supplement proves its general square-positivity and separation properties in Lean. The matrix interpretation follows by expanding a polynomial in monomials. No asymptotic density hypothesis enters the finite result. These research modules are separate from the repositories' core Lean libraries.

## Reproduce the checks

Use Python 3.10 or later, Lean 4.35.0 and a built Mathlib checkout at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Keep the sibling folders edge_transfer and edge_moments together. From the Mathlib project root run

~~~sh
lake env python -B /path/to/lab/edge_moments/replay.py
~~~

The runner checks the eight imported sources against the original manifest, rebuilds them and the seven new modules in a temporary directory, checks dependencies, rejects two false controls and compares the exact integer tests with the [reference output](../edge_transfer/checks.txt). To rebuild the paper, run the following command in this directory.

~~~sh
tectonic ExactOrder.tex
~~~

The [manifest](SHA256SUMS) identifies the distributed files. This AI-assisted supplement has no priority or peer-review claim.
