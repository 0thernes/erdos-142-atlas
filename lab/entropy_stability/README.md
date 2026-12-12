# Sharp avoidance and vertex deletion distance

[Paper](sharp-avoidance.pdf) · [LaTeX](sharp-avoidance.tex) · [Standalone Lean 4 proof](SharpAvoidance.lean) · [Replay](replay.py) · [Independent enumeration](verify_stability.py) · [Recorded checks](checks.txt)

**11 December 2026 · proof-checked finite result.** This is a contribution to item 26, SP-43 / E1. The all-length counting question and Erdős #142 remain open. The manuscript is unrefereed and historical priority is unverified.

## What the bound measures

Take a finite family of $m$ edges of size $k$. Delete a vertex by discarding every edge that contains it. Let $t$ be the minimum number of vertex deletions that leave pairwise disjoint edges. Under independent sampling with rational retention $0<q<1$, set $A=1-q^k$. Then $2t\le m$ and

$$
\Pr(\text{no edge retained in full})\ \ge\
 A^{m-2t}\big(A^2+q^{2k-1}(1-q)\big)^t.
$$

**All equality cases.** Apart from isolated vertices, the components must be single edges or pairs of edges sharing exactly one vertex. Every such union attains equality. Even after restricting to progressions, the multiplier per deletion is optimal. For every $k\ge3$ the first $k$ nonnegative integers together with their multiples by $2k$ induce exactly one such pair.

For triples the count is at least $2^n(7/8)^m(50/49)^t$, where $n$ is the number of vertices. The set $\{0,1,2,6,12\}$ has exactly 25 independent subsets, attaining the bound. The [earlier note](../entropy_transfer/README.md#combining-the-two-item-26-tests) used chosen pairs at probability one half. The new theorem derives the number of pairs from the deletion minimum and gives all equality cases at every positive rational bias below one. The [parallel paper](../entropy_e1/README.md) uses different packing conditions for an upper bound.

## Where to check it

| Declaration | Content |
|---|---|
| `Rigidity.classification` | Weighted inequality, nontruncated exponents, and both directions of equality |
| `Rigidity.fair` | Unweighted independent-set count and equality |
| `Stability.weighted_inverse` | Below a proposed threshold a short vertex-deletion list exists |
| `HostPair.induced_edges`, `Stability.exact_AP` and `Stability.optimal_AP` | Actual arithmetic progressions and optimality for every $k\ge3$ |
| `Rigidity.triples_test` | Integer threshold test for excess at a given finite length |
| `Rigidity.five_sites` | Compressed five-vertex example and deletion minimum |
| `Distance.clean_iff`, `Distance.distance_spec` and `Rigidity.shape_distance` | Induced residual edges, existence of a minimum and distance in the equality family |
| `Bias.count_eq_weight_sum` and `Strict.equality_iff` | Weighted cube enumeration and equality in positive association |

## Replay

Use Lean 4.35.0, its bundled leanchecker and Python 3.9 or later. Run from this directory.

~~~text
lean -DwarningAsError=true SharpAvoidance.lean
python -B replay.py
~~~

If the executables are outside PATH, pass `--bin` followed by the Lean toolchain’s bin directory to the Python command. It rebuilds in a fresh directory under this folder with only the one Lean source and the standard library, audits the reported dependencies, runs leanchecker and executes the independent integer comparisons. The paper builds with `tectonic sharp-avoidance.tex`. Generated PDF metadata may change after a rebuild.

The enumeration covers all 1,114,178 labelled simple uniform hypergraphs on six vertices with $2\le k\le6$ at each of $q=1/5,1/2,4/5,9/10$. Every one of the 4,456,712 inequalities and equality classifications passed. At each bias 552 graphs attained equality.

The proof uses [Harris’s association inequality](https://doi.org/10.1017/S0305004100034241). The [equality criterion for Boolean events](https://arxiv.org/abs/2012.12216) is prior theory. The manuscript credits Alexander Stephen Donahue as author and discloses AI assistance. The proof contains no asymptotic claim about $r_k(n)$.
