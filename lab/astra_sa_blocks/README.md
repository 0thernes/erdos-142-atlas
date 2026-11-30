# Exact one-round Sherali–Adams bounds for three-term progressions

Let $V(N)$ be the optimum of Neon's full one-round Sherali–Adams LP for the three-term progression hypergraph on $\{0,\ldots,N-1\}$. Its objective is $\sum_i x_i$. The edge inequalities are $\sum_{i\in E}x_i\le2$. The lift uses **all** multipliers $x_j$ and $1-x_j$ for every site $j$, including outside $E$, with squarefree pair variables $y_{ij}$. Then

$$
V(N)=\frac{4N}{7}\quad\text{for }N=7,9\text{ and every }N\ge11.
$$

| $N$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $V(N)$ | 1 | 2 | 2 | 3 | 4 | 4 | 4 | $60/13$ | $36/7$ | $166/29$ |

The first two entries have no edges and are attained by assigning all sites one. The two strict excesses over $4N/7$ at $N=8,10$ are $4/91$ and $2/203$. The certificate package gives matching exact upper and lower values for all 15 lengths from 3 through 17.

Neon implemented the full outside-multiplier model following the Codex/Astra audit of the earlier local model, reported the finite $4N/7$ pattern numerically, and supplied the uniform feasible lower bound. The Wave 3 working files were `neon4-dossier/lab/probe_wave3_full_sa2.py` and `neon4-dossier/lab/results/probe_wave3_full_sa2.json`. The present package supplies the complete LP model, exact rational certificates, an independent checker and the deduction for every $N\ge11$. All values on this page concern the stated linear program. [Symbolic model and checker](check.py)

## Finite certificates and the all-length deduction

The constant assignment $x_i=4/7$, $y_{ij}=2/7$ is feasible at every length. The pair lower inequality $x_i+x_j-y_{ij}\le1$ has left side $6/7$. The unmultiplied edge has left side $12/7$. For multiplication by $x_j$, the left side $\sum_{i\in E}y_{ij}-2x_j$, taking $y_{jj}=x_j$, is zero for $j\in E$ and $-2/7$ outside. For multiplication by $1-x_j$, the left side $\sum_{i\in E}x_i+2x_j-\sum_{i\in E}y_{ij}$ is $12/7$ inside and $14/7$ outside, with upper bound 2. The remaining box and pair bounds follow directly.

The rational upper certificate at $N=7$ uses just five rows. At the central vertex $j=3$, take the two $1-x_3$ multipliers of the edges $(0,1,2)$ and $(4,5,6)$, and the three $x_3$ multipliers of $(0,3,6)$, $(1,2,3)$ and $(3,4,5)$. Give every row weight one. Each $y_{3i}$ cancels and every singleton remains with coefficient one, yielding $\sum_{i=0}^6 x_i\le4$. The [complete record](certificates.json) gives the other lengths in the same form.

Restriction of any feasible solution to a subinterval preserves all the inequalities of that subinterval, because its pairs, progression edges and internal or external-to-edge multipliers all occur in the larger model. Thus $V(n+m)\le V(n)+V(m)$. Write $N=7q+r$, with $11\le r\le17$ and $q\ge0$, for each $N\ge11$. The 7-block and remainder certificates give $V(N)\le4N/7$. The uniform point gives equality.

## Replay and table format

From the repository root run

```text
python -B lab/astra_sa_blocks/check.py
```

The verifier uses Python's standard library and exact fractions. It reconstructs every row algebraically, including both box inequalities for every singleton and pair variable. For each primal certificate it checks every row and the objective. For each dual certificate it verifies positive stored weights, exact coefficient one on every singleton, exact zero on every pair, and exact equality of the weighted right-hand sides with the claimed optimum. [Independent checker](check.py)

The 10,976-byte JSON record contains 626 nonzero dual entries across 15 blocks. Each dual stores one common denominator and a list of row codes and integer numerators. Coordinates are zero-based. Codes `eA,D` denote the edge beginning at $A$ with step $D$. Codes `xA,D,J` and `cA,D,J` denote its $x_J$ and $1-x_J$ multiples. Codes starting with `p` denote the three pair inequalities. Codes `lK` and `uK` denote the lower and upper box constraints on coordinate $K$, ordering singletons first and then pairs lexicographically. A nonuniform primal stores one common denominator followed by the coordinate numerators. Upper box bounds enter the certificates for $N=4,5$.

To reproduce discovery, run `python -B lab/astra_sa_blocks/generate.py` with NumPy and SciPy installed. SymPy handles an exact basis solve if direct rational reconstruction fails. The default run checks every newly generated certificate in memory. When Neon's Wave 3 Python file is present, the generator compares its matrix, bounds and right-hand sides to the full multiset of symbolic inequalities. When that file is absent, the generator constructs the sparse SciPy LP directly from this package. The flag `--symbolic` explicitly selects the in-package model. [Discovery script](generate.py)

To save a separate reconstruction and verify it independently, run

```text
python -B lab/astra_sa_blocks/generate.py --symbolic --out reconstructed.json
python -B lab/astra_sa_blocks/check.py reconstructed.json
```

In an isolated replay containing only `generate.py` and `check.py`, the symbolic path recovered all 15 exact objectives. Its dual certificates used 627 nonzero terms, with different sets of active rows at $N=5,6,8,9,10,11,12,13,14,15,16,17$. Every independent rational check passed. The optional Neon path reproduced the original 626 terms and the published file byte-for-byte. Both runs wrote to temporary files. The published certificate SHA-256 is `f5a190eb3ed0ceee83ea19f402fc89ca87f14373cc2f578c850fa4289447acee`. Row ordering and solver versions can select different optimal dual certificates.
