# The exact linear regime of the full one-round AP relaxation

Let $H_N$ be the hypergraph of all positive-step three-term arithmetic progressions in $[0,N)$. Write $F(N)$ for the optimum of the full one-round Sherali–Adams lift of the usual independent-set LP on $H_N$. **For every $N\ge11$, $F(N)=4N/7$. The first size from which equality holds permanently is 11.** The positive smaller sizes with equality are exactly 7 and 9. Neon supplied the full LP implementation, the feasible uniform assignment and the initial numerical table. The seven-point proof, exact rational block certificates and interval argument below establish the exact conclusion. This quantity measures the limitation of a relaxation of $r_3(N)$. [Neon solver](../neon4-dossier/lab/probe_wave3_full_sa2.py) · [Feasibility declarations](../neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean) · [Seven-site certificate](astra-claim-review.md)

**Prior work.** Sanjeeb Dash's 2001 Rice dissertation uses the same interval AP integer formulation in equation (6.5). In Chapter 6, alongside Table 6.3, Dash explicitly credits the feasible matrix in (4.13) with establishing the $N/2$ lower barrier for one application of the positive-semidefinite matrix-cut operator. Neon's Lean declaration rechecks this established feasibility statement in its uniform-moment formulation. Burer and Vandenbussche studied the same interval instances with both the linear $N(K)$ and semidefinite $N_+(K)$ lifts. Their 2006 paper, §4.3.2 and Table 2, reports linear values 34.2857 at 60 and 40.0000 at 70, consistent with $240/7$ and $40$. Gasarch, Glenn and Kruskal's survey §3.4 also studies LP bounds from finite AP-free subsets, including restrictions to shorter intervals. The result proved below identifies the exact optimum of the specified **linear** lift at every size and locates its permanent threshold. Historical priority for this all-size formula remains unestablished. [Dash, Chapter 6](https://repository.rice.edu/bitstreams/8b85d465-00ba-442e-859b-da064efdc7bb/download#page=87) · [Burer and Vandenbussche, SIAM Journal on Optimization 16 (2006), 726–750](https://doi.org/10.1137/040609574) · [Authors' PDF, Table 2](https://sburer.github.io/papers/012-liftproject.pdf#page=17) · [Gasarch, Glenn and Kruskal, §3.4](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/3apsurvey.pdf#page=20)

## Model and restriction

The variables are $x_i$ and $y_{ij}=y_{ji}$ for $i\ne j$, with $y_{ii}=x_i$. In the linear relaxation $y_{ij}$ represents a product and is free to differ from $x_ix_j$. The objective is $\sum_i x_i$. There are unit-box bounds on both sets of variables, the usual pairwise constraints $y_{ij}\le x_i,x_j$ and $x_i+x_j-y_{ij}\le1$, and, for every AP $E$, the inequality $g_E=2-\sum_{i\in E}x_i\ge0$. The full lift also imposes the multilinearizations of $x_jg_E\ge0$ and $(1-x_j)g_E\ge0$ for every $j\in[0,N)$, including $j\notin E$.

**Restriction lemma.** For nonnegative $m,n$,

$$
F(m+n)\le F(m)+F(n).
$$

Start with any feasible collection of moments on $[0,m+n)$. Keep the coordinates with all their indices in $[0,m)$. Every box, pair, AP and multiplier constraint defining the smaller problem occurs among the original rows. This includes an outside multiplier $j$ whenever $j$ is in the smaller interval but outside its AP. The restriction is therefore feasible. Repeat with the indices in $[m,m+n)$ and translate by $-m$. The two restricted objectives add to the original objective. Independent small-block maximizers need not be compatible across their common boundary. The proof uses only restrictions of a single global feasible assignment. The empty interval has objective zero.

**All-size floor.** Set $x_i=4/7$ and $y_{ij}=2/7$ for $i\ne j$. The two local lifted constraints at a site in the AP have, after scaling by 7, left-hand inequalities $2+2\le4$ and $4\cdot4-2\cdot2\le14$. The two outside lifts are $3\cdot2\le2\cdot4$ and $5\cdot4-3\cdot2\le14$. The base AP, box and pairwise inequalities also hold directly. Hence $F(N)\ge4N/7$ for every nonnegative $N$, regardless of parity. At $N<3$ there are no AP rows, and the assignment remains feasible. Lean 4.35.0 checked Neon's scaled feasibility and objective theorem. It gives a lower bound even at sizes where it is not optimal.

## From seven blocks to every integer

Let $T=\{N:F(N)=4N/7\}$. Restriction plus the matching uniform floor shows that $T$ is closed under addition. The hand certificate gives $7\in T$. Exact certificates give $11,12,13,14,15,16,17\in T$. To prove the theorem, write $N=b+7t$ with $b=11+((N-11)\bmod 7)$ and $t\ge0$. A partition into one block of size $b$ and $t$ consecutive seven-point blocks gives $F(N)\le4N/7$. The uniform moments give the matching inequality, including all cross-block constraints.

The checker confirms $9\in T$, so the $14$ and $16$ certificates are redundant in this deduction since $14=7+7$ and $16=7+9$. Each archived upper certificate consists of nonnegative rational weights on valid inequalities. The weighted sum has coefficient one at every $x_i$, zero at every $y_{ij}$, and the claimed objective as its right-hand side. I reran the standard-library checker against the 15 blocks $3\le N\le17$, including all primal rows, dual column identities and objectives. Increasing the first stored dual numerator by one in each of 15 isolated copies produced 15 rejections. The checked certificate JSON has SHA-256 `f5a190eb3ed0ceee83ea19f402fc89ca87f14373cc2f578c850fa4289447acee`. [Exact block certificates](../lab/astra_sa_blocks/certificates.json) · [Independent replay command, `python -B lab/astra_sa_blocks/check.py`](../lab/astra_sa_blocks/check.py)

The complete list before the permanent regime is as follows.

| $N$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $F(N)$ | 0 | 1 | 2 | 2 | 3 | 4 | 4 | 4 | $60/13$ | $36/7$ | $166/29$ |

One proposed proof shortcut has an exact obstruction. On $N=11,12,13$ the enumerator finds respectively 40, 52 and 65 distinct supports of embeddings of the five-row seven-site certificate. At each size, a signed price on vertices has nonnegative sum on every such support but negative total sum ($-2,-4,-2$ respectively). A nonnegative fractional exact cover by those supports would force the total to be nonnegative. I reproduced all three integer checks. The raw lifted rows used in the block certificates allow a wider class of dual arguments. [Tile obstruction](../lab/astra_sa_blocks/tile_obstruction.py)

**The eventual threshold 11 cannot be lowered.** The following fully feasible solution on ten sites has objective $166/29=40/7+2/203$. Numerators use common denominator 29. The first row gives the $x_i$. The line numbered $i$ gives $y_{ij}$ for $j=i+1,\ldots,9$.

```text
x   22 16 14 17 14 14 17 14 16 22
0   12 10 11 10 12 11 12 12 20
1    4  9  8  4  9  8 10 12
2    8  4  6  8  6  8 12
3    8  8  6  8  9 11
4    6  8  6  4 12
5    8  4  8 10
6    8  9 11
7    4 10
8   12
```

I checked the unit boxes and all 555 non-box rows using exact rational arithmetic, with minimum slack zero. To reproduce the AP part using integers, set $Y_{ii}=X_i$ and symmetrize the triangular table. For every $E=\{a,a+d,a+2d\}$ within $[0,10)$ and every $j$ within that interval, verify

$$
\sum_{i\in E}X_i\le58,\quad
\sum_{i\in E}Y_{ji}\le2X_j,\quad
2X_j+\sum_{i\in E}X_i-\sum_{i\in E}Y_{ji}\le58.
$$

For the pairs, verify $0\le Y_{ij}\le\min(X_i,X_j)$ and $X_i+X_j-Y_{ij}\le29$. This lower witness alone proves strictness at 10. It does not rely on a dual optimum at 10. Likewise a separate eight-site rational feasible assignment gives $60/13=32/7+4/91$. For the other small sizes $F(0),\ldots,F(7)$ are respectively $0,1,2,2,3,4,4,4$. Sizes 3 through 5 are bounded above by one AP row plus unit bounds on the remaining sites. Size 6 uses two disjoint triples. Choose suitable subsets of $\{0,1,3,4\}$ to attain these bounds at sizes 3, 5 and 6, and $\{0,1,3\}$ at 4. Size 7 uses the certificate and integral witness in NE2.

The semidefinite strengthening obtained by requiring the moment matrix to be positive semidefinite also has value exactly 4 at seven sites, by the rank-one moment matrix of a four-point integral witness. This finite-to-infinite argument concerns the full linear lift. The $4/7$ uniform assignment has normalized Schur complement $(14I-2J)/49$ and fails positive semidefiniteness for $N>7$.
