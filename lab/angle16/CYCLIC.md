# Two cyclic separations at positive Lasserre levels

For the Boolean 3-AP hypergraph on the indicated prime cyclic groups, the following strict inequalities use `CyclicLasserrePos` from [Lasserre3Theory.lean](../../lean/Lasserre3Theory.lean). They hold over real moments by the same inequalities.

| Prime | Certified upper bound on $L_3^+$ (rounded up) | Feasible value for $L_2^+$ | Matrix size | Minimum integer margin |
|---|---:|---:|---:|---:|
| 23 | 6.025724 | 6.9208495 | 277 | 166330204544 |
| 29 | 8.010331 | 8.4286180 | 436 | 70181066604 |

These are finite bounds. The intervals of possible optima do not overlap. No optimum, interval-hypergraph claim, priority claim, or asymptotic conclusion follows here.

The [closed kernel proofs](../angle16_kernel/README.md) now certify both strict separations and the same lower values. They use different upper bounds. The two sharper upper entries above remain computer-assisted.

## Replay

Run `python -B lab/angle16/verify.py` from the repository root. Python 3.9 or newer suffices. The checker uses arbitrary-precision integers and the Python standard library. It expands all squares in the pre-existing [AGL certificate](../lasserre3_agl/l3_exact_certs.json), checks both new compressed primal witnesses, rejects three mutations per prime, and compares all results to [the receipt](receipt.json). The receipt hashes the dual JSON with CRLF converted to LF, the exact gzip bytes, and the results encoded as sorted compact JSON. The `--record` option prints a fresh receipt to standard output without modifying files.

To rerun the numerical search, use `python -B lab/angle16/generate.py OUTPUT_DIRECTORY` with NumPy. The search maximizes the singleton sum with a logarithmic barrier on positive affine-orbit moments and two Fourier blocks, then rationalizes the moments and rounds a shifted Cholesky factor. Its floating-point search may vary across platforms. The checker reconstructs the original, unreduced matrix.

## Why the inequalities hold

Let $m_\varnothing=D>0$, with $0\le m_S\le D$ for $|S|\le 2r$ and $m_S=0$ whenever $S$ contains a nonconstant progression. The matrix $(m_{I\cup J})_{|I|,|J|\le r}$ must be positive semidefinite. The objective is $\sum_i m_{\{i\}}/D$.

**Primal.** Each compressed JSON gives $D=10^7$, $S=10^5$, nonzero bitmask moments and the rows of an integer lower triangular matrix $L$. Missing moments and omitted trailing entries are zero. The checker lists all supports of size at most two in increasing bitmask order. It forms $R=S^2 M-LL^\top$ and checks every row margin $R_{ii}-\sum_{j\ne i}|R_{ij}|>0$. Using $2|x_ix_j|\le x_i^2+x_j^2$ gives $R\succ0$ and hence $M\succ0$. This verifies feasibility directly, including AP constraints and all moment bounds.

**Dual.** Average any feasible level-three functional over all invertible affine maps. Averaging preserves the objective, progression zeros, moment bounds, and positivity on squares. Its moments are constant on affine orbits. For each translation representative $R_i$ of nonempty AP-free supports through size three, set $X_{it}=\prod_{j\in R_i+t}x_j$. The earlier [AGL lab](../lasserre3_agl/) supplies positive weights on squares of two types of polynomials,

$$v_0+\sum_{i,t}v_{i+1}X_{it},\qquad
\sum_{i,t}(a_i c_t+b_i s_t)X_{it}.$$

Here $c,s$ are just integer arrays. The checker groups ordered products by relative shift and affine orbit of the union, eliminating all AP-containing supports. If the constant coefficient is $C$, the singleton coefficient is $-B<0$, and the other coefficients are $h_j$, positivity implies

$$0\le C D-Bm_{\{0\}}+\sum_j h_j m_j
\le \left(C+\sum_{h_j>0} h_j\right)D-Bm_{\{0\}}.$$

Thus the objective is at most $p(C+\sum_{h_j>0} h_j)/B$. The checker compares this exact rational with the primal objective by cross multiplication. Entrywise nonnegativity of the moments is used in the last inequality.

**Controls.** An oversized first Gram entry makes the residual diagonal nonpositive. A nonzero moment at mask 7 violates the progression $\{0,1,2\}$. Removing every constant-bearing family term (B0) leaves no negative singleton coefficient. These tests use the arithmetic checks before comparing hashes.
