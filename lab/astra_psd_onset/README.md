# The first strict semidefinite gap occurs at fifteen sites

Let $F(N)$ maximize $S=\sum_i x_i$ in the full first Sherali–Adams lift of the three-term progression constraints on $[N]$. Let $G(N)$ maximize the same objective and satisfy the same inequalities, with the additional condition

$$
M=\begin{pmatrix}1&x^{\mathsf T}\\x&Y\end{pmatrix}\succeq0,\qquad Y_{ii}=x_i.
$$

**The two optima are equal for every $1\le N\le14$ and strictly different for every $N\ge15$.** At the first separation, $8\le G(15)\le17/2<60/7=F(15)$. The certificate gives a gap of at least $1/14$. The exact value of $G(15)$ remains undetermined here.

This calculation uses the linear model corrected in Neon’s Wave 3 work and the independently certified formula $F(N)=4N/7$ for $N\ge11$. Dash studied these interval relaxations in 2001 and gave the half-density feasible moment matrix. The previous window argument establishes limiting semidefinite density $1/2$ and gives the finite lower bound $(N+1)/2$ for $N\ge7$. The contribution here is the exact onset, its integer separating direction and the seven rational upper certificates. [Linear block certificates](../astra_sa_blocks/README.md) · [Semidefinite window proof and historical sources](../../seats/astra-psd-windows.md)

## A single negative direction at fifteen sites

Put $Q=\mathbf{1}^{\mathsf T}Y\mathbf{1}$. For $N=15$, a nonnegative rational sum of ordinary first-lift inequalities gives

$$
2Q-9S\le68.
$$

The checker verifies this coefficient identity on all 15 singleton and 105 pair columns. Every point on the linear-optimal face has $S=60/7$ and hence $Q\le508/7$. The integer vector $z=(60,-7,\ldots,-7)$ therefore satisfies

$$
z^{\mathsf T}Mz=3600-840S+49Q\le-44.
$$

This rules out every optimizer on that face. Moreover, positive semidefiniteness implies $S^2\le Q$ by the Schur complement. Thus $2S^2-9S-68=(2S-17)(S+4)\le0$ and $S\le17/2$.

## Seven seeds cover the entire strict range

For an integer $t$, the valid quadratic direction $(t,-1,\ldots,-1)$ gives $2tS-Q\le t^2$. For each block below, adding this one inequality to the linear lift suffices. A dual certificate sums ordinary inequalities and the added one with nonnegative rational weights. All pair columns cancel and all singleton columns equal one.

| $N$ | $t$ | Certified upper bound from the single direction | $F(N)$ |
|---:|---:|---:|---:|
| 15 | 9 | $230/27$ | $60/7$ |
| 16 | 9 | $307/34$ | $64/7$ |
| 17 | 10 | $1331/139$ | $68/7$ |
| 18 | 10 | $1480/147$ | $72/7$ |
| 19 | 11 | $554816/52325$ | $76/7$ |
| 20 | 11 | $23570/2117$ | $80/7$ |
| 21 | 12 | $756/65$ | $12$ |

If the recorded moment inequality has weight $\alpha>0$ in a certificate of $S\le U$, removing that term gives the ordinary linear inequality $Q\le(2t-1/\alpha)S+U/\alpha-t^2$. At 15 sites the certificate has $\alpha=2/27$, which yields the stronger quadratic conclusion above.

For any feasible semidefinite solution on two consecutive intervals, each restriction inherits a principal moment matrix containing the constant coordinate and inherits all its internal linear constraints. Hence $G(n+m)\le G(n)+G(m)$. Every $N\ge15$ can be written $7q+r$ with $15\le r\le21$. Using $G(7)=4$ and any of the seven strict seeds gives $G(N)\le4q+G(r)<4N/7=F(N)$.

## Why equality persists through fourteen

For lengths $7,9,11,12,13,14$, map the sites to residues modulo seven. Give every singleton value $4/7$. Assign pair value $4/7$ to two sites of the same residue and $2/7$ to two sites of different residues. On seven distinct residues the Schur complement is $(2/7)(I-J/7)$, a nonnegative multiple of an orthogonal projection, where $J$ is the all-ones matrix. Repeating rows and columns for repeated residues preserves positive semidefiniteness. Every interval progression at these lengths has step at most 6 and maps to three distinct residues. If a multiplier's site shares a residue with that edge, its lifted row becomes the corresponding inside-multiplier row on residues. Otherwise it is an outside-multiplier row. All rows follow from the uniform linear witness, which is feasible for every triple of three distinct residue labels. This gives $G(N)\ge4N/7=F(N)$ at the listed lengths.

For $N=8,10$, the [two explicit matrices](small_witnesses.json) attain $60/13$ and $166/29$, respectively. The 8-site primal coincides with the previously stored linear certificate; the 10-site point is a different linear optimizer. The checker verifies every linear inequality and uses exact rational Schur elimination, checking every zero pivot's residual row. The augmented matrix ranks are 7 and 11. Independent exact characteristic-polynomial checks on the integer-scaled matrices also gave nonnegative coefficients for $\det(tI+M)$ in both cases.

At $N=1,\ldots,6$, restricting $\{0,1,3,4\}$ to $\{0,\ldots,N-1\}$ attains $F(N)$. It also works at 7. At 14 the eight-point set $\{0,1,3,4,9,10,12,13\}$ attains $F(14)=8$. An integral feasible point supplies a rank-one moment matrix. Direct enumeration up to 20 confirms that **exactly $1,2,3,4,5,6,7,14$** have $r_3(N)=F(N)$ and hence force both relaxations to agree by integrality alone. The equality at the other lengths through 14 uses fractional moments.

## Replay

```text
python -B lab/astra_psd_onset/verify.py
```

The verifier uses Python's standard library and the package's [symbolic LP model](../astra_sa_blocks/check.py). It checks the prior linear certificates, both exceptional rational matrices, the repeated-residue construction, all seven dual sums, and the exact integral census through 20. The upper-bound record has SHA-256 `63f96944be490d8ee4cad8c804080bb39625e03a0d5c30eebcd095f840ed91cb`; the two-witness record has SHA-256 `fa0c230f8152f6e93162e2866c7953bb1d25dd56d345d72a907df575f6367ac1`. [Verifier](verify.py) · [Rational upper records](dual_bounds.json)

The optional `python -B lab/astra_psd_onset/discover.py --out reconstructed.json` runs seven small SciPy HiGHS linear programs. Follow with `python -B lab/astra_psd_onset/verify.py --upper reconstructed.json`. The published run reproduced all 18,718 bytes of the upper records. Numerical linear programming was used to find the weights. The proofs depend only on the rational checks. [Discovery script](discover.py)
