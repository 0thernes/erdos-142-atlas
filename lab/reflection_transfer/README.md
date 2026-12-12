# Reflection-doubling towers and the transfer to integers

**12 December 2026 · Issue [#6](https://github.com/0thernes/erdos-142-atlas/issues/6) · reported.** This is an AI-assisted mathematical review of the [10 December proof](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md). The geometry and the integer transfer below work conditional on the claimed positive subeigenfunction. The argument supplies explicit constants for fixed depth and a small correction to the bridge. It does not certify the source checker or constitute a Lean proof.

Deldor14 introduced the [two-state geometry and reflected successor](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/README.md). The [earlier displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) has a reported upper rate of 0.580509588166. Danil Pokulevskii (555tery) reports 0.58050963 as a lower rate for a new displacement. The difference is 0.000000041834. Only these parameter choices are compared.

## What changes from the atlas transfer

MS23B1 uses three species and Bernstein bounds on a scalar state. Its [formal transfer discussion](https://github.com/0thernes/erdos-142-atlas/blob/main/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) separates the spectral certificate from counting and potential hypotheses. In the two-state construction the second child coordinate is $s$ or $-2s$. The argument below uses a modular distance after multiplication by $2^d$ and a Haar-random affine image of the integers. A discrete count on a prime grid is unnecessary for this route. The existing atlas theorem does not establish this construction's geometric hypothesis.

## 1. Exact state and row checks

Use the parameters, displacement $p$, and matrix $A_0$ of the pinned proof. Let $q=(s,t)$ range over $[-3/8,5/8]\times[-5/4,3/4]$. On the five strips cut at $0,1/4,k,k+1/256$, the displacement is bilinear with matching boundary values. Direct rational substitution into the physical row formulas gives

$$
0\le p\le (s-1/4)_+,\qquad p<1/4,\qquad
w_L=1/2+\min(0,s),\qquad w_H=\max(0,\min(1/4,s)).
$$

Indeed the lower row starts at $p$, the seam is $p+1/2$, and the upper row ends at $\min(p+3/4,s+1/2)$. The widths follow from the bounds on $p$. The first-coordinate successor slopes in the row variable are $2a$ and $-4a$, respectively. Their endpoints stay in the state rectangle by checking the four corners of each strip, since each endpoint is bilinear there. Translation and multiplication by $-2$ preserve normalized Haar measure. Consequently the volume recursion has exactly the two weights $1/(2a)$ and $1/(4a)$ in the source operator.

The maximum of $|p_s|+|p_t|$ on each closed strip, using its one-sided derivative at each boundary, occurs at a corner by separate convexity. Its exact values in order are

$$
0,\quad 0,\quad 1,\quad 42036601509/100784012992,\quad 61322985/484538524.
$$

Splitting a line segment at the strip boundaries proves $\mathrm{Lip}_\infty(p)\le 1$. Also $\|A_0\|_\infty=1$. These checks use the physical successor formulas independently of the package's endpoint file.

For bounded positive $f$ with $Tf\ge\lambda f$, positivity and the constant seed $1/3$ give $V_d(0)\ge f(0)\lambda^{d-1}/(3\sup f)$. This is the only spectral input needed below.

## 2. Height, including the exceptional midpoint cases

For three states summing to zero there are no three corresponding points with sum $\tau=(1/2,\ldots,1/2)$ modulo one. At the terminal row the sum lies strictly between $1/2$ and $3/2$. Otherwise the affine cap makes the row sum strictly less than $3/2$, so it must be $1/2$. All three rows are positive and hence each is below its seam. Their low successors again have state sum zero, and the remaining angular sum is still $\tau$. Induction proves the exclusion.

Fix depth $d$ and trim each nonterminal row by $\varepsilon>0$ at the lower edge, seam and upper edge. Index rows from 0. Along a modular progression $X,Y,Z$, up to the first carry or branch mismatch, the angular children are modular progressions and the states are real vector progressions. The endpoint state separation at level $i$ obeys

$$
\|\Delta q_i\|_\infty\le 4a(2^i-1)\max_{j<i}|\Delta y_j|,
$$

by iterating the one-step bound $2\|\Delta q_j\|_\infty+4a|\Delta y_j|$ from zero. Take $M=4a(2^d-1)$, $\delta=\min(1,2\varepsilon/(1+M))$.

* On a negative carry $y_X+y_Z=2y_Y-1$, roles low, high, low would force the children to have angular sum $\tau$ and vector state sum zero. This contradicts the exclusion above. In every other case either the middle row is low or some endpoint is high. Substitution of the trimmed edges gives $2p_Y-p_X-p_Z\ge4\varepsilon$ in both cases. Since $q_Y$ is the midpoint and $p$ is 1-Lipschitz, this requires an earlier endpoint separation at least $\delta$.
* At an ordinary real midpoint with a branch mismatch, some two shifted rows $y-p(q)$ differ by at least $2\varepsilon$. The real midpoint property for both row and state bounds this by $|\Delta y_i|+\|\Delta q_i\|_\infty$. A separation at least $\delta$ occurs by row $i$.
* On a positive carry the row-square defect equals $|\Delta y_i|^2/2+2y_Y+1/2\ge1/2$. Terminal rows admit no carry.

Set $\rho=\delta^2/16$. The height $H=\sum_{i=0}^{d-1}\rho^i y_i^2$ is Borel on the trimmed set by the finite chart recursion. For the first exceptional case, some row $j$ has gain at least $\rho^j\delta^2/2$, with earlier terms nonnegative. The tail costs at most $2\rho^{j+1}/(1-\rho)<\rho^j\delta^2/4$. Thus the height defect is at least $\rho^{d-1}\delta^2/4$. The sum of $d$ squared circle distances is at most $d/4$.

When there is no exception, the height defect is $\sum_i\rho^i|\Delta y_i|^2/2$. Each prior common angular multiplier is $\pm2^{h_i}$ for $h_i\le d$ and divides $K=2^d$. Therefore $\|K(X_i-Z_i)\|_{\mathbb T}\le K|\Delta y_i|$. In both cases the single scaled height

$$
F=\rho^{1-d}\max(2K^2,d/\delta^2) H
$$

satisfies $F(X)+F(Z)-2F(Y)\ge\sum_i\|K(X_i-Z_i)\|_{\mathbb T}^2$. Its bound may depend on depth and trim.

## 3. Transfer with measurable events before binning

Fix a measurable trimmed block $B$ of measure $0<\mu<1$ and $0\le F\le M_0$ with this midpoint inequality. For $k$ copies write $D=kd$, $G=\sum F$ and $X_n=n\theta+\alpha$ for independent uniform $\theta,\alpha\in\mathbb T^D$. For $x\ne z$ the map to $(X_x,X_z)$ has determinant $x-z$ **per coordinate**, hence $(x-z)^D$ in the full space. It is surjective on the torus, so the endpoints are independent Haar.

There is a convenient way to avoid assuming measurability of a general bounded potential. Before using any bins, count all nonconstant integer progressions with $X_x\in B^k$ and all coordinates of $K(X_x-X_z)$ within $\sqrt{2\eta}$ of zero, where $\eta=N^{-2/D}/32$. These events are measurable. Each has probability

$$
\mu^k(2\sqrt{2\eta})^D=\mu^k 2^{-D}/N.
$$

There are at most $N^2$ progressions. The expected number of vertices in $B^k$ minus this count is at least $N\mu^k/2$. Choose a realization attaining at least that value and delete the first vertex of each counted progression. Among surviving vertices, a progression lying in one bin of $G$ of width $\eta$ would have defect at most $2\eta$ and would already have been counted. Thus every bin is progression-free. Pigeonholing gives

$$
r_3(N)\ge \frac{N\mu^k}{2(2+32kM_0 N^{2/(kd)})}.
$$

For $L=\log_2 N$ and $b=\log_2(1/\mu)$ the base-two defect is at most $kb+2L/(kd)+O_{d,\varepsilon}(\log L)$ with $k$ nearest to $\sqrt{2L/(db)}$. This yields a leading coefficient at most $2\sqrt{2b/d}$. First let $N\to\infty$, then decrease the trim to zero at fixed depth by monotone convergence, and finally send $d\to\infty$ using the volume estimate. The resulting conditional coefficient is $2\sqrt{2\log_2(1/\lambda)}$.

For $\lambda=58050963/10^8$, rational logarithm bounds place that expression strictly between 2.5053671905 and 2.5053671906, or between 2.085855007107 and 2.085855007108 in natural logs. This reasoning gives no explicit threshold or logarithmic prefactor. The [exact two-state replay](../behrend_issue6_exact/README.md) checks the finite nodal inequalities independently. The interpolation argument remains a separate analytic step.

## Repeat the rational calculations

Run [check_reflection_geometry.py](check_reflection_geometry.py) and [check_reflection_constants.py](check_reflection_constants.py) with Python 3.12. The first checks the row endpoints, derivatives and state domains. The second encloses the two logarithmic coefficients using rational series bounds. The remaining implications above are paper arguments.
