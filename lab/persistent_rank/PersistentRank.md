# Retaining rational value spaces through density increments

**0thernes research program · 12 December 2026 · Working proof for review**

The 0thernes [P9 note](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/p9/HigherLengths.md) proposed a scalar replacement for the vector copied in a rank cut. We show how to **keep the subspaces imposing the old relations across rounds**, including root compression. Given the manuscript interfaces below, at most $DTd_0$ ambient slots and at most $DTd_0$ cuts suffice over the whole run of $T$ rounds, each adding at most $d_0$ fresh slots of weights at most $D$. This is linear in the total fresh rank.

This improves an intermediate estimate. The manuscript does not supply a numerical final exponent for comparison. [The Lean file](PersistentRank.lean) checks the combinatorial accounting and two properties of a numerical majorant. The analytic inputs remain assumptions here. We have no new unconditional bound for $r_k(N)$.

## Source and hypotheses

Section and lemma references are to OpenAI, [*Quasipolynomial Bounds for Arithmetic Progressions*](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf), 23 September 2026. The PDF checked has SHA-256 `481eaf7730dc4d581e5270cc4d514c6ee2ec386d5af643cf914e20b4d00c59be`. P9's scalar identity and degree estimate with resets are prior project work.

Use the manuscript's triangular cells. Integer coordinates $b_h\in\mathbb Z^{d_h}$ have weight $h$. The target $C_h(u,b_{<h})$ has weighted degree at most $h$ and lands identically in a rational subspace $W_h\subseteq\mathbb R^{d_h}$. Offsets $\ell_h$ belong to the residual conditions $\|b_h-C_h-\ell_h\|_\infty\le w_h$, outside $C_h$. The enlarged test uses $(1+\gamma)w_h$ with $0<\gamma\le1$. The certificate is the strict inequality $\mathbb E f B^- > a\mathbb E B^+$ with $0\le f\le1$. Write $Q_h=\log(2/w_h)$.

The application depends on these inputs, including their asserted uniformity.

* The rank test and backward transfer apply for arbitrary rational $W_h$ with $C_h$ valued there. Lemma 4.2 and the first part of Lemma 4.3 supply an integral row $\lambda$ nonzero on $W_h$, the slow and rational splitting, and the reduction to a lower-weight scalar remainder on each selected lower cell. Lower residue changes act by a common scalar per block.
* Sections 3.1 and 3.5 allow these $W_h$ in each new path tree. Sections 7.1, 9.4–9.6 and Lemma 10.1 return the actual determining targets with one common scalar modulus per block. Old targets have no fresh arguments. New targets can depend on old coordinates. Section 9.6 and Lemma 2.2 provide the fixed weight bound $D$ and total fresh rank bound $d_0$ per round.
* Section 10.3 supplies the dependence of costs. At level $j$, the extra loss in $Q_j$ can use structural bounds and numerical budgets of levels strictly above $j$. Later choices at $j$ may use the resulting $Q_j$ bound. The rank threshold can be chosen independently of the height of $W_j$. The score estimates, side requirements and returned slice costs have the stated polynomial logarithmic bounds.

These hypotheses use more information than the scalar recurrences in Theorem 2.1. Those recurrences alone cannot justify keeping a subspace.

## 1. Scalar export and coverage

For $h>1$, take a rational section $e=g/q\in W_h$ with $\lambda e=1$, $g\in\mathbb Z^{d_h}$ and positive integer $q$. Follow Lemma 4.3 through the affine projection onto the current lower sheets. Project before multiplying by $e$, keeping the lower remainder in the form $eP$ for a scalar polynomial $P$ of weighted degree at most $h-1$. Write $C_h^*=(1-e\lambda)C_h$ with the lower substitutions understood. Then $C_h^*$ is valued in $W_h\cap\ker\lambda$ identically. Absorb the rational integer-valued part into the shift $I$, the constant into $c$, and make the slow error at most $\gamma w_h/128$ by the manuscript's lower refinements.

Let $b'$ be the reindexed lower block of weight $h-1$ and dimension $m$. P9's calculation gives

$$
P/q=P_0+(n+\theta)\cdot b',\quad
n\in\mathbb Z^m,\quad \|\theta\|_\infty\le 1/2,\quad
U=P_0+\theta\cdot(C'+r).
$$

Here $P_0$ and $C'$ use arguments strictly below $h-1$ and $r$ is a lower center. Put $g(n\cdot b')$ in $I$. Set $G=\|g\|_\infty\ge1$. Take a common radius $\rho$ for the lower block and one new integer $z$ of weight $h-1$, with

$$
\rho\le \frac{\gamma w_h}{128(1+m)G}.
$$

Take the minimum with any finer pre-existing requirements. The radius can be chosen uniformly over the lower centers and residue pieces. On the enlarged box the error in replacing $eP-g(n\cdot b')$ by $gU$ is at most $Gm\rho$. Thus

$$
C_h^{\rm old}=C_h^*+gU+c+I+E,\qquad
\|E\|_\infty\le \gamma w_h/128+Gm\rho.
$$

Use the exact integer substitution $b_h^{\rm old}=b_h^*+gz+I$ in every higher argument, with constant adjustments for reindexing. The higher polynomials keep their weights since $I$ has weight at most $h$. Values in higher subspaces remain there under composition.

Choose the scalar center $\ell$ with Lebesgue measure on $[0,1)$. Test $z-U-\ell$ at radius $\rho$. Put $r_h^*=b_h^*-C_h^*$ and $r_h^{\rm old}=b_h^{\rm old}-C_h^{\rm old}$. Then

$$
r_h^{\rm old}-\ell_h
=r_h^*-(\ell_h+c-g\ell)+g(z-U-\ell)-E .
$$

The last two terms together have norm at most $\gamma w_h/32$ even on enlarged boxes. Average the center for $r_h^*$ with Lebesgue measure over the cube of radius $(1+\gamma/2)w_h$ about $\ell_h+c-g\ell$, using radius $\sigma=\gamma w_h/16$ for the new strict test. For an old strict point every allowed strict scalar choice has its whole strict center cube available, since $1+\gamma/32+\gamma/16\le1+\gamma/2$. Conversely every new enlarged tuple maps to an old enlarged tuple since $1+\gamma/2+2\gamma/16+\gamma/32<1+\gamma$. Large center translations are removed by shifting $b_h^*$ by an integer constant and adjusting later polynomials exactly. This leaves $C_h^*$ unchanged.

Integrating over $\ell$ and summing over $z$ gives $2\rho$ for strict scalar coverage by partition into unit intervals. The enlarged upper bound is $2(1+\gamma)\rho$. Given $z$ and the old tuple, $b_h^*$ is unique. Integration in the other center contributes $(2\sigma)^{d_h}$ and at most $(2(1+\gamma)\sigma)^{d_h}$ respectively. The added ratio is at most $(1+\gamma)^{1+d_h}$. Lower spatial and residual averaging uses the same uniform refinements on both sides as in Lemma 4.3. Multiplying strict lower coverage by $f\ge0$, integrating the certificate and discounting the threshold by the coverage ratio selects a strict certificate. This requires no lower bound on the original surplus. For $h=1$ the remainder is constant and the cut exports nothing.

**Precision check.** The loss at $h$ is $\log(16/\gamma)$. At $h-1$ multiply the current allowed radius by $\gamma w_h/(128(1+m)G)$, which suffices since radii are at most one. For an initially empty block use a fixed initial radius. The added logarithmic loss is bounded by

$$
\log(128(1+m)/\gamma)+\log(1/w_h)+\log G .
$$

It uses only structural quantities and costs at level $h$, all permitted at $h-1$. The enlarged-box error is tested against the gap at $h$, so no extra precision at $h$ is required when the lower radius is tiny.

## 2. Keeping the value spaces

**Claim.** After root compression, if $s_j$ fresh slots are added at weight $j$, the new target can be taken to land in $W_j\oplus\mathbb R^{s_j}$, where $W_j$ is the space at the end of preparation. The old rows annihilating $W_j$ extend by zeros.

**Proof.** The root return in §9.6 restores the determining polynomials exactly. Impose the congruence in §9.5 by $b_j=M_j b'_j+\alpha_j$ with a common scalar $M_j>0$ in the block. With $\psi$ the earlier affine and integer substitutions, rewrite

$$
\frac{b_j-C_j\circ\psi-\ell_j}{M_j}
=b'_j-\frac{C_j\circ\psi}{M_j}
 -\frac{\ell_j-\alpha_j}{M_j}.
$$

Only the middle term is a target. It remains $W_j$-valued. Center shifts by integers are handled by exact shifts of the corresponding indices. The old rows have no same-weight arguments in their targets. Order old variables before fresh ones at equal weight. In Lemma 10.1 the triangular integral reductions can therefore leave the old coordinates fixed. The residual matrix at this weight has block form

$$
T_j=\begin{pmatrix}I&0\\ B&L\end{pmatrix},
\qquad
T_j^{-1}=\begin{pmatrix}I&0\\ -L^{-1}B&L^{-1}\end{pmatrix}.
$$

The first block of the transformed target is unchanged. Applying the common smaller boxes of Lemma 10.1 only changes centers and radii. The new rows are unrestricted, establishing the claim. This choice uses no bound on the coefficients of the $C_j$ and introduces no extra loss at compression.

At the next preparation start with these spaces. The sampling condition in §3.5 only requires that the targets take values in the designated spaces. A strict point supplies a feasible center in (3.6) by taking the target modulo the lattice. Run all rank tests again. The retained equations are exact polynomial identities. No previous probabilistic test is presumed to continue holding. In the next cut $W_h$ becomes $W_h\cap\ker\lambda$ and $W_{h-1}$ gains one full scalar summand if $h>1$. All other $W_j$ persist, since their changes are by composition or common scalar division.

This proof would fail for arbitrary unequal coordinate moduli without adjusting the old rows. It would also fail if offsets were inserted into the target or if an old target could depend on fresh variables. These are the reasons for retaining the exact form of §§7.1, 9.5–9.6 and 10.1.

## 3. Accounting over all rounds

Start empty. Count only root ambient slots, including old slots whose target has just lost a value dimension. Let $A$ be this count, $C$ the cumulative number of cuts, and $F$ the cumulative number of fresh slots. Let $E$ be the sum of the weights of all fresh slots introduced to date. For every prefix of events,

$$
\boxed{
 A+\sum_{h=1}^D(h-1)\dim W_h
 = E =
 C+\sum_{h=1}^D h\dim W_h
}.
$$

Adding a fresh slot of weight $h$ increases both sides by $h$. A cut above weight one replaces one live dimension at $h$ by one at $h-1$, increases $A$ by one and increases $C$ by one. At weight one only $C$ increases and one live dimension disappears. All other operations preserve the expressions by §2 above. Hence

$$
\max(A,C)\le E\le DF\le DTd_0=:M.
$$

For an abstract process with $F$ slots all born at weight $D$, cutting each down through all levels gives equality in both estimates. This says nothing about which sequences occur in the analytic method.

## 4. Uniform choice of widths and heights

Fix $M$ before numerical choices. All path variable counts have the structural polynomial bounds in $p$ and $M$ from §10.2, as only the root dimension persists. Use $M$ to bound cuts, choose gaps and discounts accordingly, and schedule from $D$ down to $1$.

Suppose the complete numerical bounds $U_{>j}$ are fixed. Let $A_j$ be the warm upper bound for a single preparation loss at $j$, including §1 above when the cut is at $j+1$. Let $A'_j$ include the per-round return and compression loss. The warm hypotheses of §10.3 make these independent of $Q_{\le j}$. Take

$$
V_j=Q_j(0)+M A_j+T A'_j .
$$

This pays for every prefix since $M$ bounds the total cut count. Pad empty blocks with a fixed initial width. Use $V_j$ to bound all requests at $j$ which may use its current width, including the rank thresholds, before going down to $j-1$.

Every row added at $j$ has norm bounded by a common forecast $R_j\ge1$ for these thresholds. Keep the old rows with zero extensions. Their joint kernel describes $W_j$, since each new full coordinate extends every earlier row by zero while each cut intersects with exactly one kernel. The new row is independent because it is nonzero on that kernel. For $r$ independent rows including the current one, solve the homogeneous equations for the old rows and $\lambda e=1$ by an invertible $r$-column minor. With the other coordinates set to zero, Cramer's rule gives $q\le r!R_j^r$ and $G\le(r-1)!R_j^{r-1}$. Here $r\le M$. The height estimate uses a single stacked system, without multiplying successive section heights.

This ordering is essential. The height can be bounded **after** forecasting $R_j$ precisely because the rank threshold does not use the height of $W_j$ in §10.3. The resulting height and $\log G$ then belong to $U_j$ and can be charged below $j$. No old row is required to have been chosen using the current actual width. The analytic estimates must hold uniformly over all admissible spaces and widths in these forecasts. A theorem that only promised fresh full spaces at the start of each round would be insufficient.

## 5. Consequence for a shared numerical majorant

Let $T=O(p)$, $d_0=O(p^a)$ with integer $a\ge0$, and fixed $D$. Compare exponents of $p$ in scalar upper estimates for the ambient dimension.

| Accounting rule | Exponent $x$ |
| --- | ---: |
| Full copies and reset, equation (10.1) as analyzed in P9 | $(a+2)2^{D-1}-1$ |
| Scalar export with reset, P9 | $a+D$ |
| Scalar export retaining the subspaces | $a+1$ |

The first two are worst-case envelopes from the corresponding recurrences. They do not lower-bound the dimension of an actual example. For $D=3$ and $a=0$ these exponents are $7,3,1$.

For a conditional comparison choose a common integer degree $b\ge1$ bounding the per-round width increments at $j$ by a constant times

$$
\big(\max(2+p,\ \text{ambient and per-round cut forecast},\ Q_{>j})\big)^b ,
$$

after substituting the structural forecasts. Let the same degree bound each round's root logarithmic loss and cutoff using all widths. Such a coarse $b$ is available **if** the stated polynomial estimates hold for each version. The separate stacked-row calculation in the retained version uses $M$ as its structural bound. With $P$ a sufficiently large fixed multiple of $2+p$, put $v_0=x$, $v_{i+1}=1+bv_i$. Each width level costs at most $P$ times the $b$-th power of the preceding maximum, including summation over rounds. The root cost requires one more step. Thus the final sufficient log-side exponent from this majorant is

$$
B(x)=v_{D+1}=b^{D+1}x+\sum_{i=0}^{D}b^i.
$$

In the setting of Proposition 10.4 this gives $\log N\ll (2+\log(1/\alpha))^{B(x)}$ for a progression-free set of density $\alpha$, hence a density saving of the form $\exp(-c(\log N)^{1/B(x)})$ up to a constant. For $D\ge2$ the retained version improves $B(a+D)$ by exactly $(D-1)b^{D+1}$ in this **same majorant**. The more detailed width schedule in §4 can also be used directly.

There is no measured value of $b$ here. Actual cost polynomials can be insensitive to ambient rank if a different term dominates. A smaller exponent in this chosen upper estimate does not establish an improvement over the strongest exponent obtainable by other estimates or over an unspecified $\epsilon_k$.

## Verification boundary

Run the following from this directory with Lean 4.35.0.

~~~text
lean +leanprover/lean4:v4.35.0 PersistentRank.lean
~~~

The Lean constructors add one live dimension, permute live weights, cut a dimension down one level, or end a dimension at weight one. Theorems `conservation` and `horizon` check §3 for those transitions. Theorems `majorant` and `beats_reset` check the iteration of a given natural-number majorant and strict degree comparison. Their axiom lists are in [the log](Lean.txt). The geometry, analytic hypotheses and passage to real density estimates are outside this file.

OpenAI's [density definition](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean#L30-L39) and [concluding declarations](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L24-L39) give the exponent $(\log\log N)^{1+\eta}$ in the exponential for fixed $k$. The [selected comparator](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/159.md) is the reciprocal-sum consequence. Neither supplies the manuscript's exponent $(\log N)^{\epsilon_k}$. We inspected the declarations without rebuilding the upstream development.

