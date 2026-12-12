# Lengths four and above

Roadmap 24, P9. Evidence as of 11 December 2026. The source comparisons below are selective. The 198-page proof has not been replayed end to end. Neither manuscript in this note resolves the asymptotic equivalent in Erdős #142.

## Three statements with different scopes

All links in this section use OpenAI revision `231fff3d84657fd4e36282e32c099d048bbe6b68`.

* **S21, paper-only.** Theorem 1.1 on page 4 of [Quasipolynomial Bounds for Arithmetic Progressions](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) gives a positive log-power saving for each fixed length. The paper does not supply an optimized exponent. The PDF inspected has 198 pages and SHA-256 `481eaf7730dc4d581e5270cc4d514c6ee2ec386d5af643cf914e20b4d00c59be`.
* **S22, source inspected.** [Model.lean, lines 31–42](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L42) quantifies over fixed $k\ge3$ and allows $C,c,\eta>0$ depending on $k$. For $N\ge3$ its upper bound is $CN\exp(-c(\log\log N)^{1+\eta})$. [Conclusions.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L24-L39) projects the density bound and the reciprocal-sum conclusion. We did not rebuild the upstream Lean project.
* **Comparator scope.** [The family 159 interface](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/159.md) selects the reciprocal-sum conclusion. That selection alone certifies no quantitative exponent here. For every fixed $\epsilon>0$, $(\log N)^\epsilon$ eventually dominates $(\log\log N)^{1+\eta}$ for each fixed $\eta$.

## What the scalar iteration can prove

**Derived.** Theorem 2.1 on page 10 controls dimensions from strictly higher weights, then width losses using dimension forecasts and strictly higher width losses. Proposition 10.4 on page 81 iterates for $T=O(p)$ with $p$ of order $2+\log(1/\alpha)$. Given a bound $\log N\le C p^A$ with $p=2+\log(1/\alpha)$ this yields

$$
\alpha\le e^2\exp[-C^{-1/A}(\log N)^{1/A}].
$$

The needed degree is that of the final size requirement. A bound on dimensions alone cannot substitute for it. The width costs of Proposition 10.3 and the cutoff for the root cell are separate dependencies.

For example, read Proposition 10.2, (10.1), pages 77–78, as scalar inequalities. Use zero initial dimensions, fixed depth $D$, $C\ge0$, $d_0=(2+p)^C$, $H_{D+1}=0$, $H_i=d_i+H_{i+1}^2$, and the update $d_i'\le d_i+d_0+H_{i+1}^2$. Over $T=\Theta(p)$ steps the worst exponent in $d_i$ allowed by these inequalities alone is

$$
e_i=2^{D-i}(C+2)-1 .
$$

Indeed $e_D=C+1$ and $e_i=1+2e_{i+1}$ by descending induction, summing each increment over time. For a matching scalar example take $d_D'=d_D+p^C$ and $d_i'=d_i+d_{i+1}^2$ below the top. Induction for every fixed positive fraction of the time horizon, summing on the latter half of that fraction, gives the matching powers. At $D=3,C=0$ the first exponent is already seven. This rules out deducing a degree-six bound for all these scalar dimension trajectories. It gives no lower bound on a realizable cell or its root cost.

## A possible one-coordinate refinement

**Derived local identity, global applicability unverified.** In the [rank reduction in Section 4](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/03-major.tex), consider a lower remainder $eP$ at weight $h>1$ with a rational column $e=g/q\ne0$ and scalar $P$. Independent rounding of matrix entries can destroy this line. Instead, after the lower residue substitution, write $P/q=P_0+v^\top b'$ where $b'$ has weight $h-1$. Write $v=n+\theta$ with $n$ integral and $\|\theta\|_\infty\le1/2$. Absorb $g n^\top b'$ into the integer shift $I$. If $C'+r$ is the lower center, set $U=P_0+\theta^\top(C'+r)$. Then

$$
\|eP-gn^\top b'-gU\|_\infty
\le \tfrac12\|g\|_\infty d_{h-1}\|b'-C'-r\|_\infty .
$$

One incoming integer $z$ can approximate $U$ modulo one. Use the exact substitution $b_h^{old}=b_h^{new}+gz+I$ in every higher polynomial. If the lower and incoming radii are at most $\gamma w_h/[128(1+d_{h-1})\|g\|_\infty]$, even doubled boxes contribute less than $\gamma w_h/32$ together. For incoming center $\ell$, shift the new center by $-g\ell$ in place of a full incoming vector. Integrating first in the new center and then in $\ell$ preserves the center volume by translation. The extra precision cost is paid below weight $h$. For a section obtained from $r$ independent integral rows of height $R$, a nonsingular minor and the adjugate give $q\le r!R^r$ and $\|g\|_\infty\le(r-1)!R^{r-1}$.

**Conditional dimension calculation.** If every such cut can use one coordinate throughout the [iteration](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/08-iteration.tex), and each cut consumes one value dimension with no other within-round refill, the number of cuts at $i$ is at most $\sum_{j\ge i}d_j$. Charging at most $d_0$ fresh coordinates at each weight per round gives $d_i(t+1)\le d_0+\sum_{j\ge i}d_j(t)$. From zero, summing binomial coefficients gives $d_i(t)\le d_0\binom{t+D-i}{D-i+1}$, of degree $C+D$ at weight one. The remaining test is to propagate the altered widths through every stage and bound the resulting size requirement. No improvement to $r_k$ follows here.

## A necessary bound independent of the iteration

For $a=\lceil\log_2 k\rceil$, [O’Bryant's refinement of Rankin](https://arxiv.org/abs/0811.3057) forces $\epsilon_k\le 1/a$ for any genuine pure log-power saving. Thus a blanket sixth-root extension fails at $k=65$, even allowing the log-log loss in S09. The attached [proof](P9.pdf) treats the endpoint $33\le k\le64$ separately. A generic formula for all lengths should be tested against this obstruction first.
