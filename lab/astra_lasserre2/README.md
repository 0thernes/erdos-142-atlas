# Order-two Boolean moment bounds for three-term progressions

**ALS2A** · class `problem` · status `fixed` · label `computer-assisted`. The first interval on which the Boolean order-two moment relaxation certifies a density strictly below one half has length **17**. **ALS2B** · class `problem` · status `fixed` · label `derived`. Restriction to blocks gives a limiting density strictly below one half. This answers the second-level question in the atlas for the formulation below. The [first-lift proof](../../seats/astra-psd-windows.md) gives limiting density exactly one half for the earlier relaxation. [Source question, item 5](../../seats/grok-state-of-atlas.md#next-moves-ranked-by-value)

## Model and proof

Let $L_2(n)$ maximize $\sum_i y_{\{i\}}$ on an interval of $n$ sites. The real variables are $y_S$ for $|S|\le4$, with $y_\varnothing=1$. Set $y_S=0$ whenever $S$ contains a nonconstant arithmetic triple. Require

$$
M_{I,J}=y_{I\cup J},\qquad M\succeq0,\qquad |I|,|J|\le2 .
$$

Taking unions implements Boolean idempotence $x_i^2=x_i$. This is the order-two, degree-four moment relaxation of the Boolean model with forbidden monomials $x_ax_{a+d}x_{a+2d}=0$. No linear-inequality localizers or shell conditions are needed. Additional valid constraints on these same moments preserve the upper bounds. A formulation using a different truncation or starting ideal needs its own comparison. A genuine progression-free set gives feasible moments by the integral point evaluation.

Every feasible moment has absolute value at most one. For $|I|\le2$, the principal minor on $\varnothing,I$ gives $y_I^2\le y_I\le1$. Every set of size three or four splits as $I\cup J$ for $|I|,|J|\le2$, and Cauchy–Schwarz gives $|y_{I\cup J}|^2\le y_Iy_J\le1$.

The certificate stores an integer matrix $H$ and positive scale $D$. Put $Z=HH^\mathsf{T}/D^2$. On expanding $\langle Z,M\rangle+\sum_i y_{\{i\}}$, omit the forbidden moments, group identical supports, and write the result as $c+\sum_{S\ne\varnothing} e_S y_S$. Since both $Z$ and $M$ are positive semidefinite, $\langle Z,M\rangle\ge0$. Consequently

$$
L_2(n)\le c+\sum_{S\ne\varnothing}|e_S|.
$$

All quantities on the right are rational. The checker reconstructs every product using integer arithmetic and detects forbidden supports by testing every three-element subset. The residual pays for the entire dual equation error. No eigensolver or floating-point sign test enters verification.

| $n$ | Moment matrix order | Columns in $H$ | Exact upper bound | Upper bound per site, approximate |
|---:|---:|---:|---:|---:|
| 17 | 154 | 73 | $40007124496144471/5000000000000000$ | 0.470672053 |
| 19 | 191 | 55 | $41311698349313621/5000000000000000$ | 0.434859983 |
| 23 | 277 | 82 | $46363623121702599/5000000000000000$ | 0.403161940 |

At 17, the eight-site set $\{1,2,4,5,10,11,13,14\}$ supplies a lower bound. Intersect it and $\{1,2,4,8,9\}$ with each prefix and take the larger witness. This gives at least half the sites for every positive interval length up to 16. Hence 17 is the first strict crossing. The certified interval at 17 contains 8 and has width less than $0.001425$. Equality of the relaxation value with 8 is undetermined.

**The strict inequality holds at every length from 17 onward.** Padding a feasible array with zero at new sites preserves feasibility, so $L_2$ is nondecreasing. The 19-site upper bound therefore works for lengths 18 and 19, and the 23-site bound works for lengths 20 through 23.

On any forbidden triple, the total singleton mass is at most 2. To see this for the specified moment model, consider all seven Boolean assignments other than $(1,1,1)$. Each assignment indicator is a product of three literals. Its cubic term vanishes modulo the forbidden monomial, leaving degree at most two. Its square reduces to the same indicator under Boolean idempotence and the forbidden monomial, so the PSD matrix gives it nonnegative expectation. The seven indicators sum to one modulo the ideal. Their weighted sum with weights equal to the assignment sizes is the triple's total singleton mass, giving the bound.

Write $N=23+r$ for $1\le r\le10$. Partition the last $r$ sites into consecutive triples and at most two singletons. The total mass is at most $U_{23}+2\lfloor r/3\rfloor+(r\bmod3)<N/2$, where $U_{23}$ is the certified 23-site bound in the table. We now have every length 17 through 33, with minimum certified strict margin $1136376878297401/5000000000000000$ across these estimates. For $N\ge34$, remove a 17-site block and use induction on the remaining interval.

Restriction of any feasible moment array to an interval preserves all its constraints. Splitting $N=s+t$ implies $L_2(N)\le L_2(s)+L_2(t)$. Thus $L_2(N)/N$ converges to $\inf_{n\ge1} L_2(n)/n$ by subadditivity. Each table entry bounds this limit. Equivalently a length-$b$ block bound $U_b$ gives $L_2(N)\le\lfloor N/b\rfloor U_b+(N\bmod b)$. The limiting value and a matching lower bound are open here. The true integer optimum has density tending to zero.

## Replay and provenance

Run the commands from the repository root with Python 3.12. The checker uses the standard library.

~~~text
python -B lab/astra_lasserre2/check.py --require-below-half
python -B lab/astra_lasserre2/check.py lab/astra_lasserre2/block19.json --require-below-half
python -B lab/astra_lasserre2/check.py lab/astra_lasserre2/block23.json --require-below-half
python -B lab/astra_lasserre2/check.py --check-threshold
~~~

| Certificate input | SHA-256 of certificate file | SHA-256 of checker stdout with LF line endings |
|---|---|---|
| [17 sites](block.json) | `2d32450736a67c06fe10449a73bdddfff6753cfa7b651fed915172e514b1dc1f` | `1093d144ba795ea0425b4215ed075122ab0fd5c4e45eb07a74cd638b0d174efa` |
| [19 sites](block19.json) | `a15b49371acb28c2ed136cac391f036906c4291acbb451defa6dee068e884ddd` | `1da8d5f662ba1ba941a9923961f65135997a2933d1ab3fd4c5f6e5f728cdd8bb` |
| [23 sites](block23.json) | `1de96dc7edecfdb141e710e77e8bb934ec3988d75ebeb279ee72aef52d759fe1` | `01259ee72e19675fcd054e87a22f1e2a3979056c0ac2425194e202abce7de09f` |

The [checker](check.py) has LF SHA-256 `9cd8507cfbdf72c99c2066005cdde04ecb8dcf5e0f9c667fadc94470ce00af42`. The full threshold check prints LF stdout SHA-256 `2c76ed2ad742e9f8ea0770e221b6a99a6dd78d8f7e1cfe5f41e729a360c052a7`. To search for another Gram matrix, use the [optional search script](search.py) with NumPy 2.5.4, SciPy 1.18.1, and SCS 3.3.2. Its LF SHA-256 is `48c59e5822f18fc9e2822338bb08ed654a263314a844d74c0575f7227710e537`. The original search used `python -B lab/astra_lasserre2/search.py 17 --output candidate17.json` and the same command at 19 with `--tolerance 0.0001`. It solved in 3,800 and 4,875 iterations respectively. The optimizer and eigendecomposition may produce different factors across installations. Verify any candidate independently with the checker. [SCS cone data layout](https://www.cvxgrp.org/scs/api/cones.html)

At 23 the command used the default tolerance and hit the 12,000-iteration limit. Its floating-point estimates for the primal and dual objectives were 9.2541569037 and 9.2541562138. The rational checker bounds the objective by 9.2727246243405198, including its residual. This certificate gives the strongest density upper bound in the table, $46363623121702599/115000000000000000<0.403162$.

**Literature and priority** · `unverified`. Burer and Vandenbussche report interval three-term-progression computations for Lovász–Schrijver relaxations. The Boolean moment construction uses an established hierarchy. The search in this audit did not locate an earlier statement of these specific rational bounds or the first crossing for this formulation. Historical priority remains undetermined. [Burer–Vandenbussche, Table 2](https://sburer.github.io/papers/012-liftproject.pdf#page=17) · [Combinatorial moment matrices](https://doi.org/10.1137/25M1806326) · [Related hypergraph theta bodies](https://doi.org/10.1007/s00493-023-00040-9)
