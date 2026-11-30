# Two different golden-ratio progression problems

**Finding.** The two predicates offered for object 19 in the [source transcript, line 1818](https://github.com/0thernes/erdos-142-atlas/blob/68c2e6c0ac2f3d0d9a4a2712f6a39637b607a182/Google%20AI%20Search%20Ideas.txt#L1818) define distinct hypergraphs. Their extremal sizes first differ on four sites. **Class** `conflict`. **Evidence for inequivalence** `derived`. **Evidence for the census** `computer-assisted`.

Let $\varphi=(1+\sqrt5)/2$. Use $1\le a<b<c\le N$ and set $u=b-a$, $v=c-a$. In each model maximize the size of a subset avoiding its forbidden triples.

1. **Floor offsets.** A triple is forbidden if $b=a+\lfloor d\rfloor$ and $c=a+\lfloor\varphi d\rfloor$ for some **real** $d\ge1$. This is equivalent to $\lfloor\varphi u\rfloor\le v\le\lfloor\varphi(u+1)\rfloor$. Indeed, as $d$ runs through $[u,u+1)$ its scaled values run through $[\varphi u,\varphi(u+1))$. Both endpoints are irrational, so the right endpoint's floor is attained.
2. **Successive-gap tolerance.** A triple is forbidden if $|(c-b)-\varphi(b-a)|<1$. Here $c-b$ can equal either $\lfloor\varphi u\rfloor$ or $\lfloor\varphi u\rfloor+1$. The transcript explicitly specifies tolerance one.

The floor-offset rule forbids $(1,3,4)$ by $d=2$. The tolerance rule allows it since $|1-2\varphi|>1$. Conversely, $(1,3,6)$ satisfies the tolerance inequality, but $\lfloor d\rfloor=2$ forces $\lfloor\varphi d\rfloor\le4$, too small for $c-a=5$. Neither edge family contains the other on six sites.

At $N=4$ every three-element subset is a floor-offset edge, so the optimum is two. The tolerance model allows $\{1,3,4\}$, and the full set contains the forbidden triple $(1,2,3)$. Its optimum is three. For $N\le3$ the two edge lists agree. At $N=32$ the computed floor-offset maximum is 10, attained by one set, and the tolerance maximum is 11, attained by 133 sets. The full [table](golden_ratio.tsv) gives 64 optima, all multiplicities and one witness per row.

## Both limiting densities are zero

**Theorem** (`derived`, class `problem`). Let $C(L)$ be the largest size of a subset of $\{0,\ldots,L-1\}^2$ containing no positive corner $(i,j),(i+h,j),(i,j+h)$ with $h>0$. For either of the two transcript models, write $M(N)$ for its optimum. For every integer $L\ge2$,

$$
\frac{M(N)}N\ \le\ \left(1+\frac{12L^2}{N}\right)\frac{C(L)}{L^2}.
$$

In particular, $M(N)=o(N)$ for both models. The input $C(L)=o(L^2)$ is the classical corners theorem. Shkredov proves the positive-step version in a quantitative form. [On a problem of Gowers](https://arxiv.org/abs/math/0405406)

**Proof.** Take Fibonacci numbers $F_1=F_2=1$. Let $q=F_m$ be the first term with odd $m$ and $q\ge L$, and take $p=F_{m+1}$. Then $q<3L$ by the two-step recurrence, and $q<p\le2q$. The identity $\varphi F_m-F_{m+1}=(-1)^{m+1}\varphi^{-m}$ gives $0<\varphi q-p<1/q\le1/L$. Thus $\lfloor\varphi hq\rfloor=hp$ for every $1\le h\le L$.

Take $w=p$ for the floor-offset model and $w=p+q$ for successive-gap tolerance. For each integer $t$, pull an avoiding set $A\subseteq[N]$ back to the grid via $(i,j)\mapsto t+iq+jw$. A positive corner of side $h$ would map to the three distinct sites $a,a+hq,a+hw$. In the first model these are forbidden by the real parameter $d=hq$. In the second, the successive gaps are $hq$ and $hp$ and satisfy $|hp-\varphi hq|<1$. Every pullback therefore contains at most $C(L)$ points.

Write $B=(L-1)(q+w)<12L^2$. Only $1-B\le t\le N$ can give a nonempty pullback. Summing the sizes of the pullbacks over those $N+B$ translations counts each $a\in A$ exactly $L^2$ times, once for each grid site. Consequently $L^2|A|\le(N+B)C(L)$, giving the displayed inequality. Taking $L=\lfloor\sqrt{N/12}\rfloor$ for sufficiently large $N$ and applying the corners theorem proves zero limiting density. The quantitative bridge leaves open the correct decay rate of either extremum and the ratio of the two. Historical priority for this specialization is unverified.

**Earlier qualitative result.** Koutsogiannis's Theorem 1.1 already forces both shapes in every integer set of positive upper Banach density, even at a common shifted-prime parameter. Write $v$ for the nearest integer to $\varphi n$. Apply the theorem on $\mathbb Z$ to the three polynomials $-t,-\varphi t,-(1+\varphi)t$. They vanish at zero and have no half-integer ambiguities at positive integers. There are then four sites $x,x+n,x+v,x+n+v$ in the set. Since $v$ lies between $\lfloor\varphi n\rfloor$ and $\lfloor\varphi(n+1)\rfloor$, the first three sites form a floor-offset triple. The sites $x,x+n,x+n+v$ satisfy the successive-gap tolerance. The theorem permits $n$ in each of the two families prime minus one and prime plus one. This establishes prior general theory for the qualitative conclusion. The finite inequality above gives a direct comparison to the corner extremum. [Koutsogiannis, Theorem 1.1, page 2](https://arxiv.org/pdf/1512.02264#page=2)

## Reproduction

Run `python -B lab/astra_transcript_models/check.py`. Python's standard library suffices. The [checker](check.py) generates every edge by integer square roots and independently tests all triples by the sign of $z^2-uz-u^2$. For $u>0$ and $z\ge0$, the sign is the sign of $z-\varphi u$. It checks agreement of the two edge encodings through $N=32$.

The search processes candidate vertices in ascending order. Including a new vertex $b$ removes each future vertex $c$ for which a previously selected $a$ completes a forbidden triple. Including or excluding $b$ partitions all possibilities. Pruning requires the number of chosen and available vertices together to be **strictly** smaller than the incumbent, preserving every tie. An independent enumeration of all subsets checks both maximum and multiplicity through $N=15$. Adding `--write` regenerates the table.

The pinned Git transcript has SHA-256 `a731de6a44d61aeb96d6781ae7e5a0d3f56621eeaef357fae43ff6ec7ce42b97`. The generated LF table has SHA-256 `0040bcb68b5e03264d86ae922164633b0e8a39fa7d0b5e0e1cd1f95890a4b1a0`.
