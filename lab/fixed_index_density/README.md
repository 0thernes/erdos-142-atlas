# A fixed adjacent ratio on a positive upper-density set of lengths

> **11 December 2026 update.** [Roadmap 27](../adjacent_windows/README.md) gives a set of upper natural and upper logarithmic density one at the same exponent, with a possibly different fixed index and coefficient. The argument below records the earlier counting result. Its sharpness example concerns abstract factors. Interval extrema obey an additional block inequality.

**P1 Corollary 5.9 · gap · derived.** Write $r_j(N)$ for the largest size of a subset of $\{1,\ldots,N\}$ avoiding nonconstant $j$-term arithmetic progressions. There is an index $j\in\{3,\ldots,4096\}$ and a constant $d>0$ for which the set

$$
E_j=\left\{N\ge1:\frac{r_j(N)}{r_{j+1}(N)}\le
             \exp\!\left(-d(\log N)^{1/12}\right)\right\}
$$

has upper asymptotic density at least $1/4094$. In particular, the ratio at this fixed index has limit inferior zero. The estimates used here are the published upper bound of Kelley and Meka and the lower construction of O’Bryant. The atlas already states the qualitative fixed-index consequence and the moving-minimum bound in its [ratio note](../../grok-dossier/R3_RJ_REMARK.md). Worldwide priority for the upper-density formulation is unverified. [Kelley and Meka](https://arxiv.org/abs/2302.05537) · [Bloom and Sisask, published exposition, Theorem 1.1](https://msp.org/ent/2023/2-1/p02.xhtml) · [O’Bryant, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

Neon’s [separation note](../../neon4-dossier/notes/RATIO_SEPARATION_NOTE.md) gives the same upper-density fraction for a fixed tolerance $\varepsilon>0$. Here the threshold itself decreases with $N$ at a specified rate, and the Lean prefix counts concern this smaller set of lengths.

## Proof from the published bounds

Write $L=\log N$ with natural logarithms. For sufficiently large $N$ there are constants $c,C>0$ for which

$$
r_3(N)\le N\exp(-cL^{1/12}),\qquad
r_{4097}(N)\ge N\exp(-CL^{1/13}).
$$

The second exponent is $1/\lceil\log_2 4097\rceil=1/13$. O’Bryant states the estimate with logarithms and exponentials to base two, a positive multiplicative constant and a positive logarithmic factor. Changing the bases and enlarging $C$ gives the displayed lower bound. The exponent gap gives $CL^{1/13}\le (c/2)L^{1/12}$ eventually. The product of the $4094$ positive adjacent ratios from $j=3$ through $4096$ is $r_3(N)/r_{4097}(N)$. Its smallest factor is at most its $4094$th root. Thus for each sufficiently large $N$ at least one index satisfies the displayed inequality with $d=c/8188$.

To extract an index, choose $B\ge1$ such that the conclusion holds for all $N\ge B$. For every integer $M>B$, the sets $E_j$ cover $[B,M)$. The sum of their counts below $M$ is at least $M-B$. Some index therefore contributes at least $(M-B)/4094$ lengths. There are finitely many indices, so one fixed $j$ satisfies this count for unbounded $M$. Divide by $M$ and take the limit superior to obtain the asserted upper asymptotic density. Since $d>0$, the upper envelope tends to zero along these lengths.

The general argument takes an endpoint $m=3+t$ with $t>0$, an upper exponent $a$, and a lower exponent $b<a$. It gives coefficient $d=c/(2t)$ and a good set of upper density at least $1/t$. For the liminf conclusion one also needs $a>0$. Using Raghavan’s preprint with $m=65$ gives $t=62$. For instance $a=13/84$ lies strictly between $1/7$ and $1/6$, so the factor $(\log\log N)^{-1/6}$ in Theorem 1.4 is absorbed on passing to $L^a$. This yields a good set of upper density at least $1/62$ with the weaker exponent $13/84$ for the smaller index range, conditional on that preprint. [Raghavan, Theorem 1.4, version 3](https://arxiv.org/html/2603.27045v3)

## What the pigeonhole argument can establish

The constant $1/t$ is sharp for an abstract family of positive factors. For $N\ge 2$ and $0\le i<t$, take factor $1/N$ when $i=N\bmod t$ and factor $1$ otherwise. Their product equals $1/N$ at every length, and each fixed factor is small on a set of density exactly $1/t$. When $t\ge2$, each also equals 1 infinitely often. This example describes abstract factors only. Whether there is an actual fixed $j\ge3$ with $r_j(N)/r_{j+1}(N)\to0$ along all lengths remains open in this atlas.

## Formal scope

**proof-checked.** The [Lean development](../../grok-dossier/lean-ci/proofs/GrokFixedIndex.lean) uses the atlas definition `FV142B.maxCard`. `GrokStmt.endpoint_of_exponential_bounds` absorbs the smaller power. `GrokStmt.frequently_many_in_one_class` gives the prefix count for unbounded $M$. `GrokStmt.fixed_index_of_exponential_bounds` combines both with the [generic adjacent-minimum theorem](../../grok-dossier/lean-ci/proofs/GrokCor59.lean). `GrokStmt.fixed_index_4096_from_estimates` proves a literal real-valued `Filter.liminf` equal to zero from the two displayed bounds. The external analytic estimates are explicit arguments of the Lean declarations. The unconditional mathematical conclusion above uses the two cited publications. The kernel statement counts lengths in $[0,M)$, where Lean’s total real division gives a value also at $N=0$. Removing this one length has no effect on upper asymptotic density.

`GrokStmt.upper_density_of_good_counts` proves the real-valued limit-superior estimate from the prefix counts. At the endpoint 4097, `GrokStmt.fixed_index_4096_from_estimates` gives the literal limit inferior and the literal upper density for the same index.

With the repository's Lean 4.33.1 Mathlib environment, `grok-dossier/lean-ci/run_all.sh` compiles the module after `GrokCor59`. A separate invocation of `leanchecker GrokCor59 GrokFixedIndex` replays the kernel declarations. The axiom reports list `propext`, `Classical.choice` and `Quot.sound`.
