> **Current status / errata (added 2026-12-01, Lane E audit; the proof below is dated evidence from 2026-11-29 and is not rewritten).**
> Live corrections and dispositions concerning this note are FINDINGS ACWIN and APROGTR (fixed), ADBL2 and ADBL3 (accepted) and MC09 (open: O'Bryant's $r_{k,D}$ counts degree-$D$ polynomial progressions, a different object from the bounded-difference density $\beta_k(D)$ used here). The certified values of $\beta_k(D)$ are in `BOUND_ZOO.csv` and `lab/out/beta3.csv`.

## Comparing bounded differences with the unrestricted extremum

Fix $k\ge3$. Write $r(n)=r_k(n)$ for the largest size of a subset of $[n]=\{1,\dots,n\}$ containing no nonconstant $k$-term arithmetic progression, and $\delta(n)=r(n)/n$. For an integer $D\ge1$, let $f_{k,D}(n)$ be the analogous maximum when the forbidden common differences are $1,\ldots,D$. Write $\beta_k(D)=\lim_{n\to\infty} f_{k,D}(n)/n$. Partitioning an interval proves subadditivity of $f_{k,D}$, so this limit exists. The length $L_D=(k-1)D+1$ has a special role. It accommodates a progression of difference $D$, and every progression it accommodates has difference at most $D$.

Raff and Zeilberger introduced this bounded-difference problem, proved eventual additive periodicity at fixed $k,D$, and obtained the rational limiting slope they denote by $\alpha_{k,D}$ in their arXiv paper. This slope is $\beta_k(D)$. They explicitly proposed relating its decay to the unrestricted extremal function. The comparison below quantifies how accurately it recovers $\delta(L_D)$ on typical scales. Its proof uses a short-range estimate for changes in dyadic density that also occurs in Pollard and OpenAI Codex's November 27 counting manuscript. Their estimate compares the number of unrestricted progression-free subsets with the largest size of one such subset. The quantity compared here is the fixed-difference limiting slope. The calculation below carries no claim of priority. [Raff and Zeilberger](https://arxiv.org/abs/0907.2831) · [Pollard and OpenAI Codex, pp. 2–3](https://open-author-production.up.railway.app/files/a4fba6ae-5124-488d-923f-8a196f86215b.pdf)

### A uniform bound on multiplicative windows

Put $\alpha=1/\lceil\log_2 k\rceil$, and use natural logarithms unless a base is indicated. Define $E(D)=\log(\delta(L_D)/\beta_k(D))$. For every real $Y\ge1$ and every integer $H\ge2$,

$$
0\le \frac1H\sum_{Y\le D<2^H Y}\frac{E(D)}{D}
\ \ll_k\ \frac{\log(H+2)}{H^{1-\alpha}}.
$$

The implied constant is independent of the starting point $Y$. The harmonic weight $\sum 1/D$ of such a window is $H\log 2+O(1)$ uniformly in $Y$. In particular, for each fixed $\varepsilon>0$, the fraction of that weight on which $\delta(L_D)/\beta_k(D)>1+\varepsilon$ tends to zero as $H\to\infty$, uniformly in $Y$. This formulation allows the starting point to depend arbitrarily on $H$. It continues to allow individual exceptional octaves at arbitrarily large scales.

**Pointwise bounds.** Every block of $L_D$ integers in a bounded-difference-free set contains at most $r(L_D)$ elements. Partitioning and passing to the limit gives $\beta_k(D)\le\delta(L_D)$. In the opposite direction, put an unrestricted extremizer of length $t$ in each period of length $t+D$, followed by $D$ empty places. Between occupied positions in distinct blocks the distance is at least $D+1$. Thus a progression with positive step at most $D$ stays in a single block, where the choice of the extremizer excludes it. It follows that $\beta_k(D)\ge\delta(t)/(1+D/t)$ for every positive integer $t$. Taking $t=L_D$ gives the pointwise control $0\le E(D)\le\log(1+D/L_D)<\log(k/(k-1))$. This also bounds contributions from the smallest lengths.

For a concrete boundary effect, take $k=3$ and $D=2$. The set $\{1,2,4,5\}$ is progression-free and five consecutive occupied points contain a triple, so $\delta(5)=4/5$. On the infinite line the periodic word $110$ has density $2/3$. Steps $1$ and $2$ each visit all three residue classes in three terms and encounter the missing class. Conversely, forbidding difference $1$ permits at most two occupied positions in every block of three. Therefore $\beta_3(2)=2/3$ and $\delta(5)/\beta_3(2)=6/5$. The finite interval can fit an extra occupied point at its boundary. The uniform theorem allows this behavior at a particular $D$ while constraining the frequency of large relative discrepancies.

**Control of changes in density.** Set $F(i)=\log(2^i/r(2^i))$ for integers $i\ge0$. Partitioning into halves shows $F(i+1)\ge F(i)$. The Behrend–Rankin construction gives $F(i)\ll_k(1+i)^\alpha$. We will need the same type of bound for $F(b)-F(a)$ uniformly in the starting index $a$. [O’Bryant's quantitative form of the construction](https://arxiv.org/abs/0811.3057)

For integers $m,v\ge1$, choose unrestricted extremizers $A\subset\{0,\ldots,m-1\}$ and $B\subset\{0,\ldots,v-1\}$. The integers $x+2my$ with $x\in A,y\in B$ are distinct and lie in $[0,2mv)$. In any progression among them, each successive second difference of the low digits is divisible by $2m$ and has absolute value at most $2(m-1)$. Hence every such difference vanishes. The low digits form an integer progression of length $k$, which must be constant since $A$ excludes nonconstant progressions in either orientation. The high digits now also form a progression and are constant by the same argument. Translation gives $r(2mv)\ge r(m)r(v)$. Substituting $m=2^a$ and $v=2^{b-a-1}$ gives, for any $b>a\ge0$,

$$
0\le F(b)-F(a)\le\log 2+F(b-a-1)\ll_k(1+b-a)^\alpha .
$$

The dependence on the length $b-a$ is essential for a bound uniform in $Y$. The weaker estimate $F(b)\ll_k b^\alpha$ alone would lose this uniformity at large starting scales.

**Proof of the window bound.** For a shell index $j=\lfloor\log_2 L_D\rfloor$, choose an integer $1\le h\le j$. Put $s=2^{j-h}$ and $t=2^{j+h}$. Tiling $[L_D]$ by at most $\lceil L_D/s\rceil$ intervals of length at most $s$ gives $\delta(L_D)\le\delta(s)(1+s/L_D)$. Combine this with the padded construction of period $t+D$. Since $s/L_D\le2^{-h}$ and $D/t\le 2^{1-h}/(k-1)$, one obtains

$$
E(D)\le F(j+h)-F(j-h)+O_k(2^{-h}).
$$

Let $M_j$ be the supremum of $E(D)$ over the shell, with value zero for an empty shell. Consider any $H$ consecutive indices starting at $J\ge0$, and use $h=\lceil\log_2(H+1)\rceil$. There are at most $h$ indices with $j<h$, whose contribution is $O_k(h)$ by the pointwise bound. For the others put $a=\max(J,h)$. Each nonnegative increment of $F$ occurs at most $2h$ times when summing $F(j+h)-F(j-h)$ over $a\le j<J+H$. If this range is nonempty, its sum is at most

$$
2h\big[F(J+H+h)-F(a-h)\big]\ll_k h(1+H+2h)^\alpha .
$$

The sum of the padding errors is $O_k(H2^{-h})=O_k(1)$. We have proved $\sum_{J\le j<J+H}M_j\ll_k H^\alpha\log(H+2)$ at every starting index. Each shell of nonempty integer differences has harmonic weight $O_k(1)$, by comparison with an integral. As $D$ ranges over $[Y,2^H Y)$, the values of $L_D$ have ratio at most $2^H$. They meet at most $H+2$ consecutive shells. Applying the last estimate with $H+2$ proves the assertion.

**An explicit density-one conclusion.** On blocks $J\le j<2J$ with $J$ a power of two, discard the shells with $M_j>J^{-(1-\alpha)/2}$. At most $O_k(J^{(1+\alpha)/2}\log(J+2))$ shells are discarded per block. Sum these bounds geometrically up to the last block, including a partial block by using its full upper bound. The omitted differences have harmonic weight $o(\log X)$ up to $X$. On the retained differences the ratio tends to one. A pointwise conclusion at every $D$ would require an argument that controls the remaining shells individually.

### What this tells us about extremizers

The same variation estimate also constrains the placement of points inside extremizers. Fix an integer $q\ge1$. For $N=2^j$, write $R=r(N)$, take any unrestricted progression-free $A\subset[N]$ with $|A|\ge(1-\zeta)R$, and let $P\subset[N]$ be any progression segment with positive step $d\le q$, including ordinary intervals. Set $p=|P|/N$. For $j\ge h$, put $m=2^{j-h}$ and $V=F(j)-F(j-h)$. Divide $P$ into pieces of at most $m$ consecutive terms. Each contains at most $r(m)$ points of $A$, since passing to term indices preserves progressions. The complement of $P$ splits into at most $d+1$ segments along the residue classes modulo $d$. Tiling them the same way gives

$$
1-\zeta-e^V\big(1-p+(d+1)2^{-h}\big)
\ \le\ \frac{|A\cap P|}{R}\
\le\ e^V\big(p+2^{-h}\big).
$$

When $V\le1$, the absolute difference from $p$ is at most $\zeta+O(V+(q+1)2^{-h})$. When $V>1$, the trivial discrepancy bound $1\le V$ suffices. Consequently the supremum of the discrepancy, simultaneously over all such sets and segments, has mean at most $\zeta+O_{k,q}(H^{\alpha-1}\log(H+2))$ over any $H$ consecutive indices. This follows by the preceding sum of increments with the same choice of $h$, treating early indices by the trivial bound. Along typical dyadic scales, extremizers therefore distribute their mass evenly across macroscopic subintervals and fixed residue classes. The estimate concerns one segment at a time, uniformly in its location. Correlations between several points, including the progressions whose absence defines the problem, can persist.

Finally, the padding argument identifies a sufficient hypothesis for an all-length comparison. If $\delta(\lfloor cn\rfloor)/\delta(n)\to1$ for every fixed $c>0$, use $t=ML_D$ for fixed integer $M$. The ratio $\delta(L_D)/\beta_k(D)$ then has limit superior at most $1+1/((k-1)M)$. Letting $M\to\infty$ proves convergence to one at every difference bound. Establishing that slow variation, or finding an explicit equivalent for either density, is a further mathematical problem.

There is a converse transfer if one can first prove slow variation for the bounded-difference slope. Set $D_n=\lfloor(n-1)/(k-1)\rfloor$. Every progression inside $[n]$ has step at most $D_n$, so partitioning into blocks of length $n$ gives $\beta_k(D_n)\le\delta(n)$. Apply padding to the same interval with the smaller difference bound $D'=\lfloor D_n/M\rfloor$. This gives $\delta(n)\le(1+D'/n)\beta_k(D')$. If $\beta_k(\lfloor cD\rfloor)/\beta_k(D)\to1$ at every fixed $c>0$, these inequalities, first as $n\to\infty$ and then as $M\to\infty$, imply $\delta(n)\sim\beta_k(D_n)$ for all integer lengths. Monotonicity of $\beta_k$ lets one squeeze bounded rounding errors between dilations $c-\varepsilon$ and $c+\varepsilon$, giving slow variation of $\delta$ as well. Starting from slow variation of $\delta$, the preceding paragraph gives slow variation of $\beta_k$ by the same comparison at $L_D$. Here the rounding error is harmless because changing the interval by a bounded number of points changes $r$ by at most that number, and $r(n)\to\infty$. Thus proving slow variation for either function would transfer a pointwise asymptotic for one into a pointwise asymptotic for the other.
