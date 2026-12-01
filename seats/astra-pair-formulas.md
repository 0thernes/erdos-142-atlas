# Exact densities for two prescribed progression differences

**Scope and provenance.** This November 29, 2026 note gives a paper derivation for every pair of differences at progression length three. Its general theorem applies whenever one of the two primitive differences is divisible by the progression length. Both the formulas and their proofs have status **derived**. The finite numerical checks at the end have status **computer-assisted**. The finite-range density framework, rationality and computation of periodic extremizers predate this work. Raff and Zeilberger treated bounded spacings, and their accompanying work includes periodic witnesses. Frankl, Kupavskii and Sagdeev studied densities avoiding translates of a three-point shape and its reflection. Here both the shapes $\{0,a,2a\}$ and $\{0,b,2b\}$ must be avoided simultaneously. A targeted search did not settle priority for the two-difference formula. The general proofs here have no accompanying Lean verification. [Raff and Zeilberger](https://arxiv.org/abs/0907.2831) · [Frankl, Kupavskii and Sagdeev](https://arxiv.org/abs/2203.03873)

## Definitions

Fix an integer $k\ge3$ and a finite nonempty set $S$ of positive integers. Let $f_{k,S}(n)$ be the greatest cardinality of a subset of $[n]$ containing no $k$-term progression of common difference in $S$. Define $\beta_k(S)=\lim_{n\to\infty}f_{k,S}(n)/n$. Partition into two intervals to obtain subadditivity and hence existence of the limit. This density can be attained by a periodic binary word. To see this, store the last $(k-1)\max S$ bits, append any bit that completes no forbidden progression, and weight the transition by the appended bit. Repeating a maximum-mean directed cycle gives a word with that density. Conversely, an arbitrarily long admissible walk splits into cycles and a remainder of bounded length, so its limiting upper weight per step is bounded by the maximum cycle mean. Initial conditions affect only a bounded prefix. This permits averages below to be taken over a uniform translate of a periodic maximizing word.

Dividing every difference by $g=\gcd(S)$ preserves $\beta_k(S)$. Each progression stays in one residue class modulo $g$. Restriction to the classes gives the upper bound after rescaling, and inserting the same admissible word in each class gives the lower bound. A **primitive** pair has greatest common divisor one.

## The exact formula at length three

For a primitive pair of distinct positive integers $\{a,b\}$ the following list is exhaustive.

| Condition | $\beta_3(\{a,b\})$ |
|---|---:|
| $3\nmid ab$ | $2/3$ |
| $3\mid v$, $u\equiv1\pmod 3$, where $\{a,b\}=\{u,v\}$ | $\displaystyle\frac23-\frac{2}{3(u+2v)}$ |
| $3\mid v$, $u\equiv2\pmod 3$, where $\{a,b\}=\{u,v\}$ | $\displaystyle\frac23-\frac{1}{3(u+v)}$ |

The least density is $4/7$, attained exactly by dilations of $\{1,3\}$. In the second row $u+2v\ge7$, with equality only for $(u,v)=(1,3)$. Its next possible denominator is $10$, giving $3/5$ for $(4,3)$. The third row starts at $u+v=5$, giving $3/5$ only for $(2,3)$. Thus the next value above the minimum is exactly $3/5$, leaving a gap of $1/35$. Along primitive pairs with $\max(a,b)\to\infty$, the density tends to $2/3$. In the two nonconstant rows its deficit from $2/3$ has order $1/\max(a,b)$.

For a direct check of the minimizer, an occupied set of five in $[7]$ needs two vacancies to hit all consecutive triples. The only possible pairs of vacancies are $\{2,5\}$, $\{3,5\}$ and $\{3,6\}$. Each leaves the triple $\{1,4,7\}$ occupied. Tiling by intervals of length seven proves the upper bound. Residues $\{0,2,3,5\}\pmod7$ give the matching lower bound. Their complements hit all cyclic triples of steps one and three. An earlier suggested residue set $\{0,1,4,5\}$ fails because the step-three triple $1,4,0$ is occupied.

**Exact finite extremum for the minimizing pair.** Write $f(n)=f_{3,\{1,3\}}(n)$. For every $n\ge0$ other than five, $f(n)=\lceil 4n/7\rceil$, and $f(5)=4$. Thus the sharp uniform surplus bound is $7f(n)\le4n+8$. To see why the exceptional five-site surplus cannot persist, index the twelve sites from zero. Eight occupied sites would force four points in each end five-site window because each complementary seven-site window has at most four. Avoiding three consecutive occupied sites forces both end windows to be `11011`, which occupies the forbidden triple $1,4,7$. The bound $f(12)\le7$ propagates by adding seven-site blocks. The full Lean proof includes the periodically shifted lower construction and every remainder class. Priority for this exact finite formula remains unverified. [Proof and replay](../lab/sparse_formal/one_three_density.md) · [Lean theorem](../lab/sparse_formal/OneThreeDensity.lean)

## Equality at the single-difference upper bound

For every finite nonempty $S$, put $g=\gcd(S)$. Then

$$
\beta_k(S)=\frac{k-1}{k}
\quad\Longleftrightarrow\quad
\gcd(d/g,k)=1\ \text{for every }d\in S.
$$

Work with the normalized set. Write $h(n)=1$ for a vacancy and $h(n)=0$ for an occupied site in a periodic extremizer. For any $d\in S$, each $k$-window along $d$ contains a vacancy. Averaging gives $\mathbb E h\ge1/k$. At equality the window sums are identically one. Subtract consecutive sums to get $h(n+kd)=h(n)$ for every $d\in S$. Bézout's identity gives period $k$ because the normalized differences have greatest common divisor one. There is exactly one vacant residue in each period. A step $d$ visits that residue from every start in $k$ terms precisely when $d$ is a unit modulo $k$. Conversely, leaving residue zero vacant modulo $k$ works for all such units. This argument describes every periodic maximizing word at equality. Before normalization, each residue class modulo $g$ may choose its own vacant class in the rescaled period.

## A formula for all residues when one difference is divisible by $k$

Let $\{u,v\}$ be primitive and $k\mid v$. Write $u=k\ell+r$, $1\le r\le k-1$, and $c=k-r$. Define $P=u+cv=kq+r$. Then

$$
\boxed{\displaystyle
1-\beta_k(\{u,v\})=\frac{q+1}{P}
=\frac1k+\frac{c}{kP}.}
$$

In particular $u\equiv-1\pmod k$ gives a deficit of $1/[k(u+v)]$ from the occupied density $(k-1)/k$. For $u\equiv1\pmod k$ the deficit is $(k-1)/[k(u+(k-1)v)]$. Together with the equality criterion these give the three rows for $k=3$.

### Upper bound on the occupied density

Write $z=\mathbb E h=1/k+\varepsilon$. The nonnegative excess
$e(n)=\sum_{i=0}^{k-1}h(n+iu)-1$ has mean $k\varepsilon$. Since
$h(n+ku)-h(n)=e(n+u)-e(n)$, the probability of a directed change from zero to one at shift $ku$ is at most $k\varepsilon$. If a path of $v/k$ such shifts starts at zero and ends at one, it has a directed change on at least one edge. Translation invariance gives

$$
\Pr\big(h(n)=0,\ h(n+uv)=1\big)\le v\varepsilon.
$$

Consider the $u$ consecutive sites with indices $0,\ldots,u-1$ along the $v$-track starting at $n$. Their vacancy count $W$ is at least $\ell$, by partitioning off $\ell$ disjoint $k$-windows. Suppose $W=\ell$ and $\ell\ge1$. Write $L,R$ for the lengths of their initial and final occupied runs. Each of the $\ell-1$ internal occupied runs has length at most $k-1$. Counting occupied sites gives $L+R\ge k-1+r$. Since $L,R\le k-1$, both are at least $r$ and $L\ge k-R$. Among the first $k-R$ sites immediately after the window there must be a vacancy. Its index is $u+j$ with $0\le j<k-R\le c$. Position $j$ is occupied because $j<L$. This exhibits a directed change between two sites separated by $uv$.

If $\ell=0$, all $u=r$ sites are occupied on the event $W=0$. The first vacancy in the succeeding $k-u=c$ sites has index $u+j$. The earlier site with index $j$ is occupied by choice of the first vacancy, including when $j\ge u$. This supplies exactly the same directed change, and covers $u=1$. A union bound over $j=0,\ldots,c-1$ now gives $\Pr(W=\ell)\le c v\varepsilon$. As $W\ge\ell+1$ everywhere else,

$$
\ell+1\le \mathbb EW+\Pr(W=\ell)
\le uz+cv\varepsilon
=u/k+(u+cv)\varepsilon .
$$

Consequently $\varepsilon\ge c/(kP)$.

### An attaining periodic construction

Both $k$ and $v$ are invertible modulo $P$. Indeed $\gcd(k,u)=\gcd(v,u)=1$ since $k\mid v$ and the pair is primitive. Put $t=k^{-1}\pmod P$ and relabel the cyclic positions by multiplication by $tv^{-1}$. The two common differences become $t$ and $-ct$. In the relabeled period leave the $q+1$ residues $0,\ldots,q$ vacant. A set of cyclically ordered points whose largest gap is at most $q+1$ meets every translate of this vacant interval, since the longest consecutive run between points then has at most $q$ sites.

For difference $t$, take $1\le t<P$ and write $kt=hP+1$. Then $hc\equiv1\pmod k$. The sorted representatives of the $k$ points $jt\bmod P$, $0\le j<k$, are $(pP+j)/k$ with $p=hj\bmod k$ running through $0,\ldots,k-1$ in increasing order. Their order agrees with the order of $p$ because $P>k-1$. When $p$ increases cyclically by one, the change in the index $j$ is $c$ or $c-k$. Including the final gap back around the period, the gap sizes are therefore $(P+c)/k=q+1$ and $q$. For difference $ct$, one has $ct\equiv q+1\pmod P$ since $k(q+1)=P+c$. The points $0,q+1,\ldots,(k-1)(q+1)$ occur in this order. The last gap is $q-c+1\ge1$ because $P=u+cv\ge1+ck$ implies $q\ge c$. All gaps are at most $q+1$, and reflection preserves this property for $-ct$. Every translate of either progression meets a vacancy. This finishes the construction, including progressions that wrap around the end of the period.

## The worst pair for each prime length

Let $\gamma_k(2)=\inf_{|S|=2}\beta_k(S)$. For every prime $k\ge3$,

$$
\gamma_k(2)=\frac{(k-1)^2}{k^2-k+1},
$$

and the minimizing pairs are exactly the positive dilations of $\{1,k\}$. Indeed, a primitive pair of units has density $(k-1)/k$. For all the other primitive pairs the deficit from this density is $1/[k(v+u/c)]$. Here $v\ge k$, $u\ge1$ and $c\le k-1$, so $v+u/c\ge k+1/(k-1)$. Equality forces and is attained by $v=k$, $u=1$.

### A finite reduction at every length

The minimax question for a fixed composite $k$ also reduces to finitely many primitive pairs. Write $d_0=(k-1)^2/(k^2-k+1)$, the density for $\{1,k\}$. A unit-circle phase $x$ in the open interval

$$
I=\big(d_0/(k-1),\,1-d_0\big)
$$

has $(k-1)x<1$, and the largest circular gap between $0,x,\ldots,(k-1)x$ is $\max(x,1-(k-1)x)<1-d_0$. The length of $I$ equals $1/(k^2-k+1)$. For normalized $a<b$ with $b\ge k^2-k+1$, fix an irrational $y\in I$ and solve $bt=y\bmod1$. The possible phases $at$ form a translated grid of spacing $1/b$ because $\gcd(a,b)=1$. Its irrational displacement precludes equality with either rational endpoint, so some choice has $at\in I\bmod1$ as well. Thus each of the two orbit shapes has maximum gap strictly smaller than $1-d_0$. A common vacancy arc of length strictly between these two numbers (the larger gap and $1-d_0$) meets every translate of both shapes. Pulling it back under rotation by irrational $t$ gives occupied density strictly greater than $d_0$ by equidistribution. Therefore only primitive pairs with $b<k^2-k+1$ need be checked to compute $\gamma_k(2)$, with the finite-state method giving each remaining density exactly.

### The composite case $k=4$

In fact $\gamma_4(2)=2/3$, with equality precisely for dilations of $\{1,2\}$. The prime formula evaluated at four gives $9/13$, which exceeds this value.

To prove the upper bound for $\{1,2\}$, list the positive gaps $g_i$ between successive vacancies of a periodic maximizing word, allowing an even multiple of the period. Every gap is at most four. A gap of four has endpoints of the same parity. The nearest vacancies of the opposite parity on either side are at most eight units apart because each four-term window of step two has a vacancy. Hence $g_{i-1}+4+g_{i+1}\le8$. A gap of four has no neighboring gap of four and its two neighbors contribute at least two units in total to the deficits $(3-g_j)_+$. Each neighboring deficit can appear at most twice when summing over the gaps of four. Consequently the total deficit is at least the number of gaps of four. The mean gap is at most three. A period $011$ attains the bound.

For the converse, repeat the rotation argument with $d_0$ replaced by $2/3$. The phase interval is $(2/9,1/3)$, of length $1/9$, so any primitive pair with $b\ge9$ has strictly larger density. For $b\le8$ two odd steps give $3/4$ by the equality criterion, and a step divisible by four gives at least $9/13$ by the general formula. The remaining primitive pairs other than $\{1,2\}$ have the following witnesses. In a modular row use the positions $tx\bmod p$ and leave $g$ consecutive residues vacant. For each allowed difference the maximum gap among its four orbit points is at most $g$, so the occupied density is $1-g/p$.

| Steps | $p$ | $t$ | $g$ | Occupied density |
|---|---:|---:|---:|---:|
| $2,5$ | 7 | 1 | 2 | $5/7$ |
| $1,6$ | 7 | 2 | 2 | $5/7$ |
| $5,6$ | 11 | 5 | 3 | $8/11$ |
| $2,7$ | 13 | 5 | 4 | $9/13$ |
| $6,7$ | 13 | 5 | 4 | $9/13$ |

For $\{2,3\}$ use the six vacant residues $\{0,1,5,8,12,13\}\pmod{20}$. Within each parity the vacancy gaps are at most eight. Multiplication by $7$, the inverse of $3$ modulo $20$, gives sorted residues $0,4,7,11,15,16$ whose gaps are at most four. Both types of progression meet a vacancy, and the occupied density is $7/10$. This exhausts the primitive cases for the claimed minimum.

The same gap count determines one pair at every even $k\ge4$. For $\{1,2\}$ the vacancy gaps satisfy $g_i\le k$. A gap of length $k$ has endpoints of the same parity, while the surrounding opposite-parity vacancies are at distance at most $2k$. Thus its neighboring gaps sum to at most $k$ and contribute at least $k-2\ge2$ units to the deficits $(k-1-g_j)_+$. Each deficit is charged at most twice. The mean gap is at most $k-1$, and one vacant residue modulo the odd period $k-1$ attains it because steps one and two are units there. Consequently $\beta_k(\{1,2\})=(k-2)/(k-1)$, which is smaller than the prime minimax expression by $1/((k-1)(k^2-k+1))$. This supplies an upper bound for the minimum over all pairs at each even length.

### Every length one greater than an odd prime

For every odd prime $p$ the preceding upper bound is sharp:

$$
\gamma_{p+1}(2)=\frac{p-1}{p}.
$$

The pair $\{1,2\}$ attains it by the even-length gap argument. For the reverse inequality, normalize any pair to have greatest common divisor one. If $p$ divides neither step, leave residue zero vacant modulo $p$. Any $p$ consecutive terms along either step visit every class. Otherwise let $v$ be the step divisible by $p$ and $u$ the other step. Write $Q=p^h$ for the exact power of $p$ dividing $v$, and $M=pQ$. Multiplication by $t=u^{-1}(Q-1)\bmod M$ permutes the residues. In these coordinates a progression of step $v$ visits the entire coset of the subgroup of order $p$ in its first $p$ terms, because $\gcd(tv,M)=Q$. The cyclic gaps of its orbit are all $Q$. The $p+1$ terms along step $u$ have phases

$$
0,Q-1,2(Q-1),\ldots,p(Q-1)=M-p .
$$

Their consecutive gaps are $Q-1$, with closing gap $p\le Q$. Therefore any interval of $Q$ consecutive residues meets every translate of both shapes. Leave exactly such an interval vacant in the relabeled coordinates. The occupied density is $1-Q/M=1-1/p$. This argument permits $v$ to have arbitrarily large $p$-adic valuation.

### The minimizers at length six

At $k=6$, the value $\gamma_6(2)=4/5$ thus follows without a computer. The primitive pairs attaining it are exactly $\{1,2\},\{1,3\},\{1,4\}$. The following finite certificates give the classification of ties status **computer-assisted**.

For $a<b$ with $\gcd(a,b)=1$ and $b\ge25$, use the phase interval $(4/25,1/5)$ in the grid argument above. For a phase $x$ in this interval the six orbit points $0,x,\ldots,5x$ have largest gap $\max(x,1-5x)<1/5$. The interval has length $1/25$, so both phases can be chosen strictly inside it, including at $b=25$ by irrational grid displacement. The occupied density for those pairs is strictly greater than $4/5$.

There are 179 primitive pairs with $b\le24$. The certificate file gives an explicit period for each. The verifier checks every cyclic starting point at both specified differences. For 159 pairs the witnesses use modular arcs. A further 17 use the listed vacant residues of a periodic word. All 176 have density strictly greater than $4/5$. Each of the three candidate minimizers admits the word of period five with a single vacancy. [Finite certificates](../lab/sparse_formal/k6_pair_certificates.json) · [Replay program](../lab/sparse_formal/verify_k6_pairs.py)

For the upper bounds at the three minimizers, the file includes an integer potential $H$ on every state of a finite graph. Store the last $5b$ bits with the newest bit at position zero. Appending zero is always legal. Appending one is legal precisely when, for each $d\in\{a,b\}$, at least one of the five earlier positions at offsets $d-1,2d-1,\ldots,5d-1$ is zero. For every legal transition $s\to s'$ appending $x\in\{0,1\}$ the verifier establishes

$$
H(s')-H(s)\ \ge\ 5x-4.
$$

Summing along a word bounds five times its occupied count by four times its length plus the range of $H$. Every admissible word is included by starting with zeros. Thus the asymptotic upper bound is $4/5$. Including even the states with invalid internal histories in this check is harmless. The verifier checked 1,988 edges on 1,024 states for $\{1,2\}$, 63,552 edges on 32,768 states for $\{1,3\}$, and 2,033,664 edges on 1,048,576 states for $\{1,4\}$. The standard-library Python replay command from the repository root is:

~~~sh
python -B lab/sparse_formal/verify_k6_pairs.py
~~~

The verified certificate JSON has SHA-256 **8699ca2b3aa72e3295b262e10b1917025eeb701a624c64da6c0627d98afbd036**. The verifier has SHA-256 **93c7529a11d6b4427e8b4cb95d20721d3bd40f67ecdb582e563131ce4c348dee**. Discovery used a short-period arc enumeration, SAT to propose 17 additional words, and a maximum-weight walk recurrence to propose the three vertex potentials. The replay reads the proposed objects and checks their defining inequalities directly.

## Computational checks and remaining cases

An exact finite-state computation reproduced the following sample. The program maximizes weights of walks of successive lengths until the normalized vector of terminal scores repeats. A repeat certifies its additive growth over one period. The sample includes both intermediate residues modulo five.

| $k$ | Primitive steps | Reachable states | Maximum density |
|---:|---:|---:|---:|
| 4 | 1, 4 | 2,872 | $9/13$ |
| 4 | 3, 4 | 3,375 | $5/7$ |
| 4 | 3, 5 | 24,389 | $3/4$ |
| 5 | 2, 5 | 831,744 | $13/17$ |
| 5 | 3, 5 | 878,400 | $10/13$ |

Run from the repository root. The tested source file had SHA-256 **c1c95374f12135125b506f10721e56b21b6a7fdfc21bcfa831ebf00a27892a90**.

~~~python
# Run with python -B from the repository root.
import runpy

module = runpy.run_path("erdos142-codex-computation/finite_range.py")
for k, steps in [(4, (1, 4)), (4, (3, 4)), (4, (3, 5)),
                 (5, (2, 5)), (5, (3, 5))]:
    states, incoming = module["build_graph"](k, steps)
    density = module["find_density"](states, incoming)
    print(k, steps, len(states), density)
~~~

For prime $k$, the formulas classify every pair, since each difference is either zero or a unit modulo $k$. For composite $k$, pairs such as $\{2,3\}$ at $k=6$ have neither a difference divisible by $k$ nor two units. The equality criterion gives a strict deficit and the automaton computes each individual case. A symbolic formula covering those pairs and a closed minimax expression for all composite lengths remain outside the derivation. Theorems for two prescribed differences do not give an asymptotic formula for $r_k(n)$ with all admissible differences.
