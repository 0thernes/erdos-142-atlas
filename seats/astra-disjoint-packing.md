# Disjoint near-extremal progression-free sets

**APKG1** · class `problem` · status `fixed` · label `derived`. The target is variant 24, lines 1890–1894 of the owner's research transcript. GAC158 left its relation to the unrestricted extremal function open. The argument below answers that question for every fixed number of colors. Historical priority is `unverified`. [Transcript](../Google%20AI%20Search%20Ideas.txt#L1890-L1894) · [GAC158](grok-google-ai-claims.tsv)

## Statement

Fix an integer $k\ge3$. Write $r(n)=r_k(n)$ for the largest size of a subset of $[n]=\{1,\dots,n\}$ containing no nonconstant $k$-term arithmetic progression. Put $R=r(N)$. Start with **any** maximum set $A_1$ in $[N]$. For every integer $m\ge2$ there are pairwise disjoint $k$-AP-free sets $A_1,\dots,A_m\subseteq[N]$ satisfying

$$
|A_1|=R,\qquad |A_i|\ge R-i\,r(R) \quad (2\le i\le m).
$$

In particular, if $P_{k,m}(N)$ denotes the maximum total covered by $m$ disjoint $k$-AP-free colors, then for every fixed $k\ge3$ and $m\ge1$,

$$
\lim_{N\to\infty} \frac{P_{k,m}(N)}{r_k(N)}=m.
$$

The uncovered sites are allowed. A progression that uses both colors is allowed. For the rescaled condition in variant 24, every fixed $0<\theta<1$ admits a blue set of size at least $\theta R$ alongside **every** chosen red maximizer once $N$ is sufficiently large. The maximum red size is therefore exactly $R$ eventually. For a fixed blue requirement $pN$ with $p>0$, Szemerédi's theorem makes the constraint infeasible eventually. The theorem gives no conclusion at the endpoint $\theta=1$.

## Proof

Fix $1\le T\le N$. Suppose $U$ is the union of $j\ge1$ previously chosen disjoint $k$-AP-free sets in $[N]$. Each color contributes at most $r(T)$ points to any interval of $T$ consecutive integers, by translating its intersection into $[T]$. Count ordered pairs consisting of a red point $a\in A_1$ and a point of $U$ in the next $T$ sites. Counting by their difference gives

$$
\sum_{h=1}^T |(A_1+h)\cap U|
=\sum_{a\in A_1} |U\cap[a+1,a+T]|
\le R j\,r(T).
$$

Choose a shift $h$ for which the overlap is at most $\lfloor Rj\,r(T)/T\rfloor$. All red points whose translate falls beyond $N$ lie in the last $T$ sites, so at most $r(T)$ are lost at the boundary. Set

$$
A_{j+1}=((A_1+h)\cap[N])\setminus U .
$$

This class is disjoint from $U$. Translation and restriction preserve progression-freeness. In particular,

$$
|A_{j+1}|\ge R-r(T)-\left\lfloor Rj\,r(T)/T\right\rfloor .
$$

Taking $T=R$ proves the finite claim by induction. The powers of two in $[N]$ give an unbounded three-term-free example, so $R\to\infty$. Szemerédi's theorem for fixed $k$ now gives $r(R)/R\to0$. For fixed $m$, sum the bounds and use $P_{k,m}(N)\le mR$ to obtain the limit. The same inequalities permit $m=m(N)$ with $m\,r(R)/R\to0$, giving $P_{k,m}(N)/(mR)\to1$ in that range. [Szemerédi, Acta Arithmetica 27 (1975)](https://doi.org/10.4064/aa-27-1-199-245)

## Why the definitions matter

Variant 6 adds cross-midpoint exclusions. It forbids, for example, two red endpoints with a blue midpoint. Restricting a translated set to the complement of red controls coincidences of sites only. Under the equal-size comparison, direct enumeration first distinguishes the variants at $N=6$, where the maximum common size is 3 for variant 24 and 2 for variant 6. For variant 24 take red $\{1,2,4\}$ and blue $\{3,5,6\}$. Under variant 6, a full coloring of $[6]$ would require the three odd sites to have pairwise different colors because each pair has an occupied midpoint. Two colors cannot do that. The halves construction already gives $r_3(\lfloor N/2\rfloor)\le r_3^{\rm twin}(N)\le r_3(N)$ for variant 6. [Definition of variant 6](../Google%20AI%20Search%20Ideas.txt#L1648-L1655) · [Earlier halves argument, GR103](grok-google-ai-findings.tsv)

The proof allows arbitrary AP-free color classes. Imposing two complete concentric Behrend spheres is a further geometric constraint. Their sizes relative to $r_3(N)$ remain undetermined. The packing asymptotic uses the unknown $r_k(N)$ as its scale and supplies no explicit asymptotic formula for Erdős #142.

The same proof applies to a translation-invariant family of finite sets of integers closed under taking subsets. If its interval maximum $r(n)$ tends to infinity with $r(n)/n\to0$, then any fixed number of disjoint classes has total maximum asymptotic to that number times $r(n)$. Translation, local restriction, and vanishing density are the only family-specific inputs in the proof. A related primary source studies the minimum number of colors for complete interval coverage. A search for disjoint near-extremizers and for translation packing in hereditary families did not establish priority for this finite bound or its corollary. [Minimum Number of Colours to Avoid k-Term Monochromatic Arithmetic Progressions](https://www.mdpi.com/2227-7390/10/2/247)

## Finite checks

**APKG2** · class `issue` · status `accepted` · label `computer-assisted`. The standard-library checker enumerates all $k$-AP-free masks for $k=3,4,5$ and $1\le N\le16$. For every maximizing red set and every window length, it checks the pair-count inequality, boundary loss, and sizes of two successive extensions. It compares the first extension against an independent maximization over all submasks of the complement. An independent ternary-color enumeration compares the balanced definitions of variants 24 and 6 up to $N=9$. [Checker](../lab/astra_packing/check.py) · [Expected output](../lab/astra_packing/expected.txt)

Run `python -B lab/astra_packing/check.py --verify` from the project root. The 3,667 maximizer/window combinations each pass both extension checks. For $k=3,N=16$, there are 14 red maximizers of size eight. The smallest over these red choices of the best possible blue size is five. Optimizing total coverage over both colors gives 14.

| SHA-256 input or output | Digest |
|---|---|
| Original transcript, Git LF bytes at `24d254e` | `a731de6a44d61aeb96d6781ae7e5a0d3f56621eeaef357fae43ff6ec7ce42b97` |
| GAC158 source table, Git LF bytes at `24d254e` | `8a722abd48dda7015e635287e104d873955a870510485a95881db51a64478057` |
| Self-contained checker including the parameter grid, LF | `83f0659742ecf79e4bb173c0b5773a2aa44669eccbadbf4e28eac8b3bcb11c56` |
| Standard output (UTF-8, LF) and expected output | `a915794b1feeba0e71e2b8b4ba3b220e8591a7243d13dbee37b4c11d60e2786d` |
