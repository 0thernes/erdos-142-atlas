# Exact values and counts at the one-deletion boundary

**ABDY1 Â· error Â· derived Â· fixed.** The previous GA12/GA18 interpretation said that deleting the midpoint sufficed for every $k\ge\lceil(N+1)/2\rceil$ with $k\le N$. At $N=7,k=4$, the interval progressions of step one have unique common site 4. The additional progression $1,3,5,7$ misses it. Two deletions are necessary and sufficient. The original experiment already reports 5. Its table also gives $r_6(11)=9$. [Original data](../lab/out/experiments.json) Â· [Earlier statement](https://github.com/0thernes/erdos-142-atlas/blob/24d254e/lab/EXPERIMENTS_2026-11-30.md)

For integers $k\ge3$ and $1\le N\le2k$, the number of attaining subsets counts reflections separately.

| Range | $r_k(N)$ | Number of attaining subsets |
|---|---:|---:|
| $N<k$ | $N$ | 1 |
| $k\le N\le2k-2$ | $N-1$ | $2k-N$ |
| $N=2k-1$, $k$ odd | $N-1$ | 1 |
| $N=2k-1$, $k=2m$ | $N-2$ | $3m(m+1)/2$ |
| $N=2k$ | $N-2$ | $\lceil k/2\rceil^2$ |

Complementation identifies a maximizer with a smallest set of sites meeting every progression. The threshold at which a single deletion first fails is the classical mixed van der Waerden number with color lengths $2,k$. Its parity dependence is given in Landman and Robertson, exercise 2.6. The multiplicity computation below accompanies that known threshold. Historical priority for the counts is unverified. [Ramsey Theory on the Integers, exercise 2.6](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/BOOKS/RTI-LR.pdf)

### Proof

Below $k$ the entire interval is allowable. From $k$ through $2k-2$ every progression has step one. The common sites of all length-$k$ intervals form $[N-k+1,k]$, of size $2k-N$.

At $N=2k-1$, the intersection becomes the singleton $k$. The only other progression is the odd sites. For odd $k$ the central site meets both families. For $k=2m$ even, a minimum transversal is a pair. If one site is $k$, the other must be one of the $k$ odd sites. Otherwise the two sites $x<y$ must straddle $k$ strictly, have $y-x\le k$, and include an odd site. These conditions bound the three consecutive runs avoiding both sites by $k-1$ and meet the odd progression. For a difference $2j$, there are $j$ such pairs, for $1\le j\le m$. For difference $2j+1$, there are $2j$ such pairs, for $1\le j<m$. Adding these counts and the $k$ pairs through the center gives $3m(m+1)/2$.

At $N=2k$, two disjoint runs of length $k$ force at least two deletions. For a pair $x\le k<y$, the pair meets every run if and only if $y-x\le k$. The two step-two progressions are the parity classes, so the difference $y-x$ must be odd. No larger step fits. For each odd $s\le k$ exactly $s$ pairs straddle the middle with difference $s$. Their sum is $\lceil k/2\rceil^2$. The pair $k,k+1$ gives an explicit witness.

**ABDY2 Â· issue Â· computer-assisted Â· accepted.** The independent checker generates every progression, searches deletions of size zero, one, and two, and counts minimum transversals for every $3\le k\le50$ and $1\le N\le2k$. It also checks the supported rows of the original ILP output. Run `python -B lab/astra_boundary/check.py`. [Checker](../lab/astra_boundary/check.py)


The run checked 2,544 interval/length pairs and 99 previously stored experimental values. LF SHA-256 digests are `e5b076e0f370c39cb166606626e25cf0f0aaae797d7f84a03c5b38ca2cba5ddc` for the checker and `a8543c1784668efef0a0a5bd34c52dab1c6a4677afe5c525704f72861eb8cfb0` for the original input table.
