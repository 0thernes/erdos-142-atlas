---
title: "Erdős #142"
subtitle: "Progression-free sets, local obstructions, and the cost of changing scale"
date: "November 29, 2026"
---

> **Current status / errata (added 2026-12-01, Lane E audit; the report below is dated evidence from 2026-11-29 and is not rewritten).**
> The live registers are `BOUND_ZOO.csv`, `FINDINGS.tsv` and `CLAIMS.md`; the current frontier summary is in `ATLAS.md` and in the errata block of `FRONTIER.md`. Since this report the three-term lower-bound constant has become $2\sqrt{\log(250/73)}\approx2.219010$ (555tery, kernel-checked, B050) and, reported only, $C\sqrt{\ln 2}<2.17035$ (Elsholtz–Roth, arXiv:2611.40206v1, ERB01). The bounded-difference ladder now runs well past the cutoffs discussed here (see `AGENTS.md` and `lab/out/beta3.csv`). Erdős #142 remains open.

## The question and the result of this investigation

How many integers can we keep from $1$ through $N$ if we must discard at least one term of every $k$-term arithmetic progression? Call the maximum $r_k(N)$. Erdős asked for a formula predicting this number with relative error tending to zero as $N$ grows, with $k$ fixed. Even for three terms the problem remains open. If we write the answer as $N\exp(-g_k(N))$, a relative asymptotic requires an independently specified $g_k$ within additive $o(1)$ of $\log(N/r_k(N))$. Even the limiting exponent of $\log N$ in that deficit is undetermined for $k=3$. [Erdős's problem](https://www.erdosproblems.com/142) · [Google DeepMind's statement and distinct variants](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/ErdosProblems/142.lean)

This investigation connects a computable model to the open problem. Let $\beta_k(D)$ be the largest limiting density obtainable when the forbidden common differences stop at $D$. At interval length $L=(k-1)D+1$, the unrestricted density $r_k(L)/L$ lies between $\beta_k(D)$ and $(1+D/L)\beta_k(D)$. We derive the stronger conclusion that **their ratio tends to one outside a set of cutoffs of logarithmic density zero**. The proof gives an error bound uniform over the starting points of long multiplicative windows. The value of $\beta_k(D)$ at large $D$ and the behavior at exceptional cutoffs both remain unknown. Raff and Zeilberger introduced this model, and Pollard and OpenAI Codex used a related averaging argument for a counting problem. The comparison is a derivation in this report, with priority and independent review open. [Raff–Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html) · [Pollard and OpenAI Codex](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d)

Two finite investigations expose different obstructions. In the first, committing to a locally maximum set can permanently exclude the global optimum. In the second, several different families of forbidden differences have the same optimal density at a finite cutoff. A certificate can therefore survive deletion of constraints at one cutoff and still fail at the next. The finite tests below exhaust their stated domains.

The companion notes give the [source-by-source frontier](FRONTIER.md), the [proof of the scale comparison](SCALE_COMPARISON.md), and the [research routes and unresolved questions](RESEARCH_ROUTES.md). The PDF brings the four sections together.

### What changes in the existing 0thernes dossier

The prior dossier in the Unsolved Mathematics Atlas was already tracking #142 and correctly kept it open. Its status file describes $1/9$ as the three-term frontier, lists a polylogarithmic four-term benchmark, and calls the longer reciprocal-sum conjecture open. Raghavan's May theorem, the family 159 manuscript and its Lean scope materially change those entries. Bloom and Sisask's $1/9$ improvement also has a different arXiv identifier from the one attached to it there. The phrase “shape … pinned down” needs care. Bounds on each side allow for the possibility that a limiting exponent fails to exist. The local research packet records these corrections. [Prior 0thernes status at the inspected commit](https://github.com/0thernes/unsolved-mathematics/blob/da387296d91f9bbf97527d489c52a24a05b41893/problems/erdos-szemeredi-asymptotic-bounds/status.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3) · [Bloom–Sisask](https://arxiv.org/abs/2309.02353) · [Family 159 formal scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md)

### A cross-check against the concurrent GLM report

The local file titled *REPORT FROM ABLITERATED GLM 5.3* proposes several candidate behaviors. Two can be screened immediately. Its T2 entry suggests $r_3(N)=N/(\log N)^{\theta+o(1)}$ for fixed finite $\theta$. The published Kelley–Meka bound already rules this out, since $\exp(-c(\log N)^{1/12})$ eventually lies below every fixed inverse power of $\log N$. Its T3 range also includes exponents strictly below $1/6$, which conflict with Raghavan's theorem. Its O-C1 hypothesis that the exponent equals $1/\lceil\log_2 k\rceil$ is a coherent stronger interpretation of the lower-construction pattern, but its stated precision would only determine the leading deficit. Moreover an infimum over digit and convex-body constructions would describe that class. Identifying it with the unrestricted optimum requires an extremal theorem. These observations concern the copy inspected during concurrent work. [Kelley–Meka](https://arxiv.org/abs/2302.05537) · [Raghavan](https://arxiv.org/html/2603.27045v3) · [O'Bryant](https://arxiv.org/abs/0811.3057)

The same report's inverse formulation does preserve the finite problem exactly. If $S_k(s)$ is the smallest interval length accommodating $s$ admissible points, then $S_k(s)\le N$ precisely when $r_k(N)\ge s$. This is a good way to translate a witness or a nonexistence certificate between teams. Turning a proposed approximate formula into an approximate inverse requires control of how it grows across the uncertainty interval. A rerun of an existing half-extension dataset and an independent proof of its upper bound also have different evidential value, even if their JSON tables match.

## What a locally optimal choice can cost

Split $[2m]$ into two adjacent intervals. One player chooses any maximum admissible subset $A$ of the left half. A second player keeps that choice and adds as many points of the right half as possible. Write $T(A)$ for the best total. The best and worst first moves give different numbers, and even the best first move can score strictly below $r_k(2m)$. This game measures the information discarded when a recursive search remembers only local maxima.

| $k$ | $m$ | $r_k(m)$ | Optimal left halves | Best completed total, by number of first moves | $r_k(2m)$ |
|---:|---:|---:|---:|:---|---:|
| 3 | 7 | 4 | 10 | 6 from 5 moves, 7 from 4, 8 from 1 | 8 |
| 3 | 12 | 6 | 25 | 8 from 16, 9 from 9 | 10 |
| 3 | 14 | 8 | 1 | 9 from the unique move | 11 |
| 3 | 18 | 8 | 97 | 9 from 3, 10 from 17, 11 from 28, 12 from 44, 13 from 4, 14 from 1 | 14 |
| 3 | 20 | 9 | 2 | 12 from both moves | 15 |
| 4 | 15 | 10 | 2 | 16 from both moves | 18 |

At $m=14$, the unique optimal left half is $\{1,2,4,5,10,11,13,14\}$. Its best extension adds only 28. An unrestricted solution instead keeps $\{1,2,4,8,9,11,19,22,23,26,28\}$, with six points on the left and five on the right. Reflection also rules out an optimal right half in any eleven-point solution. Two exhaustive integer algorithms checked the global and constrained optima. Exact small values of $r_3$ themselves have a substantial earlier literature. [Gasarch, Glenn and Kruskal](https://www.cs.umd.edu/~kruskal/papers/threefree.pdf)

![Exact three-term examples. Squares mark selected integers. Shading shows how the left-half choice changes the largest possible completed set.](half-extension.png)

The obstruction in the fourteen-point example has a short proof. Shift the eight selected points down by one. They are the three-digit ternary integers using only 0 and 1. In general let $C_t$ consist of the $t$-digit integers of this kind, allowing leading zeroes. There is no carry in $a+c=2b$ for $a,b,c\in C_t$, and each digit equation forces all three digits equal. For every $x\in[0,3^t-1]\setminus C_t$, express $x=2b-a$ digit by digit. For digits $0,1,2$ take $(a_i,b_i)=(0,0),(1,1),(0,1)$ respectively. At least one digit is 2, so $a<b<x$. Thus every missing point in that entire interval completes a progression from two existing points. For $t=3$, points 15 through 27 in the original coordinates are all blocked, and 28 can be added. The classical ternary construction is itself too sparse asymptotically, having $2^t$ points in an interval of scale $3^t$. This explains the obstruction and where it loses to Behrend-type constructions.

Even allowing deletion from two independently chosen local maximum sets can fail. At $(k,m)=(3,12)$ the best union of **subsets of two local maxima** has size 9 while the unrestricted answer is 10. At $(5,8)$ the corresponding values are 12 and 13. One can preserve exactness by retaining every inclusion-maximal local set and allowing deletions, since every legal half extends to some inclusion-maximal set. That rule alone supplies no compression guarantee. A boundary description must retain which cross-boundary progressions a candidate completes.

### Finite-range certificates and equivalence of constraints

A binary word records membership. With differences restricted to $D$, the previous $(k-1)D$ bits suffice to decide whether appending a 1 completes a forbidden progression. The finite directed graph has a maximum mean edge weight, with weight 1 for adding a member. A repeating cycle attains this density. An upper certificate with rational target $a/b$ assigns integers $p(v)$ so that $b w-a\le p(v)-p(u)$ on every edge $u\to v$ (or the sign-reversed potential convention). Summing around a cycle proves the upper bound. One avoiding periodic word of the same density proves equality. The graph can grow exponentially with $D$.

For three terms the optimum is $4/9$ throughout $D=4,\ldots,8$. The repeating word 000101101 gives a witness in this range. At step 9 each occupied residue repeats, immediately producing triples. At $D=12$ the optimum is $56/177$. Its denominator forces the length of any optimizing period to be divisible by 177. At $D=13$ the optimum drops to $6/19$, realizable with a much shorter period. Length of an optimal period can move in the opposite direction from the number of constraints. These density values replicate Raff and Zeilberger's table. [Original table and accompanying programs](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html)

The second computation considers all $2^8=256$ subsets of the forbidden steps $\{1,\ldots,8\}$ at $k=3$. Exactly 54 enforce density $4/9$ and 202 permit a higher density. Among the 54 there are 13 inclusion-minimal sufficient families. Only two have four steps, $\{1,2,3,4\}$ and its dilation $\{2,4,6,8\}$. The latter has the same density because evens and odds decouple. The other eleven minimal families have five steps. There are 19 inclusion-maximal insufficient families. Monotonicity and certificates on these two boundaries classify the entire lattice. A single number can therefore represent different constraints. Retaining a witness and its range of validity prevents deduplication from erasing those differences. [Local computation and reproduction instructions](erdos142-codex-computation/README.md)

There is additional structure at the exceptional-looking fraction $56/177$. The certificate graph contains 96,847 states and 140,840 allowed transitions. At density $56/177$, equality in the potential inequality must hold on every edge of an optimizing cycle. In this graph the equality edges contain a unique directed cycle up to rotation. A separate checker contracts the displayed 177-cycle and topologically sorts the remainder, which proves the uniqueness assertion. Within one period the witness has ten starting residues for a newly forbidden step-13 triple. At least eight occupied residues must be deleted to repair it while keeping that period and adding no points. A different word of period 19 achieves $6/19$, exceeding the repaired density $48/177$. The limiting densities differ by only $2/3363$ even though their optimizers reorganize. The 2024 Maple output on the authors' site skips cutoff 12. The certificate package supplies the word and the finite upper check. Nonperiodic maximizing configurations can still differ on zero-density sets. [Raff and Zeilberger's addendum](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html)

At cutoff 19 the certificate gives a further quantitative test. Three optimal 19-cycles for cutoff 13 also avoid every step through 18. When step 19 is forbidden, a walk can follow at most 145 consecutive zero-slack edges in the cutoff-13 certificate graph. Every block of 146 edges therefore pays at least one unit of integer slack. Summing the inequalities and dividing by word length yields
$$
 \frac{8}{27}\ \le\ \beta_3(19)\ \le\ \frac6{19}-\frac1{19\cdot146}
  =\frac{875}{2774}<\frac6{19}.
$$
The lower witness repeats the eight ternary residues using digits 0 and 1 modulo 27. To see why it works, reduce an alleged modular triple modulo three. Its lowest digits must coincide. Subtract that digit, divide by three and repeat. All three residues must coincide, which is impossible for allowed positive steps below 27. An additional exhaustive [period check](period19.py) finds that $8/27$ is the maximum over all periodic words with period at most 40. Closing the displayed interval now requires either a longer-period improvement or a sharper upper certificate. Its exact value remains undetermined in this work.

### Reproduction and attribution

The interval experiment covers all half-lengths $1$ through $20$ for $k=3$, through $16$ for $k=4$, and through $14$ for $k=5$. Nine of the fifty cases rule out **every** optimal left half as the start of a globally optimal solution. Python generation uses a search by the final newly selected position, an interval upper bound for the suffix, and integer comparisons. A separate verifier enumerates legal halves by bit shifts, rejects every pair above the claimed optimum, and rebuilds every extension histogram. The work here concerns the commitment experiment and the two-template tests. It makes no priority claim for the finite extrema.

From the workspace directory, run these commands with Python 3.10 or later.

~~~text
python half_extension.py --output half_extension.json
python verify_halves.py
python -B period19.py
~~~

The [generator](half_extension.py), [independent verifier](verify_halves.py), and [full output with witnesses](half_extension.json) are included. The [finite-range directory](erdos142-codex-computation/README.md) contains its own code and verification commands. The literature review checks statements and scope. The long external proofs were not independently certified in this investigation. This is local AI-assisted research prepared for 0thernes. The named outside model teams have supplied no review verdict for this packet.
