# Finite common differences in Erdős #142

Let $R_{k,D}(n)$ be the maximum number of occupied positions in an $n$-letter binary word with no occupied $k$-term arithmetic progression of positive integer step at most $D$. Write $\alpha_{k,D}=\lim_{n\to\infty}R_{k,D}(n)/n$. Erdős #142 asks for an asymptotic formula for the unrestricted $r_k(n)$, where the forbidden steps grow with the interval. A fixed $D$ retains a positive-density periodic optimizer. [Problem #142](https://www.erdosproblems.com/142)

## Published baseline and reproducible results

Paul Raff and Doron Zeilberger proved rationality of the finite-step densities and published every value below. All 24 numerical equalities are independent replications. Their paper also records the equivalence between Szemerédi's theorem and $\alpha_{k,D}\to0$ for each fixed $k$. The authors' 2024 addendum supplies cyclic words for $k=3$ up to $D=13$, expressly skipping $D=12$. Raff's dissertation leaves that witness entry blank. The package provides a word for that entry and checks uniqueness up to rotation and repetition. Historical priority for the witness, classifications and additional bounds is unverified. [Raff and Zeilberger, 2010, pp. 313–319](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/szemeredi.pdf) · [Authors' addendum, 2024](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html) · [Raff, 2009, §2.9, Fig. 2.6](https://sites.math.rutgers.edu/~zeilberg/Theses/PaulRaffThesis.pdf)

| $k$ | $D$ in increasing order | Independently verified densities |
|---:|:---|:---|
| 3 | 1–13 | 2/3, 2/3, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9, 2/5, 4/11, 1/3, 56/177, 6/19 |
| 4 | 1–6 | 3/4, 2/3, 2/3, 3/5, 4/7, 4/7 |
| 5 | 1–5 | 4/5, 4/5, 4/5, 4/5, 2/3 |

A lower certificate repeats an explicit word and tests every phase and every required step, allowing integer progressions to revisit a residue class. An upper certificate assigns an integer potential $h$ to every legal history of length $(k-1)D$. Appending bit $b$ yields an edge $u\to v$. To certify $p/q$, each edge must satisfy

$$
h(v)-h(u)\ge qb-p.
$$

Summing gives $q\#1-pn\le h(v_n)-h(v_0)$. The bounded right-hand side disappears after division by $n$. The periodic witness realizes equality in density. The JSON records contain the number of deterministic integer relaxation passes needed to reconstruct the potential and the witness bit strings. The verifier grows histories as strings, tests every progression by index and recomputes the potential by forward relaxation. It also verifies the finite prefix bound $qR_{k,D}(n)\le pn+C$, where $C=\max h-h(0)$ is stored in each record. This additive constant can exceed the best possible one.

## A 177-position optimizer and the cost of repairing it

At $k=3,D=12$, 96,847 states and 140,840 edges suffice for the certificate. The optimizer in [certificates.json](certificates.json) has 56 occupied positions per period of 177. Since 56/177 is reduced, no shorter period attains this density. Summing the potential inequality around an optimal cycle makes the sum of the nonnegative slacks zero. Every edge on such a cycle must therefore be tight. Contract the 177-cycle, retaining every other tight edge. The quotient admits a topological ordering on all 96,671 vertices. Any additional optimal directed cycle, including a detour returning to the proposed cycle, would contradict that ordering. Consequently every optimal **periodic** configuration is a rotation or repetition of this single orbit. Zero-density deletions can preserve asymptotic density in nonperiodic configurations.

The first progression in this word has step 13. Taking residues in step-13 order is a single cyclic traversal because $\gcd(13,177)=1$. Six occupied runs have length three and two have length four. There are ten step-13 AP starts. A run of $t$ ones requires exactly $\lfloor t/3\rfloor$ deletions to eliminate every triple, by disjoint triples and deletion of every third point. Deleting positions from this period-177 word costs at least eight ones and achieves 48/177. Reoptimizing at cutoff 13 achieves $6/19$. The density difference between the two optima is only $2/3363$. A small change in extremal value can therefore require a change of periodic structure.

## From the published plateau to an explicit drop at step 19

The cutoff-13 certificate has a period-19 word whose first positive progression step is 19. This certifies $\alpha_{3,D}=6/19$ throughout $13\le D\le18$ by monotonicity. The published table ends at 17. The additional equality at 18 follows immediately from the earlier period-19 witness. The three period-19 words used in the following check appear in the authors' 2024 output. [Published cyclic words](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oENDREplus1.txt)

At cutoff 13, the checker contracts the three tight 19-cycles. It topologically orders all 204,326 vertices of the resulting graph, establishing that these are the only cyclic components of the tight graph. Consider a path emitting a word that also avoids step 19. A run of tight edges can visit each component at most once. At a singleton vertex it emits at most one bit. On a 19-cycle where the longest cyclic zero-run has length $g$, it emits at most $38+g$ consecutive bits. A longer segment would have $g+1$ consecutive starts for a step-19 triple, and at least one would be occupied in all three copies. A longest-path calculation with these vertex weights gives 145. Every block of 146 edges in the stricter model therefore contains at least one unit of integer slack. Summing the inequalities gives

$$
\frac{8}{27}\le\alpha_{3,19}\le\frac{6}{19}-\frac{1}{19\cdot146}
=\frac{875}{2774}<\frac{6}{19}.
$$

For the lower bound, occupy the eight residues modulo 27 whose three base-three digits belong to $\{0,1\}$. For $1\le d\le19$, at the least significant nonzero ternary digit of $d$, the three terms visit all three digit values. Lower-order digits do not change or produce a carry into that place. One term has digit 2 and is excluded. The exact density at 19 remains undetermined by these certificates.

## Which constraints force 4/9?

For $S\subseteq\{1,\ldots,8\}$, forbid exactly the steps in $S$ for $k=3$. Of all 256 subsets, **54** force density $4/9$ and **202** admit higher density. There are 13 inclusion-minimal sufficient sets and 19 inclusion-maximal insufficient sets. The only sufficient four-step sets are $\{1,2,3,4\}$ and $\{2,4,6,8\}$. Eleven other minimal sufficient sets use five steps, including $\{1,3,4,5,7\}$. The two four-step sets are dilates. Partitioning the integers into residue classes modulo the dilation factor transfers both upper and lower densities. Equal optimum values can coexist with different admissible words.

The records in [constraint_cores.json](constraint_cores.json) certify both frontiers. A potential proves the upper bound for each minimal sufficient set. The full-family word of density 4/9 proves the lower bound for all subsets. A higher-density word witnesses each maximal insufficient family. The verifier checks each of the 256 masks against both frontiers and requires exactly one applicable conclusion.

## Two general deductions

1. Let the finite set of positive steps $S$ contain 1. Its maximum density is $(k-1)/k$ exactly when every $d\in S$ is coprime to $k$. Any $k$-window must contain a zero. A maximizing periodic word exists by the finite directed graph, and equality forces exactly one zero in every $k$-window. Sliding that window by one position forces $k$-periodicity with a single missing residue. Every step coprime to $k$ visits that residue, and any other step has a residue-class orbit that avoids it. Hence the first cutoff at which this initial plateau breaks is the smallest prime factor of $k$.
2. Let $L=(k-1)D+1$. Every window of length $L$ in a word for the restricted model avoids every $k$-AP within that window. Conversely, repeating an extremal $L$-word with $D$ intervening zeros prevents a step of length at most $D$ from crossing between copies. Therefore $r_k(L)/(L+D)\le\alpha_{k,D}\le r_k(L)/L$. More generally the padding lower bound uses $r_k(m)/(m+D)$ for every $m$. The sandwich gives comparison up to a factor $1+D/L$, which approaches $k/(k-1)$ at this choice of scale. A ratio-one asymptotic for $r_k$ requires further control.

## Reproduce

Use Python 3.9 or later from this directory. The verification commands use only the standard library.

~~~text
python -B finite_range.py verify
python -B constraint_cores.py verify
python -B critical_orbit.py
~~~

Use the generate commands below to regenerate the two JSON files, or run the final command to check one case.

~~~text
python -B finite_range.py generate
python -B constraint_cores.py generate
python -B finite_range.py case --k 3 --cutoff 8
~~~

State counts grow rapidly with $(k-1)D$. The evidence here establishes finite-step statements, leaves the large-$D$ rate open and supplies no solution of Erdős #142.
