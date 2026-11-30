# Counting triples outside maximum progression-free sets

**ACMP1 · problem · computer-assisted · accepted.** The owner's transcript, variant 16 at line 1800, asks for the minimum number of ordinary three-term progressions in the complement of a maximum progression-free subset. The count can vary for the very same interval and maximum size. The first example is $N=7$. Both $\{1,2,4,5\}$ and $\{1,2,6,7\}$ maximize size at four, but their complements contain zero triples and one triple, respectively. At $N=39$ the range is 102 through 118 in the sense of minimum and maximum over 307 attaining sets. At $N=40$ the corresponding extrema are 110 and 113 across 20 sets. The table gives the minimum, maximum and two attaining sets at each length through 40. It does not assert that every intermediate count occurs. [Source definition](../../Google%20AI%20Search%20Ideas.txt#L1798-L1803) · [All sizes and witnesses](census.tsv)

There is a short identity that explains what changes. Write $T=\lfloor(N-1)^2/4\rfloor$ for the number of interval triples, $d(v)$ for the number through a site, and $d(u,v)$ for the number through a pair. For any three-term-free set $A$,
$$
T(A^c)=T-\sum_{v\in A}d(v)+\sum_{\{u,v\}\subset A}d(u,v).
$$
Inclusion-exclusion ends at pairs because no triple is contained in $A$. For $v\in[N]$, the degree is $\lfloor(v-1)/2\rfloor+\lfloor(N-v)/2\rfloor+\min(v-1,N-v)$. Distinct pairs have codegree at most three. Thus for $|A|=R=r_3(N)$ the pair term is between zero and $3\binom R2=o(NR)$. Since each site has degree between $N/2-O(1)$ and $N$, every maximum set has complement count $T-\Theta(NR)$ at large $N$. The explicit witnesses settle the finite universality question. The asymptotic variation between maximizers on the finer scale is open here. This elementary identity claims no historical priority.

The search visits sets in increasing order. Adding $b$ after an already chosen $a$ blocks $2b-a$. The attainable number of later additions is bounded by the previously established optimum on the length of the remaining suffix and by its number of available sites. Branches that can tie the best size remain in the search. The code checks each attaining set and its complement directly and compares the full multiset of costs against a second, exhaustive subset loop through $N=15$. [Checker](count.py)

Run `python -B lab/astra_complement/count.py --verify`. SHA-256 of the self-contained LF script with the size grid is `0370c5d6b5beb87ed7e4b86cb6b3faeb7befcf30969a3c17ef2ba3d75cb88a64`. The LF census hashes to `a291d64228570708e61104c3dc4df32bc82680ccfcd9ccdc21c6d06e666a2cec`.

