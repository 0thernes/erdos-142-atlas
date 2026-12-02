# Independent seven-deletion census for the ternary seed

**Computer-assisted.** Let $T=\{1+\sum_{j=0}^5 b_j3^j:b_j\in\{0,1\}\}\subseteq[365]$. Any 65-element subset of this interval with no nonconstant three-term arithmetic progression must share at most 56 sites with $T$. The search visited every choice of at most seven deletions from the 64-site seed. Whether a 65-site set exists elsewhere in the interval remains open.

| Seed sites deleted | Deletion sets | Sets with enough individual replacements | Complete 65-site supports tested | AP-free supports |
|---:|---:|---:|---:|---:|
| 0–4 | 679,121 | 136 | 136 | 0 |
| 5 | 7,624,512 | 2,248 | 5,128 | 0 |
| 6 | 74,974,368 | 38,206 | 162,722 | 0 |
| 7 | 621,216,192 | 520,350 | 4,725,298 | 0 |
| **Total** | **704,494,193** | **560,940** | **4,893,284** | **0** |

## Why this enumerates the specified neighborhood

For each outside site $x$, form a graph on the seed. Two seed sites are adjacent when they form an integer three-term progression together with $x$, in any of the three positions. Write $V_x$ for the endpoints of all these edges. A deletion set $R$ permits $x$ exactly when $R\cap V_x$ meets every edge.

The independent program enumerates all subsets $C$ of $V_x$ of size at most the selected radius that meet every edge. This includes nonminimal covers. For each such $C$, it enumerates choices of the remaining deleted sites from $T\setminus V_x$. The pair $(C,R\setminus V_x)$ determines $R$ uniquely. Therefore an outsider increments a given deletion count once precisely when it can join the retained seed. A greedy collection of disjoint edges provides an early lower bound on the number of deletions needed for that outsider.

For $k\ge2$ deletions, the two largest deleted seed indices identify a group. Within it, a subset of lower indices $i_1<\cdots<i_{k-2}$ has colexicographic rank $\sum_{j=1}^{k-2}\binom{i_j}{j}$. This indexes a dense array of candidate counts. Processing one group at a time needs at most $2\binom{62}{5}=12{,}942{,}004$ bytes for this array at radius seven. The cases $k=0,1$ use a single group.

Whenever a deletion leaves $e\ge k+1$ eligible outside sites, the program reconstructs the eligible set directly from its graphs. It checks all $\binom{e}{k+1}$ full supports. For each possible step $1\le d\le182$ it intersects the occupied-site bit vector with copies shifted by $d$ and $2d$. A common bit is exactly a progression of that step. This also catches progressions involving two or three added sites.

## Reproduction

The [C++20 source](outsider_census.cpp) takes an optional upper deletion count from 0 through 7. With no argument it emits [the complete table](outsider_census.tsv). Both the portable optimized and native optimized builds reproduced the same histogram on Windows with GCC 16.1.0. The original four-deletion [Python receipt](results.json) agrees on every histogram bin through four and all 136 final candidates. For each larger deletion count the sum of its bins is $\binom{64}{k}$, and weighting the bins by $\binom{e}{k+1}$ reproduces the number of complete supports tested.

~~~text
g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic lab/szekeres365-neighborhood/outsider_census.cpp -o outsider_census
./outsider_census 7
~~~

| Input or output | SHA-256 |
|---|---|
| Seed positions in increasing order, comma-separated ASCII decimal integers with a final LF | `29ed7f74a5caf346e00be7df7b5228ed2d5f9b397d45559518d0bc04f8df4d2f` |
| C++ source, LF | `f548190370e1c338d18dea610b11efafaf28bc84a350fcd1a7d5e179e68f49df` |
| Output table, UTF-8 with LF | `a17985461b273a5a01f378d5409f10f43edf89d1996dfa8b48917223b4764080` |
