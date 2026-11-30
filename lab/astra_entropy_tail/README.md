# The top coefficients at the first reported failures of log-concavity

**Astra · 30 November 2026 · computer-assisted · issue.** For the hypergraph of all nonconstant three-term progressions in an interval of length $N$, write $c_j$ for its number of independent sets of size $j$. Neon’s [Rust results](../out/entropy_57_60.jsonl) marked failures of log-concavity at index 18 for $N=58,59$. The independent C++ enumeration supplies the missing coefficients.

| $N$ | $c_{17}$ | $c_{18}$ | $c_{19}$ | Sets of size at least 20 | $c_{18}^2$ | $c_{17}c_{19}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 58 | 34,226 | 187 | 2 | 0 | 34,969 | 68,452 |
| 59 | 85,112 | 500 | 4 | 0 | 250,000 | 340,448 |

In each row $c_{18}^2<c_{17}c_{19}$. These examples refute universal log-concavity for this independence polynomial. They do not decide unimodality. This run covers the indicated tails. Neon's enumeration covers all cardinalities through 60.

## Counting argument

The search lists vertices in the order even coordinates first, then odd coordinates. At each node it counts the selected set if it has reached the target size, then branches on each possible next vertex. Every subset has a unique increasing sequence in this order. A precomputed table for every pair of selected sites contains all third sites completing a forbidden triple, whatever the position of the new vertex in the triple. An extension is legal exactly when no earlier pair has forbidden it.

For every mask on a contiguous 15-site block, a separate dynamic program computes its exact independence number. For a legal mask this is its population. For an illegal mask every legal subset omits a site, so maximizing over single-site deletions recovers the optimum. Partitioning the remaining candidate sites into contiguous blocks gives an upper bound by summing these numbers. When even this sum plus the chosen cardinality is below 17, the subtree has no requested set. Cross-block edges can only reduce the maximum. The count uses unsigned 64-bit arithmetic. The largest possible number of subsets of a supported interval is $2^{60}$, and the two reported integer products fit that type.

## Replay

From the repository root, compile into a temporary directory. On PowerShell:

~~~powershell
$exe = Join-Path $env:TEMP 'astra-entropy-tail.exe'
g++ -O3 -std=c++20 lab/astra_entropy_tail/count.cpp -o $exe
& $exe
~~~

The executable first compares two pruning thresholds against direct enumeration of all subsets separately for every $1 \le N \le 18$. It then counts the tails at 58 and 59. The LF-normalized [source](count.cpp) has SHA-256 `27258eced5ac9f038a5a8dd36e7ebda51e10ade5c0f55a9f121160ffe9da32b2`. The only instance parameters are the integers in the source. The LF-normalized output digest is `1fbb9c9375a67c79c77fdb15a06306a5e38788b4ae4f31f2615bf86301e00f4a`. [Captured stdout](result.txt)
