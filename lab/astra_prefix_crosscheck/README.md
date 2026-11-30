# Three cutoff certificates and their independent replay

**Latest result.** The upper and lower certificates now meet at $3/13$ for every cutoff from 39 through 51. The first-stage bounds below document the earlier replay. [Theorem and exact receipt](cutoff39.md)


**Finding** `computer-assisted`, class `problem`. Let $f_D(n)$ be the maximum number of ones in a word of length $n$ with no occupied arithmetic triple of positive difference at most $D$. Write $\beta_3(D)=\lim_{n\to\infty} f_D(n)/n$. The limit exists by subadditivity. The independent [C++ certificate replay](check.cpp) and [run receipt](receipt.tsv) give these bounds:

| Cutoff | Lower density | Upper density | Upper bound on $qf_D(n)-pn$ for all $n$, with upper ratio $p/q$ |
|---|---:|---:|---:|
| 28 | $8/29$ | $8/29$ | 136 |
| 29–36 | $10/37$ | $10/37$ | 182 |
| 37–38 | $10/39$ | $10/39$ | 214 |
| 39 | $3/13$ | $61/250$ | 1,499 |

At $D=39$ the interval has width $43/3250$. A run for $17/70$ hit its state limit. That trial leaves the interval above intact. Historical priority for these particular values and bounds is unverified. The question fixes a finite list of forbidden differences. The unrestricted extremal function in Erdős #142 forbids every positive difference that fits inside the interval. [Raff and Zeilberger's finite analogue](https://arxiv.org/abs/0907.2831) · [Earlier cutoff-27 method](../astra_cyclic27/README.md)

## Periodic lower bounds

| Cutoff | Periodic word, starting at residue zero |
|---|---|
| 28 | `11000000000000000110110000110` |
| 29–36 | `0100010000000001000000110011000001011` |
| 37–38 | `000100000001100110000001011010001000000` |
| 39 | `1101000110100000001000000000000010000110010100000000` |

The first three witnesses came from the companion cycle search. The last one has occupied residues $0,1,3,7,8,10,18,32,37,38,41,43$ modulo 52. A separate independent-set search on the 52-residue hypergraph found it after the cyclic-cap cache suggested cardinality 12. All four witnesses can be checked directly from this table. The checker tests each start and every integer step $1$ through $D$ under periodic wraparound, including a test when residues repeat. Repeating each word realizes the displayed density.

## Positive-prefix certificate

Give each occupied position weight $q-p$ and each zero weight $-p$. Any legal word can be reduced by deleting a nonempty prefix whose total weight is at most zero, and iterating on the suffix. Deletion preserves legality because it only discards positions from one end. The weight of the initial word is at most the weight of the final suffix. The latter is either empty or has every nonempty prefix of **strictly positive** weight.

The checker jumps between consecutive occupied sites of a positive-prefix word. Just after a one, record its surplus $s$ and its last $2D$ bits, where bit $a$ represents occupancy $a$ places before the latest one. Its first state has only bit zero set and $s=q-p$. If the next one is at gap $g$, the intervening $g-1$ zeros require

$$1\le g\le 1+\left\lfloor(s-1)/p\right\rfloor.$$

The new surplus is $s+q-pg$. The next one is illegal precisely if a previous occupied midpoint of age $a$ has $g+a\le D$ and the previous endpoint of age $2a+g$ is occupied. These two ages are at most $2D-1$ because $g\ge1$. Shifting the stored history by $g$ and setting the least significant bit to one gives the new state. As a separate coordinate check, the verifier enumerates every unordered pair of ages below $2D$ and checks this predicate directly on the sites $-b,-a,g$.

For each history, store the highest surplus seen. A higher value permits all extensions available at a lower value, and the same extension preserves the score difference. Whenever a better label appears, requeue the history. A final sweep verifies the initial condition and **every** inequality from the stored upper labels to all legal destinations. This post-fixed condition is sufficient for an induction on the number of ones, even if a positive-prefix word lasts arbitrarily long. All words ending in zeros have at most the score at their most recent one. The largest label therefore bounds the surplus of every original finite word. This argument certifies density even when the full binary language of positive prefixes does not become empty.

At cutoff 39 for $61/250$ the sweep checked 1,813,497 inequalities on 1,813,461 histories. A state budget, queue-visit budget, or large surplus terminates the search with `LIMIT`, which supplies no upper certificate. The stage following search must report `UPPER`. In particular, silently discarding a reachable state on reaching a limit would break the induction. Equality of a word's *total* surplus with zero is compatible with an optimal density, so this strict-prefix upper-bound computation does not classify maximizing cycles.

## Reproduction

Compile with a GCC or Clang toolchain supporting unsigned 128-bit integers. The following examples assume a shell where the current executable is invoked with `./`.

```sh
g++ -O3 -std=c++17 check.cpp -o check
./check 28 8 29
./check 29 10 37
./check 37 10 39
./check 39 61 250 2200000 8000000
./check 39 17 70 2200000 8000000
```

Columns after the two densities in the TSV are the run status, number of stored states, queue pops, maximum surplus seen and number of inequalities checked at closure. The lower fractions are the unnormalized witness counts and periods. The receipt includes separate runs for every cutoff in both plateau interiors. The finite constants and exact periodic witnesses above can be checked without a solver, solver library, or network connection.

A second run reproduced all 19 TSV rows byte for byte. On Windows the largest measured peak working set of a checker process across these 19 runs was 209,866,752 bytes. SHA-256 of the LF receipt is `117845f050780c97786c3afa5c551b062a0097a3615e667bfeaf78cac621308b`.
