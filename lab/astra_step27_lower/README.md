# Lower bound at step cutoff 27

Let $\beta_3([27])$ be the maximum possible upper density of a set of integers avoiding every triple $x,x+d,x+2d$ for $1\le d\le27$. Repeating the residues $\{0,1,3,4,9,10,12,13\}$ modulo $28$ proves

$$
\frac27\le\beta_3([27])\le\frac{25}{86}<\frac8{27}.
$$

The upper bound is inherited from the independently checked cutoff-19 result by inclusion of the forbidden differences. For the lower bound, the residues are in $[0,13]$. A midpoint congruence $x+z=2y\bmod28$ therefore gives equality in the integers, since $|x+z-2y|\le26$. The eight numbers have only digits zero and one in base three. In an equality $x+z=2y$, the lowest digits must all coincide. Removing that digit and repeating gives $x=y=z$. This forces $d=0\bmod28$, impossible in the prescribed range. The resulting word has ordinary density $8/28=2/7$. Its first positive progression step is $28$. [Earlier cutoff certificate](../../seats/neon-report.md)

The repository's earlier period-19 computation already recorded an eight-point maximum at period $28$. Steps $1,\ldots,19$ cover all nonzero steps modulo $28$ up to reversal, so that result also implies the same unrestricted lower bound at cutoff $27$. This is a transfer of an existing cyclic construction. [Period enumeration](../../period19.py)

## Bounded search

The direct verifier checks all $28\cdot27=756$ starting-residue and step combinations, including wrapped triples with repeated residues. It uses only the Python standard library. The search uses OR-Tools CP-SAT 9.15.6755 with two workers, seed 142, a 65-second search budget and at most five seconds per period. Translating a nonempty witness permits fixing its zeroth bit. Deleting excess points preserves feasibility, so the target size $\lfloor 2p/7\rfloor+1$ detects any strict improvement at period $p$.

In the recorded run and its short-period follow-up, the solver reported `INFEASIBLE` for all the following pairs $(p,\text{target})$.

| Period | 31 | 34 | 38 | 41 | 44 | 45 | 48 | 51 | 52 | 54 | 55 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Target cardinality | 9 | 10 | 11 | 12 | 13 | 13 | 14 | 15 | 15 | 16 | 16 |

The right endpoint uses the [period-27 run certificate](../astra_phase_breaks/README.md). The separate [critical-graph calculation](../astra_step27/README.md) classifies the maximizing periodic orbits and gives the earlier upper bound `517/1746`. The period rounding below already works with the older $8/27$ upper bound.

These are all possible improvements at periods through 55. Periods at most 27 have step $p$ forbidden, and every omitted period between 28 and 55 would exceed the inherited $8/27$ upper bound by integer rounding. The recorded CP-SAT decisions therefore place $2/7$ first through period 55. This finite upper comparison uses solver return statuses without an independently replayable infeasibility certificate. The lower-bound witness has both the elementary proof above and a solver-independent exhaustive verification.

At periods $58,62,65,69,76,79,82,83,86,89,90,97,110$, the initial bounded run returned `UNKNOWN`. Those results leave those thresholds open. Other longer periods were unexamined. The unrestricted optimum at cutoff 27 remains undetermined here.

```powershell
python lab/astra_step27_lower/search.py --verify-only
python lab/astra_step27_lower/search.py
```
