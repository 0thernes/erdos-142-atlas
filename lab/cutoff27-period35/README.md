# A period-35 lower bound for four-term progressions

For every integer $D$ with $27\le D\le34$,
\[
  \frac25\ \le\ \beta_4(D)\ \le\ \frac{11}{27}.
\]
The upper and lower bounds differ by $1/135$. Each unrestricted density in this interval remains open. Here $f_{4,D}(n)$ is the maximum number of occupied sites in a length-$n$ interval avoiding every four-term progression with positive step at most $D$, and $\beta_4(D)=\lim_{n\to\infty}f_{4,D}(n)/n$.

## The periodic construction

Repeat the following word from left to right, starting at index zero.

~~~text
11101101010010100000101000100110000
~~~

Its support in one period is $\{0,1,2,4,5,7,9,12,14,20,22,26,29,30\}$. For each of 35 starting residues $a$ and all 34 steps $d=1,\ldots,34$, at least one of $a,a+d,a+2d,a+3d$ is vacant modulo 35. This check includes steps divisible by 5 or 7. It follows that every finite prefix is admissible at every cutoff $D\le34$. At step 35 the four sites $0,35,70,105$ are occupied. Thus this word is admissible at cutoff 35 through prefix length 105 and first fails at length 106.

For the displayed rotation, each prefix of length $0\le r<35$ contains at least $2r/5$ occupied sites. Writing $n=35q+r$ shows that the prefix of length $n$ contains at least $14q+2r/5=2n/5$. Consequently $f_{4,D}(n)\ge\lceil 2n/5\rceil$ for every $n$ and every $D\le34$.

For $D\ge23$, every admissible word also satisfies the cutoff-23 constraints. The previously certified inequality $27f_{4,23}(n)\le11n+166$ therefore bounds $27f_{4,D}(n)$ at every length. Dividing by $27n$ and taking limits gives the upper endpoint. For $23\le D\le26$ an existing period-27 construction attains $11/27$. [Cutoff-23 certificate and plateau](../cutoff23-26/README.md)

## What the fixed period establishes

**Computer-assisted.** At period 35 and cutoff 22, the archived SAT instance rules out weight at least 15. Its receipt records 216 variables, 1,337 clauses, and a verified UNSAT result for the LRAT trace. Every word admissible at a larger cutoff is admissible at cutoff 22. The 14-site witness above attains the resulting cap throughout $22\le D\le34$, so the maximum weight for the specified period equals 14 on that entire range. The interval-density problem permits every period. [SAT encoding, checker and replay commands](../../grok-dossier/certs/cyclic_k4_d22/README.md) · [Period-specific receipts](../../grok-dossier/certs/cyclic_k4_d22/results.jsonl)

## Optimal density among periods through 81

**Computer-assisted.** At cutoff 27 the exhaustive search rejected weight $\lfloor 2P/5\rfloor+1$ for every period $28\le P\le81$. Deleting occupied sites preserves admissibility, so rejection at this threshold also excludes larger weights. The 54 runs visited 538,649,154 nodes in total. For $1\le P\le27$, any occupied residue repeats at the allowed step $d=P$, which rules out every nonempty word. Increasing the cutoff can only remove words. The displayed witness therefore gives the exact maximum $2/5$ over periods $1\le P\le81$ for **each** cutoff $27\le D\le34$. [One row per period](periods28-81.tsv) · [Witness and search replay](verify.py) · [Search implementation](../cutoff22-lower/period_search.cpp)

A period $P$ attaining the upper endpoint would have integer weight $W=11P/27$. Since $\gcd(11,27)=1$, this forces $27\mid P$. The first multiple of 27 above 81 is 108. A period between 82 and 107 could still give a strict intermediate density. Whether the unrestricted density exceeds $2/5$ remains open.

## Formal scope and replay

**Proof-checked.** The core Lean 4.35.0 module proves cyclic avoidance, the all-prefix lower bound and the sharp failure length. For every $a,b,D$ for which the repository's rational limiting-density predicate `IsDensity 4 D a b` holds, `density_lower` gives $2b\le5a$ when $D\le34$. Given the cutoff-23 affine upper certificate, `density_bracket_of_upper` also gives $27a\le11b$ when $23\le D\le34$. The finite-period theorem `period35_cap_of_cap22` takes the cutoff-22 cardinality cap as a hypothesis. Lean proves the empty-word assertion for $P\le D$. Given the 54 search exclusions, `bounded_period_cap` transfers the finite cap to every $P\le81$ and $D\ge27$, and `attaining_period_ge_108` gives the divisibility consequence. The numerical upper certificates and period exclusions have external checkers. [Lean module](../../lean/Cutoff27Period35.lean) · [Axiom queries](../../lean/VerifyFiniteAxioms.lean)

From the repository root, the following commands build the proofs and validate the archived SAT receipt metadata. The SAT replay linked above checks the LRAT trace itself. The final `--replay` command compiles the C++ search and repeats all 54 exclusions; running the script without that flag checks the table and witness. The axiom output for the cyclic checks lists `propext` and `Quot.sound`. The density comparisons also use `Classical.choice`.

~~~sh
(cd lean && lake build && lake env lean VerifyFiniteAxioms.lean)
python -B grok-dossier/certs/cyclic_k4_d22/check_receipts.py
python -B lab/cutoff27-period35/verify.py
python -B lab/cutoff27-period35/verify.py --replay
~~~
