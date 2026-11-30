# An explicit lower bound at cutoff 52

**Updated upper bound.** Neon proved a strict drop at 52 in commit `c2e9592`. A second C++ replay with a separate hash-table implementation reproduced the universal inequality 48 f₅₂(n) ≤ 11n + 317. Both runs reached 16,132,384 histories, popped 16,132,386 queue entries and verified 16,132,384 final transition inequalities. By monotonicity the current bracket at every cutoff from 52 through 64 is **14/65 ≤ β₃(D) ≤ 11/48**, with width **43/3120**. Cutoff 51 is therefore the actual end of the 3/13 plateau. The initial monotonicity-only bound below is retained with its original rationale. [Neon proof receipt](../../neon4-dossier/tsotchke-bridge/results/beta3_D52_strict_drop.txt) · [Alternate executable](check.cpp)

Compile `check.cpp` as in the [induction and replay notes](README.md), then run `./check 52 11 48 21000000 35000000`. The last four numerical fields should be `16132384 16132386 317 16132384`.



**APFX3 · gap · computer-assisted.** For every \(52\le D\le64\), the maximum density \(\beta_3([D])\) of a set of integers avoiding all triples with common difference \(1,\ldots,D\) satisfies
$$
\frac{14}{65}\ \le\ \beta_3([D])\ \le\ \frac3{13}.
$$
The interval width is exactly \(1/65\). The upper bound follows from monotonicity and the [exact cutoff-39 theorem](cutoff39.md). The value at 52 and the optimal unrestricted period remain open in this calculation.

## The lower witness

Repeat the following 14 distinct residues modulo 65:
$$
\{0,1,7,8,17,18,21,22,31,32,38,39,51,53\}.
$$
The direct cyclic check finds **zero** occupied triples across all \(65\cdot64=4160\) starts and nonzero differences modulo 65. At difference 65 there are 14 occupied starts. Thus the word survives through 64 and its first positive forbidden difference is 65. Any shift of this period gives the same limiting density. Averaging its translates gives the finite lower bound \(f_{3,[D]}(n)\ge\lceil14n/65\rceil\) throughout the stated range.

## How strong is the period search?

A bounded constructive search at cutoff 52 tested targets in periods 53 through 126, using at most 1.3 seconds per target. It found densities \(11/53,12/57,13/61,14/65\) successively. Each next target was one point above the current density threshold, with the search stopping for an individual period on failure or timeout. The last threshold was the best witness found. Timeouts give no impossibility result.

There is a separate exact interpretation of the external finite table. For \(p\le52\) every nonempty period-\(p\) word has a step-\(p\) triple. For \(53\le p\le79\), every nonzero residue is \(\pm d\bmod p\) for some \(1\le d\le52\). Hence the maximum at each such period is its ordinary cyclic three-progression-free cap, with a step of order two also forbidden. Inspecting the published cap entries gives \(14/65\) as the unique largest ratio among these periods. The table supplies the optimality comparison through period 79. The explicit lower witness is independent of that table. This cyclic cap value is documented prior data. No priority is claimed for it. [OEIS A304884, table and original attribution](https://oeis.org/A304884) · [Halbeisen and Halbeisen, cyclic progression convention](https://user.math.uzh.ch/halbeisen/publications/pdf/colmar39.pdf)

## Exact replay

The following standard-library Python calculation takes only the displayed residues as input. The counts output is serialized in step order, as decimal integers separated by commas followed by one LF. Its SHA-256 is `90f6030cd164692d92cd404d1af0754d71443a1245726f23c0b5a67d86df1233`.

~~~python
from hashlib import sha256

period = 65
occupied = {0, 1, 7, 8, 17, 18, 21, 22, 31, 32, 38, 39, 51, 53}
assert len(occupied) == 14 and min(occupied) == 0 and max(occupied) < period
counts = [sum(all((start + j*step) % period in occupied for j in range(3))
              for start in range(period)) for step in range(1, period + 1)]
assert counts == [0] * 64 + [14]
data = (",".join(map(str, counts)) + "\n").encode("ascii")
assert sha256(data).hexdigest() == "90f6030cd164692d92cd404d1af0754d71443a1245726f23c0b5a67d86df1233"
~~~

The previous cutoff-39 finite upper bound \(13 f_{39}(n)\le3n+85\) also has an explicit sharpness witness. On 41 positions take the binary word `11011000011011000000000000011011000011011`, which already occurred among the [cutoff-27 finite witnesses](../astra_cyclic27/strict_prefix.json). A direct scan gives 16 occupied positions and zero integer progressions, with \(13\cdot16-3\cdot41=85\). This establishes sharpness of the additive 85 on finite intervals at cutoff 39.

A trial for the stronger upper ratio 8/35 used bitwise positive-prefix layers with surplus 35 times the weight minus eight times the length. It stopped at the first layer above a 4,500,000-history budget. Length 56 had 5,093,085 histories. This run produced no upper bound.
