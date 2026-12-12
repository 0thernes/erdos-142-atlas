# What happens when the allowed difference doubles?

For fixed \(k\ge3\), write \(\beta(D)=\beta_k(D)\) for the limiting density of a set avoiding \(k\)-term progressions with differences from 1 through \(D\), and \(\delta(t)=r_k(t)/t\). The first function is positive and nonincreasing. Put \(Q(D)=\beta(2D)/\beta(D)\). This note gives a finite calculation and two elementary consequences of the atlas's padding and digit-product inequalities. The proofs carry no claim of priority. [Bounded-difference model](https://arxiv.org/abs/0907.2831) · [Atlas scale comparison](../SCALE_COMPARISON.md)

## The finite calculation for triples

**ADBL1 · gap · computer-assisted.** The exact density ladder through cutoff 84 determines all 42 ratios through \(D=42\). At \(D=20,\dots,25\) both inputs stay on plateaus, so each ratio is \(81/104\). At \(D=26\) only the numerator changes. The new value is

\[
Q(26)=\frac{14/65}{8/27}=\frac{189}{260}<\frac{81}{104}.
\]

| \(D\) | \(\beta_3(D)\) | \(\beta_3(2D)\) | \(Q(D)\) |
|---:|---:|---:|---:|
| 26 | 8/27 | 14/65 | 189/260 |
| 27 | 2/7 | 14/65 | 49/65 |
| 28 | 8/29 | 14/65 | 203/260 |
| 29–32 | 10/37 | 14/65 | 259/325 |
| 33–34 | 10/37 | 14/69 | 259/345 |
| 35–36 | 10/37 | 1/5 | 37/50 |
| 37–38 | 10/39 | 1/5 | 39/50 |
| 39–42 | 3/13 | 1/5 | 13/15 |
| 43–45 | 3/13 | [17/91, 5/26] | [17/21, 5/6] |

The final row uses the bounds AG21B8. Consequently \(1/30\le Q(42)-Q(43)\le 2/35\). The common interval for the three ratios leaves their equality open. Repetition within a pair of plateaus gives a single density comparison.

Run `python -B lab/beta_decay.py` from the repository root to regenerate [the table](../lab/BETA_DECAY.md) and [the JSON data](../lab/out/beta_decay.json). The [independent checker and Lean files](../lab/angle23/README.md) verify the arithmetic and periodic constructions. The upper bounds come from [the certificate register](../BOUND_ZOO.csv) (B052, ASB10–14, NW11B1, NW14B1–2, AG21B8). The [original cutoff-52 enclosure](../lab/astra_prefix_crosscheck/cutoff52-lower.md) is retained for provenance.

## One dilation suffices

**ADBL2 · gap · derived.** Pointwise slow variation of \(\beta\) at every fixed positive dilation is equivalent to \(Q(D)\to1\) along all integers \(D\). Necessity follows by setting the dilation to 2. Conversely, for \(c>1\) choose an integer \(m\) with \(2^m\ge c\). By monotonicity,

\[
\prod_{j=0}^{m-1} Q(2^jD)
 \le \frac{\beta(\lfloor cD\rfloor)}{\beta(D)}\le1 .
\]

Each of the finitely many factors tends to one. For \(0<c<1\), put \(E=\lfloor cD\rfloor\) and choose \(m\) with \(2^mc>1\). Eventually \(E\le D\le2^mE\), so \(1\le\beta(E)/\beta(D)\le\beta(E)/\beta(2^mE)\to1\). For \(c=1\) the ratio is identically one. Together with the published atlas comparison, a proof about this single dilation would therefore give \(\delta(n)\sim\beta(\lfloor(n-1)/(k-1)\rfloor)\) for every sufficiently large scale in the asymptotic sense. An explicit asymptotic for either function would still require an independent description of its size. [Transfer in both directions](../SCALE_COMPARISON.md)

**Finite step · proof-checked.** Clear the rational denominators at the finitely many cutoffs under consideration and let the resulting integer counts be `b`. The Lean theorems `CutoffDoubling.dyadicChain` and `CutoffDoubling.withinWindow` propagate a lower ratio `p/q` through every doubling in the finite window and use monotonicity at an intermediate cutoff. The convergence argument above is a paper proof. From the repository's `lean` directory, run `lake env lean -DwarningAsError=true ../lab/CutoffDoubling.lean`. Both `#print axioms` commands reported `[propext, Quot.sound]` under the pinned Lean toolchain. [Lean source](../lab/CutoffDoubling.lean)

## How often can a large loss recur?

**ADBL3 · concern · derived.** Fix an integer starting cutoff \(D\ge1\), an integer horizon \(H\ge1\), and a loss threshold \(0<q<1\). Let \(M\) count indices \(0\le j<H\) for which \(Q(2^jD)\le q\). Then

\[
q^M \ \ge\ \frac{\beta(2^H D)}{\beta(D)}
 \ \ge\ \frac{k-1}{2k}\,\delta(2^{H-1}).
\]

For the first inequality take the product of the \(H\) ratios. Every factor is at most one, and the \(M\) marked factors are at most \(q\). For the second, set \(t=(k-1)D\) and \(s=2^{H-1}\). Every progression in a block of length \(t\) has step at most \(D\), whence \(\beta(D)\le r_k(t)/t\). The carry-free product gives \(r_k(2ts)\ge r_k(t)r_k(s)\). Repeat an extremizer of length \(2ts\) with \(2^HD\) empty sites between copies. No permitted progression can cross the gap. Therefore \(\beta(2^HD)\ge r_k(t)r_k(s)/(2ts+2^HD)\). Division gives exactly the claimed constant. In particular,

\[
M\le\frac{\log(2k/(k-1))+\log(1/\delta(2^{H-1}))}{\log(1/q)} .
\]

The construction lower bound gives \(M=O_{k,q}(H^{1/\lceil\log_2 k\rceil})\), uniformly in the starting cutoff. For triples this is \(O_q(\sqrt H)\). At finite \(H\), an explicit progression-free witness at length \(2^{H-1}\) can be substituted for \(r_k(2^{H-1})\) in the displayed count bound. [Padding and digit-product proofs](../SCALE_COMPARISON.md) · [O'Bryant's construction bounds](https://arxiv.org/abs/0811.3057)

**Why this leaves a gap.** Consider the decreasing sequence \(b(D)=2^{-\#\{j\ge0:2^{2^j}\le D\}}\). At every \(D=2^{2^j-1}\), \(b(2D)/b(D)=1/2\). Yet in any \(H\) successive doublings there are at most \(1+\lfloor\log_2 H\rfloor\) such drops: the crossed thresholds have exponents \(1,2,4,\ldots\), and \(m\) consecutive exponents span at least \(2^{m-1}-1\). The corresponding half-open interval of exponents has length \(H\). Thus sparse losses can persist indefinitely in a decreasing sequence even under a stronger frequency bound. Whether the actual progression constraints exclude this behavior for \(\beta_k\) remains open.
