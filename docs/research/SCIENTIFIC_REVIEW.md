# Certified cutoff densities, size-refined counts and outstanding questions

**Scope.** For fixed k at least three, Erdős asks for an asymptotic formula for the largest size r_k(N) of a subset of the integer interval [1,N] that contains no nonconstant k-term arithmetic progression. It remains open. Here we establish finite and restricted results, compare the mathematical claims with primary references, and identify which parts of the computations have been checked independently. Git tags and commit IDs distinguish concurrently produced contributions. The dated Google handoffs are historical evidence. [Problem and bibliography](https://www.erdosproblems.com/142) · [Original question](https://www.renyi.hu/~p_erdos/1981-16.pdf)

## A density theorem for every interval

Write f_D(n) for the largest number of ones in a binary word of length n avoiding three equally spaced ones at every positive distance up to D. Write β₃(D) for its limiting density. Subadditivity gives the limit. The following table combines the published base cases with certificates in the atlas. The estimates in the last column apply even to the densest translated interval in an infinite configuration.

| Allowed interval lengths | Forbidden steps | Exact limiting density | Certificate |
|---|---|---|---|
| All | 1 through 12 | 56/177 | Published value, least maximizing period 177 |
| All | 1 through D, for 13 ≤ D ≤ 18 | 6/19 | Published through D=17, period-19 witness still admissible at D=18 |
| All | 1 through D, for 19 ≤ D ≤ 26 | 8/27 | At D=19, 14,273,328 states and 19,925,242 edge inequalities. One weight-eight period-27 word survives through D=26 |
| All | 1 through 27 | 2/7 | 7 f₂₇(n) ≤ 2n + 30 |
| All | 1 through 28 | 8/29 | 29 f₂₈(n) ≤ 8n + 136 |
| All | 1 through D, for 29 ≤ D ≤ 36 | 10/37 | 37 f_D(n) ≤ 10n + 182 |
| All | 1 through D, for 37 ≤ D ≤ 38 | 10/39 | 39 f_D(n) ≤ 10n + 214 |

**Updated result.** The exact 3/13 plateau now covers cutoffs 39 through 51. The bounds below are dated intermediate certificates. [Upper proof and period-52 witness](../../lab/astra_prefix_crosscheck/cutoff39.md)

Raff and Zeilberger developed the finite-range method and tabulated the three-term case through D=17. The exact later plateaus extend the table we located. Worldwide priority remains undetermined. At D=39 the Astra certificate at revision 6aa0018 proves 3/13 ≤ β₃(39) ≤ 61/250. A 12-site support in a period of 52 supplies the lower endpoint. A run terminated by a resource cap supplies no upper bound. [Primary paper and supplement](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html) · [Plateau replay](../../lab/neon_plateau_replay/README.md) · [Exact ladder and D=39 witnesses](../../lab/astra_prefix_density/README.md)

**Prefix lemma.** For a target density a/b, assign each word the excess b times its number of ones minus a times its length. If every legal word with strictly positive excess on every nonempty prefix has total excess at most H, every legal word has total excess at most H. To prove this, remove any nonempty prefix of nonpositive excess. The suffix remains legal and its excess is at least that of the complete word. Length decreases at each removal. The procedure ends at the empty word or a strict-positive-prefix word. Dividing by length yields a uniform upper density bound. A periodic construction at the target density proves equality.

At D=27 there are 79,685 such words including the empty word, one survives at length 62, and none survive length 63. At D=28 the corresponding numbers are 285,079 in total, three at length 68 and none at length 69. Counts of all words differ from counts of distinct graph states that merge several histories. At both cutoffs a 41-site word with 16 ones attains the finite additive constant. In each case the eight occupied residues 0,1,3,4,9,10,12,13 supply the matching lower bound when repeated modulo 28 and modulo 29 respectively. The standalone Lean theorem at cutoff 28 proves the general interval inequality from two expressly stated, bounded premises. The bit-mask verifier checks those premises outside Lean, independently checking all 70 level counts. [Cutoff-27 original certificate](../../lab/astra_cyclic27/README.md) · [Cutoff-28 counts and attaining word](../../lab/atlas_review_20261130/words-28-8-29.json) · [Independent whole-word check](../../lab/atlas_review_20261130/verify_cutoff28_bits.py) · [Lean theorem and assumptions](../../lab/atlas_review_20261130/StrictPrefix28.lean)

At D=27 there are exactly two periodic maximizing orbits up to rotation. Each has least period 28. Multiplying residues by 23 modulo 28 takes one class into the other. The preceding plateau has 81 maximizing period-27 classes in the reported graph classification. Individual aperiodic sequences can preserve the same density after sparse deletions. Thus a classification of periodic equality and a classification of every infinite sequence are distinct questions. [Equality graph and proof](../../lab/astra_cyclic27/README.md)

## A failure of log-concavity beyond the published triangle

Let c_j(N) count the j-element subsets of [N] avoiding ordinary three-term progressions. We computed the following upper tails by two exact increasing-site traversals. One blocks the future third site determined by each pair and uses 12-site capacity bounds. The other reflects the incidence mask and uses 15-site bounds. Each admissible set has exactly one increasing list. A sum of maximum feasible occupancies in disjoint blocks is an upper bound on any completion, so pruning branches below the cardinality threshold preserves every reported count.

| N | Degrees | Counts in increasing degree |
|---|---|---|
| 71 | 19, 20, 21 | 499,592 / 3,122 / 4 |
| 72 | 19, 20, 21 | 1,208,154 / 9,496 / 26 |
| 73 | 19, 20, 21 | 2,943,046 / 27,077 / 82 |
| 74 | 20, 21, 22 | 79,166 / 278 / 1 |
| 75 | 20, 21, 22 | 210,218 / 930 / 2 |

**Finite corollary.** At N=74 and j=21 the log-concavity inequality fails by 1,882 because 278 squared is 77,284, smaller than 79,166 times 1. The 957 published coefficients through N=70 already give failures at (58,18), (59,18), (63,19), (64,19) and (65,19). The extension supplies submaximal counts beyond that triangle. The maximum-set counts alone were public. These finite witnesses leave open whether such failures recur infinitely often. [Validated rows and controls](../../lab/atlas_review_20261130/validated.json) · [Reproduction commands](../../lab/atlas_review_20261130/README.md) · [Published size-refined triangle](https://oeis.org/A334187) · [Known maximum-set counts](https://oeis.org/A262347)

## What the relaxations and saturation results establish

The first full Sherali–Adams linear relaxation has optimum 4N/7 for all N ≥ 11. A feasible fractional assignment has one-site moments 4/7 and two-site moments 2/7. Exact upper certificates on blocks and a restriction argument match it. Requiring a positive semidefinite moment matrix first improves the finite optimum at N=15, where the center-weighted bound gives 25/3 ≤ G(15) ≤ 433/51. Its limiting density is 1/2. At the next Boolean moment order (monomials through degree four), integer Gram certificates give per-site upper bounds below 0.471 at N=17, 0.435 at N=19 and 0.404 at N=23. The first half-density crossing occurs at 17. The N=23 certificate bounds the limiting density by 46,363,623,121,702,599 divided by 115,000,000,000,000,000. The exact limit remains open. Every such number depends on the precise inequalities and polynomial degree in the model. [Center-cut certificate](../../lab/astra_psd_cut/README.md) · [Order-two model and certificates](../../lab/astra_lasserre2/README.md)

A saturated set is AP-free and cannot accept another site. Its minimum size s_k(N) measures a different extremum. At k=4, N=28 the minimum saturated size is 11 with 218 minimizers. The maximum AP-free size is 17 with four maximizers. For triples the all-length square-root order for minimum saturation follows from prior constructions by Csajbók and Nagy. Their proof supplies a small AP-free integer set covering every missing site in a longer interval by a third-point relation. Translation puts the construction in [1,N]. The interval Lean development and enumerated witnesses provide replication. At four terms the bounds √(5^t) ≤ s₄(5^t) ≤ 3^t leave a genuine exponent gap. [Prior construction, section 3.2](https://arxiv.org/html/2606.30186v1#S3.SS2) · [Atlas four-term census](../../seats/astra-saturation4.md)

## Errata and open questions

| Claim under examination | Result of checking |
|---|---|
| One deletion always suffices for 3 ≤ k ≤ N ≤ 2k−1 | When N=2k−1 and k is even, every unit-step k-window shares only the site k, while the unique step-two progression uses odd sites. Deleting k and 1 suffices, giving N−2. The remaining parameters in that range give N−1. Hence r₄(7)=5. |
| The rounded dimension of the Behrend digit model forces an order-one ripple | For g(d)=a d+2 log(N)/d, its loss at integer d relative to the real optimizer x is exactly a(d−x)²/d. Optimal rounding costs O(1/√log N). At a=log 2, 0.102015 is a safe coefficient, whereas the printed 0.102 fails at N=2^465. Oscillations of the actual extremal function remain open. |
| The known finite range resolves N=212 | r₃(100)=27, r₃(150)=35, r₃(211)=43. The reviewed record leaves r₃(212) in {43,44}. A feasible set certifies a lower bound. An accepted impossibility certificate for all branches is needed to exclude 44. |
| The constant 2.219010 is a new atlas asymptotic | 555tery's construction gives the lower bound eventually for each fixed C strictly greater than 2√ln(250/73). EHPS's preceding threshold is 2√ln(24/7). The atlas verified the external theorem with its quantifiers. |
| A clean Lean build settles the prize | Forty selected core declarations replayed without sorryAx. Two headline declarations in the patched open-problem file remain admitted. The finite prefix theorem identifies its enumeration assumptions in its type. |
| A hash match counts as a fresh proof replay | The review checked 326 feasible witnesses, reconstructed 312 SAT-input hashes and matched 312 proof digests. This review independently ran drat-trim on 238 distinct proofs. Earlier atlas logs record all 312. |

[Corrected endpoint theorem](../../seats/astra-short-intervals.md) · [Exact integer data](https://oeis.org/A003002) · [N=212 search and proof scope](https://arxiv.org/abs/2606.04016) · [555tery proof and verification](../../seats/astra-constant-replay.md) · [SAT trace register](../../lab/astra_audit/trace-replay.tsv)

For L=(k−1)D+1, block restriction and padding with D zeros give L β_k(D) ≤ r_k(L) ≤ (L+D) β_k(D). The remaining multiplicative slack can persist as D grows. On typical logarithmic scales the atlas proves a stronger comparison. Uniform quantitative control on all large scales, or a different mechanism with the same power, is still missing. Writing G(N)=ln(N/r₃(N)) shows the required accuracy succinctly. An explicit approximation N exp(−g(N)) has relative error tending to zero exactly when G(N)−g(N) tends to zero. Even an exponent and leading constant can leave an unbounded error in the defect. The primary bounds currently constrain the liminf and limsup of log G / log log N between 1/6 and 1/2. Other outstanding questions include the exact D=39 density, the second moment-relaxation limit, and external priority for the extended cutoff and coefficient tables. [Scale comparison](../../SCALE_COMPARISON.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem4)

Revision 7282a08 records the sharper D=39 upper bound 4/17 from a finite surplus inequality 17 f₃₉(n) ≤ 4n + 108. With the period-52 lower witness the remaining interval has width 1/221. The same revision adds a distinct pure linear second-round Sherali–Adams calculation, with degree-three moments and no positive-semidefinite constraint. At N=17,18,19 its certified density upper bounds are approximately 0.48744, 0.48376 and 0.48062 respectively (rounded upward). The N=19 rational upper bound on the objective is 22,829,073/2,500,000. A Hessian from Eshkol automatic differentiation and a spectral statistic from Moonlab test their specified numerical models. A Hessian at one parameter point establishes neither uniqueness over all parameter families nor a universal lower bound for the extremal problem. [Neon source and receipts](https://github.com/0thernes/erdos-142-atlas/tree/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/tsotchke-bridge) · [Pure linear relaxation](https://github.com/0thernes/erdos-142-atlas/blob/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md)
