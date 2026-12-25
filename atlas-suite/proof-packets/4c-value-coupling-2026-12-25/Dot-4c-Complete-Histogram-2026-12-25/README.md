# Exact fixed-shell histogram and phase-score classification
25 December 2026. Private scoped proof. No global 4c bound, novelty or priority claim.

## Input
Six specific repaired base-15 square-score shells, block modulus M=15^6=11,390,625. From the prior proof packet's manifest 2ae3819daa218ffba327bb5402aaaf36a2c3b0be986a81b3d4af2433eb7b16ed. Numeric witness lists are included in shells.json. Their disjoint scores and cardinalities:
355: 4406
367: 4350
379: 4309
391: 4232
403: 4244
415: 4336
Let these sets be A_0,...,A_5 in score order. All six were freshly verified to be cyclic 3AP-free in Z/MZ: for every ordered pair x!=y, the candidate (2y-x) mod M is absent. 111,599,196 exact ordered-pair checks. Membership, distinctness, digit bounds and actual squared-digit scores checked.

## 1. Complementary two-block lemma and exact witnesses
For every pair i!=j of shells, there are two proper integer block APs (x0,y0,z0) and (x1,y1,z1), each lying in A_i union A_j, whose label triples are complementary: each channel uses one element of each shell. These witnesses were found afresh from the actual repaired shell lists and independently checked for exact integer AP, membership and complementary labels. All 15 pair witnesses are in result.json. For example, shells355 and367: (5171,1719251,3433331) and (5331687,2668429,5171) have complementary labels (367,367,355) and (355,355,367). This improves the older four-/six-block opposite-sign certificates.

General lemma: insert these two exact local APs at *any two distinct positions* u,v of an n-block word, with all remaining positions identical across the three channels. In each position the block midpoint equation holds exactly over integers, so multiplying by M^position and summing gives a global integer AP without incoming or outgoing carry. At least one block differs, and base-M injection prevents collapse; hence the AP is proper. Every channel contains one block from each of the two labels, independent of their order.

## 2. Complete histogram classification, exact maximum
Fix counts h_0,...,h_5 with sum n≥1. The *complete histogram fiber* contains every block sequence with exactly h_j blocks chosen from A_j, in all possible positions. Its cardinality is n!/(prod h_j!) prod |A_j|^h_j by disjointness and base-M injection.

If at least two h_j are positive, insert the complementary two-block AP for these labels in any two positions. Fill remaining positions with common arbitrary blocks matching the remaining nonnegative counts. All three words belong to the fiber. Thus every mixed complete histogram is dirty, not merely histograms with several blocks of each label.

Conversely, a pure histogram (one nonzero label count) is the full product of one cyclic cap. Reduction of any modular AP modulo M forces equality of its three lowest blocks by cyclic cap freeness, then division and induction forces equality of every block. So pure histograms are cyclic AP-free, not just integer AP-free.

Exactly the six pure histograms are clean, and the largest size is exactly 4406^n, attained by A_0^n. No exceptional blocks, no polynomial multiplicity gain, and no exponential label diversity gain for complete histograms. This theorem is scoped to these six specific finite shells.

## 3. Complete global total-score fibers
A block label j in {0,...,5} has score 355+12j, so total score equals 355n+12t where t is the sum of label indices. Every 0≤t≤5n is feasible. For n≥2 and any interior t in [1,5n-1], write t=5q+r, 0≤r<5. If r=0 use q labels5 and n-q labels0 (both positive). If r>0 use q labels5, one label r, and n-q-1 labels0. Since n≥2 and 0<r<5, this is mixed. Thus the complete total-score fiber contains a dirty mixed histogram. The only clean complete total-score fibers for n≥2 are the two extreme scores 355n and 415n, which are the pure endpoint products. For n=1 all six scores are clean. The maximum size for any n≥1 is exactly 4406^n. These are exact integer/AP statements; no asymptotic extrapolation is needed.

## 4. Complete phase-resolved fibers, arbitrary even varying period
Partition positions by their residue modulo arbitrary positive integer p; let n_r be the number in phase r. Prescribe a complete histogram h_{r,j} in each phase. If any phase has two positive label counts, pick two of that phase's positions, insert its complementary two-block AP there, and pad all other positions with common blocks matching remaining phase counts. Arbitrary separation does not matter: each local midpoint identity is exact and multiplying by M^position preserves it. Hence the entire phase histogram fiber is dirty. If every nonempty phase has only one label, each position's label is fixed; the product of possibly different cyclic caps is cyclic AP-free by the same digitwise modular induction. Therefore clean phase histogram fibers are exactly the phase-pure ones; the maximum |fiber|=4406^n for every p, with p allowed to grow with n.

For complete phase-total score fibers, apply Section 3 in each phase independently. For any phase with n_r≥2, a normalized interior index 1≤t_r≤5 n_r-1 admits a mixed histogram; hence the full phase-total fiber is dirty by the same two-position padding. Otherwise each nonempty phase is either a single position (its feasible total fixes a label) or has endpoint total, fixing all its labels. Those products are cyclic AP-free. Thus precise phase-total criterion: every phase with at least two blocks must have endpoint total; empty or one-position phases are automatically clean when feasible. Again maximum 4406^n exactly.

These classifications do not imply that a proper subset of a mixed fiber is dirty. They do not cover an arbitrary different cap orientation, differing selected shells, nonlinear inter-block scores or a construction that couples labels nonlocally. The fixed-B product's power exponent is not a 4c square-root-log bound, and separate local shell score selection incurs per-block label loss.

## 5. Concrete nonlocal next gate (not a proof of AP-freeness)
For any mixed histogram, color its label words by the weighted position checksum sum_{i=0}^{n-1} i * label_i modulo a prime P>5n. A transposition of unequal labels at positions u,v changes the checksum by (u-v)(label_v-label_u), a nonzero integer of magnitude <5n<P. Therefore the two distinct label orders used by the complementary two-position witness cannot both lie in one checksum color. Selecting a largest color loses at most a factor P for this checksum, rather than freezing all label positions. Even P=5n+1 (not necessarily prime) suffices since the nonzero difference has magnitude below P. This is an explicit polynomial-loss way to remove *every two-position padded witness of the exact form in this note*, not every possible AP. Longer or coupled-label carry paths can cancel the checksum. The next serious certification task is to test the resulting proper subfiber against general multi-position carry/score/label constraints and prove a global bound on losses; the present checksum suggestion is not a construction-rate claim.

## Replay
Run python -X utf8 verify.py. Exact integer modular checks (NumPy int64 with values below 2M), fresh complementary-pair search, independent explicit padding construction and cardinality regression. 7,947 mixed complete histograms checked n=2..10, 261 interior score checks, 466 arbitrary-gap random phase padding checks, 83 toy multinomial count checks. Analytic proof covers all n and p; finite regression is not the basis of the universal quantifier. No Lean claim.
