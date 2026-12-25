# Selected square-score Hill112 fibers and cross-block global-score test
25 December 2026. Private research. Exact finite lower witnesses, no new asymptotic 4c coefficient, no priority claim.

## Source / finite search
Use the full transformed Hill112 cap, orientation sample 0 from prior packet manifest c09ac62ec59e766914ca35e1e8c5560542a0daa2cff3bcb48d387d6516826b4b. Generator source: Yves Edel, https://www.yvesedel.de/Matritzen/CAPs/details/(112,6,3).html, numeric fixture included. Affine orientation is specified in orientation.json. Every cap test is replayed.

For each B=9,15, enumerate all six-digit words over 0..B-1 with coordinate residues in this 112-cap. Count complete integer square score sum x_i^2. Select the largest 12 raw score levels at B9 and largest six at B15. In each exact level enumerate all proper integer AP edges by integer NumPy searchsorted over sorted values: each midpoint and every smaller endpoint, then membership of 2y-x. NumPy uses only exact int64 operations here (values <15^6). Compare complete digit multisets to count the narrower previously studied conflicts. No inference about untested levels.

Greedy high-degree deletion with five deterministic tie seeds and reinsertion gives an AP-free subset. Every retained value is checked for membership and score; every retained pair of endpoints is checked against the selected set by a separate pure Python exact midpoint loop. This is a lower witness, not an exact maximum. A disjoint AP matching yields independently checkable upper bound on that specific raw shell's possible AP-free subset. Full-cube shell denominators are exact independent integer convolutions. The carry-free reference alphabet is 0..ceil(B/2)-1; its entire equal-square shell is cyclic AP-free by digitwise no-carry and equal norms. The best such reference shell is computed across all its scores.

## Actual finite witnesses
B=9, score127: raw 818; 361 complete square-score APs, only 20 same-multiset; certified 677-point AP-free subset, matching upper702; best ordinary guarded shell in the same ambient base has 525. This is a 28.95% finite improvement over that restricted reference. Full cube score127 has 4,980 points.

B=15, score355: raw 5,996; 7,136 complete square-score APs, only 10 same-multiset; initial repair 4,393, then independently reinforced local one-out/multiple-in swaps give 4,406-point certified subset, matching upper4,797. Full cube score355 has 37,620 points. The standard guarded alphabet's best shell has 3,300 points; finite gain 33.52%.

B=15, score367: initial 4,327, improved 4,350; full cube score367 has 37,140 points. All exact chosen witnesses in result.json and improved-result.json. The 12 plus 6 levels all pass their independent selected-set AP-free checks. No claim that the best of these is the global maximum over even these levels.

The improved B9 score127 and B15 scores355/367 were additionally tested for all directed wrap-around modular APs: for every ordered pair x != y, z=2y-x outside [0,B^6) was reduced modulo B^6 and checked for membership. Zero wrapping APs; nonwrapping already checked. Thus these three specific repaired sets are cyclic caps in Z/(B^6). This is not assumed for the other repairs.

## Finite diagnostic and its limitations
For a selected shell, define the descriptive *effective tag count* K_eff=729*|selected subset|/|full cube shell at that score|. This is a shell concentration statistic, not the count of surviving tag vectors or a proof of the asymptotic packing density. Model C(K)=2 sqrt(2 ln(3/K^(1/6))/ln2); plugging K_eff is only an illustration of the conditional two-loss budget.

B9 score127: K_eff=164511/1660=99.103012..., illustrative C≈1.95922.
B15 score355: K_eff=178443/2090=85.3794258..., illustrative C≈2.031078.
B15 score367: K_eff=105705/1238=85.3836834..., illustrative C≈2.031054.
Thus the finite repaired B15 ratios exceed the rounded 85-tag/interim 2.033186 diagnostic, but are below the sub-2 threshold K_eff>91.125. A literal target C≤2.033186 requires K≥729*2^(-3C^2/4)≈85.000005 in the exact conditional model; integer tag count would be 86, whereas K=85 corresponds to the displayed rounded C. No coefficient is achieved here.

### Tensorization boundary
A cyclic block cap S modulo M=B^6 gives an injective cyclic cap of size |S|^m modulo M^m by reducing an AP modulo M, forcing equality of the low block, dividing, and iterating. Thus the B15 score355 witness has an exact block-product cardinality 4406^m; at fixed B15 this is power exponent ln4406/(6 ln15)≈0.5164, not a Behrend-type square-root-log loss. The B9 witness gives exponent≈0.4944. These finite comparisons do not improve the unrestricted standard binary digit growth.

Crucially, selecting a single square-score shell separately in each of m six-digit blocks costs a B^2-type label loss *per block*, not the one-time global label loss O(mB^2) assumed in the two-loss asymptotic model. Even an excellent finite shell ratio cannot be substituted into that formula without a new global selection and carry proof. The desired route needs an explicit global-score condition across a genuinely high-density block alphabet, or some other proof that avoids multiplicative score loss per block.

## Exact cross-block obstruction: every tested pair of B15 score shells
For each of the 15 pairs among the six repaired B15 levels, including improved 355/367, find a zero-carry integer block AP with positive score second difference and another with negative score second difference. Every pair has both. A particularly simple pair uses score355 and367:
* (5171,1719251,3433331) has scores (367,367,355), difference -12.
* (5171,2668429,5331687) has scores (367,355,355), difference +12.

General concatenation lemma: let positive AP have score difference p>0, negative AP -q<0. For each AP use both the block and its endpoint reversal. Each pair then contributes equal endpoint score sums and endpoint-minus-midpoint score difference p or -q. Take q/gcd(p,q) copies of the positive pair and p/gcd(p,q) copies of the negative pair. Their concatenated integer words remain a proper AP because every constituent block is an exact AP in base M and at least one is nontrivial. All three global scalar score totals are equal. For a union of only two shell labels, equal total and equal block count imply equal histograms of the two labels. Thus any function summed over block score labels, and even full block-label histogram, fails to separate these witnesses. cross-block-result.json verifies all 15 concatenated APs, each of at most six blocks. Individual cyclic shell safety does not make the union safe under a single global square score.

A necessary condition for protecting every global-score fiber of arbitrary products of a block alphabet is absence of two zero-carry AP triples with opposite scalar score second differences (and absence of a nontrivial zero-difference triple, which also symmetrizes). A stronger sufficient condition is an explicit live carry potential: for each allowed block transition c+x+z-2y=M c', with c,c' in {-1,0,1}, require the adjusted energy s(x)+s(z)-2s(y)+h(c)-h(c') to be nonnegative, strictly positive for every nontrivial transition on a zero-to-zero path. Summing telescopes and equal global scores contradict any nontrivial transition. The tested pair unions violate even the necessary zero-carry sign condition; a potential cannot fix them. A different block alphabet, globally coupled digit selection or nonlocal score may still satisfy a useful certificate. This packet does not furnish one at the required asymptotic density.

## Replay and stop limits
python -X utf8 verify.py: 90-second guard; exact top-level enumeration and independent lower-witness checks. python -X utf8 improve.py: bounded local swap extension, complete independent ordinary and wrap check for the three recorded witnesses. python -X utf8 cross-block.py: exact global-score counterexamples. No Lean or global optimality claim. All computations concern finite arithmetic and the separately proved concatenation implications.
