# Constructive cyclic mixed-value cap beyond complete shell histograms
25 December 2026. Private research. Exact finite lower witness, no new global record or 4c asymptotic coefficient claim.

## Source and objective
Six fixed B15 selected square-score shells from the prior complete-histogram packet (manifest e2c54a0cf23d200afe12374f0f067a389b799c3f0d487ba85f94c57e7554bc8a; data shells.json). Each shell is individually a cyclic cap modulo M=15^6=11,390,625. Their union contains 25,877 distinct actual encoded integer values. Prior results showed every complete mixed histogram fiber is dirty. Here we select actual values nonlocally *within the six-digit block*, without requiring all values of any shell or every value sharing a label. This changes the admissible set, not merely its labels.

## Exact finite hypergraph and construction
Build every proper modular midpoint triple in the union, enumerating midpoint y and every endpoint x, computing z=2y-x mod M via an exact int32 dense membership lookup, and retaining unordered endpoints once. All values and intermediate operations are in range for int32. The resulting oriented-midpoint count and canonical size-three hyperedge count both equal 427,620. A cyclic cap is exactly an independent vertex set in this finite hypergraph.

Use six initial trials seeded with each whole cyclic shell and maximal safe extension, then 32 deterministic randomized or degree-biased greedy trials (actual encoded values). Best greedy size 9,188. Apply bounded local replacement: remove one selected vertex whose deletion unlocks at least two unselected vertices, add them only if they complete no live edge, and repeat. The final pass reached the predetermined 150-successful-swap limit within a 100-second budget, yielding 9,491 distinct points. This is a constructive lower bound, not an exact optimum. It did not prove other constructions impossible.

Scores of the final witness:
355: 1,521
367: 1,549
379: 1,576
391: 1,697
403: 1,679
415: 1,469
All six positive; no whole-shell or complete histogram fiber is selected. result.json contains every actual encoded value and construction-run receipts.

## Independent exact verification and finite gains
The optimized set is first checked against every hyperedge, then directly from scratch with sorted-array modular membership (center and endpoint): 90,069,590 ordered distinct pairs, zero AP. Independent.py uses the different endpoint method: for every unordered distinct endpoint pair x<z, compute the unique midpoint modulo the odd group M by halving x+z when even and x+z+M when odd, reducing modulo M. A separate dense membership array gives 45,034,795 exact endpoint checks, zero conflicts. It also decodes every selected value to its six base-15 digits, verifies source shell membership and actual squared score, and recomputes the six-label histogram. The output is independent-result.json. No floating point enters either AP check.

Exact finite lower bound r3(Z/MZ)≥9491, with no claim of exact extremality. Compared to the previous best single selected shell 4,406, the new cardinality is 9491/4406≈2.154108 times, or +115.41%. Relative to the restricted standard guarded square-score reference shell 3,300, factor 9491/3300≈2.876061. Retention of the six-shell union=9491/25877≈36.68%. Density in the entire cyclic group is exactly 9491/11390625≈0.000833229. These are finite, source-specific comparisons, not an external world-record comparison.

## Fixed block-product and 4c boundary
This is a genuine cyclic cap rather than only ordinary integer AP-free: if block words from the 9491-point set are concatenated, modular AP equality modulo M^m reduces modulo M, forcing equality of the three lowest blocks, and after division continues inductively. Thus there is a cyclic cap of size 9491^m modulo M^m. This is an exact constructive lower bound for all m≥1. It retains label diversity because the cap contains selected values in every score shell; the earlier complete-histogram obstruction does not apply.

At fixed B15 the product's exponent is log9491/log(15^6)≈0.563634, not a Behrend or sqrt-log density rate. The per-digit packing fraction is (9491/15^6)^(1/6)≈0.306757; the loss grows linearly in log N. This is not sufficient for 4c sub-2 or 2.033186. In particular it does not realize the conditional 112-tag density with a one-time global B^2 score label loss. Selecting only a constant number of local score levels at growing B would still incur a B^2-type loss per block (and repair costs). A genuine next bridge is a family of value-level repairs at growing B, with a provable global score/packing tradeoff and carry exclusion, or an independently designed high-density cross-block code. Avoid simply extrapolating this finite factor or repeating the same finite block as a proof of a new asymptotic coefficient.

## Replay and boundaries
Run python -X utf8 verify.py for construction; deterministic seeds and explicit 100-second guard, with 150 successful local-replacement stop. A slower machine can stop earlier; result.json fixes the actual certified witness. Run python -X utf8 independent.py against that recorded result for the independent exact check. NumPy integer arrays only for hypergraph and modular arithmetic. No Lean claim. No publication or global maximum claim.
