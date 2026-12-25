# Beyond consecutive motifs: parametric all-base repair obstruction for Hill112
25 December 2026. Private scoped research. No novelty or global 4c coefficient claim.

## Input and scope
Uses the actual normalized Hill112 matrix from Yves Edel's generator (https://www.yvesedel.de/Matritzen/CAPs/details/(112,6,3).html), matching the prior private packet manifest 3011a6f9ad2ee99544618236a3ed0001a718e7a984c75ac2f0f4518dcebe5854. Numeric matrix fixture SHA-256 151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310. Candidate data records the exact 106 survivor of the old minimum deletion set for base class 3 mod6 and three affine transforms with zero listed consecutive motifs at that class. All cap properties rechecked.

## Exact broader hypergraph
At B=9, construct every six-digit word whose residues are in the candidate tag set. Group by complete sorted digit multiset, not only squared sum. In each group, exhaust all distinct endpoint pairs and test the integer midpoint. The separate oracle enumerates midpoint and lower endpoint and matches the complete AP count. Every detected AP defeats every position-independent additive score, not just squared norm. The search does not test all same-square-score APs with different multisets, so the resulting support hypergraph is a lower collection of mandatory deletions for protecting every additive score fiber.

### Analytic unbounded-radix bridge
For each base-9 AP with digital carry path c_0=0,c_6=0, rewrite each distinct digit v consistently as
d_v(B)=v+t_v(B-9)/2, where t_v is one of 0,1,2.
For B=6k+3≥9 the increment (B-9)/2 is a nonnegative integer multiple of 3. Digits stay within [0,B-1]: 0≤v≤8 and 0≤t_v≤2 imply d_v(B)≤8+(B-9)=B-1. Residues are preserved and equal multisets stay equal. For each position require t_x+t_z-2t_y=2c_(i+1). This finite linear integer constraint makes
c_i+d_x(B)+d_z(B)-2d_y(B)=B c_(i+1)
because it already holds at B=9. Therefore the exact same zero-to-zero carry path yields an integer AP for every B in the progression. A nonzero carry is necessary for a proper equal-multiset AP (all-zero carries force coordinatewise midpoint and equal squared sums force triviality), so the preserved carry path ensures properness. Distinct tag supports additionally verify properness in the explicit witnesses. No approximation or asymptotic truncation is involved.

Enumerate all t choices (at most 3^6); memoized pattern-only tests identify such affine-liftable APs. This is a limited sufficient family of lifts, not a characterization of all possible parametric APs. For every support, one exact lifted witness and carry path are retained; independent direct integer tests at B=9,15,21,1005 verify the lift implementation.

## Results
Candidate | tags | complete-multiset APs at B9 | supports | liftable APs | stable supports | disjoint stable supports
natural full | 112 | 10032 | 1154 | 1652 | 211 | 20
natural prior repair | 106 | 8024 | 901 | 866 | 150 | 17
affine sample 0 | 112 | 805 | 112 | 121 | 27 | 12
affine sample 5 | 112 | 1533 | 162 | 190 | 38 | 12
affine sample 9 | 112 | 1078 | 139 | 110 | 39 | 11

All five complete lifts are invalid. Natural 106 repair was only one of many possible minimum deletions for the old narrow motif set; its new disjoint matching forces at least 17 additional deletions, hence at most 89 tags. The transformed samples are also defeated as full lifts, but their remaining-subset bounds 100,100,101 do not exclude the ≥92 threshold.

### Exact minimum deletion for all 112 natural tags
For the 211 stable supports in the natural full cap (all are three-element edges), split into four connected components: 30 vertices/104 edges, 30/99, 6/4, 6/4. A hitting-set DP uses F, the bitset of remaining uncovered edges. Choose any edge e in F. Every feasible hitting set must contain a vertex v of e; selecting v removes all incident edges. Thus the exact recurrence is
T(empty)=0; T(F)=1+min_{v in e} T(F minus edges incident to v).
It terminates because each selected vertex removes at least the chosen edge. Memoize integer values; evaluate each component exactly with deterministic edge choice. Minimal deletion cardinalities are 12,13,1,1 (600,295 cached states total, each component below 400k guard). Explicit optimum covers reconstructed and checked against every edge. Thus this 211-edge hypergraph requires exactly 27 deleted tags, leaving at most 85 of the original 112 under the all-fibers condition, irrespective of which subset is selected. This is stronger than the independent disjoint matching bound of 20, which alone only proves ≤92.

Since strict sub-2 in the conditional six-digit two-loss model requires 8K>729 (K≥92), no retained subset of the natural Hill112 orientation can meet that threshold with bare residue lift and protection of all position-independent additive-score fibers for B=6k+3≥9. The earlier packet independently established ≤74 for B=0 mod6; together all sufficiently large bases divisible by 3 are excluded under these exact restrictions. No statement covers other congruence classes, arbitrary affine transformations, selected clean score fibers, non-product coupling, or richer score functions. An orientation-independent 112 transfer may still exist. The model coefficients themselves are not achieved constructions.

## Reproduce and stop
Run python -X utf8 verify.py. Exact pure Python (no floating point or external solver), finite full enumeration at B9, independently checked AP counts, stable affine-lift witnesses, disjoint matchings, and exact component DP for natural full support. No Lean claim. Stop at B9: the analytic digit-affine bridge already certifies the infinite B congruence class; no brute-force larger base is necessary. Future research should design an actual carry-safe orientation/subset or adaptive score/fiber, not relabel any of these failures as a new 4c bound.
