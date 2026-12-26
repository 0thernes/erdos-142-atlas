# Tagged forbidden target finite graph with source-dependent high shift

General analytic tagged extension of the correlated graph proof, and actual finite nonconstant-target example. It does not improve the volume rate or 4c benchmark: certified same lambda 0.575907992 as underlying 96-state graph. No Lean claim. This is architecture knowledge only.

Source: sibling Dot-4c-CorrelatedReachability-2026-12-26 and Dot-4c-QuantizedCorrelatedGraph-2026-12-26. Their quantized geometries, weak midpoint tube and transfer arguments apply with the following changes.

## 1. Tagged proof interface

Fix finite states z_i in interval I, quantizer with error bounded by Delta/2, |g|<1, reference tau0=1/2. Row lower l_i≥0, seam l_i+1/2, upper u_i=min(b_i,l_i+3/4,1). Same low and high raw child updates as prior graph (use reference tau0 for ALL state updates):
  low: g z_i+2w-2tau0/3;
  high: -2g z_i-4w+2+4tau0/3.
Clip raw child to I and quantize. Low tail map unchanged. But choose for each state s a target tau_s in a finite set of values strictly between0 and1. High tail map is (tau_s)_vec-2X. For each target t define a symmetric forbidden triple state relation R_t satisfying:
- for every state s, negative root carry seed (two low children, one high child from same state) lies in R_{tau_s};
- for each (i,j,k) in R_t, sum caps≤1+t and 1/2+sum lower selectors≥t;
- whenever three low subrow choices from these states have representative sum exactly t, actual quantized children lie in R_t.
For any fixed tag t, raw child sum of an all-low forbidden triple is g(z_i+z_j+z_k)+2(t-tau0). Seed raw child sum is 0 regardless of tag, because reference tau0 cancels.

These conditions are finite interval reachability tests on ordered child labels, using exact closed child-bin intersections and Minkowski sum as in the previous reachability packet. Full bounding relation for tag t may be |sum z|≤E_t where
 E_t=(2|t-tau0|+3Delta/2)/(1-|g|).
This contains seed sum by rounding and is closed under all-low tagged propagation by contraction and rounding. A smaller closed reachable R_t is sufficient.

Terminal interval must be common to all targets: use (max_t t/3, (1+min_t t)/3). Its length is positive since tags in (0,1). Any three terminal reps sum in (max t,1+min t) and cannot equal any t modulo1.

Forbidden lemma: for a triple in R_t, cap ensures representative sum positive and <1+t; congruence to t forces exactly t. A high branch would give sum>1/2+sum lower≥t, impossible. Thus all low and by propagation children in R_t, tails unchanged. Induction from common terminal interval.
Negative root carry exclusion: same state s and root defect-1 forces endpoints low, midpoint high by width/seam. Child raw states sum0, quantized states in R_{tau_s}, and transformed tails sum tau_s modulo1. Forbidden lemma yields contradiction.

## 2. Weak height under source-dependent shifts

A row is now ordinary only if it has real midpoint relation AND all three use the same affine tail map (on low all identity; on high same tag and multiplier -2). Terminal needs only real midpoint. Prior ordinary rows preserve torus midpoint relation. Their square defects are nonnegative. If all earlier ordinary defects vanish, all earlier representatives, labels and states of the three points coincide, thus at the first exceptional row the three states are equal and have identical tag. A negative root carry is excluded; a positive carry gives positive square defect; mixed branch real midpoint also gives positive defect unless all representatives (and hence choice) equal. A same-branch different-tag exception cannot occur with earlier representatives all equal. Hence some positive defect occurs before or at first exception. Finite compact trimmed chart and carry families again give a uniform positive maximum through exception; geometric weights dominate later negative terms. All AP defects nonnegative.

For sufficiently small defect every row ordinary. Each coordinate representative endpoint difference O(sqrt(v)) is congruent modulo1 to a fixed nonzero integer multiple of that physical AP step coordinate, determined by midpoint branch path; affine shifts cancel by ordinary-row assumption. Haar-preserving map gives uniform step tube O(v^(d/2)). Larger v enlarge constant. Volume transfer matrix unchanged by choice of high shift, since nonzero integer tail multiplier preserves Haar measure. Common terminal volume positive dominates positive W up to constant. The all-N transfer in the previous packets therefore applies verbatim in order: N_integer→infinity for fixed d and trimmed geometry, remove trim, then d→infinity. No claim of strict positivity on all proper progressions.

## 3. Actual tagged example and exact replay

Reuse sealed 96-state cap/weight candidate. Assign tag 9/20 to source states32,33,34,35,36; all other states tag1/2. Use conservative trust upper b_i+1/1000 clipped by width bound (actual caps unchanged). Discovery generated R_(9/20) with1764 unordered triples and R_(1/2) with2066. Independent verify.py tests only ordered triples outside each R_t in the full E_t band for every seed source and every relation triple, exact closed interval conditions, plus cap and lower constraints in each relation. Exact PASS:
- tag9/20: 5 seed states, 128574458 outside interval tests;
- tag1/2: 91 seed states, 14016186 outside interval tests.
All outside-band outputs impossible by the analytic rounding bound. Every state row volume independently rechecked with Fraction weighted integrals, certified same lambda=71988499/125000000. Common terminal interval length19/60.

This demonstrates source-dependent shifts with true correlated forbidden-tag closure, a valid additional design interface. It did NOT remove any of the previous 2066 half-target relation constraints: the remaining half-target seeds already generate all of them, so adding smaller tags introduces extra constraints instead of providing a useful relaxation in this candidate. Exploratory higher target tests 0.51,0.525,0.55 had no eligible nonempty seed state at the fixed profile's high-elimination lower-sum gate; those finite exploratory outcomes are not general impossibility theorems. No stronger coefficient promoted.

Replay: python verify.py, exact fractions and bounded NumPy int64 interval tests; source data SHA pins included. tagged.json is the certified relation data. explore.py, explore-high.py, tag-trust.py and their results are optional discovery scripts, not proof premises. No optimum or minimal relation claim.
