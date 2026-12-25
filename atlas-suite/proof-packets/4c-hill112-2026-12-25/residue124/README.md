# Hill112 natural orientation: symbolic equal-multiset carry obstructions in residues 1,2,4

Private audit, 25 December 2026. An independent companion to Dot-4c-Hill112-Lift-2026-12-25. No new 4c construction or global lower bound, no affine-invariant or arbitrary selected-shell claim. Source matrix SHA256 151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310, same published Hill orientation as prior packet.

## Result

The natural full residue lift cannot make **every** position-independent additive digit-score class progression-free with 92 or more retained original tags in any of the three listed residue classes, for any integer base B≥3 in those classes.

| base representative | words in full lift | multiset groups | midpoint APs | symbolic support edges | verified pairwise-disjoint support matching | surviving tag upper bound |
|---:|---:|---:|---:|---:|---:|---:|
|7 (residue 1)|19,328|244|5,620|364|39|73|
|8 (residue 2)|41,563|460|9,030|252|32|80|
|4 (residue 4)|672|20|552|100|21|91|
|10 (residue 4)|161,568|1,356|16,596|472|38|74|

Each representative gives a symbolic obstruction for B=B0+6n, n≥0, not just a finite search at that base. In particular B4 closes the small exception and the stronger B10 bound covers every B≥10 in residue4. These are lower bounds on needed deletions, **not exact minimum hitting sets**. A subset retaining at least 92 tags cannot meet all support edges.

For the prior full-fiber six-coordinate model with squared-score loss exponent b=2, its conditional binary coefficient is 2 sqrt(2 ln(3/K^(1/6))/ln2). This is strictly below 2 exactly when 8K>729, i.e. K≥92. Since our verified matching bounds force K≤91 in each assigned residue, that model cannot deliver sub2 in the fixed natural orientation while protecting all additive-score fibers. This does not obstruct a chosen clean score/shell, non-product coupling, other affine orientations, position-dependent scores, or other constructions.

## Explicit symbolic proof

Read digits least-significant first. At representative B0, each witness consists of three words x,y,z with equal complete digit multiset and distinct integer AP values E_B0(x)+E_B0(z)=2 E_B0(y). Each digit value d in that common multiset receives a shared slope t(d) in {0,1,2}. For every base B=B0+6n set

    D_B(d) = d + t(d)(B-B0)/2 = d + 3n t(d).

The new digit is integral and congruent to d mod3. Since 0≤d<B0 and 0≤t≤2, 0≤D_B(d)≤B0-1+6n=B-1. Applying one common deterministic map to the existing equal multisets preserves their equality, even if some digit values coincide after the map.

For i=0,...,5 put a_i=x_i+z_i-2y_i and b_i=t(x_i)+t(z_i)-2t(y_i). Then twice the AP difference as a polynomial in B is

    sum_i [2a_i-B0 b_i+B b_i] B^i.

The independent checker verifies each of its seven coefficients is zero:

    2a_0-B0 b_0=0,
    2a_i-B0 b_i+b_(i-1)=0 (1<=i<=5),
    b_5=0.

Thus the transformed words are APs identically at every admissible B. Every retained edge has at least two distinct residue tags, so the three integer values stay nonconstant under the residue-preserving transformation and injectivity of digit encoding; a nonconstant 3AP has three distinct entries. The independent checker additionally supports a general same-sign affine endpoint-difference non-collapse test, though it is unnecessary for these certificates.

Every supported AP occupies a single additive-score fiber for any scalar function f(d), including nonlinear choices (the complete multisets agree). A retained tag set protecting all full fibers must delete at least one tag from the witness's support. Pairwise-disjoint supports require distinct deletions. The JSON certificates store all symbolic edges and actual disjoint matching supports; direct verification is independent of the search and matching algorithm.

## Search and replay

search.py constructs every base-B six-word in the natural cap's residue lift by Cartesian product of residue-allowed digits in each tagged coordinate. Group by sorted digit tuple. Enumerate each unordered endpoint pair and test the integral midpoint in the same group, with no missing cross-group cases (equal multiset forces the group). For each observed AP solve the six slope-difference equations exactly over 0,1,2 per distinct digit value. This is complete for that representative and this particular common-digit slope template family, not complete among all possible carry motifs. Each base finished in under 4 seconds on MSI, and B4 in under 1 second. No huge CPU run. improve_matching.py performs 5,000 deterministic greedy shuffled orders to improve support matching lower bounds; no optimality claimed.

verify_certificate.py is separate, reads only source matrix plus the JSON certificates, never imports search. It checks matrix hash and all 12,432 ordered distinct cap pairs; every listed symbolic edge's actual digit values, exact cap support, common slopes, polynomial coefficients, symbolic non-collapse, and sample B=B0+6n at n=0,1,2,10,100,10000 with complete carry sequences. It independently verifies all four pairwise-disjoint matchings; mutated out-of-range digits and duplicate matching supports are rejected. The checker passes ordinary and optimized Python mode. No Lean kernel result is claimed in this packet.

To reproduce:

    py -3.12 -B search.py 4
    py -3.12 -B search.py 7
    py -3.12 -B search.py 8
    py -3.12 -B search.py 10
    py -3.12 -B improve_matching.py
    py -3.12 -B -O verify_certificate.py

The certificates are read-only evidence for this scoped negative result unless replayed, and the original/source published data were not modified.
