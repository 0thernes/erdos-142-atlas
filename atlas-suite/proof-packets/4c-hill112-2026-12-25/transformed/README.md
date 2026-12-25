# Transformed Hill112 orientations: finite repair and rational-slope obstruction
25 December 2026. Private scoped research. No priority, new 4c coefficient or global impossibility claim.

## Inputs
Exact prior private source packet manifest 5f68769938f5ca7ae5d9bb493c7a8537639449e40a21914ab1fd1180f337462b. Uses Yves Edel's numeric 112-cap generator (https://www.yvesedel.de/Matritzen/CAPs/details/(112,6,3).html), normalized exactly as in the preceding proof. input.json carries the three reproducible affine transforms 0,5,9 and previous stable lift witnesses. Each transformed set is checked to be a 112-tag cap.

## B9 exact minimum deletion
Exhaust every six-digit B9 word in each cap lift; group by complete sorted digit multiset. For each group enumerate all unordered endpoint pairs, test midpoint, then independently replay total AP count by midpoint and smaller endpoint. Project each AP to its set of distinct tags. A hitting set of this hypergraph is precisely the tag deletion needed to eliminate every equal-multiset AP *at that finite base*. It is NOT sufficient to eliminate all equal-squared-sum APs with unequal multisets. Split into connected components, then enumerate deletion subsets of increasing size for exact minimum. Components of size >20 are disallowed. Exact results:

Orientation | all B9 supports | min delete B9 | max B9 | min delete prior stable motifs | max prior stable
0 | 112 | 32 | 80 | 13 | 99
5 | 162 | 36 | 76 | 12 | 100
9 | 139 | 35 | 77 | 13 | 99

The stable supports from the preceding packet apply to every B=6k+3≥9. Choose an exact optimal stable-only repair for orientation 0, 99 tags. This is not B9 clean and cannot be labelled a 4c construction.

## Complete B15 check of the 99-tag repair
For each of the 38,760 multisets of six digits from 0..14, group admissible tags by residue multiset. For every matching tag, assign permutations of the multiset digits within each residue class to the corresponding positions. This generates exactly all words in its full lift, without enumerating the entire 15^6 box. Word count 1,546,875=99*5^6, exact checked. Groupwise endpoint scan of 47,691,750 pairs finds 773 complete-multiset APs in 53 distinct supports. Exact component hitting minimum is 20 (max79 at B15). No ≥92 subset of this particular 99-tag repair protects all scores at B15.

Among these APs, the previous half-integer slopes {0,1/2,1} give 11 liftable APs, five stable supports, exact minimum four. Deleting these four tags leaves the explicit 95-tag survivor in result.json. It avoids the tested B9 and B15 *half-integer parametric support families*, but is NOT clean at either finite B9 or B15 (explicit APs retained). It is not a usable 4c bound; the associated conditional target model only is about 1.98. No claim of safety at larger bases.

## Complete rational affine slope feasibility
For each of the 688 complete-multiset B15 APs remaining in the 95 tags, retain its base15 carry path c_0=c_6=0. Give each distinct digit v a single slope s_v in [0,1], and set d_v(B)=v+s_v(B-15). The necessary and sufficient equations for this affine lift to preserve every recorded carry are
s_x+s_z-2s_y=c_next
at every coordinate. The previous half-integer slope family is a small subset of this polytope.

To test *all rational slopes* in this cube, use exact Fraction row reduction. If a feasible point exists, the nonempty bounded polytope has a vertex. If equality rank is r and there are n distinct digits, some n-r independent coordinate constraints s_v=0 or 1 can be imposed at a vertex. Enumerate every set of n-r coordinate indices and assignments of 0/1, solve exactly by RREF, and check [0,1] and all original equations. This is a complete feasibility decision for the affine-slope model; it does NOT rule out nonlinear lifts where no affine solution exists. The exact verified result is 685/688 feasible APs, 42 distinct liftable tag supports. One minimum-denominator vertex is retained per support; denominators range from 4 to 22 (none from the previous half-integer family).

For rational slopes of common denominator q, all B=15+6qk preserve integer digits and residue mod3, because the increment is divisible by 3q. Bounds hold since v in [0,14] and 0≤s≤1. Mapping the same digit consistently preserves equal multisets; the exact carry equations preserve integer AP, and the nonzero carry path ensures a proper AP. A disjoint matching of 17 supports has common B=15+5040k. Hence this nominal 95-tag repair can retain at most 78 tags on that entire subsequence while protecting every additive-score fiber. Shorter subsequence certificates: denominator divisor q=5 gives five disjoint supports and ≤90 on B=15+30k; q=6 gives six disjoint supports and ≤89 on B=15+36k. These alone fall below the 92-tag threshold for sub-2. Each support witness is a finite certificate with exact slope fractions, base15 digits and carry path.

This disproves the 95-tag candidate as an *all-scale* bare residue lift over every sufficiently large B congruent to 3 mod6. It does not disprove a base grid deliberately avoiding these arithmetic subsequences, a different affine orientation or subset, or a selected clean score fiber/nonlocal carry-aware construction. In particular the proof is not an impossibility theorem for 4c. No favorable asymptotic numerical coefficient has been achieved.

## Replay and stop
Run python -X utf8 verify.py (finite exhaustive B9, complete B15 scan in this receipt) and python -X utf8 rational-lift.py. First script has a 30-second B15 guard; it requires complete multiset and word coverage before reporting exact maxima. Second script uses finite RREF vertex enumeration with at most six variables, and checks each witness at multiple points in its arithmetic subsequence. Both used exact arithmetic and no external solver. No Lean claim. Future work should target a new actual carry-safe grid or selected-score construction rather than treat finite repairs as a proof of asymptotic gain.
