# Constant-slice nonattainment for one-sided root carry-free torus sets

Analytic refinement of Dot-4c-LexicographicSliceLP-2026-12-25 (manifest 41b5347406583b79487332909c46433d189dd1c8b3fc6b1260668388cf722eea). No global 4c result or new coefficient.

Let S_u be open vertical subsets of T indexed by u in a full-measure subset E of (0,1), each with Haar measure exactly 1/3. Suppose that for all x,z,y in E satisfying x+z-2y=-1 in real root representatives, the sets S_x+S_z and 2S_y are disjoint. This follows from absence of actual proper negative-root-carry APs of an open K, including x=z by perturbing identical tail endpoints oppositely within an open fiber. Then no such family exists.

The hypothesis concerns the constant length profile only, not every length profile attaining total area1/3.

## 1. Saturation and folding of upper fibers

Every negative-carry root triple with good roots satisfies |S_x+S_z|≥2/3 by the connected-circle sumset bound proved in the parent packet; |2S_y|≥1/3 by measure-preserving doubling. Disjointness forces equality in both, and S_x+S_z is the complement of 2S_y up to null sets.

For every good y in (1/2,1), there exist good x,z in (0,1) with x+z=2y-1: admissible x form an open interval of positive length, while bad x or z form null subsets. Therefore |2S_y|=|S_y|=1/3. Since the full preimage of 2S_y is S_y union (S_y+1/2) and doubling is Haar-preserving in the preimage sense, this union has the same measure as S_y. Thus S_y is invariant under the half-shift almost everywhere.

## 2. Back-propagation from high-low versus low-low representations

For good y>3/4, the number 2y-1 lies strictly between 1/2 and 1. It admits both a representation as two good low roots (both below1/2), and as one good high root (above1/2) plus one good low root. Existence in each case follows from the nonempty open interval of choices and the good-root full measure.

Both endpoint sumsets equal the complement of 2S_y almost everywhere by saturation. The high-low sumset is half-invariant: the high fiber is half-invariant almost everywhere. For open sets A,B, their sumset is exactly the positivity set of the circle convolution 1_A*1_B; a point in the sumset has positive convolution by openness, and positivity implies an actual pair. Hence modifying an open summand by a null set through an open union does not change this sumset. In particular half-invariance propagates from one summand to the sumset (indeed exact equality for the open sumset).

Consequently the low-low sumset is half-invariant almost everywhere. If A,B are open with |A+B|=|A|+|B|=2/3 and A+B is half-invariant almost everywhere, set A'=A union (A+1/2), B'=B union (B+1/2). Then A'+B'=(A+B) union (A+B+1/2) has measure2/3. Circle sumset inequality implies |A'|+|B'|≤2/3 (since sumset measure<1); each enlarged measure is at least original. Equality forces A and B individually half-invariant almost everywhere.

Given any good low u in (0,1/2), choose a good low z in (1/2-u,1/2) with y=(1+u+z)/2 good. Then y>3/4, so the above argument forces S_u half-invariant. Thus every good fiber except possibly at the single root 1/2 is half-invariant almost everywhere; remove that root from E.

## 3. Infinite dyadic descent contradiction

Replace each S_u by the open full half-preimage S'_u=S_u union (S_u+1/2), same measure and equal a.e. The circle sumsets are unchanged exactly by the open-convolution argument, and 2S'_u=2S_u exactly, so the negative-carry disjointness condition persists.

Let T_u=2S'_u. Then T_u is open of measure1/3, S'_u=pi^(-1)(T_u) for pi doubling. For any negative-carry triple in E,
 S'_x+S'_z = pi^(-1)(T_x+T_z)
by surjective homomorphism and full preimages. This set is disjoint from 2S'_y=T_y. If T_x+T_z intersected 2T_y, a preimage point belonging to T_y would be in that full preimage, contradiction. Therefore the T_u also satisfy the same negative-carry disjointness condition, with the same E and constant lengths.

Repeat the argument. At each depth the original S_u is equal a.e. to a full preimage under the corresponding power of doubling. This follows inductively because each open half-union changes measure zero, and preimages of null sets under doubling remain null. Thus each original good fiber is invariant a.e. under shift 1/2^k for every k≥1. Its Fourier coefficient at any nonzero integer n vanishes, since choose k for which exp(2*pi*i*n/2^k)!=1 and use translation invariance. Fourier completeness gives an almost-everywhere constant indicator; its constant is 1/3, impossible for an indicator.

## 4. Scope and controls

No constant-slice area1/3 realization exists, even for merely a.e. constant open fibers on a full-measure set of roots. The length relaxation is nonetheless feasible with constant 1/3 or triangular profile from the parent packet. Nonconstant extremal profiles have not been excluded. This result does not improve the numeric upper area1/3, does not prove strict gap uniform over all geometries, and does not constrain compensated negative carries or higher-dimensional fibers.

Exact finite controls replay full-preimage sum identity, image-disjointness descent, and half-union invariance on small cyclic groups. These are sanity checks for algebraic steps only, not a replacement for connected-circle sumset and Fourier completeness. A finite group can retain a nontrivial 1/3-periodic pattern through finitely many dyadic quotients; the contradiction requires all depths on the circle.
