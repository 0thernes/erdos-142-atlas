# Complete plateau-label cells: exact finite complexity obstruction

Analytic theorem with finite exact replay. No Lean claim; no 4c solution or new coefficient. This tests a general tie-rich piecewise-constant / lexicographic score architecture, allowing arbitrary nonlocal label combinations but not proper within-cell selection.

Let p≥2, V=(Z/p)^m. Fix nonzero a of additive order >D≥1. Partition each coordinate's ordinary residues {0,...,p-1} into L_i nonempty contiguous integer intervals (uneven lengths allowed). Let A be any union of complete Cartesian cells obtained from these intervals. Equivalently, A may be defined by any predicate of the complete vector of interval labels, including arbitrarily many coupled label scores, ties, and nonlinear or lexicographic ordering. Suppose no x∈A has both x-ja and x+ja in A for any j=1,...,D.

The orbit-order hypothesis guarantees each such ja is nonzero. For prime p, a≠0 and D<p suffice. For composite p, the theorem requires the actual order>D. If one instead considers the word t↦1_A(x+ta) in the integers, any period dividing D gives a forbidden integer AP through every occupied site at the period step even if vector endpoints coincide. The geometric proper-direction interpretation does require order>D; we do not silently treat a repeated vector as a proper progression.

## Anisotropic short-return lemma
For integer radii b_i≥0 with b_i≤floor((p-1)/2), partition coordinate i into consecutive bins of at most b_i+1 residues. There are ceil(p/(b_i+1)) such bins. If their product is ≤D, the D+1 points 0,a,...,Da contain two in the same product bin. The indices differ by 1≤j≤D; coordinatewise ordinary differences have absolute value ≤b_i, so centered modular differences ja do as well. Distinct orbit points guaranteed by order>D imply ja≠0. An order-two modular vector has some coordinate equal to p/2 (if p even), which cannot fit b_i≤floor((p-1)/2); therefore the returned progression even has three distinct vector points. Thus a nonzero return lies in the specified rectangular radius.

## Exact complete-cell capacity
For any occupied full cell C with side lengths ell_i, choose its coordinatewise central integer midpoint x and set b_i=floor((ell_i-1)/2). If the product of bin counts from the lemma were ≤D, some j would have x-ja,x+ja in C, an actual contradiction. Thus
D < product_i ceil(p/ceil(ell_i/2)).
But ceil(p/ceil(ell_i/2)) ≤ 2p/ell_i+1 ≤3p/ell_i.
Therefore the cell normalized volume product_i (ell_i/p) < 3^m/D.
There are at most product_i L_i complete cells, hence
|A|/p^m ≤ min(1, 3^m product_i L_i / D).
The inequality is strict against the second quantity for nonempty A (writing weak bound also covers empty A). No randomness, independence of scores, balanced lengths, or particular rule choosing cells is used.

This also gives an exact test for an ordinary no-wrap midpoint AP inside C: a prescribed nonzero common difference ja fits iff all centered |ja_i| ≤ floor((ell_i-1)/2). Necessity follows because both endpoints fit within each ordinary interval; sufficiency uses the central midpoint. This condition is sufficient for a proper modular AP but is not necessary for a possibly wrapped modular AP when an interval spans more than half the circle. The capacity proof uses only sufficiency. The finite replay separately checks this no-wrap equivalence and the sufficient modular implication.

## Complexity consequence
If L_i≤L and density delta>0, the theorem gives
log L ≥ (log D + log delta)/m - log 3.
For m asymptotic to c sqrt(log D) with c>0 and delta≥exp(-C sqrt(log D)) for fixed C, this implies
log L ≥ log D/m - O(1).
Thus a finite square-root-log coefficient requires at least D^(1/m) times a fixed constant many interval pieces per coordinate in the uniform-cap case; more generally the geometric mean of L_i obeys this threshold. With m=O(sqrt(log D)) and L_i polynomially bounded in log D, density ≤D^(-1+o(1)), far below every finite square-root-log coefficient. This holds even for arbitrary nonlinear combinations of ties, multiple lexicographic plateau scores, and union of their complete label fibers. A finite number of per-coordinate piecewise-constant scores can be refined to the common interval partition; its total number of pieces, not the number of nominal score values, is what enters L_i.

## Pointwise variant
The same lemma yields a variant for any selected midpoint set S (not necessarily full cells) with the stronger property that for each x∈S and each j≤D, at least one of x-ja,x+ja differs from x in its interval-label vector. Put b_i(x)=minimum distance to either endpoint of its actual interval and Z_i=(b_i(x)+1)/p. Then product_i ceil(p/(b_i+1))>D. As ceil(p/(b_i+1))≤2/Z_i, one gets product_i Z_i<2^m/D.
Under uniform independent coordinate samples, for 0<u≤1,
Pr[Z_i≤u] ≤ min(1,2 L_i u)
because each interval contributes at most 2 floor(pu) sites within that distance-plus-one threshold. Thus Z_i stochastically dominates U/(2L_i) with U uniform on [0,1]; E[Z_i^(-t)] ≤ (2L_i)^t/(1-t) for 0<t<1. Independence and Markov give
|S|/p^m ≤ D^(-t) product_i [(4L_i)^t/(1-t)].
For m=O(sqrt(log D)), L_i polynomial in log D, choosing t=1-m/log D when positive yields again D^(-1+o(1)). This pointwise property is stronger than ordinary AP-freeness of a proper within-cell subset, so no extension to arbitrary such subsets is claimed.

## Scope and constructive implications
Plateau ties alone cannot beat the density loss for complete interval-label cells at low complexity. The theorem leaves open: proper within-cell value selection; partitions whose boundaries depend jointly on other coordinates (not Cartesian labels); sufficiently many pieces with complexity ~D^(1/m) or larger; and score methods with continuous or nonlinear within-cell dependence. It does not bound an exceptional affine line if the global parent contains forbidden APs elsewhere. It gives an explicit complexity requirement for the next branch rather than a universal bound on r3 or beta3.

Finite replay checks arbitrary uneven partitions, prime and composite groups of adequate orbit order, exact no-wrap radius criterion and independent modular AP enumeration, arbitrary cell unions at small dimensions, and endpoint distribution. A nonempty singleton at orbit order≤D illustrates why vector proper AP and repeated integer word must not be conflated.
