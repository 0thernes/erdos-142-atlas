# Certified nonlinear zero-sum upper profile and recursive volume rate 0.580392

Analytic all-N construction and independent exact rational volume subeigenfunction replay. It is weaker than the original modern Gu rate 0.58051804 and the user's stronger reported/current conditional candidate; no improved record or exact 4c closure. No Lean.

This construction extends the scalar-state Gu-like carry invariant by replacing an affine upper cap with an arbitrary piecewise-linear cap constrained only on zero-state-sum triples. Source comparison and fixed-block transfer: Gu's pinned proof https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant/PROOF.md . The theorem below is self-contained and certifies this separate parameter/profile choice.

## 1. General nonlinear-cap family

Let state z lie in a fixed real interval I=[L,U] containing 0 (our exact cert L=-1/2,U=1). Choose 0<tau≤1/2 (our cert tau=1/2), g real (our cert -1/6). Choose measurable lower selector l(z)≥0, and upper cap b(z) satisfying
 b(z1)+b(z2)+b(z3)≤1+tau whenever z_i in I and z1+z2+z3=0.
Put u(z)=min(b(z),l(z)+(1+tau)/2,1), branch seam h(z)=l(z)+tau.

Define open row intervals low (l,min(h,u)), high (h,u), further intersecting with the following state-admissibility ranges:
 low child z′=g z+2w-2tau/3 in I;
 high child z′=-2g z-4w+2+4tau/3 in I.
Endpoint equalities may be removed except initial fixed root state selection. Empty intervals allowed.

For dimension d>1, require first angular representative w in the relevant row interval (within [0,1)) and remaining vector X in the corresponding preimage of K_(d-1)(z′): low keeps X unchanged, high maps X to tau_vec-2X. Terminal K_1(z)=(tau/3,(tau+1)/3) for all states. Each terminal length is 1/3.

### Forbidden-sum invariant

For any three states z_i summing zero, no choices of points X_i in their respective K_d can sum to the half-like target tau_vec modulo one. At d=1, sum of representatives lies strictly between tau and tau+1. For d>1, representatives w_i have sum>0 and <1+tau by upper-cap invariant. If sum≡tau modulo1, it equals tau. Any high branch w_i>l(z_i)+tau, others w_j>l(z_j)≥0, gives sum>tau; hence all low. Child states sum g*0+2*tau-2*tau=0 and tails unchanged. Induction gives contradiction.

### Negative root carry exclusion

For points X,Z,Y of one K_d(z) with torus midpoint relation, first-coordinate defect x+z-2y is integer in {-1,0,1}, because row width ≤(1+tau)/2≤3/4. If defect=-1, midpoint y cannot be low: 2y-1<2l+2tau-1≤2l, while endpoint sum>2l. Both endpoints must be low: if any high, their sum>2l+tau, whereas 2y-1<2u-1≤2l+tau. The child states of low,low,high sum 2(x+z-2y)+2=0, and transformed tails sum to tau_vec by original midpoint relation. The forbidden-sum invariant rules this out. Terminal interval width1/3 has no nonzero carry.

### Exact grid characterization of a piecewise linear b

Take uniform grid z_i=z_min+i Delta, with -3 z_min/Delta integer (our grid z_i=i/96 for i=-48,...,96, so aligned to 0). For any triple of grid cells, intersect their closed box with plane z1+z2+z3=0. Every vertex of this polytope fixes at least two coordinates at cell endpoints, and the third is a grid point by divisibility; degenerate lower-dimensional cases also have vertices with at least two active box constraints. The function sum b(z_i) is affine on each grid-cell box for PL b. Therefore verifying b_i+b_j+b_k≤1+tau on ALL zero-sum grid triples suffices for every real zero-sum state triple. This is exact, not a sampled scalar test. The stored profile is rational rounded down from discovery values, preserving all these constraints.

This finite upper-profile characterization allows optimization over nonaffine linear-cap profiles by ordinary linear constraints rather than choosing only one affine slope.

## 2. Exact all-state lower volume operator

On the exact cert partition I into 4608 equal refined subcells (32 per original grid cell), choose rational lower selector l_i constant on each subcell. Choose one deterministic adjacent-cell convention at boundaries. The positive step weight W_i is a positive integer from lower-cert.json. Let phi(z)=W_i.

For a fixed z, volume operator Lvol(phi) integrates phi(z′) over each admitted row branch w. The nonzero integer tail maps preserve Haar measure, so no extra density cost from ±2 on tails. Changing variable w→z′ gives low weight 1/2 and high weight 1/4.

On each current-state subcell, child interval endpoints are maxima/minima of finitely many affine functions of z (because l fixed and b affine there). Compute the COMMON child interval contained in all actual child intervals for every z in the subcell: use worst lower maximum and worst upper minimum across the two endpoints and every affine constraint. Empty common intervals contribute zero. The independent verifier expands each affine bound directly and integrates integer step weight exactly on the selected common intervals.

All 4608 cells have Lvol(phi)(z)/phi(z) at least the stored minimum ratio
 290719185333966646649 / 500900963966400000000
which is strictly greater than lambda=72549/125000=0.580392. There are 1801 exact zero-sum grid triple checks; all weights strictly positive. The independent Fraction-only verifier checks every all-state inequality, exact min ratio, profile constraints and expression. No numerical spectral solver is needed for replay.

Since terminal volume is 1/3 and phi bounded, it dominates c*phi for c=1/(3 max W)>0. Positivity of the volume operator gives for all d, every initial state (in particular 0),
 |K_d(z)| ≥ c*lambda^(d-1)*phi(z).
This is an actual uniform constructive lower volume rate.

## 3. Global AP height and tube for fixed d

For fixed d, each branch sequence, PL cell choice, selector cell, and integer lift choice gives finitely many polyhedral charts: state updates are affine in preceding representatives, and row inequalities are affine within each chart. Select compact subsets of these open/half-open actual chart regions exhausting their volumes. Equivalently trim representatives, row seams, and state-bin boundaries with positive margins. For all later states z′ varies affinely with a nonzero coefficient in the preceding row coordinate, so grid-boundary sets are null; initial state 0 on a boundary uses the deterministic convention. The coordinate maps are nonzero integer multiples plus shifts, so representative seam preimages are null. Thus for fixed d compact trimmed K_{d,epsilon} can approach |K_d(0)| arbitrarily closely and each retained chart has a continuous branch/state/representative description.

For a torus AP in this compact retained set, denote row square defect D_i=w_i(X)^2+w_i(Z)^2-2w_i(Y)^2. Call a row ordinary if its real midpoint relation holds and all three points take the same branch (terminal row requires only real midpoint equality). Before the first exceptional row j, common affine tail maps preserve the torus midpoint relation and D_i=(w_i(X)-w_i(Z))²/2≥0.

If all earlier D_i vanish, earlier representatives coincide, hence states coincide in row j. The local negative root carry is impossible by the proved invariant. Positive root carry gives D_j≥1/2 (root reps nonnegative), and ordinary mixed branch gives D_j>0 because equality of endpoint representatives would force all three representatives and states/branches equal. Thus every exceptional triple has at least one D_i>0 for i≤j; earlier ordinary terms are nonnegative. Fix chart choices and integer carries: the relevant AP families are compact (branch labels and carries fixed, real maps continuous), so the finite union has a uniform positive lower bound c0 on max_{i≤j}D_i for exceptional triples. If no exceptions, take arbitrary c0>0.

Choose 0<r<1 with 2r/(1-r)<c0; every D_i≥-2 since reps in [0,1]. Height F=sum_i r^(i-1)w_i² gives strictly positive total defect on exceptional triples (at the earliest term ≥c0, preceding terms nonnegative, later negative terms bounded geometrically). On entirely ordinary triples total defect is nonnegative. Zero defect on some proper APs is possible because prior even multipliers can annihilate half-period steps; strict positivity everywhere is not required for the transfer.

For fixed midpoint Y and v below the uniform exceptional gap, any D_Y(h)≤v implies all rows ordinary, and each representative endpoint difference ≤sqrt(2v/r^(d-1)). In row i this difference is congruent modulo1 to 2 m_i h_i up to sign, where m_i is product of earlier branch integer multipliers along the midpoint path (nonzero). Coordinatewise Haar preservation gives step volume ≤[2 sqrt(2/r^(d-1))]^d v^(d/2). Larger v use total measure1 and enlarge constant. Thus the required uniform step tube holds despite even multiplier folding.

## 4. All-N transfer and benchmark comparison

For fixed d and trimmed area mu>0, height range H0, tube |{h:D_Y(h)≤v and endpoints retained}|≤C v^(d/2), choose j independent copies, Haar-uniform affine line n→n theta+xi on T^(dj), and sum scalar heights. Use bins of width eta=(1/2)(2C)^(-2/d)N^(-2/(dj)). For each proper integer AP, midpoint and step uniform independent; common-bin retention implies all d-block defects nonnegative and each ≤2eta. Probability at most mu^j[C(2eta)^(d/2)]^j=mu^j 2^(-j)/N. Delete one vertex per monochromatic AP; with at most N² APs and expected retention N mu^j, some choice leaves at least N mu^j/2 vertices. Divide by at most1+jH0/eta bins. Optimizing j nearest sqrt(2 log2 N/(d log2(1/mu))) yields
 C4c ≤ sqrt(8 log2(1/mu)/d).
First N→infinity for fixed d, then trim loss→zero, then d→infinity using exact volume rate lambda gives
 C4c ≤ sqrt(8 log2(125000/72549)) ≈ 2.5058339308861463.
This is a fully analytic all-N construction and independent exact finite volume certificate. It is weaker than Gu's 0.58051804 (coefficient ~2.50533) and the user's current stronger candidate; no record claim.

## 5. Additional exact invariant interfaces (not numerically certified at improved rate)

Periodic/nonstationary rows: let incoming forbidden target tau_i≤1/2 vary with row. Low tail map X→X+delta_i, delta_i=(tau_(i+1)-tau_i)/3, high X→t_i-2X with t_i=tau_(i+1)-2delta_i. Negative root L,L,H seed maps to child sum target tau_(i+1) because 2delta_i+t_i=tau_(i+1). Incoming forbidden all-low sum tau_i also maps to tau_(i+1) because tau_i+3delta_i=tau_(i+1). Scalar state update in section1 uses tau_i. Different row parameters and state domains can thus compose if each state-admissibility range and upper-profile invariant holds. This gives a valid joint positive-operator product interface. Numeric two-phase tests did not improve benchmark.

Auxiliary offset h-state: maintain forbidden relation sum z_i=0 and sum h_i≥0. Allow lower l(z,h)≥h/2 and bounded reps w> -delta with delta<1/4. Upper cap b(z,h) must sum≤1+tau whenever both invariants hold (e.g. affine b=(1+tau)/3+a*z-beta*h with beta≥0). Low child h′=alpha h+f(z), high child h′=-2(alpha h+f(z)), alpha≥0, convex f(0)=0. Seed sum h′=0; all-low sum child h′≥0 by Jensen. Bounded h domain |h|≤H invariant if 2(alpha H+max|f|)≤H. Positive carry square defect≥1/2-2delta>0. With finite piecewise-continuous charts and inner compact approximation, the same height/tube proof applies. This describes a valid proof interface, not a certified new coefficient. Nonlinear offset exploration and periodic profiles remained numeric only and below benchmark, so no stronger claim is made.
