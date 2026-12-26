# Growing-radix coarse dilation of the T/U CRT45 automaton: exact balanced obstruction

Source: sibling Dot-4c-DFlow-CRTCarryRepair-2026-12-26, finite T/U radix45 construction. This packet concerns a new thick-lift attempt only, not the source valid fixed-base theorem. No Lean or global 4c claim.

Let T={0,1,10,11,15,18,23,33,38,41}, U={6,8,13,17,23,27,32,36,42}. In low-to-high order choose a coarse digit a from current state. T sends 23,33 to U and others T; U sends 23,27,32,36 to U and others T. Initial state T. For each integer L≥2 set true base B=45L and lift coarse digit to aL+u, 0≤u<L. State transitions depend only on a. The source base45 construction is AP-free; the lifted family is not.

## 1. Exact carry defect under scaling

For triple of coarse/fine digits in column i, write delta a=a_X+a_Z-2a_Y and likewise delta u. A sufficient carry transition c_i→c_(i+1) is
 delta a=45 c_(i+1), delta u=-c_i.
Then delta digit+c_i=B c_(i+1) exactly for EVERY L. Summation weighted by B^i telescopes; c_0=c_d=0 gives an actual integer AP, not a congruence. With fine labels u=0,1, all digits are valid whenever L≥2. The original source needs delta a+c_i divisible45; the lift instead can erase the prior carry by fine residue delta u=-c_i. In particular the first row coarse(0,23,1), fine(0,0,0) has carry -1 and next states T,U,T. Second row coarse(1,6,11), fine(1,0,0) cancels incoming -1 and returns to T,T,T, carry0. This gives a proper length2 AP at every L≥2.

## 2. Exact same-multiset AP (35 positions)

balanced-M2.json contains a connected explicit sequence of 35 triples, represented as three (coarse,fine) pairs per column. The independent verify.py starts at TTT, carry0, checks membership, successor state, both signed equations above and carry range -1..1 in every column, and verifies final state TTT, carry0. The words differ; because all digits lie in [0,B) and radix representations are injective, they encode three distinct integers. It also checks equality of all three exact digit-pair multisets (24 distinct symbols). Therefore they have identical histograms of actual digits aL+u for every L≥2, and every shared position-independent additive score, including linear sum, square sum, arbitrary strictly convex integer score, etc., has equal total on all three.

Discovery used a finite integer Euler-flow search with equality of symbol counts and source/target node conservation, requiring a genuine initial root carry. The final witness was selected after excluding an isolated self-loop type in the first candidate. No minimum length claim is needed. The proof is the explicit connected path replay only, not solver trust.

Repeated copies and arbitrary common valid suffix (start T) extend the gadget through larger dimensions while maintaining carry0, end-compatible identical state, score equality and proper AP. Uniformly shift all fine digits by any common t in [0,L-2]; this gives L-1 distinct translated witnesses with same-multiset equality. These are counterexamples to an assertion that every full common-score fiber in a thick lift is automatically AP-free. They do not prove all fibers are dirty.

## 3. Exact abundant equal-square family

Write t_i for a common additive shift of fine labels in each column. For any 0≤t_i≤L-2, every fine label u_i+t_i is valid. Because all three labels shift equally, carry equations and states are unchanged. The equal-square score remains equal for all L if
  sum_i t_i (a_Xi-a_Yi)=sum_i t_i (a_Zi-a_Yi)=0,
  sum_i t_i (u_Xi-u_Yi)=sum_i t_i (u_Zi-u_Yi)=0.
Indeed original totals of d_i^2 coincide; the shift contribution difference is 2 sum_i t_i(d_Xi-d_Yi), split into coefficient of L and constant. Linear totals also remain equal.

For the explicit witness the four rows have rank4: first four columns give determinant315. Exact rational elimination in verify.py produces 31 independent integer nullspace vectors, each with its own nonzero free-coordinate pivot, with maximum over coordinate rows of sum absolute basis coefficients equal to 867. The constant vector is in the kernel from histogram equality. Let r=floor((L-2)/1734). For every choice of integer coefficients k_j in [-r,r], put
 t_i=floor((L-2)/2)+sum_j k_j v_ji.
All t_i lie in [0,L-2] since absolute perturbation ≤867r. Thus at least (2r+1)^31 distinct proper ordered APs have equal actual square score in this fixed coarse template. Distinct coefficients give distinct shifts by the free pivots; distinct shifts give distinct digit words. This is Omega(L^31) actual APs as L grows, not merely a finite numerical coincidence. It is not a lower bound on incidences in arbitrary selected proper subfibers; these APs may be removed, and they need not live in one score level.

## 4. Density budget and scope

Filling every fine digit multiplies the source word count by L^d at length d. The source count matrix [[8,2],[5,4]] has Perron eigenvalue 6+sqrt(14), so the thick-lift raw density rate in (45L)^d is (6+sqrt(14))/45, unchanged by L. This is substantially below 1/2, much less than the needed volume rate 1/sqrt(2) in the usual square-score shell transfer. Even a hypothetical proof that the raw thick lift was safe would not by itself improve current 4c. Sparse use of the coarse constraint or truly correlated additional row geometry is a separate possible architecture; arbitrary proper subfibers not excluded.

Replay: python verify.py, independent exact Python integer/Fraction checks, no external library. The source digit alphabets and transitions are explicitly embedded for reproducibility. Runtime numeric checks at L=2,3,7,31,1001,2001,1000003 are controls; symbolic carry and nullspace proofs establish all L≥2.
