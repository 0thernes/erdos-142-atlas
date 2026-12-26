# Shared-state CRT witness-start profile and exact nonlocal cutoff gain

26 December 2026 UTC. Private analytical and finite-computational research. No claim of priority, new global coefficient, or independent peer review. This packet extends the actual finite periodic D-flow approach, using canonical beta_3(D) and the verified all-N bridge in Dot-4c-DFlow-AllN-2026-12-25. The finite results are architectural optima, not unrestricted beta_3(D).

## Exact state join invariant

Let g≥1; let q_1,...,q_k≥2 be pairwise coprime (they need not be coprime to g); put Q=product q_i, m_i=g q_i and P=gQ. Fix A_i subset of Z/m_i. Consider the periodic word S={x in Z/P: every x mod m_i lies in A_i}. For s in [0,g), define the conditional digit fibre B_{i,s}={u in Z/q_i:s+gu in A_i}, with density alpha_{i,s}=|B_{i,s}|/q_i. For d in Z, define W_i(d)={s in Z/g: some x mod m_i with x mod g=s and x,x+d,x+2d in A_i}. Then:

(1) |S|/P = (1/g) sum_s product_i alpha_{i,s}.
(2) d is an AP step in S iff intersection_i W_i(d) is nonempty.
(3) The entire set of AP start residues modulo g for d is precisely that intersection.

Proof: write x=s+gu with u mod Q. The fibre membership for each i is u mod q_i in B_{i,s}. Since the q_i are pairwise coprime, CRT gives independent simultaneous choices of these residues, proving (1). The same CRT applied to choices u_i=(x_i-s)/g from the AP start sets compatible with s proves (2),(3), in both directions. No assumption of period minimality or no carry is involved. The common-state witness mask is strictly more informative than the unlabelled directional indicator E_i(d)=(W_i(d) != empty). Keeping only E_i imposes a sufficient but not necessary condition, and misses exact feasible words. Safe d is equivalently every shared state is excluded in at least one factor.

This gives an explicit state-dependent constraint formulation: a pattern edge is indexed by (s,d) with transitions to s+d, s+2d modulo g. Writing d=gh+t, the conditional digits see shifts h+floor((s+t)/g) and 2h+floor((s+2t)/g), respectively. For each edge at least one factor must have no witnessing fine digit. This retains actual phase/carry consistency. The density objective is the product-sum in (1), not a product of unconditional occupancies.

## Exact finite strict gain

Take m=9,n=15,g=3,P=45. For every D in {18,19,20,21}, the maximum |S| over all such shared-state two-factor products with no cyclic AP step 1..D is 10; imposing the stronger condition E_1(d) and E_2(d) never both true reduces the exact maximum to 8.

Actual witness A={0,1,2,5,6} mod9, B={0,1,3,8,10,11} mod15. Their intersection lifts to S={0,1,10,11,15,18,23,33,38,41} mod45, density 2/9. The first bad actual step is 22, while both factor direction masks already report a hit at d=8. At d=8, W_A={2}, W_B={0,1}, so there is no common start state. At d=22, W_A={0,1,2}, W_B={1,2}; concrete AP (1,23,0) modulo45. The coarse optimum witness A=B={0,1,3,4} in their respective moduli has actual size8 and coarse safe cutoff44, with density8/45. The gain 10/8=1.25 is a finite, fixed-architecture comparison only. The unrestricted beta_3(D) may be stronger; no assertion of global finite records.

Upper proof and exact computation: for D≥18, restrict to any state s with both factor fibres nonempty. Steps d=15 isolate the mod9 factor (all other factor residues unchanged): on q=3 inner positions this tests nonzero step 5 mod3. Steps d=9 and18 similarly isolate the mod15 factor on q=5, inner steps 3 and6 mod5; these cover all nonzero direction classes up to reversal. Thus each active conditional fibre has size≤2; exact cyclic AP-free maxima in Z/3 and Z/5 are both 2 (direct enumeration in verify.py). States empty in one factor can be deleted from the other factor without changing S and without creating a coarse-mask conflict. Therefore for any counterexample of size≥9 we may enumerate exclusively factors with ≤2 entries per state. There are 342 nonempty choices for A and 4095 for B; 189,000 pairs with total size≥9 remain. Independent verify.py constructs actual period45 bitsets, counts cardinality, finds first cyclic AP step via independent rotations, and compares the coarse masks. It proves every actual maximum is 10 and no coarse-safe pair of size≥9; the size8 explicit witness supplies the coarse lower bound. It also checks actual AP witness-state equality and explicit cyclic tuples. The separate discovery state-search.py originally exhausts all nonempty mask pairs (511*32767 for 9,15), with full results in state-result.json. These are exact finite computation proofs, not a Lean proof of the exhaustive upper optimum.

## Identical coarse profiles do not determine safety

For m=6,n=10,g=2,P=30, use low pair A={0,1,2}, B={0,1,2,5,6}, and high pair A'={0,4,5}, B'={2,4,7,8,9}. Both A profiles have state sizes (2,1), both B profiles (3,2), coarse masks equal in each matching modulus, and both global size8. Nonetheless low true cutoff0 and high true cutoff4. Therefore even coarse direction masks plus exact conditional occupancies do not determine safe cutoff. This is a useful countermodel against compressing state-specific witness information. Eight Lean 4.36.0 declarations certify the explicit witnesses, exact equality of profiles, and reported safe/unsafe cutoffs; the general CRT proof is analytical prose and the finite upper proof independent Python.

## Asymptotic transfer AND a limitation

Let S be D-safe. For every active shared state s, the independent coprime CRT product T_s={u mod Q: u mod q_i in B_{i,s}} must be floor(D/g)-safe: a forbidden step h in T_s gives actual step gh in S. There exists such s with density(T_s)≥density(S) by (1). Consequently a family of shared-state products with growing D, log g=o(log D), and normalized loss limsup log2(1/density(S))/sqrt(log2 D)≤c already yields an independent coprime-product family with cutoffs floor(D/g) and normalized limsup≤c. The same dense-log-scale all-D requirement applies to the extracted family; if original witnesses span every D and log g=o(log D), one may evaluate at D' = ceil(D^(1+epsilon)) for arbitrary fixed epsilon>0, for sufficiently large D, to guarantee extracted cutoff at least D and loss at most (c+o(1))*sqrt(1+epsilon)*sqrt(log2 D). Then let epsilon decrease. For a sequence with log ratios tending to 1, same argument picks the first adequate extracted scale. Thus a fixed or subpolynomial shared modulus cannot by itself deliver an asymptotic advantage over independent coprime-product constructions. It may still improve actual finite cutoffs, as proved above.

Conversely, any independent product with cutoff K and density delta can be lifted into one shared residue state mod g, with density delta/g and cutoff gK+g-1. A step not divisible by g has middle in another state; a step divisible by g has inner step ≤K. If log g=o(sqrt(log K)), this cost is asymptotically negligible. This proves equivalence for that architecture and growth regime, not an obstruction to general beta_3. To leverage nonlocal state coupling asymptotically, one must move beyond merely subpolynomial common g, or use truly dependent conditional fibres not expressible as coprime products. The finite gain does not do this.

More generally, each factor i can be isolated by any d=(P/q_i)h≤D. In an occupied state, all other factor fibres can be held fixed while factor i is tested at inner step (Q/q_i)h mod q_i, since Q/q_i is invertible mod q_i. Let K_i=floor(D/(P/q_i)), and let M_i be the exact maximum size of a subset of Z/q_i avoiding steps h=1..K_i (M_i=0 if K_i≥q_i). Scaling by the unit Q/q_i gives |B_{i,s}|≤M_i, hence density(S)≤product_i M_i/q_i. This is a simultaneous isolation upper certificate, useful for ruling out falsely strong large-cutoff claims. It does not bound arbitrary periodic words.

For any actual period P word D-safe at density delta, cyclic averaging over the P translates gives an ordinary subset of [N] of density at least delta for every 1≤N≤2D+2: all possible positive AP steps in [N] are ≤D. Dense logarithmic scales of genuine witnesses give the canonical all-N implication as in the cited D-flow bridge. The finite size10 witness does not represent such growing scales and does not establish a new asymptotic bound.

## Replay

- py -3.12 -B verify.py (independent pruned exact bitset and direct tuple replay; direct-replay.json).
- py -3.12 -B mask-collision.py (17,250 selected pairs /392 profile classes, discovery; independent explicit pair check in verify.py).
- py -3.12 -B state-search.py (full independent discovery across three period pairs, potentially slower).
- py -3.12 -B search.py (exploratory distinct-prime independent direction-mask Pareto catalogue up to three factors, not an asymptotic proof or global finite optimum).
- lean +leanprover/lean4:v4.36.0 -o CRTCover.olean CRTCover.lean; set LEAN_PATH to packet directory, elan run leanprover/lean4:v4.36.0 leanchecker --fresh CRTCover (finite witness declarations only).

The general proof relies on the elementary Chinese remainder theorem, and the finite verification on direct bit/tuple arithmetic. Scope and quantifier deliberately separate. No source licensing or priority claim, no public publication.
