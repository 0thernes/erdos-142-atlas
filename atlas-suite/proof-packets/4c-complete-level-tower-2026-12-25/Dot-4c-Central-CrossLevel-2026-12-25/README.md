# Exact cross-level obstruction in all-even odd-radix score bands
25 December 2026. Private scoped analytic proof. No novelty, priority or global 4c claim.

## Definition
Let B=2q+1 with q≥3, d≥15. Scale the all-even digit box by 2: digits u_i in [0,q], ordinary integer encoding E(u)=sum_i 2u_i B^i. For an integer L, the complete scaled-score level consists of all such words with sum u_i^2=L. Actual squared-digit score is 4L. We only bound unions of COMPLETE levels, not arbitrary proper subsets. This complements the prior parity-many-level cardinality necessity, which did apply to arbitrary subsets.

## Exact pair-witness theorem
For any integer m with 1≤m≤floor(q/2), define L0(m)=8m^2+6 and T(m)=2m^2+1. For every integer
L0(m)≤L≤L0(m)+(d-15)q^2,
and every gap 2≤t≤T(m), the union of complete levels L and L+t contains a proper integer AP whose midpoint has scaled score L and both endpoints scaled score L+t.

Proof. In the first eight coordinates put midpoint (m,m) repeated four times. If t is even, put j=t/2 (1≤j≤m^2). If t is odd, put j=(t-3)/2 (0≤j≤m^2-1). By Lagrange's four-square theorem choose nonnegative a_1,...,a_4 with sum a_i^2=j; each a_i≤m. In the first eight coordinates use displacement (a_1,-a_1,...,a_4,-a_4), orthogonal to the midpoint, with squared norm 2j. All midpoint-plus/minus entries remain in [0,q] since 2m≤q. In the next three coordinates use midpoint (2,1,1), adding baseline score6. For even t take zero displacement there. For odd t take (1,-1,-1), orthogonal to (2,1,1), squared norm3, and endpoints (3,0,0) and (1,2,2), valid since q≥3. The total displacement has squared norm t>0 and inner product zero with the midpoint.

It remains to realize r=L-L0(m). Write r=s q^2+r0 with s=floor(r/q^2)≤d-15, 0≤r0<q^2. In the d-11 tail positions use s copies of q and a four-square representation of r0 (each of the four digits automatically ≤q), with zeros in all remaining positions. Since s+4≤d-11 the tail fits. Use zero displacement in every tail coordinate. Thus midpoint y has squared score L, endpoints x=y-h,z=y+h have squared score L+t by orthogonality. They lie in the digit box and are distinct since t>0. Their coordinatewise midpoint identity implies E(x)+E(z)=2E(y) exactly. No carry or modular transference assumption is needed.

Note the upper score L+t may exceed the central midpoint interval endpoint; the theorem only requires L in that interval. Complete levels of both scores are nonempty because the construction realizes them.

## Central-level count, including exact forbidden-gap packing
Take m=floor(q/2), put C=[L0(m), L0(m)+(d-15)q^2]. In an AP-free union of complete levels, any two selected scores in C must avoid gaps 2,...,T(m), by the theorem. Partition its (d-15)q^2+1 integers into windows of T(m)+1 consecutive integers. Each window contains at most two selected scores (if two, adjacent). Hence the number K_c of selected central scores is bounded by
K_c ≤ 2 ceil( [(d-15)q^2+1]/[2m^2+2] ) ≤ 5(d-15)+2.
The last inequality follows from q≤2m+1 and (2m+1)^2≤5(m^2+1), equivalent to (m-2)^2≥0, and the integer ceiling. This is O(d) with an absolute constant.

Optional sharper exact packing number for this gap prohibition alone: if a window comprises n consecutive integers and gap 2,...,T is forbidden, the selected points break into consecutive clusters of size 1 or 2, separated by at least T unselected integers. For s selected points, at least ceil(s/2) clusters, so the minimum span is s+T(ceil(s/2)-1). It is attained by adjacent pairs, with a final singleton if needed, separated by exactly T empty positions. Thus the exact optimum under this forbidden-gap rule is the largest s satisfying that inequality ≤n. This does not certify that a union of the corresponding complete levels is AP-free: other APs may remain.

In particular if the complete union uses only central scores then K=O(d) and ln K=o(sqrt(d ln B)); the earlier parity multi-level counting theorem forces normalized binary loss ≥2 sqrt(2). This conclusion is for this restricted complete-level construction. Proper subsets can remove the witnessed AP and are not covered.

## Optional extension: the lower tail (q≥9,d≥16)
For a score 14≤L<L0(floor(q/2)), choose m=floor sqrt((L-6)/8). Then 1≤m<floor(q/2) and the remaining r = L-(8m^2+6) is between zero and 16m+7. Since m≤q/2, r≤8q+7≤q^2 for q≥9, and q^2≤(d-15)q^2 when d≥16. The same theorem therefore applies at this actual smaller midpoint score with T(m)=2m^2+1. For L≥64, m=floor sqrt((L-6)/8) is at least half that square root; hence 2m^2+1 ≥ (L-6)/16+1 ≥ L/16. Partition each dyadic score interval [2^j,2^(j+1)-1], j≥6, into 16 windows each of length 2^(j-4). For any two selected scores in one window with smaller score L and gap ≥2, the gap is ≤2^(j-4)-1 < L/16 ≤T(m), giving a proper AP in their complete union. Thus ≤2 selected scores per window, ≤32 per dyadic scale. The bounded scores below64 contribute at most64; lower tail contributes O(log q) total. This refinement is only asserted for q≥9,d≥16; smaller fixed q is not the target asymptotic regime.

Combining lower and central regions, an AP-free union of complete levels at scores ≤L0(floor(q/2))+(d-15)q^2 has only O(d+log q) distinct levels in this growing regime. Since log(d+log q)=o(sqrt(d ln B)) as N grows, prior parity counting again forces the classical coefficient floor for unions restricted to these regions. This does NOT control the upper extreme tail of width O(q^2), nor arbitrary value-level proper subfibers. To pursue many complete levels, one must exploit a different region/architecture; to pursue many proper subfibers, one needs quantitative deletion avoiding the actual cross-level APs. The mere presence of the pair witnesses does not bound the density of a repair.

## Replay
python -X utf8 verify.py. Independent integer four-square witness oracle for 0..1225 by pair sums; 69,768 exhaustive central L,t constructions for q3..10,d15..18, exact digit bounds, orthogonality, scaled actual scores and integer AP. 221,344 variable-m lower-tail controls for q9..35,d16 and20, and 112 forbidden-gap packing controls (small independent brute-force subset oracle). Seven-plus explicit representative witness records. Lagrange's theorem supplies the general existence beyond finite control. No Lean certification or claim of priority.
