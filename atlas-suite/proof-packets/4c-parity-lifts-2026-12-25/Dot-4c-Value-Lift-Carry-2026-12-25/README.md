# Growing-radix lift of the actual 9,491 cyclic cap: reachable carries and bounded-height obstruction
25 December 2026. Private research. Scoped analytic proof and exact computational controls; no 4c coefficient or global impossibility claim.

## Input and directly observed carry structure
Let M=15^6=11,390,625 and A be the exact 9,491-element cyclic cap in Z/MZ from private packet manifest 8ff87daa1ea109ceefdce25232eb51ee3d8b7335f9983bb2e89e0f8053de085d. cap.json contains the actual value list and prior result hash. The source cap was freshly checked by 90,069,590 distinct ordered midpoint pairs.

For integer q≥1 let B=M q and define the bare digit residue lift D_q={a+M t:a in A, 0≤t<q}. This has size 9491q and density 9491/M. A digit word's score is the sum of the squared actual digits. The hoped-for mechanism would protect every such score fiber in all dimensions with only one global score loss O(d B^2). It is not sufficient that A is a cyclic cap.

Read least significant first. For each triple of digits x,y,z, input c and output c' obey c+x+z-2y=B c', with c,c' in {-1,0,1}. At c=0, reducing modulo M forces all three residues equal (since A cyclic AP-free), but output c' can still be nonzero from quotient digits. At c=±1, the shifted tag equation admits 80,554 and 81,124 ordered actual tag triples (for c=-1,+1 respectively, exact counted). This is not a missing carry edge but an actual reachable one.

Indeed all nine ordered state transitions c → c' are possible for q≥4: for c=0 use three equal tags; for nonzero c use the fixed actual return residues below. Write tag delta plus c=M h0, with h0=0 or ±1. Choose quotient digits to achieve delta_t=q c'-h0, possible because |q c'-h0|≤q+1≤2(q-1) and every integer between -2(q-1) and 2(q-1) is realizable as t_x+t_z-2t_y with t's in [0,q-1]. Thus every state and transition is live from zero to zero. Thirty-six representative edges are replayed. This defeats the naive projected-state invariant "tag cap forces every carry zero," but is not itself a proof of an equal-score AP.

## Balanced actual return transitions
For c=+1 the actual lifted triple
R+=(9,536,479; 10,965,625; 12,394,770)
has raw delta -1, so exits to zero. For c=-1
R-=(11,088,151; 11,935,602; 12,783,054)
has raw delta +1. Every listed value reduces to a tag in A. Writing energy E(w)=x^2+z^2-2y^2, the exact energies are 4,084,891,789,091 and 1,436,371,960,909. Their sum is 5,521,263,750,000=2M*242360.

Let h=242360. Shift all three values of R+ by M h, producing R+'; residues and raw delta remain unchanged. Its energy drops by 2M h because raw delta=-1. Hence E(R+')+E(R-)=0. Both actual return triples lie in D_q for every q≥h+2=242362 (unshifted digits are below 2M). This supplies exact opposite return energies in the *actual* cap lift, not arbitrary abstract carry states.

## Every sufficiently large even q: a bounded 8-digit same-score AP
Fix any a in A. Write q=2k. Quotient digit triples (k,0,k) and (0,k,0) have raw delta +q and -q, and exactly opposite squared energy. Lift each quotient t to a+M t. They now have raw delta ±B, so from zero they transition to carry ±1 respectively. Their lifted square energies still sum to zero because the raw quotient deltas and original quotient energies cancel.

Pair the positive start with R+' as the next digit, and the negative start with R-. Each two-digit triple is a proper exact integer AP: low delta B*c, high delta -c, so the weighted sum vanishes. The sum of square-score second differences across both cycles is zero (start energies cancel; return energies cancel). Concatenate the two cycles, and also each cycle's endpoint reversal. Reversal duplicates total second difference and equalizes endpoint scores across the combined words. Hence all three global square scores agree. They form a proper integer AP (at least one unequal digit in each cycle, base-B injection), all eight digits in D_q. Thus the full bare lift fails at a fixed height independent of q, for every even q≥242362.

## Every sufficiently large odd q: a bounded 16-digit same-score AP
Use the classical Lagrange four-square theorem to write odd q=x^2+y^2+z^2+w^2. The four Hadamard transforms x+y+z+w, x+y-z-w, x-y+z-w, x-y-z+w are all odd (their parity is q mod2). Taking absolute values gives four positive odd d_i with sum d_i^2=4q, each ≤2 sqrt(q)≤q-2 for q≥242362.

Construct two positive quotient starts and two negative ones. For a positive start with separation d, choose middle digit t_+ in the integer interval [0,(q-d-2)/2], and endpoints (2t_++q-d)/2 and (2t_++q+d)/2. For a negative start choose t_- in [(q+d)/2,q-1], endpoints (2t_--q-d)/2 and (2t_--q+d)/2. All are integer digits in [0,q-1] with raw deltas respectively +q and -q.

Assign d_1,d_2 to positives and d_3,d_4 to negatives. Choose middles so that sum(t_-) - sum(t_+)=q+1. The minimum possible difference is (sum_i d_i)/2+2 ≤ 2 sqrt(q)+2 ≤ q+1, by Cauchy-Schwarz and q sufficiently large. The maximum is 2(q-1)≥q+1. Integer intervals of middle digits imply every integer between these bounds is achievable (start at minimum, decrement positive middles and increment negative middles until the target is reached).

For any such triple of separation d with delta ±q, its squared-energy difference is ±2 t q + q^2/2 + d^2/2. Summing across the four starts gives
2q(sum positives' middles - sum negatives' middles)+2q^2+2q=0.
Their raw deltas also sum to zero. Lifting by the common actual tag a preserves the aggregate zero energy exactly:
E(a+M t)=M^2 E(t)+2aM delta(t).
Pair each positive start with R+', each negative with R-. The total return energy is also zero, since there are two of each. These four cycles are proper integer APs with carry zero-to-zero. Concatenate them and all their endpoint reversals. All three resulting 16-digit words have exactly equal global squared score and form a proper integer AP. All digits are in D_q for every odd q≥242363.

Therefore for *every integer q≥242362* the full bare residue lift D_q cannot protect every global squared-score fiber even at bounded heights 8 or 16. In particular the fixed-height obstruction applies along arbitrary unbounded q subsequences in this family, unlike previous arithmetic-progression-only counterexamples. Any strict positive live carry-energy potential for this actual lifted alphabet and square score is impossible: summing along these exact zero-to-zero words would contradict equal squared score. The proof does not assert every selected score is dirty, does not cover a proper coupled subfiber, and says nothing about arbitrary unrelated block alphabets.

## A genuine reachable-state-safe but weak constructive variant
Every value of A is odd (directly checked; all constituent square scores and digit base are odd). Restrict quotient t to be even, retaining D'_q={a+M t: a in A, t even}. Every actual digit is then odd. If B is odd, input carry 0 implies the raw delta even and no outgoing ±1 (odd B), hence all carries remain zero. If B is even, an odd carry cannot have a valid outgoing transition at all because odd plus even is odd whereas B c' is even. Thus in a zero-to-zero path no nonzero carry can occur. Digitwise midpoint equality follows, and equality of squared norms forces triviality. This is a safe all-height global-score construction (not per-block score fixing); one largest shell has at least |D'_q|^d/[d(B-1)^2+1] points by integer pigeonhole. However asymptotic packing fraction is 9491/(2M)≈0.000416615, far below the classical 1/2 and the desired 1/sqrt(2). This safe parity guard is quantitatively much too expensive for sub-2. No coefficient claimed. The real challenge is a higher-density nonlocal or coupled residue selection excluding the actual nonzero carry cycles without simply halving or retaining a tiny fixed residue fraction.

## Replay
python -X utf8 verify.py. Pure exact integer proof controls except NumPy integer modular pair counting; no floating-point inference. Eight representative q values (242362..500001, both parities), construct actual digit words, exact integer AP, all tag memberships, equal global squared scores, and every zero-to-zero carry state. The odd sample four-square routine is finite and only supports replay; the analytic argument uses Lagrange's theorem for all q. No Lean claim or public action.
