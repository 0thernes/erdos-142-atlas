# Digit-shuffle score: exact bounded AP incidence despite many original carries

Genuine all-N construction at classical coefficient, not an improved record. New mechanism is exact cancellation of carries by digit multiplication, followed by ONE square score on the transformed digits. This gives an explicit S whose AP incidence per vertex is constant after score, without requiring carry sparsity in the original representation.

## Exact shuffle

Fix even integer q≥2, B=qL, L≥1, d≥1. Every integer X in [0,B^d) has digits x_i=L a_i+u_i, 0≤a_i<q, 0≤u_i<L. Read digits least significant first; set a_{-1}=0. Define

 v_i=q u_i+a_(i-1),   0≤v_i<B.

Then qX=sum_i v_i B^i + a_(d-1) B^d. Thus v is exactly the base-B digit word of qX mod B^d.

For an actual integer AP X,Y,Z, original digit residuals satisfy delta x_i=B c_(i+1)-c_i with c_0=c_d=0 and c_i signed in {-1,0,1}. Write delta a_i=a_i(X)+a_i(Z)-2a_i(Y), delta u_i analogous, and delta a_{-1}=0. From q delta x_i=B delta a_i+q delta u_i and delta v_i=q delta u_i+delta a_(i-1) one obtains

 e_i=q c_i-delta a_(i-1),    delta v_i=B e_(i+1)-e_i.

Here e_0=0; e_d need not be assumed zero a priori since reduction mod B^d may wrap. Inductively every integer e_i is in {-1,0,1}: |delta v_i+e_i|≤2(B-1)+1<2B. This includes e_d.

## Full preselection and score-aware incidence

Let P be all words whose category a_i is even at each coordinate, with ALL low digits u_i freely allowed. Exactly q/2 category choices per coordinate, each with L low digits, so |P|=(B/2)^d. This is not a carry-free set in original digit coordinates: for L≥1 the digit pairs 0 and B/2 belong whenever q/2 is even (e.g. q divisible by 4), and for L≥2 the four-column balanced gadget in Dot-4c-ScoreAwareCarryShell-2026-12-25 lies within P (digits 0,1,B/2; repeats yield linear negative carries). More generally the shuffle identity, not original carry sparsity, drives the result.

Any actual integer AP in P has all delta a_i even. Since q is even, every e_i=q c_i-delta a_(i-1) is even. Combined with signed carry bound e_i in {-1,0,1}, all e_i=0, including terminal e_d. Thus every actual AP in P is coordinatewise midpoint in v digits, with no transformed wrap.

Keep a largest exact squared norm level S of v, sum_i v_i². There are at most d(B-1)^2+1 levels, so |S| ≥ (B/2)^d/[d(B-1)^2+1]. Every proper integer AP in S has equal v norm and coordinatewise midpoint, hence its v words are all identical. Conversely any AP among integers with the same v belongs to the same score level if the fiber lies in P.

The full v fiber in P has exactly m=q/2 points: fixing v determines every u_i by integer division by q and each a_(i-1) by remainder, leaving only final category a_(d-1) unrestricted among the even categories. Changing that final category changes X by integer multiples of 2 L B^(d-1)=2B^d/q. Thus each fiber is an ordinary m-point AP. It is entirely in one score layer, and there are NO inter-fiber APs in S by the preceding argument. Let T be number of proper 3APs in S (increasing endpoints). Exact count in an m-point interval is floor((m-1)^2/4), obtained by summing possible positive common differences. Therefore, whenever S nonempty,

 T/|S| = floor((m-1)^2/4)/m.

For q=6,m=3 this incidence per vertex is exactly 1/3. This is an explicit high-cardinality score shell with constant proper AP incidence, not an asymptotic estimate from finite samples. For q=4,m=2 the incidence is zero; for q=2,m=1 zero. For a genuinely 3AP-free subset choose exactly one point per fiber (equivalently fix top category a_(d-1)=0). The count is exactly |S|/m. No random alteration needed; it is an exact optimal choice for eliminating cross-fiber interactions, though it need not be optimal selection within each fiber when m>2.

This construction is analogous to the preceding random-prime rank gate but uses a transformed score rather than original digit square score. Its surviving within-fiber APs have nonzero transformed encoding displacement only at the discarded top quotient; original digit APs may be coordinatewise degenerate after quotienting. Hence do not blindly apply the original-score rank lemma to them; direct fiber deletion is cleaner.

## All-N lower bound

Fix q even (e.g. q=6). For each sufficiently large integer N choose d nearest sqrt(2 log2 N), and B=q floor(N^(1/d)/q), so B^d≤N and N/B^d=1+o(1). Thus

 r3(N) ≥ (B/2)^d / [m(d(B-1)^2+1)].

The logarithmic loss is d +2 log2 B+O(log d), giving C4c≤2 sqrt(2). This matches classical leading coefficient; no priority or novelty claim on that coefficient. The mechanism is a genuine all-N family with bounded score-aware incidence, rather than an unproved assumption of sparse original carries.

If q grows subexponentially relative to d, with q/B->0 sufficiently fast for rounding and log q=o(d), the same leading rate holds and T/|S|=2^{o(d)}. The density rate remains .5 under this category-parity restriction; improving it by an actual correlated category/value proper subfiber is open.

## Controls

verify.py enumerates digit words for modest even q and bases, verifies qX modular shuffle, exact transformed carry cancellation for ALL actual APs in P, largest v-square shell count, exact within-fiber incidence, and AP-free selection with fixed final category. Also checks an explicit repeated original negative-carry gadget. These are finite controls for the identities; all-N theorem is analytic.
