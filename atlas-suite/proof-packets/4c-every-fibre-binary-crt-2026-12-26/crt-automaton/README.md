# A state-dependent shared-CRT carry invariant: actual all-length AP-free words

26 December 2026 UTC. Private research. The fixed-radix language below is a new result relative to our earlier local shared-state CRT packet, not a priority assertion or an improvement of the unrestricted 4c record. It has a rigorous all-N polynomial-density construction that is much weaker than Behrend asymptotically. Distinguish the actual arbitrary-length Lean AP theorem from the analytic counting and padding argument.

## 1. Actual two-state non-product construction

Use radix B=45, low-order digit first. States T and U have digit sets and deterministic state updates:

* T = {0,1,10,11,15,18,23,33,38,41}; T goes to U on digit 23 or 33 and to T otherwise.
* U = {6,8,13,17,23,27,32,36,42}; U goes to U on digit 23,27,32,36 and to T otherwise.

Both digit sets are actual shared-CRT intersections from periods 9 and 15, common state modulus 3: T factors have masks 103,3339 (bits indexed by residue), U factors 369,12612. Each is cyclic D18-safe (direct checker), though not a full cyclic cap. Start from T and let S_n consist of encodings of all valid length-n words, encoding (x_0,...,x_{n-1}) as sum_i x_i45^i. Valid means each digit belongs to its current state's set, and updates deterministically as specified. There is no product independence between positions: the current state depends on earlier values.

For three valid words, an integer AP equation is equivalent to a digit carry path with initial c=0 and residual x+z-2y+c =45*c' at every digit, final c'=0. Starting from equal states and c=0, either all three digits are equal and they update to equal states with c'=0, or a nonconstant valid digit triple divisible by45 gives exactly -45 and next states (T,U,T). Once in that flagged state triple with c=-1, every admissible triple again has residual -45 and next states (T,U,T). Thus proper triples never reset to zero. This proves AP-freeness of every valid length-n word set (from either starting state).

Exact local certificate: 1000 T diagonal triples,729 U diagonal triples,900 T,U,T flagged triples, 2629 cases total. Proper or flagged admissible triples: 4 from T diagonal,2 U diagonal,6 T,U,T; all obey the same invariant. The condition is exact integer arithmetic, not a numerical residue threshold. The all-length proof is direct induction and is **actually formalized** in AllLength.lean:
- checked_step binds the finite list Boolean check to membership;
- preserve proves the invariant is inductive for actual allowed digits and arbitrary integral carry satisfying the radix step;
- path_sound proves the invariant and equal-length valid-word conclusion recursively;
- all_length_AP_free proves equality of the three original words from their literal Int encoding AP equation;
- value_injective proves actual injection for equal-length valid words;
- digit_bound and value_bound prove digit bounds and the actual interval 0 ≤ value < 45^n.

CRTCarryRepair.lean checks both alphabets and exact state transitions (three bool transition proofs, two count checks and two CRT identities). These named declarations use only standard axioms or none. There is no sorry, numerical optimizer or unproved path invariant. Cardinality recurrence and asymptotic padding below are separately analytic elementary consequences of the proved language and injection (do not claim they are themselves Lean-formalized).

## 2. Exact count and all-N lower bound

Let a_n,b_n count accepted length-n words starting in T,U, respectively, with a_0=b_0=1. Disjoint first-digit choices and deterministic transitions give
  a_(n+1)=8a_n+2b_n,
  b_(n+1)=5a_n+4b_n.
Each word encoding is injective by value_injective, so |S_n|=a_n. The count matrix [[8,2],[5,4]] has characteristic polynomial t^2-12t+22 and eigenvalues lambda=6+sqrt(14), mu=6-sqrt(14). Thus a_0=1,a_1=10,a_2=98,a_3=956, and a_(n+2)=12a_(n+1)-22a_n. The exact closed form is
  a_n = ((10-mu)/(lambda-mu))*lambda^n + ((lambda-10)/(lambda-mu))*mu^n.
Because lambda<10, mu>0 and lambda>mu, the first coefficient exceeds 1 and the second is negative; a_n≥lambda^n for all n≥0.

Put alpha=log_45(lambda), approximately 0.59800711836. For every N≥1 choose n=floor(log_45 N), so 45^n≤N<45^(n+1). The translated S_n+1 fits in [1,N]. Hence
  r_3(N)≥a_n≥lambda^n≥N^alpha/lambda.
This is an actual all-N polynomial lower bound (not an improved asymptotic record, since classical Behrend is N^{1-o(1)}). Its exponent exceeds log_45 8≈0.5462637 for the independent architecture below; the comparison is fixed radix and strictly scoped, not a comparison to the known global extremum.

Direct canonical D-flow lower bound: for n≥1 set P_n=2*45^n-1. Every x,y,z in S_n has absolute second difference ≤2(45^n-1)<P_n, so a modular AP in Z/P_n is an ordinary integer AP, which is constant. Periodic repetition of S_n mod P_n is therefore D-safe for every integer D<P_n. Choose minimal n≥1 with P_n>D for any D≥1; then 45^n≤45(D+1)/2. Its density gives
  beta_3(D) ≥ a_n/P_n ≥ (1/2)*(45(D+1)/2)^(alpha-1).
Cyclic averaging over translations gives the ordinary N-scale transfer exactly as in canonical D-flow all-N packet. This is constructive at every D, but its log loss is linear in log D, so normalized loss /sqrt(log D) diverges. Neither sub-2 nor sub-sqrt-log construction is claimed.

## 3. Exact obstruction for independent position-varying alphabets from same local class

Prior shared-state CRT packet Dot-4c-DFlow-CRTCover-2026-12-26 proves exact maximum size10/45 for D18-safe products of a mod9 factor and a mod15 factor, by isolation-pruned enumeration, and exact size8 for coarse-mask method. We now show arbitrary sequences of such D18-safe alphabets independently chosen for radix45 positions have sharp AP-free cardinality ceiling 10*8^(n-1) for each n≥1. This holds even if the choice differs at every position; it does NOT apply to arbitrary alphabets, other radices, or state-dependent selection.

For a given digit alphabet S, define relation R_c of carries r in {-1,0,1} with x+z-2y+c=45r for digits x,y,z∈S; for c=0 exclude all-equal triples. Keep the set V⊆{-1,1} of possible carries from any flagged (already nonconstant) prefix. At next position the exact flagged reachable set is R_0 union all R_c with c in V. (Every unflagged prefix can choose any diagonal digit, since alphabets depend only on position.) If 0 enters the next set, a proper AP of the prefix exists and can be extended with identical following digits, so full product cannot be safe. Conversely if no flagged zero is reachable at final length, no AP occurs. The set-state graph consists of empty, negative, positive, or both.

For size≥7, enumerate all normalized mod9/mod15 masks with ≤2 elements per shared state fibre, sufficient by the isolation theorem in the prior packet. Deduplicate actual lifted period45 bitsets and retain D18-safe. Exactly 36,630 unique alphabets and191 distinct carry profiles. For any safe edge V→W, define potential h(empty)=5, h(nonempty)=4. Exact independent replay proves
  |S| h(W) ≤ 8 h(V)
for every edge; the same follows trivially for alphabets size≤6. Telescoping from empty yields product≤ (5/4)*8^n =10*8^(n-1). Exact witness: first alphabet {2,7,9,17,24,28,29,37,43,44} takes empty→{-1}; repeat {1,6,16,23,28,36,38,43} which takes {-1}→{-1}. Both are D18-safe actual shared CRT alphabets and their relation rows independently verified. Hence the ceiling is sharp.

verify.py implements a second independent path: instead of enumerating full masks/triples as search.py does, it generates per-state fibre combinations and uses endpoint pair sumsets to find exact possible residual carries. The result is a finite exact universal certificate over the declared class, not a proof of the general shared-state asymptotic conjecture. The all-depth two-state example above grows as lambda^n with lambda>8, so it escapes this specific product obstruction by varying alphabet according to accepted earlier digit states.

## 4. Additional finite two-layer branch (separate)

Take low alphabet T10 as in section1. Its only proper modular triples have unordered endpoints (0,1), midpoint23 and (10,11), midpoint33, plus reversals, carry -1. For high alphabet at low digits23/33 use M={0,1,5,8,13,23,28,31,35,36}; at all other low digits use E={1,3,11,12,18,22,27,31,37,38}. Each upper alphabet has size10 and is ordinary integer AP-free; cross no exact residual +1, excluding AP reset. Direct enumeration checks 100 distinct length-two values and all 4,950 unordered endpoint pairs: no integer AP. This is larger than the independent product ceiling80 at n=2. It is NOT the all-depth automaton (which has count98 at n=2), nor claimed cyclic AP-free or extendable at every length.

Discovery script automaton-10x10-search.py found no 10/10 pair in its narrower signed template search. This is exploratory and not presented as a complete automaton optimality theorem. No global priority or exhaustive larger-state search claimed.

## 5. Reproduction and scope

- py -3.12 -B verify.py; compare direct-replay.json (also -O; explicit failure helper, not removable asserts).
- search.py, dependent-search.py, automaton-search.py and automaton-10x10-search.py are bounded discovery scripts, not the independent proof replay.
- Lean 4.36.0: lean -o CRTCarryRepair.olean CRTCarryRepair.lean; set LEAN_PATH to packet directory; lean -o AllLength.olean AllLength.lean; leanchecker --fresh CRTCarryRepair and leanchecker --fresh AllLength. Named axiom reports and exact kernel receipt are included.

Sources: actual local canonical beta3(D) integer transfer in Dot-4c-DFlow-AllN-2026-12-25; prior shared-state mask theorem in Dot-4c-DFlow-CRTCover-2026-12-26 (manifest 3dbd1758f9b9c626caebe9e77dc76cbf058934730150d349c44eef5ade89257f). Remaining major open gate: produce a growing-radix state-dependent family with density/scale suitable for sub-sqrt-log D-flow. The fixed radix cannot do that. No public edit or global coefficient improvement.
