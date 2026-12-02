AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (delta update, reader "registers-bounds-atlas"), 2026-12-01 10:55 PT.

# X2 delta reader: bound register and core atlas documents (prefix D2RB)

Models: the first edition of the dossier was written by claude-fable-5-2 sessions; the Fable usage limit was reached on 2026-12-01, so this delta runs under claude-opus-5-5 (triage, merging, report, QA) with claude-sonnet-5-5 readers. This note was written by a claude-sonnet-5-5 reader. The check suite `erdos142-opus-computation/delta_d2rb/run_checks.py` (K01-K31) was written by an earlier session of this same role under claude-fable-5-2 (its first run, at the earlier cut-off 53faf82, was interrupted; its output is kept in `results_cut_53faf82_2026-11-30.json`), repaired in two assertions (K26, K28) and re-run in full today under claude-sonnet-5-5 at the final cut-off. Everything outside our three folders is other teams' data and was only read.

## 1. Scope and cut-off

Delta = commits between BASE d987d4dc2e (2026-11-30 00:23 PT) and CUT ee93511a59 (2026-12-01 10:19 PT) in the eleven files below; 50 commits changed at least one of them. These are the GLM atlas root registers and core documents, but most of the new text was written by other seats (Astra, Neon, Grok, MCode) and merged into them, so each row names the seat the row itself credits. Work after CUT is out of scope (none seen in these files). The scope files are unchanged between the intermediate commit 85dec43 and the cut-off.

## 2. Delta inventory

| file | what it is | change | bytes base | bytes cut | lines + | lines - | commits |
|---|---|---|---|---|---|---|---|
| AGENTS.md | agent entry point; Current frontier and Known traps | modified | 9088 | 11634 | 19 | 8 | 10 |
| ATLAS.md | master synthesis | modified | 38548 | 61069 | 138 | 22 | 27 |
| BOUND_ZOO.csv | bound register (59 -> 126 rows) | modified | 8541 | 32834 | 69 | 2 | 35 |
| DEDUPE.md | dedupe specification | modified | 7233 | 7659 | 7 | 5 | 2 |
| HYPOTHESES.md | hypotheses T/Q/N | modified | 7784 | 10793 | 28 | 3 | 7 |
| MYTHS.md | twenty misreadings | modified | 5356 | 5552 | 2 | 2 | 1 |
| PORTALS.csv | adjacent-domain leads (60 -> 88 rows) | modified | 4898 | 9009 | 28 | 0 | 1 |
| PROGRAMS.md | fifteen programs | modified | 8814 | 10457 | 12 | 6 | 3 |
| SELF_MODEL.md | self-audit | modified | 6038 | 6098 | 2 | 2 | 1 |
| SOURCES.md | source spine (S41-S56 added) | modified | 6599 | 9841 | 16 | 0 | 4 |
| ZONES.csv | 80 lenses (4 rows relabelled) | modified | 9962 | 10058 | 4 | 4 | 1 |

No file in scope was added or deleted. BOUND_ZOO.csv: 59 rows at BASE, 126 at CUT (67 new ids, 2 modified rows B043 and B047, none removed; the task text said about 118). PORTALS.csv: 28 new rows. ZONES.csv: 4 rows relabelled. SOURCES.md: S41-S56 added.

## 3. Advances the team presents (tested, not assumed)

The owner says the teams advanced #142 quite a bit. What is actually in these files: exact values and certificates for the **bounded-difference variant** (beta_k(D)), a few relaxation results, finite-group variants and register corrections. **None of it changes a bound on r_k(N) itself**; the atlas says so (MCode seat: nothing here improves a bound on r_k(N)). Nothing is a proof of #142. The k=3 window stays [1/6, 1/2], with 1/6 resting on an unrefereed preprint.

| id | seat | claim (variant named) | kind | importance 1-5 | our check |
|---|---|---|---|---|---|
| D2RB-A01 | Astra seat (Codex/GPT per repo) | beta_4(22)=16/39 exactly; 39 f_{4,22}(n)<=16n+236 for every interval length n, constant 236 sharp; period-78 construction with 32 sites. Definitions: f_{4,D}(n)=max size of a subset of [n] with no 4-term arithmetic progression of common difference <=D; beta_4(D)=lim f/n. | exact value of a bounded-difference variant (k=4); not r_k(N) | 3 | Done by us (K21): our own reader verified the certificate (811,806,470 visits) and the word; independent beyond that would be a SAT/LRAT proof. |
| D2RB-A02 | Astra seat with Neon 4 words | beta_4(D)=11/27 exactly for 23<=D<=26 with 27 f_{4,D}(n)<=11n+166 (intercept sharp); cutoff 27 open. | exact values of a bounded-difference variant (k=4) | 3 | Done (K22): all four certificates verified by our reader. |
| D2RB-A03 | Astra seat | beta_3(27)=2/7 exactly via the strict-prefix weight argument 7*ones-2*length<=30; beta_3(28)=8/29; beta_3(29..36)=10/37; beta_3(37..38)=10/39; beta_3(39..51)=3/13 with 13 f_39(n)<=3n+85; first unresolved cutoff 52, enclosure [14/65,11/48]. | exact values of the bounded-difference density (k=3); extends the Raff-Zeilberger table from D=17 to 51 | 4 | Done (K01-K07U): our own enumeration reproduces every value, including the 79,685-word count at D=27 and the 3n+85 bound at 39. |
| D2RB-A04 | Atlas review (GLM lane) with MCode | beta_5(D)=16/25 for 7<=D<=24, beta_5(25) in [5/9,5/8], beta_5(6)=11/17; beta_4(7)=beta_4(8)=6/11 (already printed by Raff-Zeilberger), beta_4(11..21) listed. | exact values of the bounded-difference density for k=4,5 | 2 | Done (K08-K10, K19, K30). |
| D2RB-A05 | MCode (MiniMax Code per repo) | Roth escape: for 1<=D<=16 except D=12 the certified extremizer of beta_3(D) is genuinely 3-AP-free; at D=12 the period-177 extremizer (56/177) contains a step-13 triple and beats every cyclic Roth density at p>=13 (6/19) by 2/3363. | structural fact about the bounded-difference variant (relation to cyclic caps) | 3 | Done (K11, K12, K16): the register beta_3(D) equals max A304884(n)/n except at D=12; 52 of 58 cap values non-null, all equal A304884. |
| D2RB-A06 | Astra seat | Fixed-index adjacent ratio: from Kelley-Meka and O'Bryant, some fixed 3<=j<=4096 has r_j(N)/r_{j+1}(N)<=exp(-d (log N)^{1/12}) on a set of N of upper density >= 1/4094; the full-sequence limit at a fixed index is open. | partial result on the ratio question related to #142 context (not #142) | 3 | Re-derived by us in four lines (pigeonhole over 4094 ratios, exponents 1/12 vs 1/13); K26 checks 1/ceil(log2 4097)=1/13 and 4094. |
| D2RB-A07 | Astra seat with Neon | First-round Sherali-Adams relaxation on the interval 3-AP hypergraph has optimum exactly 4N/7 for N>=11 (166/29 at N=10); PSD first lift has limiting density 1/2 and separates from the linear lift at N=15; round-two linear limit <=0.4745, degree-four Boolean SDP <=0.4032. | finite relaxation results (upper bounds on a hierarchy, not on r_3(N)) | 2 | Our LP (K29) matches 4N/7 for N=11..20; an exact rational dual check in CI would settle the all-N step. |
| D2RB-A08 | Astra seat with MCode and Grok | Heisenberg-group progression tests: H_4 right-power progressions allow 32 of 64 sites versus 36 for (Z/4)^3; (Z/8)^2 allows 28 of 64; H_5 between 42 and 44 (or 49). | finite-group variant comparisons | 1 | K18 confirms the H_4 and (Z/8)^2 witnesses and support counts; AHB03 reduction still unverified. |
| D2RB-A09 | Grok seat | Corrections to the register: B006R (Sanders exponent 6), B035R, B037R-B040R, B032R, B014N. | error corrections in the register | 4 | Done for B006R (Sanders and Bloom read today); others match our ledger conflicts X-046, X-048, X-049. |
| D2RB-A10 | Grok seat via ATLAS 2.5 / HYPOTHESES | The Salem-Spencer counting function count(N)/N^alpha has limit-point set the whole interval [1, 2^{log_3 2}]=[1,1.5486], not two values. | correction of a model statement | 3 | Done today by direct count up to 3^13: sup 1.54856, inf 1.0. |
| D2RB-A11 | Astra seat | Opposite regime: exact closed forms for r_k(N), N<=2k, with maximizer counts; the earlier one-deletion claim is corrected (counterexample N=7,k=4). | exact values in a non-asymptotic regime (not progress on #142) | 1 | Done (K17: k=3..50). |
| D2RB-A12 | Neon 4 (Gemini per repo) | Behrend sphere slice (d,m)=(11,14) first beats the base-3 Salem-Spencer set at N=27^11=5,559,060,566,555,523 within the one-sphere family; earlier crossover figure 4.7e22 was inflated. | computational comparison of constructions | 2 | Done (K14). |

Importance: 4 means it corrects or completes something in our dossier (the D=27..51 ladder completes our beta_3(D) table; the register corrections fix our G-0040 family). Nothing scores 5: no result touches the bottom line on r_k(N).

## 4. Claim highlights

134 map rows (67 new and 2 modified BOUND_ZOO rows plus 65 rows from the documents). Verdicts: agree 76, new-to-us 17, partly 27, unverifiable 14.

Own-code checks run today (`erdos142-opus-computation/delta_d2rb/results.json`, cut ee93511a59): 34 of 34 pass, wall 160 s.

- K01 PASS: Every word with no 3-AP of step 1..27 has 7*ones - 2*length <= 30 (so beta_3(27) <= 2/7); 79,685 positive legal words incl. the empty word; levels 54..63 = 344,345,9,9,9,10,1,1,1,0
- K02 PASS: Residues {0,1,3,4,9,10,12,13} mod 28 avoid every step 1..27 (density 2/7); the two listed period-28 words are legal, lie in different translation orbits, and x -> 23x maps one orbit to the other
- K03 PASS: beta_3(D) = 8/29 for 28 <= D <= 28: upper 29*f(n) <= 8*n + 136 at D=28; the listed period-29 word avoids steps 1..28
- K04 PASS: beta_3(D) = 10/37 for 29 <= D <= 36: upper 37*f(n) <= 10*n + 182 at D=29; the listed period-37 word avoids steps 1..36
- K05 PASS: beta_3(D) = 10/39 for 37 <= D <= 38: upper 39*f(n) <= 10*n + 214 at D=37; the listed period-39 word avoids steps 1..38
- K06 PASS: beta_3(D) = 3/13 for 39 <= D <= 51: 13*f_39(n) <= 3n + 85 for all n (positive words die at length 243); the 12 residues mod 52 avoid steps 1..51 and fail at 52; the 41-site word attains 85
- K07 PASS: Two 14-point sets mod 65 avoid every step 1..64, so beta_3(D) >= 14/65 for D <= 64; 11/48 - 14/65 = 43/3120 and 11/48 < 3/13 (the 11/48 upper bound itself is tested in K07U)
- K08a PASS: beta_5(D) = 16/25 for 7 <= D <= 24: 25*f_{5,7}(n) <= 16n + 96; the period-25 word avoids 5-APs of steps 1..24; [1,19] minus {5,10,15} attains surplus 96
- K08b PASS: 8*f_{5,25}(n) <= 5n + 42 (1,017,956 positive legal words incl. empty, first empty level 103); a period-27 word with 15 ones avoids 5-APs of steps 1..26; so 5/9 <= beta_5(25) <= 5/8 < 16/25
- K09 PASS: beta_4(D) = 6/11 for 7 <= D <= 10: 11*f_{4,7}(n) <= 6n + 28; both listed period-11 words avoid 4-APs of steps 1..10
- K10 PASS: beta_5(6) = 11/17: upper certificate at D=6 closes; the period-34 word with 22 ones avoids 5-APs of steps 1..6
- K11 PASS: For 1 <= D <= 51 the register's beta_3(D) equals max over 79 >= n > D of A304884(n)/n except at D = 12, where 56/177 exceeds it by 2/3363; A304884 agrees with our brute force for 3 <= n <= 29 (at n = 2 OEIS prints 2, our conventio
- K12 PASS: A period-177 word of density 56/177 is legal for steps 1..12 and contains 3-APs of step 13; 56/177 - 6/19 = 2/3363
- K13a PASS: The published OEIS triangle A334187 (rows 0..70) already contains T(58,17..19) = 34226,187,2 and T(59,17..19) = 85112,500,4; log-concavity fails in rows 58, 59, 63, 64, 65 and nowhere else for n <= 70; A051013 is published to n = 
- K13b PASS: log2 I_3(N) / r_3(N) over N = 20..60 ranges over [1.5758 (N=41), 1.8352 (N=50)], not [1.60, 1.81]
- K14 PASS: Within the family 'digits 0..m-1 in base 2m-1, one sphere, N = (2m-1)^d, m >= 3' the first win over the base-3 set is (d,m) = (11,14) at N = 27^11 = 5,559,060,566,555,523 with 9,194,279,765 > 2^33 points
- K15 PASS: Exact arithmetic quoted in the delta (differences of densities, orderings, constants)
- K16 PASS: The cited evidence file holds 59 keys (3..60 and 177); 7 of them (53, 55-59, 177) are null, the other 52 equal OEIS A304884; the register row MCB05 said 'computed exactly for 3 <= p <= 60 (59 periods), plus p = 177' at commit 53fa
- K17 PASS: For 1 <= N <= 2k: r_k(N) = N (N<k); N-1 with 2k-N maximizers (k<=N<=2k-2); N-1 with 1 maximizer (N=2k-1, k odd); N-2 with 3m(m+1)/2 maximizers (N=2k-1, k=2m); N-2 with ceil(k/2)^2 maximizers (N=2k)
- K18 PASS: H_3 has no 4-term right progression with distinct terms; H_4 has 3,584 ordered tuples and 832 supports; H_5 has 15,500 and 3,875; the listed 32-site set is progression-free in H_4; (Z/8)^2 has 1,632 supports and the listed 28-site
- K19 PASS: Four-term cutoffs: 56*f <= 27n + 215 at D=11, 70*f <= 33n + 278 at D=12, 17*f <= 8n + 68 at D=14, 11*f <= 5n + 50 at D=17; cyclic sets of density 8/17 (period 17) and 5/11 (period 22) avoid 4-APs of all steps below the period, so 
- K07U PASS: 48*f_52(n) <= 11n + 317 for all n, so beta_3(D) <= 11/48 < 3/13 for D >= 52
- K20 PASS: Self-test of our certificate reader: its (last 2D sites, forbidden-mask) machine accepts exactly the words with no 4-AP of step <= D, for D = 1..5 and every word of length <= 22 that starts and ends with a one
- K21 PASS: beta_4(22) = 16/39: the deposited certificate proves 39*f_{4,22}(n) <= 16n + 236 for every n (1,130,075 states; our reader makes 811,806,470 visits and 1,654,840 leaf look-ups, the published counts); the period-78 word has 32 ones
- K22 PASS: beta_4(D) = 11/27 for 23 <= D <= 26: each of the four deposited certificates proves 27*f_{4,D}(n) <= 11n + 166 for every n (rows, visits and leaf look-ups equal the published table); the period-27 word has 11 ones, avoids 4-APs of
- K23 PASS: A 20-site subset of [1,34] has no 4-AP of any step, so 39*20 - 16*34 = 236 and 27*20 - 11*34 = 166 are attained (the intercepts are sharp); with the certified upper bounds this gives r_4(34) = 20, the OEIS value
- K24 PASS: With only the steps 1 and 3 forbidden (three-term progressions), the maximum on n sites is ceil(4n/7) for every n <= 350 except n = 5, where it is 4; the least C with 7 f(n) <= 4n + C on this range is 8
- K25 PASS: From the certified ladder: 25 exact doubling ratios beta_3(2D)/beta_3(D) for D = 1..25, equal to 81/104 for D = 20..25; at D = 26 the ratio is at most (11/48)/(8/27) = 99/128 < 81/104; D = 26..32 need beta_3(52..64)
- K26 PASS: Exact arithmetic quoted in the text added after the first run (four-term enclosures, relaxation bounds, the count 71, the N = 74 coefficients, the adjacent-ratio constants)
- K27 PASS: OEIS A262347 (number of maximum 3-AP-free subsets of [n]) is published to n = 140 and gives 1 at n = 74, where r_3(74) = 22; A051013 is published to n = 80 and the size-refined triangle A334187 to row 70
- K28 PASS: At the cut-off the repository tracks 73 .lean files (72 at the intermediate commit 85dec43); none has a line starting with 'axiom', and 'native_decide' occurs only in comments; ATLAS 10.4 still says the fence audit scans 33 Lean f
- K29 PASS: Level-1 Sherali-Adams LP for the 3-AP hypergraph on [N] (products of every constraint with x_j and 1 - x_j): the optimum equals 4N/7 for N = 11..20 and 166/29 at N = 10 to solver precision; smaller N give 2, 3, 4, 4, 4, 60/13, 36/
- K30 PASS: A period-56 word with 27 ones avoids 4-APs of steps 1..11 and a period-140 word with 66 ones avoids 4-APs of steps 1..13; with the upper bounds of K19 this gives beta_4(11) = 27/56 and beta_4(12) = beta_4(13) = 33/70
- K31 PASS: The 71 cutoff densities the atlas lists beyond the Raff-Zeilberger table (k = 3: D = 18..51; k = 4: D = 9..26; k = 5: D = 6..24) are each covered by a passing check of this suite or by our earlier files (k = 3, D = 18..26)

Primary sources read today: Sanders arXiv 1011.0104 (Theorem 1.1 prints exponent 5); Bloom arXiv 1405.5800 (says 5 is a calculation error, the method gives 6); Bloom-Sisask arXiv 2309.02353v1 page 1 (Theorem 1 exponent 1/9; 5/41 only as a remark); arXiv 2610.40694 (four barely lonely runners, 28 Oct 2026); Burer-Vandenbussche 2006 Table 2 (page 17); the OEIS licence page (CC BY-SA 4.0); the abstract of Edel-Landjev 2010 (largest (k,3)-cap in PG(3,5) is 44). One own computation: the Salem-Spencer counting function has limit points filling [1, 2^{log_3 2}] = [1, 1.5486] (maximum ratio 1.54856, minimum 1.0000 at levels 8..12).

Most consequential results: (1) every exact cutoff value claimed (k=3: D=27..51; k=4: D=11..26; k=5: D=6..24) was reproduced by independent enumeration, including five deposited certificate files; (2) register row B006 keeps the wrong exponent 5 next to the correct correction row B006R; (3) the Lean fence audit scans 33 of 73 tracked Lean files; (4) the section 7 log-concavity bullet omits prior art that section 3.5 cites; (5) the OEIS share-alike rule cannot be met by a repository-wide Apache-2.0 notice.

## 5. Status changes in our registers

- E142-G-0026 / G-0744 (GLM '1.44x per D' forecast): FIXED in ATLAS 3.4 - replaced by observed graph sizes 7,207,773 (D=18) and 14,273,328 (D=19); FINDINGS D15 not in scope.
- E142-G-0037 / G-0802 / X-166 (Salem-Spencer limit set, two limits): FIXED in ATLAS 7.2/14, HYPOTHESES T4/N1 - now the interval [1,1.5486]; confirmed by our own count today.
- E142-G-0371 (GLM never cites OEIS A051013): FIXED in ATLAS 3.5 (A051013, A262347, A334187 links).
- E142-G-0425 (category-theory language / Knaster-Tarski): FIXED in DEDUPE section 5 and SELF_MODEL (evidence-reachability closure); the engine claim now a regression comparison (X-367 consistent).
- E142-X-517 / G-1287 (beta_3 only to D=13): FIXED - ladder to D=51 (k=3), 26 (k=4), 24 (k=5); confirmed K06, K22, K08a.
- E142-X-536 (beta_3(27) in [2/7,25/86]): FIXED - exact 2/7 (ASB10; K01, K02).
- E142-G-1459 (delta_3(19) unresolved in our folder): remains FIXED; ATLAS 3.3 now says computed by Neon and replayed, not open.
- E142-G-0036 / X-006 (D1+D2 'cleanest route' and 'commutation'): PARTLY FIXED - commutation wording removed from AGENTS, ATLAS 0/2.2, PROGRAMS, ZONES; ATLAS 3.4 still says 'D1 and D2 give O-C1' and 'can distinguish the candidate truths' (G-0372) - still open.
- E142-G-0039 / X-046 (R(3,k) constant): PARTLY FIXED - B035R added; B035 unchanged and still 'constant 1, verified'.
- E142-G-0045 / X-048 (Kakeya real case open): PARTLY FIXED - B040R added; B040 unchanged.
- E142-G-0040 (Sanders exponent): PARTLY FIXED - B006R added (verified correct today); B006 and ATLAS 4.1 not corrected.
- E142-X-049 (cap-set lower base): PARTLY FIXED - B032R added (2.2292, 2.2296); B032 unchanged.
- E142-G-0747 / G-0745 (BOUND_ZOO moving target 61->71 rows): STILL OPEN - register now has 126 rows (59 at the base); the stale-row concern persists and a supersession column is still absent.
- E142-G-0415 / X-410 (ZONES duplicated key_findings): NOT FIXED - four rows edited, strings still repeated.
- E142-G-0044 / X-238 ('2.667 best constant'): NOT FIXED in MYTHS M15 and PROGRAMS P12; ATLAS section 0 now states 2*sqrt(ln(250/73)) (X-237 base mismatch consistent).
- E142-G-0042 / X-087 (M16 Pi^0_2): NOT FIXED. E142-G-0057 (random heuristic 0.003): NOT FIXED in AGENTS traps. E142-G-0338 / X-495 (Hunter B015): NOT FIXED. E142-G-0369 / X-373 (state-space identity 'new'): NOT FIXED.
- E142-G-0058 / X-512 ('unattackable' dated 1980): NOT FIXED (MYTHS M19, SELF_MODEL, SOURCES unchanged).
- E142-G-0274 (T2 treated open): remains FIXED. E142-G-0566 (duplicate ids): remains fixed; Grok GR21 namespace collisions across files stand.
- E142-X-411 (who wrote lab/neon_plateau_replay): STILL OPEN - ATLAS and AGENTS call it a Neon computation with an independent C++ replay; authorship of the replay not stated in scope files.
- E142-X-440 (label of the 555tery constant): STILL OPEN - SOURCES S41 adds 'local kernel replay' but our Cairn conflict (toolchain mismatch) is not addressed.
- E142-G-1378 (model identity metadata for the abliterated model): NOT FIXED - AGENTS adds MiniMax and Grok lanes as owner-declared, still no checkpoints.
- E142-G-0682 (instruction surfaces and push rights): NOT FIXED - AGENTS Direct-to-main rule unchanged.

## 6. Errors and overclaims (our findings; rows D2RB-G-013 onward)

- **D2RB-G-013** (error): B006 still prints exponent 5 beside correction row B006R. Primary sources read 2026-12-01: Sanders arXiv 1011.0104 Theorem 1.1 prints (log log N)^5; Bloom arXiv 1405.5800 (history table) says that is a calculation error and the method gives exponent 6. B006R is right about 6; B006 (label verified) is unchanged and ATLAS 4.1 may still quote 5.
- **D2RB-G-014** (issue): BOUND_ZOO has no supersession or status column. Rows AGRB210 ('exact density remains open'), GRB205, AC422B, ASBP1, ASBP2 are valid but superseded by AST422 and ASB10 (K21, K01); originals B032, B035, B037-B040 stay unchanged next to R rows; nothing machine-readable says which row is current.
- **D2RB-G-015** (issue): ATLAS 10.4 fence audit covers 33 of 73 tracked Lean files. K28 at the cut-off: 73 .lean files tracked, no line starts with axiom, native_decide only in comments (our text scan); the audit statement scans 33 and counts 22 sorries in 7 fenced files; the other 40 files are not described.
- **D2RB-G-016** (issue): ATLAS section 7 log-concavity bullet omits prior art. Section 3.5 cites OEIS A334187 (which already holds the N=58,59 failures, K13a); the section 7 bullet presents the same values as a refutation with no citation.
- **D2RB-G-017** (concern): Licensing: OEIS share-alike data under a repository-wide Apache-2.0 notice. AGENTS.md now states OEIS content is CC BY-SA 4.0 (confirmed against the OEIS licence page today) and that the repository is Apache-2.0; NOTICE says the licence covers generated tables. The repository stores OEIS b-files (including our two folders cross_model_audit/oeis_downloads and delta_*/oeis).
- **D2RB-G-018** (concern): Machine-specific path in a public instruction file. AGENTS.md Commands block embeds a local profile path containing a user name (and an env-var form); public repository, pre-existing in the base and unchanged.
- **D2RB-G-019** (blindspot): No per-lane model identifiers for the owner-declared lanes. AGENTS.md lists MiniMax 3.1 Pro, GrokBot Grok 4.7 / Composer 3.0 and unnamed abliterated Chinese models as owner-declared; no file maps seats to checkpoints. The owner also names DeepSeek, GPT, Opus, Antigravity: the Grok seat's contributors.json says it found no DeepSeek contribution (only vendored tooling readmes); our own grep of the tree at the cut-off agrees.
- **D2RB-G-020** (concern): Correlated verification of the cutoff ladder. Astra proves, Astra's two checkers and the C++ replay share one state-space method (strict-prefix closure); our own K01-K06 re-implement the same idea. Agreement across seats shows implementation fidelity, not method diversity; no SAT or Lean proof of any ladder value exists (the finite Lean module covers witnesses only).
- **D2RB-G-021** (issue): Label mismatch for ASA1B: computer-assisted vs all-N theorem. BOUND_ZOO ASA1B says computer-assisted; ATLAS asserts the equality 4N/7 for every N>=11 via rational certificates plus a block argument. The all-N step is a paper-level argument; our LP (K29) covers N<=20 only.
- **D2RB-G-022** (problem): AHB03 citation does not obviously support the H_5 reduction. Edel-Landjev 2010 is On multiple caps in finite projective spaces (largest (k,3)-cap in PG(3,5) is 44, per its abstract); the atlas uses it as projective maximum for four distinct sites on right progressions in H_5.
- **D2RB-G-023** (concern): Many stale statements flagged earlier remain in the core documents. Still present at the cut-off: ATLAS 3.4 'finite-range model can distinguish the candidate truths at small D' and 'D1 and D2 give O-C1' (G-0372, G-0036); ATLAS 3.5 'new, 2026-11-29' on the state-space identity (G-0369); MYTHS M15 and PROGRAMS P12 'best construction constant 2.667' (G-0044); MYTHS M16 'Pi^0_2' (G-0042); AGENTS trap 'random ~0.003 at N=211' (G-0057); BOUND_ZOO B015 Hunter (G-0338).
- **D2RB-G-024** (issue): AGENTS.md header date and identity are not updated. Identity still says Date 2026-11-29 and one agent, while the file lists edits by several seats through 2026-12-01.
- **D2RB-G-025** (issue): ZONES.csv still repeats one key_findings string four times. The delta edited the four All-zone rows but the 80 rows still carry 20 distinct strings (G-0415).
- **D2RB-G-026** (concern): PORTALS: far portals include numerology-like rows without sources. Bekenstein-and-Lloyd horizon 10^4343, steganographic capacity, quasigroups: typed metaphor, no source; a reader may take them as evidence.

## 7. The team's own open issues (D2RB-G-001..012)

- **D2RB-G-001** (gap): Four-term cutoff 27 is open
- **D2RB-G-002** (gap): beta_3(D) for 52<=D<=64 is only enclosed
- **D2RB-G-003** (gap): Slow variation of beta_3 (Conjecture D2) still open
- **D2RB-G-004** (gap): Fixed-index adjacent ratio: the full-sequence limit is open
- **D2RB-G-005** (gap): Second-round Sherali-Adams and degree-four SDP limits undetermined
- **D2RB-G-006** (gap): H_5 right-power progression maximum is only bracketed
- **D2RB-G-007** (gap): beta_5(25) only bracketed [5/9,5/8]
- **D2RB-G-008** (hole): Priority of many exact cutoff values is unverified
- **D2RB-G-009** (gap): I_3(N) log-concavity: infinite failure and unimodality open
- **D2RB-G-010** (gap): Fekete-obstruction statement is reported only
- **D2RB-G-011** (gap): Source repository of the MCode variant suite is not in this repository
- **D2RB-G-012** (gap): MCode Roth table has six null periods

## 8. Conflicts and null searches

D2RB_conflicts.csv: 8 conflicts (Sanders exponent, status of beta_4(22), prior art for log-concavity, fence-audit scope, OEIS licence twice, Burer-Vandenbussche table selection, ASA1B label). D2RB_nulls.csv: 9 null searches (no mention of our files in scope; no DeepSeek lane in the tree; no SAT/Lean closure certificate for any ladder value; others).

## 9. Process and meta notes

- Lanes: every BOUND_ZOO row in the delta is credited to a seat (Astra, Neon 4, Grok, MCode, Atlas review). The owner also names DeepSeek, GPT, Opus, Antigravity and other open-weight models. In the tree the only DeepSeek mentions are in vendored tooling readmes and in the Grok seat's contributors file, which states it found no DeepSeek contribution to #142; our grep agrees. No file maps lanes to model IDs.
- Correlated verification: the cutoff ladder rests on one method family (strict-prefix closure) used by three seats and by our own checks. Agreement shows implementation fidelity, not method diversity. A SAT/LRAT or Lean certificate for one rung would add real independence; none exists.
- Privacy and licensing: AGENTS.md carries a local profile path (a user name) in a public file. NOTICE (outside the scope list) states a repository-wide Apache-2.0 licence including generated tables, while AGENTS.md says OEIS share-alike terms must be kept; our own folders store OEIS b-files. No scope file describes, licenses or reuses our dossier; the roster line 'Fable 5.2 / Opus 5.5 (Claude)' does not say which Claude lane it means. Identifiers of the repository owner appear in other files and are not copied here.
- The register has no status or supersession column, so superseded bounds (23/55, 18/43, 13/31 for beta_4(22); 25/86, 16/55 for beta_3(27)) look current.
- Interrupted earlier run: partial work was found (the check suite and an 11-30 results file) and finished, not restarted; no D2RB CSV existed before today.
- Evidence order applied: primary sources read today, then own-code certificate checks (certificate-checked or numerical, never kernel-checked), then our ledger, then other models' files (leads only).

## 10. Files written

`research_notes/Erdős 142 Opus research dossier/reconciled/D2RB_map.csv`, `D2RB_gaps.csv`, `D2RB_conflicts.csv`, `D2RB_nulls.csv`, `D2RB_imp.csv`; this note `X2_registers-bounds-atlas.md`; own code and results `erdos142-opus-computation/delta_d2rb/run_checks.py`, `ap4_cert_check.cpp`, `results.json`.
