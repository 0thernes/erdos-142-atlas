AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (delta update, reader "papers-white"), 2026-12-01 11:15 PT.

# X2 delta reader: the white papers and the local-density paper (prefix D2PW)

Models: the first edition of the dossier was written by claude-fable-5-2 sessions; the Fable usage limit was reached on 2026-12-01, so this delta runs under claude-opus-5-5 (triage, merging, report, QA) with claude-sonnet-5-5 readers. This note was written by a claude-sonnet-5-5 reader. The first check script (`d2pw_checks_v2.py`) was written by an earlier session of this role under claude-fable-5-2 (an interrupted run at the earlier cut-off 85dec43fbd); its pinned code (SHA-256 e102b4d69acd9825) was run again today, unchanged, together with three new scripts written by this session. Everything outside our three folders is other teams' data; it was only read (read-only git at the cut-off).

## 1. Scope and cut-off

Scope: `white-paper/`, `papers/local-density/` and `seats/astra-audit-white-paper/`. Delta = commits between BASE d987d4dc2e and CUT ee93511a59 (2026-12-01 10:19 PT). All 46 paths in scope are additions (none existed at BASE; 0 modified, 0 deleted). Commits touching the scope: 64 (white-paper), 3 (local-density), 2 (Astra audit paper). Work after CUT is out of scope; note: the working tree is clean for these folders, but the pack was rebuilt after the cut-off (commits 134cdbc and 3fe3cd0 moved the research revision from 7ed9318 to d7aab8a), so quote the CUT blob hashes from the INDEX table. The Grok white-paper editions belong to another reader.

## 2. Delta inventory

| group | what it is | files | bytes at CUT |
|---|---|---|---|
| white-paper: paper text (md html txt pdf) | ERDOS_142_ATLAS readable exports; md is 2,694 lines | 4 | 5,400,666 |
| white-paper: machine-readable exports | csv json xml xsd yaml xlsx of the two registers and chapters | 6 | 3,285,222 |
| white-paper: archive | ERDOS_142_ATLAS.zip (the whole pack) | 1 | 2,848,889 |
| white-paper: pack meta | README INDEX CHANGELOG HARDENING_LOG LINK_STATUS MANIFEST LICENSE NOTICE | 8 | 27,627 |
| local-density: paper exports | ERDOS_142_WHITE_PAPER md html txt pdf tex | 5 | 280,893 |
| local-density: data exports | csv json xml xsd yaml xlsx | 6 | 208,011 |
| local-density: archive and meta | ZIP, INDEX, CHANGELOG, HARDENING_LOG, LINK_STATUS, two manifests | 7 | 261,898 |
| local-density: _source | editable manuscript and 5 Python build/check scripts | 6 | 83,573 |
| astra-audit-white-paper | white-paper.md, white-paper.pdf, phase-patterns.png (Astra audit paper) | 3 | 327,083 |
| total | all added after BASE | 46 | 12,723,862 |

The three documents: (1) the Atlas white paper, pack 0.5.0 (Part I plus Appendices A-U, 2,694 lines, 552 findings and 126 bounds at revision 7ed9318); (2) the local-density paper, edition 2.1 (30 Nov, typesetting revision 1 Dec); (3) the Astra audit paper "What bounded differences reveal about Erdos #142" (30 Nov). All three are unrefereed; only the third says in so many words that it is an AI-generated working paper. Their numbers are mostly copied from lab/ certificates read by the lab readers; this reader tested what the papers assert publicly.

## 3. What was checked by us (evidence order: own recomputation first)

Scripts and logs (copies in `reconciled/tools/d2pw_checks/`): `d2pw_checks_v2.py` (pinned, 11 sections: strict-prefix ladder, witnesses, OEIS intercepts and sandwich, five-term, closure, opposite regime, group counts, PG(3,5), Csajbok-Nagy interval, arithmetic), `run_d39.py` (D=39), `d2pw_checks_v3.py` (appendix M partitions, pair completions, manifests and ZIPs, 255 pinned links, App T snippet, Maker-Breaker, App L exponent, OEIS values), `d2pw_checks_v4.py` (cutoff-27 orbits, steps {1,3} formula, relaxation arithmetic, I_3(25)), `cyc_cap.py` (cyclic capacities). OEIS b-files A003002/3/4, A304884, A334187 were read today (hashes in the logs).

Highlights: the whole k=3 ladder from D=19 to D=51 was recomputed by us on both sides. Upper side (strict-positive-prefix method, own code): intercept 104 at D=19 and D=26 (slope 8/27, closure), 30 at D=27, 136 at D=28, 182 at D=29 and D=36, 214 at D=37 and D=38, and 85 at D=39 (closes with last non-empty length 242 and 2 words; intercept 108 for slope 4/17). Lower side: exhaustive cyclic capacities cap_3(Z_27)=8, Z_28=8, Z_29=8, Z_37=10, Z_39=10, Z_52=12 give periodic words legal through steps 26, 27, 28, 36, 38, 51 (the paper's displayed words for 27, 28, 29, 52 also verified). Not recomputed: D=52 upper (the closure stops at a 14-million-state cap), the k=4 upper certificates at D=22 and 23, all relaxation certificates and all Lean; all periodic witnesses are legal up to the claimed step (k=3: p27, p28, p29, p52, p65; k=4: p17, p22, p27, p56, p78; k=5: p25, p27); the sandwich holds for all 101 ladder entries; k=5 closure gives 96 at D=7 and the word enumeration gives 42 with 1,017,956 words at D=25; opposite-regime table and counts match for k=3..8; manifests, INDEX digests and ZIP members match for both packs; all 255 distinct pinned git links exist. Section 7 lists the errors and stale statements (7 error rows in the gap file).

## 4. Advances presented as new (and how they can be checked)

Importance: 5 = would change our frontier tables or corrects or completes our dossier.

| id | importance 1-5 | statement (variant named) | where | evidence given | novelty claimed | independent check (cheap) |
|---|---|---|---|---|---|---|
| A1 | 5 | Exact beta_3(D)=3/13 for 39<=D<=51 (13 f_39(n) <= 3n+85, period-52 witness); exact ladder for k=3 now reaches D=51 (27: 2/7, 28: 8/29, 29-36: 10/37, 37-38: 10/39). Variant: bounded-difference density, not r_k(N). | white-paper App T, K, Q; Astra lab certificates | integer-potential certificate by C++ replays plus periodic witness; Lean only for the implication | priority 'unverified'; extends the Raff-Zeilberger table (our C-1183) | Whole ladder D=19..51 recomputed on both sides by us (see section 3): D39 closes at intercept 85 (last non-empty length 242, 2 words); intercepts 104, 30, 136, 182, 214 at the other left endpoints; cyclic capacities 10, 10, 12 give the witnesses for 37, 39, 52. Cheap check: py -3.12 d2pw_checks_v2.py, run_d39.py and cyc_cap.py. |
| A2 | 4 | Four-term ladder exact through D=26: 27/56 (11), 33/70 (12-13), 8/17 (14-16), 5/11 (17-21), 16/39 (22), 11/27 (23-26). Variant. | white-paper App P, Q, U | upper certificates by C++ replays (up to 1.07 billion nodes), periodic words, sharp constants 82/178/248/318/236/166 | priority unverified | Witnesses and sharpness verified; left-endpoint upper bounds at D<=17 closed by our code; D=22/23 upper certificates NOT replayed (open check: strict-prefix run at 66-69 bits). |
| A3 | 4 | Five-term: beta_5(D)=16/25 for 7<=D<=24 (25 f<=16n+96); at D=25 8 f<=5n+42 and 5/9<=beta_5<=5/8 for D=25,26. Variant. | white-paper App Q, U | positive-prefix certificates, Python and C++ replays, Lean implication | Halbeisen-Halbeisen 2005 credited for the cyclic capacities | Our closure gives 96 at D=7 and words enumeration gives 42, 1,017,956 words, first empty level 103: all match. Cyclic capacities 16 and 15 recomputed exhaustively. |
| A4 | 3 | beta_3(52)<=11/48 (48 f_52<=11n+317): the 3/13 plateau ends at 51; 14/65<=beta_3(D)<=11/48 for 52<=D<=64. | white-paper App P, Q, K | Neon certificate (16,132,384 inequalities) plus a period-65 witness | priority unverified | Witness verified (zero hits through 64, 14 at 65). Upper certificate not rerun here; run a compiled strict-prefix enumerator at D=52. |
| A5 | 3 | Adjacent-ratio results: some fixed j<=64 has liminf r_j/r_{j+1}=0 with upper density >=1/62 (Raghavan input), and j<=4096 with density >=1/4094 and rate exp(-d (log N)^(1/12)) from refereed Kelley-Meka and O'Bryant inputs. Variant of Erdos's ratio question, not #142. | white-paper App L, abstract section 1, App U | paper proof (derived) with Lean implication claimed | 'folklore in spirit', priority unverified | Re-derived by hand: product of 62 (4094) factors, nested level sets; thresholds 65, 513, 4097 recomputed. Cheap check: reread the pigeonhole and the nested-set step; Lean not rerun. |
| A6 | 3 | Formal bridge: three-term maxCard equals Mathlib rothNumberNat at every length; cutoff sandwich and window threshold in Lean; patched candidate-positivity lemmas. | white-paper App D, U | Lean 4.35 declarations with axiom logs | completes our C-0594 (derived) | Not replayed (no Lean in this reader). Check: lake build in lean/ and #print axioms output. |
| A7 | 2 | Relaxations: first SA lift 4N/7 (N>=11), first PSD lift limit 1/2 (separation at 15), round-two linear U(N)<N/2 iff N>=17 with limit <=0.47450945, degree-four Boolean moment limit <0.403162. Variants (relaxation hierarchy). | white-paper abstract, 1, App M, Q | rational certificates and zero-dependency verifiers | Dash 2001 and Burer-Vandenbussche 2006 credited | Arithmetic of every printed limit reproduced; certificates not rerun; one internal error found (App M excess). |
| A8 | 2 | Opposite regime N<=2k: exact table with maximizer counts; earlier 'one deletion' claim retracted. | white-paper 2.5, App N, R | exhaustive checkers (Eshkol and Python) for k<=50 and four controls | Landman-Robertson ex. 2.6 cited for the threshold | Own exhaustive search k=3..8, N<=2k: no mismatch; four control rows reproduced (35,456 subsets). |
| A9 | 2 | Group variants: H_4 four-term max 32 vs (Z/4)^3 36 vs (Z/8)^2 28; H_4 five-term 48 (elementary proof); odd modulus isomorphism; H_5 in [42,44] with a projectively inextendible 42-set. | white-paper App P, U; local-density 7 | exhaustions, parity argument, plane counting, Lean | Elsholtz-Pach and Edel-Landjev credited | Counts, witnesses, the 48 bound and the plane identity reproduced; maxima 32 and 28 not recomputed. |
| A10 | 2 | Log-concavity of the 3-AP-free independence polynomial fails at N=58, 59, 63, 64, 65 (readable in OEIS A334187) and at N=74 (79,166/278/1), tabulated to 92. | white-paper 3.5, 7.2, App Q | two exact counters; top-three tables | pack says the first five are in the published triangle | First five reproduced from the b-file; N=74 beyond the b-file (needs a count). |
| A11 | 1 | Complement-triples variation (N=39: 102..118 over 307 sets), Maker-Breaker thresholds 5/10, saturation citing Csajbok-Nagy, COMB-042 walk ranks. | white-paper App O, P, Q, U | exhaustive searches | prior art cited | Complement table and Maker-Breaker thresholds reproduced exactly; walk not rerun. |

## 5. Claim highlights

The map file has 105 rows (all claims of the three papers that are bounds, exact values, certificates, theorems, Lean or SAT statements, novelty or status statements, or statements about authorship, licence and packaging; the Part I narrative, Appendices A-B, E-H and the Tsotchke repository inventory (App R) were sampled, not row-mapped, because they restate GLM-atlas rows mapped by another reader or contain no mathematical claim). Verdicts: agree 51, disagree 7, error-in-model 1, new-to-us 12, partly 24, unverifiable 10. Decisions: 69 adopted, 36 open with the check named. Finding classes on map rows: concern 2, dilemma 1, error 5, issue 12.

| row | verdict | claim (shortened) | decision |
|---|---|---|---|
| D2PW-M-011 | new-to-us | Opposite-regime table: r_k(N)=N (N<k); N-1 (k<=N<=2k-2, 2k-N maximizers); N=2k-1: N-1 (k odd, 1 maximizer) or N-2 (k=2m, 3m(m+1)/2 maximizers); N=2k:  | adopted |
| D2PW-M-012 | error-in-model | 'The opposite regime has the clean theorem r_k(N)=N-1 for k >= ceil((N+1)/2)'. | open: delete or correct the App I sentence |
| D2PW-M-022 | new-to-us | beta_3(27)=2/7: 7 f_27(n) <= 2n+30 (strict-prefix argument, 79,685 words incl. empty, one survivor at length 62, none at 63); period-28 word attains i | adopted |
| D2PW-M-023 | new-to-us | Two maximizing period-28 orbits at cutoff 27 (words 0000000000000011011000011011 and 0000010001100010000010100101), related by x -> 23x mod 28. | adopted |
| D2PW-M-024 | new-to-us | beta_3(28)=8/29 (29 f_28(n) <= 8n+136; 285,079 words, 3 at length 68); beta_3(29..36)=10/37 (37 f <= 10n+182); beta_3(37..38)=10/39 (39 f <= 10n+214). | adopted |
| D2PW-M-025 | new-to-us | beta_3(D)=3/13 for 39<=D<=51; 13 f_39(n) <= 3n+85; 12 residues mod 52 {0,1,3,7,8,10,18,32,37,38,41,43} avoid every nonzero step; length-41 word attain | adopted |
| D2PW-M-029 | new-to-us | Period-65 weight-14 word {0,3,11,12,16,23,27,28,36,39,41,47,57,63} proves beta_3(D) >= 14/65 for 52<=D<=64; fails at step 65 (14 triples). | adopted |
| D2PW-M-038 | new-to-us | beta_4(22)=16/39: period-78 word with 32 ones legal through 22 (first bad step 23), 39 f_{4,22}(n) <= 16n+236 sharp at n=34 (20 sites). | open: independent strict-prefix run for k=4, D=22 (66-bit hi |
| D2PW-M-039 | new-to-us | beta_4(23..26)=11/27 (27 f_{4,23}(n) <= 11n+166; period-27 word legal through 26, fails at 27 in a prefix of length 82); beta_4(27) open. | open: independent strict-prefix run for k=4, D=23 |
| D2PW-M-042 | new-to-us | beta_5(D)=16/25 for 7<=D<=24: 25 f_{5,D}(n) <= 16n+96; period-25 word 1110110101111011110001001 (16 ones, first bad step 25); constant 96 sharp at n=1 | adopted |
| D2PW-M-043 | new-to-us | beta_5(25): 8 f_{5,25}(n) <= 5n+42 sharp at n=94; 1,017,956 positive-prefix words incl. empty, first empty level 103; period-27 word (weight 15) gives | adopted |
| D2PW-M-048 | disagree | 'worst finite excess max_{r<=18}(SA_R2(r) - r/2) = 1 at r=14' and, with 19-blocks saving 0.3683708, SA_R2(N) < N/2 for every N>=57 (three blocks save  | open: correct the stated excess (3/2 at r=5) and replace the |
| D2PW-M-052 | new-to-us | Positive-density form: for every eps>0 some fixed j in {3..64} has upper density >= 1/62 in {N : r_j/r_{j+1} <= eps}; one index works at every thresho | adopted |
| D2PW-M-064 | new-to-us | Complement triples: at N=7 the ten maximum sets have 0 or 1 triple in the complement; N=39: 307 maximizers, 102..118; N=40: 20 maximizers, 110..113; i | adopted |
| D2PW-M-069 | disagree | Saturation: every outside point is a completion of a pair inside; each pair has at most k-1 completions, so N-s <= (k-1) C(s,2) and s >= c sqrt(N). | open: replace k-1 by C(k,2)(k-2) (3 for k=3) |
| D2PW-M-084 | disagree | Prose register summary and formalisation table use classes outside the ten-class rule: B26 [error] but D02 [weird], D04 [insight], N01 [no-go], M01 [m | open: map each prose label to one of the ten classes |
| D2PW-M-085 | disagree | Constants table row 'Lower bound on c_3 / - / >= ?'. | open: delete the row or fill it |
| D2PW-M-086 | disagree | 'The full register is FINDINGS.tsv (100+ rows)'; 'the 60 portals in PORTALS.csv'; '80-lens index' while the same pack reports 552 findings and AGENTS  | open: generate these counts |
| D2PW-M-091 | disagree | Four-term: exact through D=21; at D=22 'a period-27 word attains 11/27 while the 7/16 upper run gives 11/27 <= beta_4(22) <= 7/16, exact value undeter | open: refresh edition 2.1 or mark it as a dated snapshot |
| D2PW-M-096 | disagree | 'With every step through 27 forbidden the certified interval is 2/7 <= beta_3([27]) <= 384/1321' (width 46/9247); scalar relaxation optimum 25/86 exce | open: add an erratum or update the paper |

## 6. Status changes against our registers

| our register item | status after the delta | evidence |
|---|---|---|
| E142-G-1011 / E142-G-0374 / E142-G-1312 / E142-G-1318 / E142-X-536 | fixed in the atlas pack (beta_3(27)=2/7); still stale in the Astra audit paper and App I | Own strict-prefix run: 7 f_27(n)<=2n+30, 79,685 words, last length 62; witness legal through 27. |
| E142-G-1192 (right end of the plateau unsettled) | fixed: plateau 19-26, then 2/7 at 27, 8/29 at 28, ladder to 51 | App K table; our D27/D28/D29/D37/D39 runs. |
| E142-G-0628 (beta beyond D=18 needs more memory) | fixed by Rust/C++ solvers and the strict-prefix method (exact through 51) | d2pw_checks_v2/run_d39: D39 solved in about 100 s in pure Python with the dominance encoding. |
| E142-G-0035, E142-G-0487 (E1: 14..18 'new certificates') | fixed in the pack: App P/U now say the table is printed to 17 and 18 follows from the period-19 word | WP App P table row 13-18; App U 'Derived count'. |
| E142-G-0049 (E25e OEIS licence CC-BY-NC) | fixed in these papers: CC BY-SA 4.0 with EULA link | grep of the three papers; white-paper/NOTICE item 1. |
| E142-G-1389 (no replication protocol) | partly fixed: build commands, hash manifests, ZIP and verifier (all manifests and ZIP members match) | d2pw_checks_v3 integrity. |
| E142-G-0680 (personal data in a public repository) | not fixed: owner name, ORCID, city in local-density; full name and handle in NOTICE | papers/local-density s1; white-paper/NOTICE. |
| E142-G-0363 / E142-G-0414 / E142-G-1733 (model attribution) | not fixed: lane labels collide, no model IDs, disclosure inconsistent | App S, P, U; HARDENING_LOG. |
| E142-G-1287 (large-D behaviour of beta_k(D)) and E142-G-1291 (r_3(212)) | unchanged: still open, now stated with a longer exact ladder | App K; App Q errata. |
| E142-G-0013 / E142-G-0001 / E142-G-0100 (Raghavan printed errors) | acknowledged in the Astra audit paper (criticism of Thm 4.9); no repair | AA s5. |
| E142-G-0629 (Lean patch not accepted upstream) | unchanged: patch is a proposal in lean/ | App D 7. |
| E142-X-427 (who wrote ERDOS_142.md) | unchanged | Part I header lists the file as prior work. |

## 7. Errors, stale statements and overclaims (all kept as gap rows)

- WP 8.1: 'each pair has at most k-1 completions' false for k=3 (3 completions); contradicts App O.
- WP App M item 3: max excess is 3/2 (r=5), not 1; the 3 x 19 + 5 step fails at N=62 although the N>=57 conclusion survives.
- WP App I: false 'clean theorem' for the opposite regime and a stale cutoff-27 interval left after corrections elsewhere.
- Stale four-term cutoff-22 bracket (7/16) in WP App P and in the local-density paper; stale cutoff-27 bracket in the Astra audit paper.
- WP 10.4: 22 + 7 fenced files do not make the 33 scanned.
- WP 12 and App D: finding classes outside the ten-class rule; placeholder row in 5.2; stale register sizes in 11-12.
- Provenance: AI disclosure inconsistent between HARDENING_LOG and header; no model IDs; lane labels collide; Astra paper brands our report 'Opus'.
- Privacy: owner identifiers in LD front matter and NOTICE; local drive paths in README and LD INDEX.

Gap rows: 53 (classes: blindspot 2, concern 6, conflict 1, dilemma 1, error 7, gap 10, hole 4, issue 19, problem 3; status: accepted 7, fixed 5, open 41). Conflict rows: 12. Null searches: 9. Improvement findings for the repository campaign: 36 (D2PW_imp.csv).

## 8. The team's own open issues

The pack states its limits honestly: no human checked every argument; #142 is open; D=52 exact value open; r_3/r_65 depends on an unrefereed preprint; Lee-Yang fit is finite; annealer misses N=36,37; priority of nearly every finite result is unverified. These are carried as gap rows with their appendix ids (ABDY1, ABDY2, ACMP1, APFX2 and the errata rows) in `origin`.

## 9. Process and meta notes

- Correlated verification: the pack's "independent" replays (Astra, Neon, Grok) use the same strict-positive-prefix lemma; our enumerator also uses it (proved by Appendix Q and re-read by us; restated in the header of d2pw_checks_v2.py) with a different state encoding, so agreement tests code, not the lemma. The lemma is proved in prose only (improvement row).
- Not rerun (too large or no toolchain): D=52 upper certificate, k=4 D=22/23 upper certificates, SA/Lasserre certificates, every Lean declaration, SAT proofs, COMB-042. These stay `unverifiable` or `partly` on the map.
- The Raff-Zeilberger table range was not re-read: today's PDF text has no table (image); our ledger C-1183 was used.
- The papers name no model other than GLM 5.3 (OpenCode Go), Astra 6.2, Opus 5.5 (via Antigravity), Fable 5.2 (charter only), Neon 4, MiniMax (M3.1-Flash vs 3.1 Pro) and Grok; no DeepSeek or other open-weight lane appears in these three folders.
- The pack does not cite, license or reuse our files, except the Astra audit paper, which links our report and calls it an "Opus research dossier" (provenance and branding row).
- Privacy: owner identifiers seen in the papers are not copied into any file written here.
- Clock: 2026-12-01 11:15 PT; check logs were produced today by the scripts above.
