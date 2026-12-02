AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, reader "grok-seat-tsotchke-google", file prefix D2GS), 2026-12-01 PT. The delta update is coordinated by claude-opus-5-5 (triage, verification, merging, report, QA) with claude-sonnet-5-5 readers; the first edition (2026-11-30 10:33 PT) was written by claude-fable-5-2 sessions. Read-only against all other teams' files; nothing of theirs was run, edited or moved.

# X2 - Delta reader: Grok seat files, Tsotchke material, Google-AI lane

Public name of the dossier: "Erdos #142 Research Dossier" (many AI systems contributed; the dossier is not the work of one model).

## 1. Scope, cut-off and method

- Delta = commits between BASE d987d4dc2e (last commit before our snapshots) and CUT ee93511a59 (2026-12-01 10:19 PT). Files changed after CUT were read at CUT with `git show` / `git archive` (read-only). Work after CUT is out of scope; the working tree at 11:2x PT already shows more commits, which I did not read.
- Scope: seats/grok*.md and seats/grok-*.tsv; grok-dossier/tsotchke-lab and TSOTCHKE_MAP.md; tsotchke/ and tsotchke_repos.py; seats/astra-tsotchke-catalog.tsv; lab/tsotchke_fit; google-ai-search/; grok-dossier/google-ai-verify; the root file "Google AI Search Ideas.txt" (graded as claims, not facts). Everything in scope is new in the delta except the root file (0 bytes at BASE, 373,523 bytes at CUT).
- Clock: all times Pacific; read from the system clock (this run started 10:36 PT; this note was generated at 2026-12-01 11:19 PT).
- Evidence order followed: primary source read today > own exact recomputation from own code (listed in section 5) > the other seat's file (a lead). Agreement between AI seats is not treated as confirmation.
- Map coverage: 521 rows in D2GS_map.csv. One row each: every Grok finding row in scope (GR72-GR96 from seats/grok-audit.md, the 34 rows of grok-google-ai-findings.tsv, the 47 rows of grok-tsotchke-findings.tsv), all 53 rows of grok-results-ledger.tsv, GC01-GC11, the 15 consolidated errata, the corrections file (header and the items that bear on numbers), the round-7 items, all 31 FIDELITY rows, selected google-ai-search rows (GA, README, DIGEST, IDEAS, crosswalk), every Tsotchke experiment table (SA, Moonlab, QAOA, games, groups, saturation, log-concavity), the Astra catalog, the REPO_MAP statements and the maximal-set spectrum. All 235 rows of grok-google-ai-claims.tsv are covered compactly (GAC001-GAC235): 23 confirmed by own computation or derivation, 6 with an own correction, 95 graded as standard facts not re-derived, 30 speculative (not evaluated), 16 with no source located, 65 resting on Grok's primary-source or box-script verdict that I did not re-run. Not mapped row by row: the 27 README copies in tsotchke/readmes (one licence row), the raw `results/*.out` files beyond those quoted, MARKERS.tsv, URLS.tsv and INDEX.md (statistics only), grok-audit-manifest.tsv (header only).

## 2. What "Tsotchke" and "Eshkol" are, and how they bear on #142

- **Tsotchke** is the name of a third-party GitHub account (17 public repositories; rosette-wire is a fork) and of the organisation Tsotchke-Corporation (10 public repositories; quantum-quake and OBLITERATUS are forks); Grok adds 3 collaborator repositories (GR168). I confirmed the 17+10 and the fork flags, ids and default branches of all 27 against the GitHub API today (0 mismatches against seats/astra-tsotchke-catalog.tsv). The repositories are general software (a Lisp-like language, quantum simulators, RNGs, ML demos, a game, packaging taps, product repos). None of them contains mathematics about arithmetic progressions.
- **Eshkol** (tsotchke/eshkol, MIT, release v1.3.6-evolve of 2026-10-19 exists on GitHub) is a Scheme-based language compiled through LLVM with exact bignum and rational arithmetic and native automatic differentiation. I ran a two-line probe of my own on the locally installed v1.3.6-evolve: `(expt 2 100)` and a product of two 30-digit integers come back exact and `(/ 1 3)` is the rational 1/3. **Moonlab** is a C quantum-circuit and annealing simulator (up to 32 qubits); **Rosette Wire** is a Common Lisp protocol for computations with receipts and registered verifiers.
- **Bearing on #142:** none of these tools proves, bounds or computes r_k(N) beyond what classical code already does. What the Grok seat used them for: (a) a second exact-arithmetic toolchain (Eshkol) and a receipt layer (Rosette) to re-check Sherali-Adams dual certificates and counts; (b) Moonlab's annealer and an Eshkol QAOA as validations on tiny instances (N<=10) that reproduce r_3 and the optimum counts with no advantage; (c) an Astra catalog and fit matrix ranking repositories by fit. Every mathematical statement derived in this round is a finite computation or a statement about a relaxation or a variant.

**Is the Eshkol check independent of the generator?** Of the LP generator and its rounding: yes. The verifier recomputes the bound exactly from integer weights and tags, and the tools that produced the weights (HiGHS, Grok's rounding) are not trusted. Of the specification and the author: no. The row families (atom, ap0, ap2 kinds 0-3), the "y_T = 0 on 3-APs" rule and the residual-absorption rule were taken from Neon's verifier, and fill_header.py copies the rhs, slack and upper values from the Eshkol output line into the certificate header, so the "match #t" printed by the Eshkol run is circular; only Neon's recomputation (and mine) tests it. I therefore wrote a third verifier from the definition and derived the soundness argument myself (section 5, check C1).

## 3. Delta inventory (generated from git at CUT)

| Group | Files | Bytes | Status |
|---|---:|---:|---|
| tsotchke/readmes (27 third-party README copies) | 27 | 506,075 | 27 added |
| seats/grok*.md and seats/grok-*.tsv (Grok seat reports, ledgers, findings) | 14 | 402,548 | 14 added |
| Google AI Search Ideas.txt (root dump; 0 bytes at BASE) | 1 | 373,523 | 1 modified |
| tsotchke-lab/sa_r2 (LP generator, 8 certificates) | 10 | 349,473 | 10 added |
| google-ai-search/ (Google AI lane mine) | 9 | 219,010 | 9 added |
| lab/tsotchke_fit (annealer baseline, seed controls, maximal-set spectrum) | 11 | 84,390 | 11 added |
| tsotchke/ tables, map, scripts and tsotchke_repos.py | 6 | 29,211 | 6 added |
| tsotchke-lab/eshkol (Eshkol checkers, certificate glue, data) | 12 | 26,593 | 12 added |
| grok-dossier/TSOTCHKE_MAP.md (map and experiments) | 1 | 25,984 | 1 added |
| grok-dossier/google-ai-verify (scripts and outputs) | 10 | 23,709 | 10 added |
| tsotchke-lab/results (raw outputs) | 27 | 23,111 | 27 added |
| seats/astra-tsotchke-catalog.tsv (Astra catalog of the Tsotchke repositories) | 1 | 20,081 | 1 added |
| tsotchke-lab/moonlab (annealer, Lean, README) | 4 | 17,118 | 4 added |
| tsotchke-lab/c and py (counters, games, MILP, groups) | 11 | 12,147 | 11 added |
| tsotchke-lab/rosette (receipts) | 11 | 8,728 | 11 added |
| tsotchke-lab/README.md | 1 | 4,638 | 1 added |
| Total | 156 | 2,126,339 | 0 deleted |

Counts, sizes and statuses are computed from `git diff --name-status BASE..CUT` and `git ls-tree -l CUT` for the scope paths. Largest single items: the three largest README copies (moonlab.md 66,339 B, gpt2-basic.md 67,075 B, eshkol.md 67,368 B), the 8 certificates (27,786 to 57,494 B each), grok-audit-manifest.tsv (162,664 B, a per-file hash snapshot of the e403bc5 tree) and the dump (373,523 B).

## 4. Advances presented by the team (tested, not assumed)

The owner's remark that the teams advanced #142 "quite a bit" is tested here for this scope only. Result: **nothing in scope changes an asymptotic formula, an order of magnitude or a bound on r_k(N) for any k>=3.** Every item is a finite computation, a variant (relaxation, bounded differences, group controls), a correction of earlier text or tooling; the seat files say so themselves ("relaxation statement only", "nothing new about r_3"). Importance 1-5 (5 = changes our frontier tables or bottom line).

| ID | Statement (variant named) | Where | Evidence given | Novelty claimed | Cheap independent check | Imp. |
|---|---|---|---|---|---|---:|
| D2GS-A01 | **variant (linear relaxation).** Round-2 Sherali-Adams LP on the 3-AP hypergraph of [0,N) (variables y_S for |S|<=3, y=0 on 3-APs, 0<=y<=1, rows: products of <=3 literals on triples and (2-x_a-x_b-x_c) times two literals): certified U(N)<=rational with U(N)<N/2 for N=17,20..26; with subadditivity lim U(N)/N <= 123372457/260000000 = 0.47450945; U(N)<N/2 for every N>=17, threshold exactly 17. | grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N{17,20..26}.json; seats/grok-tsotchke-findings.tsv GR171, GR172, GR203 | Integer dual certificates (denominator 10^7) checked by an Eshkol program and by Neon's Python verifier on the same file; README lists SHA-256 of all eight | no | Done here: own exact verifier (all eight pass, hashes match) and own LP; cheap next step: brute-force validity of every row family on 3-AP-free sets of [0,N), N<=12 | 2 |
| D2GS-A02 | **tooling (second toolchain).** Replay of the SA certificates in Eshkol (exact bignum/rational Scheme dialect) and Rosette Wire receipts: a receipt passes only if two verifiers give the same exact numerator; a mutant N=17 certificate is refused. | grok-dossier/tsotchke-lab/eshkol/, rosette/; TSOTCHKE_MAP.md section 2.1-2.2; GR170 | check_grok_cert.py runs Eshkol and Neon's verifier; test_check_grok_cert.py has corruption controls | no | Independent of the generator, not of the specification; own third verifier agrees. Run test_check_grok_cert.py with the installed eshkol-run (not done: other team's code) | 2 |
| D2GS-A03 | **finite computation.** Top-index log-concavity c_{r-1}^2 >= c_r c_{r-2} of the independence polynomial of 3-AP-free subsets of [N] fails exactly at N=58,59,63,64,65,74 among 58<=N<=86 (85 passes), including steps at 71,82,84 that pass; coefficients for N>=71 beyond OEIS A334187 (n<=70). | grok-dossier/tsotchke-lab/c/apfree_count.c, results/c_lc_*.out; TSOTCHKE_MAP.md 2.4; GR173, GR191, GR193, GR197 | C counter, Eshkol counter (N<=65), Neon's two C++ counters (58..69) and OpenMP counter (70..86) | yes | Done for N=58,59,60,63,64 with own pruned DFS (exact match); N=74 and 65..86 remain (heavier) | 2 |
| D2GS-A04 | **finite computation.** For every n<=40 the sizes of inclusion-maximal 3-AP-free subsets of {0..n-1} form an integer interval; at n=40 there are 364,507 maximal sets among 27,893,419 3-AP-free subsets, with size histogram 572,5236,84982,175248,84947,12644,858,20 for sizes 8..15. | lab/tsotchke_fit/saturation.md, maximal_spectrum.tsv (169 rows), two C++ programs | Two enumerations agree; extreme columns agree with A051013 and A262347; priority stated unverified | no | Done: own enumeration reproduces all 169 rows and the SHA-256; OEIS searches for s_3(n) and for the total-count sequence returned no results | 2 |
| D2GS-A05 | **correction of a lead (construction level).** Rounding the optimal Behrend dimension d*=sqrt(2 ln N/ln 2) to an integer costs at most about 0.102/sqrt(ln N) in log size, so no bounded log-periodic ripple psi(sqrt(log N)) arises from dimension rounding; exact: g(d*+delta)-g(d*)=ln2*delta^2/(d*+delta). | seats/grok-google-ai-findings.tsv GR97, GR98; grok-dossier/google-ai-verify (v2/v3) | Calculus plus numeric table (1.0205 at 1e10, 1.0065 at 1e100, 1.0002 at 1e100000) | yes | Done: identity, constants and exact worst case recomputed; the '<=' is asymptotic (exact worst case ln2/(4(d*-1/2)) is 6.5 percent larger at 1e10). Says nothing about whether r_3 has a limit (T4 open) | 3 |
| D2GS-A06 | **variant (bounded differences).** For 13<=D<=38, beta_3([D]) = max over P>D of cap_3(Z_P)/P (OEIS A304884), with D=12 the exception (56/177 > 6/19). | seats/grok-google-ai-findings.tsv GR124; seats/grok-claims.md GC01 | Replay of the exact ladder (C and Python) against A304884 | no | Done: with the A304884 b-file the identity holds for every D=13..38 and also gives 3/13 for D=39..51; larger P excluded via cap_3(Z_P)/P <= beta_3(floor(P/2)-1) <= 3/13 for P>=80 (certified beta_3(39)=3/13; a lifted set avoids every step except possibly P/2) | 3 |
| D2GS-A07 | **derived remark (variant: ratio question).** r_3(N)/r_m(N) -> 0 for every m>=65 (Raghavan preprint), m>=513 (Bloom-Sisask preprint), m>=4097 (Kelley-Meka); hence some j in 3..64 has liminf r_j(N)/r_{j+1}(N) = 0. Not an answer for any fixed k. | seats/grok-results-ledger.tsv L03; seats/grok-round7-report.md item 4; GR128 | Two-line combination with the Rankin/O'Bryant exponent 1/ceil(log2 m); draft email to the experts not sent | no | Done: thresholds 65/513/4097 and the telescoping argument re-derived; same statement already in our ledger (E142-C-0235, from FRONTIER.md B028) | 2 |
| D2GS-A08 | **certificate infrastructure (finite upper bounds).** All 312 nontrivial UNSAT certificates for r_k(N) upper bounds (k=3, N<=77; k=4, N<=67; k=5, N<=102; k=6, N<=80) re-checked by drat-trim to LRAT and then cake_lpr (CakeML, verified in HOL4); CNF and DRUP hashes match the archived rows. | seats/grok-tsotchke-findings.tsv GR206 (grok-dossier/lab/verified_sat, outside this reader's file scope) | results.jsonl with 312 VERIFIED rows; trusted base: CNF encoding and the Python lower-bound witnesses | no | Replay one or two rows through cake_lpr; encode-check against our independent branch-and-bound values (closes our blindspot E142-G-1632 and gap E142-G-1316 if it holds) | 4 |
| D2GS-A09 | **formal (statement bridge).** Kernel-checked proofs (axioms propext, Classical.choice, Quot.sound only) for two quarantined sorries of the Opus Lean drafts: block gluing step A3 of FV142BridgeA and FV142V.three_noPowerLaw via Mathlib's Roth and Behrend theorems; with A3, bridge (a) reassembles without sorryAx. | seats/grok-tsotchke-findings.tsv GR204; grok-dossier/lean-ci/proofs (outside this reader's file scope) | CI compile requires 0 sorries; HANDOFF.md asks the owner lane to paste the proofs | no | Rebuild grok-dossier/lean-ci/proofs with Lean 4.33.1 and print axioms (needs Mathlib toolchain; not done here); then update our E142-C-0614 and the lean_drafts status | 4 |
| D2GS-A10 | **variant (bounded differences, k=4).** beta_4([22]) <= 13/31 (GR205) then <= 18/43 (GR210), bracket [11/27, 18/43]; both superseded in main by the exact value 16/39 (Astra, lab/cutoff22-future). | seats/grok-tsotchke-findings.tsv GR205, GR210; AGENTS.md at CUT | Three agreeing checkers per bound (grok_prefix, Neon check_upper_flat, verify_dump) | no | Not re-run; superseded. Use the exact 16/39 from the lab/cutoff22-future reader | 3 |
| D2GS-A11 | **variant (group 4-AP control).** Maximum 4-AP-free sets (x,xg,xg^2,xg^3 distinct) in groups of order 64: H(Z_4)=32, Z_4^3=36, Z_8^2=28, Z_2^2xZ_16=32, Z_2xZ_4xZ_8=32 (optimal), Z_64>=24; so 'nilpotent harder than abelian' depends on the abelian control. | grok-dossier/tsotchke-lab/py/group_4ap.py, results/py_group_4ap.out; GR178 | HiGHS MILP, group tables written from scratch | no | Independent MILP/SAT for Z_8^2 (cheap) | 2 |
| D2GS-A12 | **finite computation (new sequence candidate).** Klein-bottle Roth function (reflected midpoint a+c+2b=2N+2, distinct a,b,c) for N=1..25: 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,8,8,8,9,9,10. | seats/grok-google-ai-findings.tsv GR107 | Exhaustive enumeration (verify v2); novelty unsearched in the file | no | Done: own exhaustive search reproduces all 25 terms (convention matters: N=4 gives 3 vs 2); OEIS search returned no results (2026-12-01) | 1 |
| D2GS-A13 | **prior-art corrections.** Novelty statements across the atlas are wrong or unverified: beta_3(13..17), beta_4(7..8), beta_6(1..4) in Raff-Zeilberger 2009; I_3 in A051013 (n<=80); cap_3(Z_n) in A304884 (n<=79); max-set counts in A262347 (n<=140); Theta(sqrt N) saturation is Csajbok-Nagy; Bloom-Sisask 1/9 is an arXiv note with no journal reference; 5/41 is a remark inside it. | seats/grok-state-of-atlas.md E01-E15; GR119-GR123, GR181, GR187, GR188 | OEIS b-files, arXiv pages, Crossref | no | Done for the OEIS ranges (b-files fetched today), the arXiv 2309.02353 remark and abs page, and Crossref for DEGS and Elkin | 3 |
| D2GS-A14 | **error catalogue of the Google AI dump.** The Google AI session contains 86 wrong and 8 misattributed claims out of 235 (r_3(100)=30 vs 27; 'nobody knows r_3(150)' vs 35; k=4 Rankin exponent 1/3 vs 1/2; base-2 constant 2.667 used in natural-log formulas giving the 4.7e22 crossover; 'Kushal' Raghavan; set with the AP 2,11,20; and others). | seats/grok-google-ai-claims.tsv (235 rows), seats/grok-google-ai-study.md | Primary sources and box scripts per row | no | Done by own computation or derivation for the rows counted in section 1, by standard-fact reading for the next group; the remainder rests on Grok's source fetches | 2 |

## 5. Own checks (this reader's exact computations; scripts in reconciled/tools/d2gs, log in d2gs_run_log.txt)

| # | Claim checked | Method (own code) | Result |
|---|---|---|---|
| C1 | SA round-2 certificates N=17,20-26 (GR171, GR203) | exact integer verifier written from the relaxation's definition; SHA-256 of the eight blobs | all eight give identical rhs, slack and upper bound to the headers; N=26: 1023 terms, rhs 123372272, slack 185, upper 123372457/10^7, per site 9490189/20000000 = 0.47450945; hashes equal the README list |
| C2 | LP values and closure (GR172) | own LP of the relaxation (HiGHS via scipy), own DP over blocks | LP(3)=2, LP(16)=8.0 exactly N/2, LP(17)=8.2863237258, LP(18)=8.7076404; closure U(N)<N/2 for 17<=N<=199 with min slack 0.2137 at N=17 (floats, numerical) |
| C3 | Maximal-set spectrum ASPEC1 | exhaustive DFS over all 3-AP-free subsets of [0,n), n<=40, maximality by blocked-site mask | all 169 rows and the integer-interval property reproduced; n=40: 27,893,419 subsets, 364,507 maximal; max-set counts equal A262347 and minima equal Grok's MILP s_3(n) for n<=40 |
| C4 | Top coefficients of the independence polynomial (GR173) | own pruned DFS with the A003002 table | N=58 (34226,187,2), 59 (85112,500,4), 60 (200848,1535,6), 63 (33485,162,2), 64 (86719,408,4): exact match; N=74 timed out at 7 minutes (not reproduced) |
| C5 | Maker-Breaker 3-AP thresholds (GC09) | exhaustive minimax N=3..13 | Maker first wins iff N>=5, second iff N>=10 |
| C6 | Klein-bottle sequence (GR107) | exhaustive search, distinct-triple convention, N<=25; OEIS search | 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,8,8,8,9,9,10 reproduced; other convention differs (N=4: 3 vs 2); OEIS: no results |
| C7 | beta_3 observation (GR124), A304884 data | b-file arithmetic | holds for D=13..38 (and gives 3/13 for 39..51); D=12 exception; max cap_3(Z_P)/P over 20<=P<=79 is 8/27 at P=27 (GR90) |
| C8 | Constants and crossovers (GR101, GR99, GR128) | arithmetic | 2*sqrt(ln(24/7))=2.220039, 2*sqrt(log2(24/7))=2.66654, 2*sqrt(ln(250/73))=2.219010; crossovers 10^17.68, 10^15.71, 10^22.68 (2.667 read as natural); ratio-remark thresholds 65, 513, 4097 |
| C9 | Opposite regime (GR184, GA12) | brute-force hitting set, N=3..14, k=3..N+2 | blanket r_k(N)=N-1 for k>=ceil((N+1)/2) fails at (7,4) (r=5) and (11,6) (r=9); corrected rule holds throughout |
| C10 | Optimum structure (GR108, GAC115-119) | enumeration of optimal sets | unique optima at N=1,2,5,14,30 (also 41); counts 220, 232, 106 at N=19, 23, 29; N=30 and N=41 optima palindromic and Klein-bottle-free; 'every optimum from 2 to 29 contains 1 and 2' false |
| C11 | Dump and citations | file statistics; Crossref; arXiv; curl | 368,978 characters, 3,643 lines, 30 unique URLs; DEGS and Elkin DOIs resolve as cited; arXiv 2309.02353 contains the 5/41 remark and has no journal reference; our two dead links 404 and arXiv 2610.00151 is unrelated (GR86, GR89 confirmed) |

SHA-256 prefixes of the check files (full files are in reconciled/tools/d2gs):

| File | SHA-256 (first 16 hex) |
|---|---|
| tools/d2gs/d2gs_checks_misc.py | b45ec6fbb5bc38ab... |
| tools/d2gs/d2gs_my_kb.py | 9f0b7d9adcfc13cd... |
| tools/d2gs/d2gs_my_maxspec.cpp | 822847fe720714f0... |
| tools/d2gs/d2gs_my_mb.cpp | 0e61b726c1b12898... |
| tools/d2gs/d2gs_my_opp.py | 62f56a60b2ef88d5... |
| tools/d2gs/d2gs_my_opt_sets.py | f11445ff23a0f01b... |
| tools/d2gs/d2gs_my_sa2_closure.py | 153ff52d36f50661... |
| tools/d2gs/d2gs_my_sa2_dp.py | ad501b24174450ae... |
| tools/d2gs/d2gs_my_sa2_lp.py | 49a2eaa03551ded0... |
| tools/d2gs/d2gs_my_sa2_verify.py | cf2b67abb0cc77d0... |
| tools/d2gs/d2gs_my_topcoef.cpp | f6596aaea2378e02... |
| tools/d2gs/d2gs_run_log.txt | 7f6d813b3e0574f2... |

## 6. Claim highlights (521 map rows; verdicts: agree 299, disagree 12, error-in-model 1, partly 64, unverifiable 145)

- **Confirmed by recomputation:** all eight SA certificates; the 169-row maximal-set spectrum; the log-concavity failures at N=58,59,63,64 (N=60 passes); Maker-Breaker thresholds; the Klein-bottle sequence to N=25; the A304884 characterisation of beta_3 for D=13..38; GR101 crossovers; GR97's identity; the ratio-remark thresholds; the optimum counts and the corrected opposite-regime rule.
- **Corrections to the team's text:** (a) GR97's '<= 0.102/sqrt(ln N)' is asymptotic; the exact worst case ln2/(4(d*-1/2)) is 6.5 percent larger at N=1e10 (refutation unaffected). (b) GAC048 '>2,500 progressions at N=100' is false (2450). (c) seats/grok-state-of-atlas.md E12 and the corrections file C18 print the same 16-digit string 5,559,060,566,555,523 as the 'wrong' and the 'right' value (27^11 = 5559060566555523). (d) The corrections file says C1-C19 are applied, but README, DIGEST, IDEAS and FINDINGS in google-ai-search still carry the corrected errors (section 8). (e) REPO_MAP's '19 of 21, misses N=36 and N=37' is a single-seed result; the lane's own seed controls show 80 of 84 exact, misses at N=30 and N=36, and N=37 exact in 4 of 4 trials (I re-checked all 84 stored witnesses: valid).
- **Status of priority claims:** the seat marks priority 'unverified' for the SA bounds, the log-concavity rows beyond 70 and the spectrum. My OEIS searches (2026-12-01 10:47 PT) for the Klein-bottle sequence, s_3(n) and the maximal-set count sequence all returned no results; that makes novelty to OEIS plausible but is not a literature search.
- **Items that touch our own dossier:** GR86 (tag 'hexagon:2610.00151v1') and GR89 (two 404 links) are real defects of our first edition (confirmed today); GR214 is a handoff addressed to us (section 7); GR204 and GR206 claim to complete things our dossier lists as open (section 4, A08 and A09, not verified here).

## 7. Status changes against our registers (94 gaps, 95 conflicts, 93 claims)

| Register row | What it says | Status after the delta | Evidence |
|---|---|---|---|
| E142-G-1713 (blindspot) Grok seat not inventoried | no X_* inventory covers the Grok seat | partly fixed: seat files, Tsotchke lab and Google-AI lane are inventoried here (D2GS_map.csv); the rest of grok-dossier (papers, lean-ci, lab, pages) belongs to other readers | this note |
| E142-G-1715 (blindspot) uninventoried lanes and AI manuscripts | | partly fixed: Tsotchke and Google-AI lanes now read; DeepSeek: no research artefact in the repository (git grep at CUT) | D2GS_nulls.csv N-004 |
| E142-G-1632 (blindspot) Grok seat lab may hold DRUP certificates | | evidence of existence and of a stronger checker (cake_lpr 312/312, GR206); not replayed by us | GR206 |
| E142-G-1316, E142-G-1283, E142-G-1305 (certificates for exact r_k values; A003003-A003005; certified pipeline) | no independent certificates | partly addressed by GR206 for k=3 N<=77, k=4 N<=67, k=5 N<=102, k=6 N<=80; our B&B values to N=152 and OEIS to 211 are not covered beyond those ranges | GR206 |
| E142-G-0060, 0061, 0427, 0428, 0429 (errors in Grok GR16, GR17, GR15, GR48 and the plan-mode counts) | | unchanged: the rows GR15-GR17 and GR48 are byte-identical to their text at the merge commit 6bece1f (only GR54 changed in the delta) | diff of FINDINGS.tsv 6bece1f vs CUT |
| E142-G-0037 (E4 Salem-Spencer limit set) | misdescribed | Grok reports its residual lines fixed (C19, E15); ATLAS.md not read by us | seats/grok-corrections-for-google-ai-lane.md |
| E142-G-0306 (attribution rests on commit messages) | | unchanged; GR214 adds a second disagreement (section 8) | git log; GR214 |
| E142-G-0084 (SA2=2N/3 claim false) | | consistent with the delta: own LP round-2 values are 4 at N=5 and 7 (not 3.33, 4.67) and 8.0 at N=16 | D2GS check C2 |
| E142-G-1333 (no known SA/SoS degree lower bound for r_3=o(N)) | | unchanged for the asymptotic; finite data added: round-2 LP stays above N/2 through N=16 and below from 17 | GR172 |
| E142-G-1592 (GR52, k>=65 separation) | | derived and written up (GR128, R3_RJ_REMARK.md); same statement as our B028/C17; depends on unrefereed Raghavan | GR128 |
| E142-X-548 (status label for Raghavan inside the corpus) | equivocation | still an equivocation; GR187 re-states that 1/9 is a preprint and Kelley-Meka 1/12 is the refereed bound | GR187 |
| E142-X-456, 457, 535, 555 | | no change observed in scope | |
| Our first-edition defects found by Grok (GR86, GR89) | not in our registers | added as D2GS gaps (open); confirmed true today | D2GS_gaps.csv |

New conflicts recorded: 26 rows in D2GS_conflicts.csv (equivocation 2, open 6, resolved 16, source-dependent 2).

## 8. Errors and overclaims found

1. google-ai-search/README.md baseline: "EHPS 2024 constant 2.667; 555tery constant 2.219010" mixes base 2 and natural log (the trap its own FIDELITY row 27 explains).
2. google-ai-search/DIGEST.md: still lists "Order of magnitude unknown" as a dump error (the order of magnitude of r_3 is unknown; FIDELITY row 2 and our report agree); counts four testable leads after one was refuted; says GA01-GA21 although GA01-GA24 exist; keeps beta_3(27) in an open interval.
3. google-ai-search/IDEAS.md sections E and G, FINDINGS.tsv GA12: the theorem r_k(N)=N-1 for k>=ceil((N+1)/2) is false (r_4(7)=5, r_6(11)=9); GA12 is marked fixed; GA15 (open) contradicts GA21 (fixed) on beta_3(27); GA11 and GA12 use evidence labels in the class column.
4. grok-dossier/TSOTCHKE_MAP.md is stale against its own lab (N=26 'did not finish', best bound N=25, N=83 running).
5. Erratum E12 / correction C18 are unreadable (identical strings); GR97 bound asymptotic; GAC048 numeric slip; google-ai-verify README disagrees with the study about which script does what.
6. "Corrections C1-C19 applied" is not uniformly true (items 1-3).
7. Overclaim risk: "independent" Eshkol check (section 2); the SA limits 0.47450945 are statements about a linear relaxation of the problem (a variant), where r_3(N)/N itself tends to 0; they must not sit beside r_k upper bounds in any frontier table.
8. Provenance and attribution: our site credit (Neon 4 "through Antigravity") and Grok's contributors file (Antigravity is the Opus seat's platform) disagree; commit authorship is the owner's account for every model, so neither is provable; DeepSeek has no research artefact in the repository (null search).
9. Licensing: tsotchke/readmes holds full copies of 27 third-party READMEs inside a repository relicensed Apache-2.0; they include AGPL-3.0 (OBLITERATUS), a proprietary Tsotchke Corporation licence (SolanaQuantumFlux), a GPLv2 base (quantum-quake) and READMEs with no stated licence; NOTICE says each keeps its licence, which does not itself grant redistribution. Our own files: NOTICE says AI agent seats worked on the owner's behalf; our notes, reports and site are not separately identified or credited as third-party or Claude-lane material.
10. Privacy: the owner's full name and handle and a third party's e-mail address (from an arXiv page) sit in public files (round-7 report, audit report, README of the Google-AI folder, GR214). Not copied here ("the repository owner"). TSOTCHKE_MAP.md and the lab README embed local drive letters and install paths.
11. Correlated verification pattern: the Eshkol/Neon pair shares a specification and an author's reading of it; the "three independent implementations" of the log-concavity rows (C, Eshkol, Neon C++) share the problem statement and the A003002 pruning idea; mine adds a fourth but also shares the problem statement.

## 9. The team's own open issues, errata and limits (kept)

All 174 rows of D2GS_gaps.csv keep the team's own IDs in the origin column (GR72-GR130, GR168-GR214, GA01-GA24, plus the gaps listed in TSOTCHKE_MAP section 3, the round-7 report and the state-of-atlas). Counts by class: blindspot 11, bug 2, concern 13, conflict 7, dilemma 1, error 43, gap 26, hole 3, issue 51, problem 17; by status: accepted 7, fixed 20, open 144, refuted 3. The gaps the team itself calls open and that matter most: r_3(212) in {43,44}; Lean checker for the SA certificates; beta_3 to r_3 bridge with explicit rates; Mathlib Lean drafts (18 sorries at the time); second implementation for log-concavity rows beyond 86; k=5 positional games for n>=20; Z_64 control; beta_4(22) brackets (superseded by the exact value in main).

## 10. Process and meta notes

- The Grok seat declares its own biases (recency, auditor, tool, single session) and nearly everything in its files comes from one session per round. Its habit of putting a handoff row for every defect it finds in other lanes, and of correcting its own rows (OP01, AGRD1, E24), is good practice; the weak spots are staleness of long-lived text (TSOTCHKE_MAP, README tables) and a count-of-agreement style that can overstate independence.
- This reader's limits: no Lean rebuild, no cake_lpr replay, no run of any other team's code (including the Eshkol programs of the seat), no fetch of erdosproblems.com or x.com; N=74 and N>=65 log-concavity rows not recomputed; the 3 collaborator repositories and 24 of the 27 README copies not read beyond licence lines.
- Counts at a glance: map 521, gaps 174, conflicts 26, nulls 11, improvement rows 30 (high 3, medium 10, low 17).

Files written (project-relative): research_notes/Erdos 142 Opus research dossier/X2_grok-seat-tsotchke-google.md; reconciled/D2GS_map.csv, D2GS_gaps.csv, D2GS_conflicts.csv, D2GS_nulls.csv, D2GS_imp.csv; reconciled/tools/d2gs/ (11 check scripts and d2gs_run_log.txt). Master copies are kept in the lane scratch area.
