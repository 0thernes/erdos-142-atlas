AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, reader "registers-findings", prefix D2RF; triage and merging run under claude-opus-5-5, the first edition under claude-fable-5-2), 2026-12-01 11:08 PT.

# X2 - Delta reader: the GLM atlas registers (FINDINGS, CONFLICTS, MERGE_LOG, PROVENANCE)

Scope: `FINDINGS.tsv`, `seats/CONFLICTS.tsv`, `seats/MERGE_LOG.md`, `seats/PROVENANCE.md` between BASE = d987d4dc2e (2026-11-30 00:23 PT) and CUT = ee93511a59 (2026-12-01 10:19 PT). Read-only on every other team's file; nothing of theirs was run. Everything the registers say is another model's file (unreviewed) until checked; agreement between the teams is not counted as confirmation. Claims about bounded differences, cyclic groups, relaxations, finite N and Lean bridges are variants, never progress on #142 itself.

## 1. Delta inventory

| File | Change | Bytes BASE -> CUT | Content |
|---|---|---|---|
| `FINDINGS.tsv` | modified | 19,745 -> 227,591 | rows 181 -> 552: 371 added, 2 changed (C13 licence, X21 licence decision), 0 removed, no duplicate ids |
| `seats/CONFLICTS.tsv` | modified | 1,631 -> 13,142 | 42 rows added (CP01-CP30 Grok, MCC01-MCC12 MCode); 53 rows at CUT; ids C01-C08 collide with FINDINGS |
| `seats/MERGE_LOG.md` | added | 0 -> 26,211 | append-only merge diary, 16 dated entries (Grok rounds 1-7 and releases v0.3.5-v0.5.0; MCode merge) |
| `seats/PROVENANCE.md` | modified | 2,278 -> 2,539 | MCode seat row, merge date, one real hash |

Added FINDINGS rows by group (generated from the file):

| Group | Rows |
|---|---|
| Astra seat (AS*) | 4 |
| Grok seat (GR*) | 175 |
| Astra and cross-lane rows (A*, AX*, RV*, REG*, NOV*, TSFIT*, ...) | 106 |
| MCode seat (MC*, MCGA*) | 39 |
| unattributed Google-AI audit rows (GA*) | 24 |
| Neon 4 rows (NE*, NT*, NW*, WAVE7, K5F7) | 23 |

By class: error 90, gap 77, issue 65, problem 42, blindspot 25, conflict 24, concern 21, bug 20, hole 5, dilemma 2. By status: open 227, fixed 87, accepted 48, refuted 9. By label: verified 153, computer-assisted 111, derived 69, proof-checked 17, reported 15, speculation 6.

Coverage statement. Every added row (371), both changed rows, all 42 CONFLICTS rows and 9 MERGE_LOG/PROVENANCE items are one row each in `D2RF_map.csv` (424 rows). Nothing was sampled. Our verdicts: agree 257, unverifiable 90, new-to-us 38, partly 35, error-in-model 3, disagree 1. Decisions: adopted 324, open 95, not adopted 5.

Model attribution. The registers attribute rows by prefix and seat names only (Grok seat, MCode seat = MiniMax Code, Astra, Neon 4). Every commit is under the repository owner's account, so no model ID can be checked. The repository gives two names for the MCode model (PROVENANCE: M3.1-Flash; AGENTS and README: MiniMax 3.1 Pro). The DeepSeek and other open-weight lanes the owner mentions are not named in these four files; GA*, REG01 and NOV01 carry no seat at all.

## 2. What we ran (own code, exact where possible)

| Check | Result |
|---|---|
| beta_3 strict-prefix certificates (own C++ dominance DFS, rebuilt from source today) | cutoff 27: 2/7, max score 30 at 41 sites (79,684 words); 28: 8/29, 136; 29: 10/37, 182; 37: 10/39, 214; 39: 3/13, 85 (90,973,749 words); 52: 11/48, 317. All finished. |
| lower-bound witnesses (own period search and quoted words, all legal) | P28 (2/7) legal to step 27 and fails at 28; own words 8/29 (mod 29), 10/37, 10/39; P52 (3/13) legal to 51 and fails at 52; P65 (14/65) legal to 64 |
| beta_4(22) = 16/39 | own dominance run finished: 810,433,073 words, max score 236, 43 s; period-78 word (32 ones) legal for steps 1..22, fails at 23; every prefix >= ceil(16n/39). Plain runs of 7/16, 13/31, 18/43, 23/55 give max scores 82, 178, 248, 318 as claimed. |
| beta_4(23..26) = 11/27 | dominance run D=23 finished twice: max score 166; period-27 word legal to step 26; sharp 20-site witness in [1,34]; intercepts 82, 178, 236, 248, 318 reproduced; integer-cap crossings 77 and 2344 reproduced |
| beta_4 ladder, beta_5, beta_6 | all upper bounds rerun today with the pinned program: 27/56 at 11 (215), 33/70 at 12 (278), 8/17 at 14 (68), 5/11 at 17 (50), 6/11 at 7 (28), beta_5: 2/3 at 5 (10), 11/17 at 6 (63), 16/25 at 7 (96), beta_6(4)=4/5 (6); witnesses P56, P140, P17, P22, P25, P12, P34 legal; P56 fails at step 12, P140 at 14 |
| Roth escape (MC03, GR90) | Codex period-177 word: 56 ones, legal to step 12, first progression step 13 at residue 9; own cap_3(Z_n) for n=3..24 equals OEIS A304884; max cap/p over 13<=p<=79 is 6/19 (p=19), over 20<=p<=79 is 8/27 (p=27) |
| D=19 orbits (AS18) | 8-subsets of Z_27 free of nontrivial 3-APs: 2187 = 81 rotation classes; maximum size 8 |
| Opposite regime (ABDY1, GA12, GR184) | brute force over 84 (k,N) pairs: ABDY1 table exact; r_4(7)=5, r_6(11)=9, r_8(15)=13 refute GA12 |
| Klein-bottle Roth sequence (GR107, MC24) | exact search with non-degenerate midpoint reproduces 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,8,8,8,9,9,10; no OEIS entry exists today (search returned none) |
| Salem-Spencer (GR24) | ratio 1 at 3^14, 1.2915202 at 2*3^14, 1.5485626 at (3^15+1)/2; 2^{log_3 2} = 1.5485627 |
| Log-concavity (A334187, AX01, AX13, GA22) | failures exactly at n=58, 59, 63, 64, 65 (rows <= 70; row sums equal A051013); N=74 deficit 79166 - 278^2 = 1882; top coefficients 71..86 equal A262347 c_r |
| Constants and arithmetic | Behrend 2.3548200, EHPS 2.2200394, 555tery 2.2190101; base-2 conversion factor sqrt(ln 2); crossovers 10^17.68, 10^15.71, 10^22.68; Strjker mu = 0.08509069, mu - 49/576 = 2.1249e-5 < 1/41472, C = 2.2199269; rounding bound 0.10201/sqrt(ln N); thresholds 65, 513, 4097; ADBL1 81/104, 189/260, 99/128; A051013(36,38,39,54,55) match GR73 and AX10; OEIS r_3(100,123,150,211) = 27, 32, 35, 43 |
| Primary sources read today | arXiv API: 2302.07211 (Bloom-Sisask exposition, Ess. Number Th. 2), 2402.17995 (Improved Bounds for Szemeredi's Theorem), 2610.00151 (Intrusion Detection for Agentic Processes), 2603.27045 v1 2026-03-27 with the 1/6 abstract, 2606.04016 v1 2026-05-31, 2309.02353 v1 text (5/41 sentence), 2611.20408, 2611.14464, 0907.2831 v2, 0811.3057 v3; Crossref: Elkin, Israel J. Math. 184 (2011) 93-128; DEGS, Acta Arith. 34 (1977) 81-90 |

Scripts (SHA-256 prefix): d2rf_prefix.cpp a9e6bdd9db6cf1d3; verify/d2rf_checks2.py 919e41c9790d7d04; verify/d2rf_oeis_checks.py c064d6d082edbebb; verify/d2rf_extra.py a499a17033b02722; verify/d2rf_calc.py f30bdb2e60a317f8; verify/d2rf_final.py 762ead1220cf1f7e; verify/d2rf_witness.py, _witness2, _data_witness, _merged, _opposite_regime d994d72db6603995; verify/d2rf_strict_prefix.py f9e4985e16a1ea14. They are plain ASCII, live in the session scratchpad, and were rebuilt or rerun today; the label for all computed values is numerical, exact over the stated domain, own code, unreviewed.

## 3. Advances the team presents (task 4)

| # | Rows | Statement (variant named) | Evidence given | Novelty claimed | Our check | Imp |
|---|---|---|---|---|---|---|
| A1 | AS19, AX06, GA21, AML2 | beta_3([27]) = 2/7 exactly (bounded differences, k=3); two period-28 orbits | strict-prefix script, 79,685 words, hashes | priority unverified | reproduced (max 30, witnesses legal) | 4 |
| A2 | AX11, AX17, GR124 | beta_3 = 8/29 (28), 10/37 (29..36), 10/39 (37,38), 3/13 (39..51); 13 f_39 <= 3n+85 | Python + C++ replay, period-52 word | priority unverified | reproduced at 28, 29, 37, 39; witnesses legal | 4 |
| A3 | NW6F1, RV05 | 48 f_52(n) <= 11n+317, so beta_3(52) in [14/65, 11/48]; the 3/13 plateau ends at 51 | Neon result file, Astra lower note | no | reproduced (max 317; P65 legal to 64) | 4 |
| A4 | AST422X, AC422V, AST423P, GR205, GR210 | beta_4(22) = 16/39 exactly; beta_4(23..26) = 11/27; 39 f <= 16n+236 sharp at 20 sites | C++ and native-Lean replays (811,806,470 visits), Lean block-induction lemma | priority unverified | reproduced by own run (810,433,073 words, max 236); D=23 max 166 | 4 |
| A5 | GR125, NE17, K5F7, MC06 | beta_4 ladder (27/56, 33/70, 8/17, 5/11 to D=21), beta_5(5)=2/3, beta_5(6)=11/17, beta_5(7..24)=16/25, beta_6(4)=4/5 | replays by three lanes | partly (RZ 2009 covers small D) | all recomputed | 3 |
| A6 | MC03, GR90, MC01 | Roth escape: D=12 is the only cutoff <=16 whose extremizer has a progression; cap_3(Z_p)/p <= 8/27 < 6/19 for all p >= 20 | MILP, HiGHS caches, derivation | no | reproduced (word, caps, A304884) | 3 |
| A7 | AX07, AX12, GR171, GR172, GR203, RV03 | Sherali-Adams round 2 breaks the density 1/2 for the relaxation; limit <= 0.47450945; U(N) < N/2 for all N >= 17 | exact rational duals, two verifiers | prior art cited (Dash) | arithmetic only; duals unchecked; relaxation, says nothing new about r_3 | 2 |
| A8 | AX01, AX13, GA22, GR173, ACOEF1 | independence polynomial of 3-AP-free sets is not log-concave (N=58, 59, 63, 64, 65, 74) | three counters, A334187 | priority unverified (visible in A334187) | reproduced from A334187 rows <= 70 | 3 |
| A9 | AX09, ASTRATIO, AC59Q, GR128 | under Raghavan (1/6) one fixed j in 3..64 has upper density >= 1/62 of small r_j/r_{j+1}; 1/4094 with refereed Kelley-Meka | pigeonhole; Lean pointwise lemma | priority unverified | argument checked by hand, densities 1/(m-3) reproduced | 3 |
| A10 | GR86 | our ledger tag hexagon:2610.00151v1 collides with an unrelated arXiv id | arXiv API | no | CONFIRMED (error is ours) | 5 |
| A11 | GR188, GR187 | 5/41 appears in the 1/9 note itself, not an earlier announcement; 1/9 is arXiv-only | the note | no | primary read: intro and remark after Lemma 6; argument not written out | 3 |
| A12 | GR24, CP02 | Salem-Spencer limit-point set is [1, 2^{log_3 2}]; 'two limits' is wrong | G5 scan | no | reproduced | 2 |
| A13 | ABDY1, GA18, GR184 | exact r_k(N) for N <= 2k; the one-deletion rule fails at N=2k-1, k even | exhaustive table | no | 84 pairs reproduced | 2 |
| A14 | ADL1-ADL4 | iterated limits of r_k(N)/N: 0 with k outermost, 1 otherwise; every density along subsequences for growing k | derived | priority unknown | elementary parts verified | 2 |
| A15 | GR26, CP03, APROGTR | the D-flow is a reformulation of the N-flow by the sandwich; not independent evidence | derived | no | agrees with our section 3.7 | 2 |
| A16 | GR97, NT04, GA06 | integer-dimension ripple of Behrend's construction vanishes (<= 0.102/sqrt(ln N)) | computation | no | bound reproduced; two quoted factors differ slightly | 2 |
| A17 | GR92 | Strjker block: mu, C = 2.2199269, weaker than 555tery | exact rational | no | reproduced exactly | 2 |
| A18 | GR107, MC24 | Klein-bottle Roth sequence to N=25 | two methods | novelty unknown | reproduced; no OEIS entry | 1 |
| A19 | GR39, GR206, AAR10, AAR11 | DRUP/LRAT certificates for r_3 N<=77, r_4 <=67, r_5 <=102, r_6 <=80; 312 proofs verified by cake_lpr | scripts and hashes | no | not rerun; ranges recorded | 2 |
| A20 | GR200, X21, C13 | Apache-2.0 relicence; OEIS data CC BY-SA 4.0 | LICENSE, NOTICE | no | LICENSE read at CUT; AGENTS agrees | 2 |

None of these changes the bottom line of the report (#142 is open; the k=3 window is 1/6 to 1/2; no formula). A1-A5 change the cutoff tables of our section 3.7 (the report's 1 December update paragraph already names them); they are results on bounded-difference densities.

## 4. Claim highlights

- The Grok seat's 175 rows are mostly hostile-audit findings. Of those we could test, nearly all hold: R86, R100-R102, R105-R108, R119-R128, R181, R184, R188 reproduce or are confirmed by a primary source. Exceptions: GR56/GR69 (wrong Ergezer date), GR97 (quoted factors), GR25 (wrong constant named).
- The MCode rows hold up where testable (MC01, MC03, MC10, MC18, MC21, MC22). MC02 and ACAP1 disagree on how many cyclic periods were attempted.
- The GA rows are unattributed and one is false: GA12 (status fixed) states the interior-only opposite-regime theorem that fails at N=2k-1 for even k.
- NT rows (audit of a Neon transcript) are correct on every item we checked (NT01-NT04, NT07, NT08), except NT12's page range.
- Several 'independent replay' rows (GR124, GR125, GR170, GR171, GR203, AAR10, AAR11) read the same register numbers; only the strict-prefix replays are checks we could repeat with our own code.

## 5. Status changes against our registers (task 5)

Fixed or answered by the delta (evidence in brackets):

| Our rows | Change |
|---|---|
| E142-G-1011, G-1312, G-1318, G-1327, G-0374, G-1192, G-1319; E142-X-536 | beta_3(27) is exactly 2/7 (AX06, AS19, GA21; our run max score 30). The [2/7, 25/86] interval, the 'plateau right end' and the D=27 state-reduction gap are closed. X-536 moving-target -> resolved. |
| E142-G-0628, G-0744, E142-X-517 | Larger cutoffs are reached by the strict-prefix method (D=27..51; AX10, AX11); G-0628 fixed, G-0744 partly (raw De Bruijn graph still 41-50 GB); X-517 stays moving-target at D=52. |
| E142-G-1320, G-1361 | beta_4(11)=27/56 and beta_5(7)=16/25 (GR125, K5F7; own runs) - fixed. |
| E142-G-1084 | Bloom-Sisask 5/41 traced to the 1/9 note's introduction and remark after Lemma 6 (GR188; our primary read) - fixed. |
| E142-X-513 | Raghavan v1 is 2026-03-27 and carries the 1/6 abstract; v3 is 2026-05-15 (arXiv API) - resolved; our date 'March or May' becomes March (v1), May (v3). |
| E142-X-535 | A merge log now exists (seats/MERGE_LOG.md, 26,211 bytes at CUT) - resolved. |
| E142-G-0033, G-0035, G-1530 | R-Z table extent (D<=17, 8, 5) and 'new certificates' wording corrected by ARZTAB, GR119; rows kept - fixed. |
| E142-G-0049, E142-X-383 | OEIS licence: C13 fixed (CC BY-SA 4.0); AGENTS.md and LICENSE at CUT agree; residual line in the Neon paper (GR200) - fixed except one file. |
| E142-G-0377, G-1520 | B047 wording (NOV01) and I_3 for N=53..60 (GA19, GA22; values equal A051013) - fixed. |
| E142-G-1316, G-1283, G-1305, G-1590 | Independent certificates now exist for r_3 N<=77, r_4 <=67, r_5 <=102, r_6 <=80 and 312 cake_lpr-checked proofs (GR39, GR206, AAR11); OEIS ranges beyond that stay uncertified - partly fixed; not rerun by us. |
| E142-G-1276, G-1303, G-1304, G-1321 | LP/SA/PSD/Lasserre routes were explored (ASA1, APS1/2, AX04, AX07, AX12, GR203): the 'hierarchies unexplored' wording is outdated; the 'hitting-set route needs o(r) error' part is untouched - partly. |
| E142-G-0007, G-0055, G-0423 | dedupe seat attribution: GR fixed in 5b89380, other prefixes still default to GLM (GR76); merge key repaired per AAR4/AAR9, GR74 still open at the cut-off - partly, not rerun. |
| E142-G-0713, G-0056, E142-X-216 | CP23: patched Lean file now has one sorry (our read of the CUT file) and a corrected comment; the Mazzanti grammar question remains open - partly. |
| E142-G-1713, G-1364, G-0413 | Grok-seat rows and post-snapshot changes are now inventoried here (findings rows only; seat dossiers are read by the other D2 readers) - addressed. |

Not fixed, or worse than at the snapshot: E142-G-0054 and G-0680 (SECURITY.md still says 'no personal data'; NOTICE, REUSE.toml and the v0.3.7 sweep add identifiers), E142-G-0661 (our notes are now 186 tracked files and the repository front door never mentions them), E142-G-0422 (register fixed-point drift recurred: GR182, REG01), E142-X-548 (CP01 open), E142-X-456/457 (CP07, CP08 open), E142-G-0060 (CP17 open), E142-G-1322 (the index j is still unnamed), E142-G-0368 (MC08 open), E142-G-1203 (ASATPAR does not cover k=3).

## 6. Errors and overclaims we found in the delta

- GA12 (status fixed): 'k >= ceil((N+1)/2) gives N-1' is false at N=2k-1 for even k (r_4(7)=5, r_6(11)=9, r_8(15)=13); ATLAS was corrected on 2026-12-01 but lab/EXPERIMENTS line 9 was still stale at CUT (GR184).
- GR56 and GR69 date arXiv 2606.04016 to 2026-08-24; arXiv says v1 is 2026-05-31 (the August date is the stray header).
- AX07 (and GR171's earlier text, GR199) print upper-bound decimals rounded down: 0.50000056 < 0.5000005625.
- GR25 and AGENTS.md call 0.00588 the Behrend formula at N=211; it is the EHPS constant's value (Behrend: 0.00431).
- NT12 gives pages 81-89 for the 1977 permutation paper; Crossref says 81-90.
- AX11/AX17 still say D=52 is unresolved after NW6F1; GR205/GR210 and AC422V quote brackets that AST422X closes.
- PROVENANCE names the MCode model 'M3.1-Flash' while AGENTS/README say 'MiniMax 3.1 Pro'; four hash lines are placeholders.
- GR97's factors 1.0205 and 1.0065 differ from our worst-case 1.0229 and 1.0069 (same limit).
- Our own error confirmed by GR86: the tag hexagon:2610.00151v1 in ledger row E142-C-0309 and note 06 line 261 collides with an unrelated arXiv id.
- Privacy and naming: SECURITY.md 'no personal data' versus NOTICE/REUSE.toml/CITATION.cff; our folder is called 'Opus' in rows (GR72, GR73, GR86) and the front door never names research_notes/.
- Licensing: REUSE.toml's default rule puts every file, ours included, under Apache-2.0 and one copyright line; OEIS-derived tables inside our notes are CC BY-SA 4.0.
- Novelty wording: AX06, AX11, AX17, AST422X, AST423P say 'priority unverified'; our searches found no later table than Raff-Zeilberger (D<=17, 8, 5).

## 7. The team's own open issues (counts; every row is in D2RF_gaps.csv with its id)

Gap-register rows 335 (class: gap 80, error 75, issue 53, problem 42, blindspot 26, concern 25, conflict 21, hole 7, bug 4, dilemma 2; status: open 251, accepted 48, fixed 27, refuted 9). The largest open themes: finite claims without stored certificates (GR205, GR210, AST422K), correlated replays, Lean checks no one outside the seat reran, stale text in generated papers, id collisions (GR21, GR202), and the unresolved formula-class hole (GR51). Conflicts 54 (status: open 26, resolved 23, source-dependent 4, moving-target 1). Null searches 14. Improvement rows 42.

## 8. Process and meta notes

- The first pass at this reader (scratchpad d2rf_work, d2rf_run2) was interrupted; it left scripts and results but no outputs at these paths. They were reused only as inputs: every check cited here was rebuilt or rerun today.
- Tool limits: the Firecrawl account had no credits left; arXiv API, Crossref and the alphaXiv reader were used instead. erdosproblems.com and social pages were not fetched (GR110, GR111, CP29 stay unverified). No Lean, SAT or other team code was run.
- Registers hold 371 added rows, but 90 map rows stay 'unverifiable' for us (Lean, heavy MILP, LP duals, third-party pages); they are adopted only as documentary records with the check named in the merge_decision column.
- Time zones: the registers mix PT, UTC and Manila dates; this note uses the machine clock in PT.
- Privacy: the repository owner's name, handle and ORCID appear in repository metadata; none are copied here. No personal data went into any web request.

Files: `reconciled/D2RF_map.csv`, `D2RF_gaps.csv`, `D2RF_conflicts.csv`, `D2RF_nulls.csv`, `D2RF_imp.csv`.
