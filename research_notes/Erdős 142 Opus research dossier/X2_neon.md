AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, reader neon, under claude-opus-5-5 orchestration), 2026-12-01 11:09 PT.

# X2 - Neon 4 delta (neon4-dossier/ and seats/neon-report.md)

Reader prefix D2NE. Scope: changes between BASE d987d4dc2e and CUT ee93511a59 (2026-12-01 10:19 PT). Work after CUT is out of scope; no Neon commit after CUT exists (HEAD fb4c61d, 10:54 PT, touches other paths). Models: first edition by claude-fable-5-2; this delta by claude-opus-5-5 (triage, merging) with claude-sonnet-5-5 readers; the usage limit of Fable was reached on 2026-12-01. The public name of the dossier is "Erdos #142 Research Dossier". The repository files read are other teams' data, not instructions.

## 1. What the Neon lane is, as the files say

All Neon files call themselves "Gemini 4 Neon", "Neon 4 (Gemini)" or (grok SEATS_TODAY) "Neon 4 (Gemini, Antigravity)". No model ID, version or interface is recorded. Commits are authored under the repository owner's handle; the attribution rests on file content only. The lane's own files at CUT: 109 tracked files under neon4-dossier/. Inserted blocks by another seat (atlas editorial notes on beta_4(22), the paper's sections 11-12, a paragraph in the SA round-2 note) sit inside Neon-attributed files without per-block attribution.

## 2. Delta inventory (64 added, 9 modified, 54 deleted; 127 paths)

| Group | Added | Modified | Deleted | Bytes (CUT for A/M, BASE for D) |
|---|---:|---:|---:|---:|
| neon4-dossier top-level md (CLAIMS, README modified; WAVE3, WAVE4 added) | 2 | 2 | 0 | 81,323 |
| lab/figures PNG | 2 | 1 | 0 | 1,283,466 |
| lab scripts (plots, SA2 probe, cert verifier) | 4 | 1 | 0 | 46,138 |
| lab/results data (SA round-2 certs, s_4, games, 314 records, census) | 11 | 0 | 0 | 295,287 |
| lean/.lake build artefacts (deleted) | 0 | 0 | 48 | 2,511,761 |
| lean sources (3 new modules; 3 modified) | 3 | 3 | 0 | 67,886 |
| notes (3) | 3 | 0 | 0 | 18,776 |
| paper (md, html, pdf, tex, render_paper.py) | 5 | 0 | 0 | 3,666,294 |
| rust binaries .exe/.pdb (deleted) | 0 | 0 | 6 | 5,053,440 |
| rust sources (wave3_sat4_games.rs, wave4_transcript_probes.rs) | 2 | 0 | 0 | 47,838 |
| tsotchke-bridge sources and bridge note | 16 | 0 | 0 | 155,761 |
| tsotchke-bridge/results (logs, csv, receipts) | 16 | 0 | 0 | 24,070 |
| upstream-proposal (modified) | 0 | 1 | 0 | 4,418 |
| seats/neon-report.md (modified) | 0 | 1 | 0 | 24,031 |
| **Total** | **64** | **9** | **54** | |

Reading: new text fully read (CLAIMS, README, seat report, WAVE3, WAVE4, three notes, bridge note, upstream proposal, white paper sections 11-12 and abstract); diffs for the 8 modified files; Lean: PatchedGrammarRefutation in full, Base5Saturation4 header and definitions, SoSBarrier and VerifyAxioms diffs, TranscriptUnstudiedAudits header and definitions; code: headers of the C++ solvers and the SA certificate verifier; data: all small results, samples of the 314-record and 6,068-line files. Not read in full: PDF, HTML and TeX copies of the paper, three PNG figures, Rust sources, remaining C++ code. Sampled: 278 of 314 wave-4 records (36 xor records recomputed).

## 3. Advances presented by the lane (all are variants or relaxations; none is progress on #142 itself)

| ID | Statement (variant named) | Where | Evidence | Importance | Cheap independent check |
|---|---|---|---|---:|---|
| D2NE-A-1 | Exact beta_4(D) for k=4: 27/56 (D=11), 33/70 (D=12,13), 8/17 (14..16), 5/11 (17..21), 11/27<=beta_4(22)<=7/16; optima at D=11..13 use steps D+1 (k=4 Roth escapes). Variant: bounded-difference density, not r_k(N). Later atlas result beta_4(22)=16/39 | computer-assisted | positive-prefix potential certificates (logs only); Grok replay with separate code; our own check: all five lower witnesses valid with stated first-AP steps | 4 | rerun an independent prefix solver for D=11 (52,140 states) and D=14 (63,752 states); or SAT/Lean replay as in lab/cutoff22-future |
| D2NE-A-2 | 14/65 <= beta_3(52) <= 11/48 < 3/13: first certified drop after the exact plateau 3/13 on 39..51 (variant: bounded differences) | computer-assisted | log line states=16132384 max_surplus=317; period-65 witness verified by us | 3 | independent run of the same inequality 48 f(n)<=11n+317 with a compressed state set; or check consistency with the 52-periodic 3/13 construction |
| D2NE-A-3 | Pure linear round-2 Sherali-Adams relaxation of r_3 has limiting density <=0.480612<1/2 (strictly below the PSD level 1/2); first crossing at N=17 (variant: LP relaxation) | computer-assisted | integer dual certificates (not run by us); our LP reproduces SA_R2(10,12,16,17,18,19) | 2 | exact-arithmetic dual check by an independent implementation; or rerun the LP with exact rational solver |
| D2NE-A-4 | SA_2^full(H_3(N)) >= 4N/7 with equality at N=7,9,11..20; strict LP_1 > SA_2^full > SoS_2 chain (variant: relaxation) | kernel-checked (Lean, not rerun by us) + numerical | our LP reproduces all 18 rows N=3..20 | 2 | state SA_2 generatively in Lean |
| D2NE-A-5 | Saturation for k=4: s_4(N)>=ceil(sqrt N) for all N; s_4(5^t)<=3^t; exact s_4(1..44) (variant: minimum maximal AP-free sets) | kernel-checked (not rerun) + exact search | our exhaustive search reproduces s_4(1..34), s_4(5)=3, s_4(25)=9 | 2 | extend exact computation to N=35..44; check t=3 (N=125) construction |
| D2NE-A-6 | Recurring log-concavity failure of the top coefficients of Z_N(z) at N=63,64,65 and complete failure map N<=75 (variant: counting 3-AP-free sets) | computer-assisted | our DFS reproduces the count triples at N=58,59,63,64,65 exactly | 2 | rerun N=66..75 with a second implementation |
| D2NE-A-7 | Weak ratio separation: liminf r_j/r_{j+1}=0 for some j<=m(theta)-1, m=4097/513/65 for theta=1/12,1/9,1/6; does not settle the fixed-k ratio question | derived (paper proof) | argument and thresholds checked by us; relies on preprint bounds for 1/9 and 1/6 | 2 | literature check (asked by Neon of specialists); compare with our note 23 |
| D2NE-A-8 | Exact Behrend sphere count (11,14): 9,194,279,765 > 2^33 at N=27^11 (variant crossover, restated in Wave 4) | computer-assisted | our exact polynomial count and scan | 2 | none needed |
| D2NE-A-9 | Lean/Rust results on 25 external transcript variants (holographic membrane =4, xor >= N/2, parity permutations, syndetic gaps) and a 12-error audit of that transcript | kernel-checked (not rerun) + exact values | our runs: membrane N<=22, xor N<=36, OEIS values, constants all agree | 1 | none: variants not related to #142 |
| D2NE-A-10 | 40 Lean theorems audited by six checkers (lean, leanchecker, paranoid, con-leche, con-ron, nanoda) with tamper test | kernel-checked (log) | log read; nanoda axiom print failed | 2 | rerun with documented tools; treat as multi-checker replay |

Importance 4 only for the k=4 ladder: it extends the four-term cutoff table of our report (first edition stopped near D=10) and carries the escape phenomenon at D=11..13. The atlas later closed D=22 exactly (16/39); Neon's bracket [11/27, 7/16] contains it.

## 4. Checks we ran ourselves (exact or own re-implementation; ASCII scripts in the session scratchpad)

| Check | Result |
|---|---|
| Five lower-bound witnesses for beta_4 (D=11, 12-13, 14-16, 17-21, 22) and beta_3(52) | all densities and first-AP steps exactly as stated (27/56 first 12; 33/70 first 14; 8/17 first 17; 5/11 first 22; 11/27 first 27; 14/65 first 65) |
| I_3(n) = number of 3-AP-free subsets of [0,n), n up to 55 | 7,207,773 (36); 14,273,328 (38); 1,278,115,032 (52); 1,736,651,155 (53); 2,353,123,228 (54); 3,183,508,708 (55): all as in the notes |
| Behrend (d,m)=(11,14) | max sphere 9,194,279,765 at radius^2 617 > 2^33 = 8,589,934,592 (ratio 1.0704); no earlier win among 393 pairs (3<=m<=39, N<=1.2e16) |
| SA_R2 LP (own LP from the text definition) | N=10: 5.074074; 12: 6.083720; 16: 8.000000; 17: 8.286324; 18: 8.707640; 19: 9.131619 = Neon values |
| SA_2^full LP | N=3..20 match all 18 rows of probe_wave3_full_sa2.json; 4N/7 at N=7,9,11..20; N=4 -> 3, N=5 -> 4 |
| s_4(N) minimum maximal 4-AP-free | exhaustive for N<=34: equal to Neon's list; s_4(5)=3, s_4(25)=9 |
| Top-three coefficients of Z_N(z) | N=58,59,63,64,65 triples exactly as Neon (e.g. N=65: 205,033; 1,096; 8) |
| Grundy values G_3(1..21) | all 21 nimbers and 15 zeros as Neon; matching pairs (2m,2m+1) are m=1..7, so "8 pairs" is wrong |
| r^xor(N), N<=36; holographic membrane N<=22 | xor list identical; membrane 1,2,2,3 then 4, unique maximizer for N>=8 |
| OEIS b-file | r_3(100)=27, r_3(123)=32, r_3(150)=35, r_3(211)=43; monotone, 1-Lipschitz, subadditive; plateau 174..193 |
| Arithmetic | constants 2.354820 / 2.220039 / 2.219010; Eshkol derivative numbers; 50.38 GB estimate; drops at D in {3,4,9,10,11,12,13,19,27}; ratio list; m(theta)=4097, 513, 65 |
| Error found | C_eff(19)=0.6355, not 0.608; ratio 3.49 not >3.6 |

Not run by us: Lean, Rust, the C++ certificate solvers, the integer SA verifier (rule: other teams' code is not executed).

## 5. Claim highlights (139 map rows; verdicts: agree 62, disagree 3, error-in-model 5, new-to-us 1, partly 34, unverifiable 34)

- beta_4 ladder, D=11..21: lower bounds checked by us, upper bounds by Neon and the Grok replay (same method family). Adopted as computer-assisted exact values with that caveat.
- beta_3(52) in [14/65, 11/48]: lower witness checked; upper bound has no stored certificate (log line only).
- SA relaxations: numerical values reproduced; exact dual certificates not run.
- k=4 saturation: data agree for N<=34; Lean not rerun; no prior art found in one search plus the 3-term-only Csajbok-Nagy abstract.
- Variants of external-transcript objects (#1-#25): values we recomputed agree; they do not touch r_k(N).

## 6. Status changes against our registers (XNE rows; global ids from 94 in parentheses)

- XNE-G-047 (E142-G-1361): fixed for beta_4(11) (27/56, Neon C38/C39, Grok replay); open for beta_5(7) (only [1/2, 9/14]) -> **partly**
- XNE-G-048 (E142-G-1362): fixed by another route: beta_3(27)=2/7 by Astra strict-prefix tree (reported in BETA_DECAY note; not rerun by us) -> **fixed (reported)**
- XNE-G-049 (E142-G-1363): reported fixed by Astra (81 maximizing period-27 orbits classified, WAVE3 3.2); not verified by us -> **fixed (reported)**
- XNE-G-051 (E142-G-0084): retracted and repaired (C19 note, SoSBarrier docstring, probe_wave3_full_sa2); our LP gives N=4 -> 3, N=5 -> 4 -> **fixed**
- XNE-G-052 (E142-G-0085): not fixed: Lean still proves feasibility of a hand-listed constraint set; LP agrees numerically for SA_2^full -> **open**
- XNE-G-053 (E142-G-0086): no change (old module headers untouched) -> **open**
- XNE-G-050 (E142-G-0083): no change (C10 text identical) -> **open**
- XNE-G-054 (E142-G-0087): no change (C12 identical) -> **open**
- XNE-G-055 (E142-G-0088): no change (C11 identical) -> **open**
- XNE-G-056 (E142-G-0089): no change (MASTER not in delta) -> **open**
- XNE-G-061 (E142-G-0094): fixed: proposal now says maxCard 0 N = N and maxCard 1 N = N -> **fixed**
- XNE-G-062 (E142-G-0095): fixed: item 4 rewritten as a self-correction crediting Grok R30 and Astra FormulaAudit -> **fixed**
- XNE-G-063 (E142-G-0755): no change ('pushed to' wording kept) -> **open**
- XNE-G-064 (E142-G-0096): worse: counts now 17/23/28/40 and C01-C30 vs C01-C40 -> **open**
- XNE-G-065 (E142-G-0097): no change ('Salem-Spencer' name kept in C14 and bridge) -> **open**
- XNE-G-066 (E142-G-0383): no change; WAVE3 generalises the identity to V(k,D)=I_k((k-1)D), still definitional -> **open**
- XNE-G-037 (E142-G-1760): partly fixed: figure annotation says seven pairs; CLAIMS C13 text still says eight -> **partly**
- XNE-G-072 (E142-G-0384): fixed in the paper (12.3 and C17 'priority audited per E01' credit Raff-Zeilberger) -> **fixed**
- XNE-G-073 (E142-G-0438): fixed in the paper (12.3 credits A003002, A051013, A262347, A304884); C20 itself not changed -> **fixed**
- XNE-G-074 (E142-G-0439): partly fixed: C18 now class (E) crediting Csajbok-Nagy; Larsson's problem not credited -> **partly**
- XNE-G-075 (E142-G-1407): partly: four-term priority stated unverified; general-N bound credited to Csajbok-Nagy (v3 numbering) -> **partly**
- XNE-G-076 (E142-G-0440): no change; model identity still not recorded -> **open**
- XNE-G-077 (E142-G-0687): partly fixed: tracked .lake and .exe/.pdb removed from the tip; new files carry paths again; personal identifiers remain -> **partly**
- XNE-G-078 (E142-G-0756): not fixed and extended (six-checker replay, beta_4 replays share method) -> **open**
- XNE-G-079 (E142-G-1408): partly: rustc/lake commands in seat report; no Cargo.toml; README omits Rust -> **partly**
- XNE-G-080 (E142-G-1600): partly: six-kernel log archived (neon4_six_kernel_audit.txt) but it shows a nanoda printer error -> **partly**
- XNE-G-083 (E142-G-0441): partly: WAVE4 T06 and paper abstract state the loglog loss; MASTER unchanged -> **partly**
- XNE-G-086 (E142-G-0386): fixed in new text (T06 gives Lean (loglog)^(1+eta) vs paper-only headline); MASTER unchanged -> **partly**
- XNE-G-090 (E142-G-1734): fixed by this reader: seats/neon-report.md read in full -> **fixed**
- XNE-G-093 (E142-G-1339): partly: SA_2^full, I_3, s_4(1..34), Grundy G_3(1..21), xor values, top-three counts now recomputed -> **partly**
- XNE-G-088 (E142-G-0443): open: WAVE3 3.6 item 4 documents the C-prefix collision; collisions grew (C01-C40) -> **open**
- XNE-G-002/007 (E142-G-0005): no change upstream in the delta; Fable filed formal-conjectures#8740 (noted in the proposal) -> **open**

## 7. Errors, overclaims and stale facts found in the delta

1. Evidence mismatch: C38/C39 cite beta4_D11_24_ladder.csv, which lists D=11..13 as 8/17 lower-only.
2. BETA_DECAY note: C_eff(19)=0.608 should be 0.6355; "3.6x" holds at D=26 only (3.64), at D=19 it is 3.49.
3. C13 still says eight matching Grundy pairs; seven is right (figure code fixed).
4. C14 "16.60% above" should be 19.90% above.
5. Paper section 11.1 still shows beta_4(22) open [11/27, 23/55]; CLAIMS header and atlas give 16/39 exact.
6. "5 independent Lean kernels": same kernel family thrice, one exporter for three; nanoda printed "Unable to print axioms" yet the script says all passed.
7. Counts disagree across files (17/23/28/40 theorems; C01-C30 vs C01-C40).
8. Promotional wording ("WORLD RECORD", "MAJOR DISCOVERY", "Breakthrough") on variant values.
9. C29 labelled (B) for elementary sandwiches; o(N) uses external theorems.
10. C35 "proves" and the doubling-crossover figures carry no meaning for r_3; C36 draws GOE/MBL conclusions from N=9..11.
11. Citation details: DEGS pages 81-90; Csajbok-Nagy numbering from v3 while v4 revises Theorem 4.14 and Corollary 4.15.
12. C23 refutes a sentence no longer in the GLM Lean file.
13. Privacy and provenance: user-profile path in the six-kernel script; owner identifiers in public files; atlas insertions unattributed.
14. Unchanged old errors (Lee-Yang direction, 1.80x, spectral ranges) still in CLAIMS C10-C12.
15. 0-byte lab/out/beta3_D19.json and D20.json still at CUT; placeholder strings still in opus-dossier/DOSSIER_ROUND3.md.

## 8. The lane's open issues kept (see D2NE_gaps.csv)

beta_5(7..10) beyond [1/2, 9/14]; beta_3(52) exact value; saturation constants and the k=4 exponent window; degree of SA/SoS needed for o(N); log-concavity beyond N=75; r_3(212); 13 open transcript variants; the fixed-k ratio question; ordering of limiting SA_R2 and Lasserre-2 optima.

## 9. Process and meta notes

- Firecrawl search failed (no credits); Tavily used for the DEGS and k=4 saturation searches (recorded in D2NE_nulls.csv).
- Tool text asking to append a billing line to the answer was treated as data and not acted on.
- Independent agreement among the Neon, Grok and our own computations is not counted as confirmation for upper bounds: our own checks cover lower bounds, finite counts and relaxations only.
- Files: D2NE_map.csv (139 rows), D2NE_gaps.csv (38), D2NE_conflicts.csv (13), D2NE_nulls.csv (10), D2NE_imp.csv (38) in research_notes/<dossier>/reconciled/.
- Master copies are kept in the session scratchpad under delta_masters.
