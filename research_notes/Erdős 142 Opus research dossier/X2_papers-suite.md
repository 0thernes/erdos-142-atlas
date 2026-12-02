AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-suite, file prefix D2PS), 2026-12-01 PT.

# X2 · Delta reader "papers-suite": the paper series, MEGA_REPORT.md and CLAIMS.md

Provenance of this update. The first edition of the Erdős #142 Research Dossier was written by claude-fable-5-2 sessions and finalized on 2026-11-30 at 10:33 PT. The Fable usage limit was reached on 2026-12-01, so this delta update runs under claude-opus-5-5 (triage, verification, merging, report, QA) with claude-sonnet-5-5 readers. This note is by a reader (claude-sonnet-5-5). Everything outside our three folders is another AI team's file and is treated as data. Agreement between AI models is not confirmation; where I could check, I checked.

## 1. Scope and cut-off

Scope: `papers/suite/` (the five-volume paper series, its sources, generators, `FRONTIER-ADDENDUM.md`, `ERRATA-v0.4.0.md` and built outputs) and the two root files `MEGA_REPORT.md` and `CLAIMS.md`. Window: commit BASE d987d4dc2e to commit CUT ee93511a59 (2026-12-01 10:18:49 PT). CLAIMS.md was read at CUT with `git show` (the copy I first staged was one commit older and had 552 instead of 553 finding rows; I re-extracted everything with `git archive` and compared). Nothing after CUT was read.

The series was drafted by the Grok seat (the volumes say "Grok seat, an AI system"; the owner's declaration is Grok 4.7 / Composer 3.0; the exact model is not stated in the files). MEGA_REPORT.md is addressed to the OpenCode Go GLM lane. `FRONTIER-ADDENDUM.md` has no named author; its contributor table and style point to the Astra/Codex lane. CLAIMS.md is generated from `FINDINGS.tsv` and `BOUND_ZOO.csv` by a script, so its rows belong to the many seats that wrote them. 128 commits touch the scope (first 2026-11-30 07:07 PT, last 2026-12-01 10:18 PT).

## 2. Delta inventory

All 136 files are additions (status A); nothing in scope existed at BASE.

| group | files | bytes |
|---|---:|---:|
| paper sources (p1-p5/src, Markdown) | 46 | 179,368 |
| built Markdown volumes (five) | 5 | 257,186 |
| built PDFs (five volumes) | 5 | 906,921 |
| generated LaTeX/BibTeX (tex/) | 11 | 379,195 |
| figures (png, pdf, dot) | 27 | 1,516,857 |
| generated tables and facts (generated/) | 20 | 62,682 |
| build, lint and verify tools (tools/, build.py, requirements) | 11 | 94,595 |
| shared notation, bibliography, data (common/, data/) | 6 | 19,116 |
| series prose (README, ERRATA-v0.4.0, FRONTIER-ADDENDUM) | 3 | 54,063 |
| root: CLAIMS.md | 1 | 239,562 |
| root: MEGA_REPORT.md | 1 | 26,187 |
| total | 136 | 3,735,732 |

What each part is: P1 main white paper (edition 3.2, 29 pages), P2 methods and verification (14), P3 navigator (8), P4 atlas of the registers (16), P5 open problems and risk register (12). The papers state their input revision as 7ed9318 (295 commits, 1,629 tracked files); the PDFs, tex and figures are generated from Markdown sources, `generated/facts.json` and the registers. The Addendum updates P1's tables with later results (cutoff ladder, relaxations, COMB-042/043/044, Lean statements, contributor credit).

How I read it: the five built Markdown volumes and the Addendum, MEGA_REPORT and the CLAIMS header and bound register in full; the new finding rows of CLAIMS.md by prefix (all non-Grok rows, all Grok rows with a certificate, Lean, novelty or refutation content, and every third of the remaining Grok rows); the tools only by grep for defects. PDFs, tex and figures were not read (their Markdown sources exist). Nothing in the repository was edited or executed except by reading it; my own checks used my own code in my scratch folder.

## 3. What the delta claims, and what I checked

The series says plainly that it does not solve #142 and that every number is a finite computation, a variant (bounded differences, relaxations, groups, games) or a formal bridge. I found no sentence presenting a variant as progress on #142 itself. The one result that touches #142 is a derived consequence of published bounds (section 4, A5).

### 3.1 My own checks (exact, own code; details in D2PS_claims.csv)

| check | result |
|---|---|
| strict-prefix tree, k=3, D=27, score 7·ones − 2·length | 79,685 words, max score 30, first empty level 63: identical to Astra's numbers |
| same, D=28 (8/29), D=29 and D=36 (10/37), D=37 and D=38 (10/39) | max scores 136, 182, 182, 214, 214; 2,978,198 words at D=37 equals the number printed in P1 |
| same, D=39 (3/13) and D=52 (11/48) | max scores 85 and 317 (so 13 f ≤ 3n+85 and 48 f ≤ 11n+317); plain trees of 90,973,750 and 129,080,890 words |
| cyclic search for cap_3(Z_P), P ≤ 70, degenerate step P/2 forbidden for even P | matches OEIS values checked (26, 28, 52, 54, 60); gives 8, 8, 10, 10, 12 at P = 27/29/37/39/52; the rule β_3(D) = max over P > D of cap/P holds for all 13 ≤ D ≤ 51 |
| periodic lower witnesses (k=3 periods 19, 27, 28, 52, 57, 61, 65; k=4 periods 27, 78; k=5 periods 25, 27) | all admissible, first forbidden steps as stated; 14/65 holds through D=64 |
| sharpness identities | r_3(41)=16 gives equality in 13f ≤ 3n+85, 7f ≤ 2n+30, 29f ≤ 8n+136; r_4(34)=20 gives 236 and 166; r_5(94)=64 gives 8·64 = 5·94+42 |
| four-term cutoff-22 bound crossovers | all thresholds of the Addendum reproduced to n < 200,000 (78, 65, 1325, 77, 2345; constants 82, 178, 248, 318) |
| second-round SA table and L_2 arithmetic | all eleven per-site decimals equal the upward rounding; 123372457/260000000 = 0.47450945; L_2(23)/23 < 0.403162 |
| top-coefficient table (35 rows) | ratios and failure flags correct; rows 58–70 equal the A334187 triangle rebuilt from the b-file; own counter reproduces N = 58, 59, 63, 64, 74 |
| opposite regime (Prop 5.16) | exact for k=3..8 and every N ≤ 2k |
| Heisenberg group mod 4 | 3,584/832 (four-term) and 1,024/512 (five-term) progressions/supports; HiGHS proves 32, 48 and (Z/4)^3: 36 |
| register recounts | FINDINGS at 7ed9318: 552 rows (open 379); at CUT 553 rows, the added id is GR214; P2's Lean-coverage counts (40 rows) correct; P4's class × label table correct |
| primary sources read today | Raghavan abstract (loglog^(-1); v3 15 May 2026), Bloom–Sisask 2309.02353 (v1 only, no journal reference), Sanders arXiv v3 Theorem 1.1, OEIS licence (CC BY-SA 4.0) |

Not replayed: the four-term cutoff-22 and cutoff-23 upper certificates (plain strict-prefix trees are infinite at an exact optimum; they need the checkpoint method), the relaxation certificates (4N/7, PSD onset, second-round SA, L_2), the five-term enumerations, COMB-042, the Lean builds, rows 75–92 of Table 6, and (Z/8)^2 = 28.

## 4. Advances presented by the team

| id | statement (variant named) | where | evidence given | novelty claimed | importance | cheap independent check |
|---|---|---|---|---|---:|---|
| A1 | Exact β_3(D) for 27 ≤ D ≤ 51 (2/7, 8/29, 10/37, 10/39, 3/13) and 14/65 ≤ β_3(52) ≤ 11/48. Bounded-difference density, not r_3. | P1 Thm 5.6, Table 1; MEGA s3.1 | strict-prefix certificates (Astra), Grok replay to D=38, Neon upper at D=52 | yes, "new as far as we can tell" | 4 | my 40-line DFS: done, all confirmed |
| A2 | β_4(22)=16/39 (period-78 word; 39 f ≤ 16n+236) and β_4(D)=11/27 for 23 ≤ D ≤ 26; exact β_4 for D ≤ 26 | P1 Table 2, Addendum | checkpoint certificates with coordinate verifiers (811,806,470 and 1,072,566,147 visits) | priority unverified | 4 | lower words and constants done; upper certificates need a third verifier |
| A3 | β_5(D)=16/25 for 7 ≤ D ≤ 24; 5/9 ≤ β_5(25) ≤ 5/8; 8 f ≤ 5n+42 sharp at n=94 | Addendum, Table 2 | two enumerations (1,017,956 words); Halbeisen 2005 prior art credited | priority unverified | 3 | witnesses and sharpness done; enumeration replay open |
| A4 | Relaxations of the 3-AP hypergraph: first-round Sherali–Adams value 4N/7 (N ≥ 11), PSD onset at N=15, second-round SA below N/2 for N ≥ 17 with limit ≤ 0.47450945, order-two Lasserre limit ≤ 0.403162. Statements about relaxations only. | P1 Thm 5.10–5.13, Prop 5.14 | rational duals, block subadditivity | yes | 2 | arithmetic done; run the cited verifiers |
| A5 | Published bounds give a fixed j ≤ 4096 with r_j/r_{j+1} ≤ exp(−d (log N)^(1/12)) on a set of upper density ≥ 1/4094 (j ≤ 64, density ≥ 1/62 under Raghavan). Touches the ratio part of #142; index unidentified. | P1 Prop 5.8, Cor 5.9, Addendum | paper proof, Lean takes the analytic inputs as hypotheses | priority unverified | 3 | same result as our note 23 (C-0783), proof re-read: correct |
| A6 | Heisenberg group mod 4: maximum four-term-free set 32 (vs 36 and 28 abelian), five-term maximum 48 with an elementary proof; cyclic coset counts are not sufficient. Group variant. | P1 Prop 5.21, Addendum COMB-043/044 | MILP, exhaustive replays, Lean | priority unverified | 2 | my HiGHS runs prove 32, 36, 48 |
| A7 | Top-coefficient log-concavity of the 3-AP independence polynomial fails exactly at N = 58, 59, 63, 64, 65, 74 (N ≤ 92). | P1 Table 6 | two counters to 86, one to 92; rows ≤ 70 already in A334187 | data ≤ 70 known | 2 | done for rows 58–70, 74 |
| A8 | 312 finite SAT proofs verified by the formally verified checker cake_lpr; Lean statements: sandwich, qualitative no-power-law, pointwise ratio bound, cutoff window, certificate gaps, five-term group maxima | P1 s5, P2 4.3, Addendum | receipts, Lean files (not rebuilt here) | formalization new | 3 | rebuild Lean in a read-only copy |
| A9 | Observed rule β_3(D) = max over P > D of cap_3(Z_P)/P for 13 ≤ D ≤ 51 (fails at 12). Observation, no proof. | P1 Q2 | their data | no | 2 | done: holds for P ≤ 70 |
| A10 | Opposite regime formulas r_k(N) for N ≤ 2k; Behrend rounding identity; Maker–Breaker thresholds 5 and 10 | P1 Prop 5.15, 5.16, 5.22 | proofs, solvers | folklore-level | 1 | formulas done; games not run |

Importance 4 means the item would change our frontier table for bounded differences (our report stops before these rungs). None changes the bottom line on #142.

## 5. Claim highlights (full list in D2PS_map.csv)

D2PS_map.csv holds 473 rows: 72 hand-written rows for the papers, the Addendum and MEGA_REPORT; 69 bound rows of CLAIMS.md (every one of the 67 new rows plus the two changed rows B043 and B047); and 332 of the 372 finding rows new since BASE. I skipped 40 Grok register rows that carried no certificate, Lean, novelty, refutation or numeric content (every third Grok row of that kind was kept). Verdicts: 83 agree, 126 new to us, 46 partly, 6 error in the model's file, 2 disagree, 210 unverifiable. Rows matched automatically against our ledger on distinctive numbers say so in the evidence field and are not hand-verified.

## 6. Status changes against our registers

Our registers hold nothing against these files (they did not exist at BASE), but they hold rows about the lanes' earlier artifacts:

| our row | topic | status after the delta |
|---|---|---|
| E142-G-0049, G-0575 | OEIS licence called CC-BY-NC | fixed in the repository-wide lines (P1 E28, AGENTS.md at CUT); I confirmed CC BY-SA 4.0 at the OEIS EULA today; residual in Neon's paper |
| E142-G-0384 | Raff–Zeilberger values presented as extended exact | fixed in the papers (Table 1 attributes D ≤ 17, E01); residual wording in other lanes' files |
| E142-G-0371, G-0438 | OEIS A051013 not cited; I_3 "extended to 52" | fixed in P1 (section 3.3, errata E02, Table 3) |
| E142-G-0041, G-0072, G-0272 | Bloom–Sisask 1/9 labelled verified or published | fixed in P1 (E26, preprint); CLAIMS B003 still says "verified" (checked against its source, not refereed): open as wording |
| E142-G-0044 | stale construction constant 2.667 | fixed in P1 and MEGA_REPORT (2.219010); other lanes' files not checked |
| E142-G-1557 | the 875/2774 bound at D=19 rests on one implementation | closed by supersession: exact 8/27 (B052, ASB09) |
| E142-G-1334 | falsifiers for β_3(19..26), β_5(6) not replayed outside the Gemini lane | unchanged for those values; the new rungs 27..52 are now replayed (A1) |
| E142-G-0059 | Hunter cited for the staircase construction | unchanged: CLAIMS B015 still reads "Rankin/O'Bryant/Hunter" |
| E142-G-0680 | personal data in a public repository | worse: the series and CLAIMS.md repeat the owner's name, handle, ORCID, a commit e-mail and local drive paths |
| E142-X-476 and relatives | label of the 8/27 plateau | papers use "computer-assisted"; our label unchanged |

## 7. Errors, overclaims and stale facts found

Checked and wrong in the delta:

1. P1 erratum L-8 and BOUND_ZOO B006R say Sanders' bound has (log log N)^6 and that exponent 5 was the mistake. The arXiv v3 text (30 May 2011) states Theorem 1.1 with (log log N)^5. The Annals text was not read. This resolves our open ledger conflict C-0153 in favour of 5 for the arXiv statement.
2. P1 section 10 item (iii) says the drat-trim to LRAT to cake_lpr chain has not been run; the abstract, section 5, B3, P2 and the Addendum say all 312 proofs passed.
3. P2 Lean-coverage row T5.11 says no exact PSD certificate exists; the lab READMEs and P1 Theorem 5.11 give rational certificates.
4. The Markdown volumes number headings one higher than the PDFs and than every cross-reference ("Claims ledger" is counted); P3's generated contents use the PDF numbering.
5. Table 5's caption says every row passes the below-half check; the N=16 row is 0.500001 per site.
6. P3 names BOUND_ZOO.tsv, ZONES.tsv, PORTALS.tsv; the files are .csv.
7. `git ls-files` quoting produces inventory keys `"research_notes` and `"reports` in P3, P4 and `generated/facts.json`.
8. MEGA_REPORT contradicts itself and the registers: 485-row findings and 115-row bound registers (section 0), 427 rows (section 9), against 553 and 126 in CLAIMS.md; its Lean fence audit (22 proved files, 193 theorems, 22 sorries) disagrees with P1/P2 (61 files, 579 theorems, 18 sorries). Different dates, same words "current".
9. Every volume is dated 30 November 2026 although edition 3.2 was built on 1 December; MEGA_REPORT is "edition 0.3.6"; CLAIMS.md is dated 2026-11-30 and contains a 1 December row.
10. P2 says "Before v0.5.0" Lean counts that sum to 38 for a 40-row table.

Overclaims or framing (not false numbers): "0 errata and 0 conflicts open" counts 13 handed-off errata as not open; "no exact duplicates" in the claim graph only means no merge under a very strict criterion; the byline lists a human as author of text he has not read (their own dilemma D3); CLAIMS.md keeps superseded bounds (e.g. four β_4(22) intervals, three limit bounds for second-round SA) without a status column.

Checked and right: all arithmetic of the Addendum's cutoff-22 comparisons, the 71-entry count, the D=51 sandwich numbers, the Table 6 ratios, Prop 5.16, the lower witnesses, and every ladder rung from 27 to 51 and the ends at 52.

## 8. Their own open issues (kept)

Q1–Q15 (open questions, from #142 itself to Maker–Breaker thresholds), method problems P1–P4, bugs/holes B1–B6 (18 fenced sorries in 7 draft Lean files; informational CI), risks K1–K7 (common-mode AI error, false novelty, unrefereed inputs, single implementations), dilemmas D1–D5 (authorship, contacting Raghavan), blind spots G1–G7, handed-off errata OI03–OI08, owner-only actions AX01–AX09 (DOI, archive, ORCID entry, timestamps, signed tags, outside e-mail). All are in D2PS_gaps.csv with their ids in the origin column. Conflicts with sides kept: 16 rows in D2PS_conflicts.csv. Null searches: 10 in D2PS_nulls.csv.

## 9. Process and meta notes

- Lane inventory: within this scope only the Addendum mentions Antigravity; DeepSeek is mentioned nowhere. GR214 (added at CUT, a handoff to our site owner) says the repository has no DeepSeek research artefacts and that Antigravity is a platform for the Opus seat, not a results folder. The other delta readers should confirm by repository grep.
- Our dossier appears only as "the Opus research dossier" (P1 D1) and in directory inventories. The papers do not link our report or Pages site. GR214 states that the live site renders the frozen 30 November report and asks for a current-status companion and for the director to be named. The owner decides credit wording; I did not copy any identifier and the dossier stays unbranded.
- A stray empty directory `research_notes/Erd/u0151s 142 Opus research dossier/` (the "ő" of our folder name re-encoded as the literal text u0151) appeared at 11:11 PT during this run. Any script that takes the first entry of `research_notes` now reads the wrong folder. I selected our folder by name and did not touch the stray one.
- The team's verification story is sound where it is machine-checkable: the cutoff ladder and witnesses reproduce exactly. Its weak points are the same as it says: all verifiers are AI-written, the four-term upper certificates have only same-lane verifiers, and priority searches skipped MathSciNet and zbMATH (my own two web searches found no table beyond D=17).
- Time budget: all computations ran well under the 10 minute CPU and 2 GB limits; my code and logs are in the scratch folder, with copies of every written file under `delta_masters`.

## 10. Files written

`reconciled/D2PS_map.csv` (473 rows), `D2PS_claims.csv` (26), `D2PS_gaps.csv` (79), `D2PS_conflicts.csv` (16), `D2PS_nulls.csv` (10), `D2PS_imp.csv` (35 improvement findings for the repository campaign), and this note.
