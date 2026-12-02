AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, delta reader "mcode-opus", prefix D2MO), 2026-12-01 PT (2026-12-01 11:05).

# X2 - MCode and the other Opus lane: delta from d987d4dc2e to ee93511a59

Provenance. This delta update runs under claude-opus-5-5 for triage, verification, merging, report and QA, with claude-sonnet-5-5 as reader (this file). An earlier run of the same reader role, by claude-fable-5-2, stopped when the Fable usage limit was reached; it left a checks script, a JSON log and web captures but no CSV or note. Those were re-run against the final cut-off, extended and are credited as such. Everything here is another model's file (unreviewed) or our own recomputation; agreement between AI models is not confirmation.

## 0. Scope, cut-off, headline

- Scope: mcode-lab/, seats/mcode.md, seats/mcode-report.md (MCode, self-described as MiniMax Code) and opus-dossier/ (the other Claude Opus lane). BASE d987d4dc2e, CUT ee93511a59 (2026-12-01 10:19 PT). No file of the scope changed after the cut (9 later commits elsewhere).
- Delta: 37 files (25 added, 12 modified, 0 deleted) in 10 commits, 292,467 bytes at the cut. The four documents already read in the first edition (white paper, HANDOFF, checklist, review request) are byte-identical to the copies we read then (SHA-256 409702b8, d4aec830, b719847a, 5a798e68), so every earlier verdict on them stands.
- Headline. The delta advances the bounded-difference variant alpha_{k,D}, cyclic Roth caps and small finite N. It does not move any bound for r_k(N) and does not touch the asymptotic question of #142; MCode's own non-claims say so. What is new against our first edition: (1) the cache and result files that were missing then now exist and show that the cyclic-cap table has 52 numbers and 7 nulls, not 59 exact periods; (2) a second-pass audit of a third-party idea dump (MC14-MC22) with several checkable claims, one of which overstates the r_3 computational wall; (3) a rewritten verification harness; (4) a transcription of the Pollard-Codex theorem statements; (5) two ledger entries of the other Opus lane (G77, G78). We recomputed the key numbers with our own code and closed the Roth-escape statement for every period.

## 1. Delta inventory

| Group | Files | What they are |
|---|---|---|
| Documents, unchanged since first-edition reading | WHITE_PAPER_Erdos142.md (M, 48,007 B), HANDOFF.md (M, 9,091 B), ERDOS_142_INTEGRATION_CHECKLIST.md (A, 13,322 B), notes/REVIEW_REQUEST_ISSUE.md (A, 8,113 B) | white paper with section 3.7 and bug B3; second-pass handoff; build-standard checklist; external review request |
| New note | notes/pollard_codex_transcription.md (A, 2,552 B) | transcription of nine control-byte passages of the Pollard-Codex manuscript |
| Seat files | seats/mcode.md (A, 3,025 B), seats/mcode-report.md (A, 14,792 B) | charter; claim table, sections 1-8 plus a second pass (9-11) added 07:53 PT |
| Verifier and library | probe/mcode_alpha.py (M), mcode_verify.py (M, 21,408 B), test_mcode_alpha.py (A), benchmark_graph.py (A), requirements.txt (A) | solver; one-command verifier rewritten; unit tests; timing script; pins numpy 2.5.4, scipy 1.18.1 |
| Probes | mcode_roth_escape.py (A), mcode_results.py (A), mcode_rk.py (M), mcode_classify.py, mcode_conflict.py, mcode_frontier.py, mcode_selftest.py (M) | Roth-function probe; RESULTS builder; r_k MILP; small edits (headers, keys) |
| Integration scripts | mcode_seat.py, mcode_integrate.py, mcode_atlas_section.py, mcode_fix_conflicts.py (A); _patch_ledger.py, _patch_paper2.py, _patch_paper3.py, _split_claims_table.py, _fix_pagecount.py (A) | write seat files and register rows; patch a second repository's working copy |
| Results | results/roth_caps_cache.json, roth_escape.json, extended_cutoffs.json, bounded_period_sweep.json, rk_tables.json, rk_validation.json (A); frontier.json, frontier_classification.json (M) | evidence files that the first edition could not read |
| Other Opus lane | opus-dossier/DOSSIER_ROUND3.md (M, +2 rows G77, G78) | the only changed file of that lane |

Commits touching the scope: 830c244, ea0e96d, cffba7a, 5c125d3, d3efeca, bd3e836, 0c0638d, 2cfc42c, 2fd3de8, 78048a1 (all authored under the repository owner's account; attribution to a model rests on file text only).

## 2. Advances claimed (all are variants, none is progress on #142 itself)

| # | Statement (variant named) | Where | Evidence given | Novelty claimed | Cheap independent check | Importance |
|---|---|---|---|---|---|---|
| A1 | alpha_{5,6} = 11/17 (bounded-difference density, k=5, cutoff 6) | results/extended_cutoffs.json; report sec 2 | potential certificate, period-34 witness | yes ("NEW") | own potential fixpoint (done in the first edition: converges at 11/17, control 16/25 fails) | 3: new to our knowledge, a variant value |
| A2 | alpha_{4,7} = alpha_{4,8} = 6/11; alpha_{3,13..16} = 6/19 | same | same | yes | values are in the Raff-Zeilberger table; check N | 2: replication |
| A3 | Roth escape: at cutoff D=12 the optimal word (56/177, period 177) contains a step-13 progression; sup over periods p>=13 of the cyclic 3-AP-free density is 6/19; margin 2/3363 | report sec 3; WP 3.7; AGENTS.md | MILP caps for p<=60 (52 numbers) | not as a priority claim | check T (own potential fixpoint at D=12), check R (own cap_3 to p=63, window bound), check B (lift bound) | 3: confirmed and now closed for all p |
| A4 | Cyclic Roth function cap_3(Z_p), p=3..60 | roth_caps_cache.json | HiGHS MILP | no | own exhaustive search (cap3.cpp) | 2: 52 of 58 values exist; our values fill the rest |
| A5 | Three of 19 stored witnesses are not tight | report MC04 | exact recomputation | no | check F | 2 |
| A6 | Audit of a third-party dump: MC14-MC22 and MCC04-MCC12 | report sec 9-10 | arithmetic, arXiv ids, OEIS | no | arXiv pages, OEIS, enumeration (check H) | 2: eight of nine confirmed, MC19 corrected |
| A7 | One-command verifier with a stage replaying the six extended cutoffs | mcode_verify.py | code | no | static reading only; not run | 2 |
| A8 | Transcription of Pollard-Codex Theorem 1 and appendix lines | notes/pollard_codex_transcription.md | rendered-PDF comparison (claimed) | no | PDF text layer compared (Theorem 1 matches) | 2 |
| A9 | openai/math cannot be checked out on Windows (G77) | DOSSIER_ROUND3.md | path name | no | check O: confirmed | 3: completes our formal-build note |

Importance 5 is not assigned: nothing here changes our report's frontier tables or bottom line. A3 and A9 complete statements in our dossier (the Roth-escape tail; the Windows build status of the OpenAI artifact).

## 3. Claim highlights and our verdicts

Counts: 82 map rows (82 claims or claim groups; carry-over documents are mapped as groups because their files are unchanged). Verdicts are in D2MO_map.csv; the ones that matter:

1. **The cyclic-cap table is 52 numbers, not 59 exact values (error-in-model).** roth_caps_cache.json: 58 keys for p=3..60 plus the key 177; 52 numbers, 7 nulls (53, 55, 56, 57, 58, 59, 177). The registers at the cut (MC02, MCB05, ACAP1) already carry the correction, but seven MCode files and three generator scripts still say "59 periods exact". Our exhaustive branch-and-bound (cap3.cpp) gives every cap_3(Z_p) for p=3..63; it equals the 52 cache values and OEIS A304884 everywhere; at the cache nulls it gives 53:11, 55:11, 56:11, 57:12, 58:11, 59:12.
2. **The Roth-escape statement is true for every period (confirmed, closed).** (i) max over 13<=p<=63 of cap_3(Z_p)/p is 6/19 at p=19 (runner-up 4/13); (ii) for p>=64, averaging over the p cyclic windows of length 64 gives cap_3(Z_p)/p <= r_3(64)/64 = 20/64 = 5/16 < 6/19, with r_3(64)=20 by our exhaustive search; (iii) independently, a cyclic cap lifts to a periodic set avoiding all steps, so cap_3(Z_p)/p <= beta_3(13) = 6/19 for p>=14. Our first-edition closure relied on MCode's cache up to 60, which has holes; this version does not. Status: derived, unreviewed.
3. **alpha_{3,12} = 56/177 recomputed (confirmed).** Own potential fixpoint on the full graph (96,847 states, 140,840 edges, the numbers quoted in ATLAS): converges at 56/177; ratio 11023/35400 (just below) diverges. D=11 gives 1/3 and D=13 gives 6/19 by the same code. The certified period-177 word has 56 ones, avoids steps 1..12, fails at 13. Not run: MCode's code.
4. **alpha_{5,6} table row (error).** The report table gives "first progression difference 34" for (5,6); the witness's first 5-AP has difference 7. The value 11/17 stands.
5. **MC19 overclaims (error).** arXiv:2606.04016 (abstract read today) says the search for r_3(212) found no 44-set, which "supports but does not prove" r_3(212)=43; 18 hard chunks were closed with verified DRAT proofs, two resisted. The certified wall is N=211, not 212. AGENTS.md at the cut agrees (43 or 44).
6. **Citation checks (confirmed).** arXiv:2402.17995 is "Improved Bounds for Szemerédi's Theorem" (k>=5; MC10). arXiv:2302.07211 is the Bloom-Sisask exposition of Kelley-Meka (14 Feb 2023); EHPS is arXiv:2406.12290 (18 Jun 2024; MC18). Constant conversion (MC17): sqrt(ln 2)=0.8325546111576977, 2*sqrt(log2(24/7))=2.66654 (floats, numerical approximation).
7. **r_k tables (confirmed).** rk_tables.json (k=3 N<=40, k=4 N<=28, k=5 N<=20): 88 values equal OEIS A003002-A003004 and our exhaustive recomputation (rk.cpp, also r_3 up to N=64). Status of XMC-C-160 changes from unverifiable to confirmed.
8. **Verifier (static).** mcode_verify.py now covers the six extended cutoffs (stage 2b) and detects the vendored layout; seven other scripts read probe/reference/ or probe/results/, which do not exist in the tree, so they cannot run in place; mcode_selftest.py's precedence bug is fixed but its path is not.
9. **Other Opus lane.** G77 confirmed (AINTLIB revision 160e4466 has the path "2026-07-16T07:39:08Z", the only NTFS-forbidden path in 4,664 tree entries; fetched today). G78 is an unlogged observation. The lane's manifest is stale for DOSSIER_ROUND3.md, 9 tracked files are not listed, and two placeholders remain.

## 4. Status changes against our registers

| Our row | Before | After the delta | Evidence |
|---|---|---|---|
| XMC-G-040 / E142-G-1523 (Roth tail p>60) | fixed by our derived closure | still fixed, now on firmer ground (closure no longer relies on the cache holes) | checks R, B |
| XMC-G-042 / E142-G-0067 (Table 1 alpha_{5,5}) | open | open, unchanged | WP hash equal |
| XMC-G-043..053, 055, 071, 072 and their E142-G ids | open | open, unchanged | WP, HANDOFF, checklist hashes equal |
| XMC-G-050 / E142-G-0075 (Pollard-Codex transcription errors) | open | partly fixed: the new transcription gives the corrected denominator (log X)^(1-alpha); only Theorem 1 compared by us | PDF text layer, page 1 |
| XMC-G-057 / E142-G-0008 (empty frontier lists) | open | disappears by removal; evidence fields lost | check F |
| XMC-G-058 / E142-G-0009 (selftest cannot run) | open | partly fixed (precedence); path still wrong | check L |
| XMC-G-060 / E142-G-1595 (verifier misses headline values) | open | mostly fixed: stage 2b; Roth caps and tightness not covered | mcode_verify.py |
| XMC-G-062 / E142-G-0431 (layout mismatch) | open | partly fixed: one script adapted, seven not | check L |
| XMC-G-064 / E142-G-0683 (personal identifiers) | open | worsened: 8 more probe files carry a personal copyright line | check M |
| XMC-G-070 / E142-G-0434 (two divergent versions) | open | fixed: the documents are committed and equal to our copies | hashes |
| XMC-G-073 / E142-G-1330 (artefacts absent) | open | partly fixed: results/*.json present; RESULTS.json, README files absent | check L |
| XMC-C-160 (r_k cross-validation) | unverifiable | confirmed | checks E, S |
| XMC-C-392 (roth_escape.json absent) | unverifiable | file present; 7 null caps | check J |
| XMC-X-022 (sweep range p<=40 vs 60) | open | explained: stage 4 sweeps p<=40; the cap table covers p<=60 with nulls | mcode_verify.py, cache |
| XMC-G-074 / E142-G-1733 (model identity) | open | sharper conflict: M3.1-Flash in seat files, MiniMax 3.1 Pro in AGENTS.md | check M |

## 5. Errors and overclaims found (new)

1. "Exactly for 59 periods" (7 files) - error. 2. alpha_{5,6} first progression difference 34 - error. 3. Certified wall at least 212 (MC19, MCC11) - error. 4. "Three mutually independent routes / share no code" - error: M2 and M3 share a matrix builder; M1 ports the Codex algorithm. 5. Charter forbids editing other seats' files while the integration scripts edit shared files - conflict. 6. Seven scripts bound to missing directories; selftest path still wrong - bug. 7. Roth-escape stage B skips null caps silently; stage C docstring describes an unrun sweep - hole, issue. 8. frontier.json lost its evidence fields - issue. 9. mcode_results.py embeds the false finite-N inequality r_k(N) <= N alpha - error. 10. MC22 triple list is incomplete ((2,13,14) is missing) - issue. 11. MC16's "28 portals" is stale (88). 12. Stale register statuses (MC03, MC08, MC13). 13. AGENTS.md cites MC04/MCB04 for a sentence they do not support. 14. The MC prefix is shared with other lanes (MC23-MC29). Privacy, licensing, provenance: personal copyright lines (8 files), a personal name and ORCID pattern and an owner handle in public files (counted, not copied), drive-letter paths in 12 files, two e-mail-like strings in the other Opus lane's ledger. No file of the delta refers to, reuses or licenses our notes, report or site (searched at the cut).

## 6. The teams' own open issues

MC02 (cap table, now fixed by us), MC03, MC06 (k=4 beyond D=8, k=5 beyond D=6), MC09/MCC03 (O'Bryant crosswalk), MC11, MC12, G74-G78 of the other lane, the two unresolved TRUSTED_BUILD and APAP placeholders, r_3(212). They are in D2MO_gaps.csv (38 rows), D2MO_conflicts.csv (13), D2MO_nulls.csv (12).

## 7. Process and meta notes

- Correlated verification: MCode's re-derivations of the Neon audit were made after reading it; our checks are Claude-lineage. The independent pieces are our own C++ searches (caps, r_k) and potential fixpoints, which share no code with MCode's.
- The seat scoring rubric rewards finding errors; the register grew to 29 MC rows. Several rows are by other lanes under the same prefix.
- Unchecked on purpose: the second public repository (its handle would enter requests), the third-party idea dump, the Neon lane's Lean and Rust counts, the 12 other witnesses of MC21, MCC08, MCC10.
- No code of other teams was run; reads were read-only git.

## 8. Checks run (2026-12-01 PT; own code, exact arithmetic, scripts in the session scratchpad, not in the project)

| Script (SHA-256 prefix) | Checks |
|---|---|
| D2MO_checks.py (05beeac6ca1738c9) | INV, A-Q: inventory, own caps against cache and OEIS, lift bound, witnesses, extended cutoffs, r_k against OEIS, 256-family table, Farey gap, MC17/MC21/MC22 arithmetic, alpha_{5,5}, null counts, script layout, text audit, R-Z table, AINTLIB tree, opus manifest, register ids |
| D2MO_checks2.py (558582aa00367fd1) with cap3.cpp (0e674400d935e27b) and rk.cpp (0f9d33ba9bdd77cf) | R: cap_3(Z_p) p=3..63 and the closure; S: r_k exhaustive, 88 values |
| bd_check.py (c6cdda17115f39c8) | T: alpha_{3,D} for D=11, 12, 13 by potential fixpoint, with controls |
Primary pages read today: arXiv abs 2402.17995, 2302.07211, 2406.12290, 2606.04016; Raff-Zeilberger 0907.2831v2 table; GitHub API tree of the AINTLIB revision; text layer of the Pollard-Codex PDF page 1. erdosproblems.com was not fetched.

## 9. Files written

D2MO_map.csv, D2MO_gaps.csv, D2MO_conflicts.csv, D2MO_nulls.csv, D2MO_imp.csv (in the reconciled folder) and this note. Masters are kept in the session scratchpad under delta_masters.
