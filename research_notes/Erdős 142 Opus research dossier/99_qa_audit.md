AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, QA fixer), 2026-11-30 PT.

# 99 · QA audit of the Erdős #142 report

**What this is.** The record of the QA pass on `reports/Erdős 142 Opus research dossier.md`. Two QA reviewers (claude-opus-5-5 sessions) read the report: reviewer A for accuracy, reviewer B for standards, completeness and privacy. This file gives their summaries, one row for each of their 54 findings with its outcome, the privacy fixes made in workflow-2 files, and what is left for the next pass. All paths are relative to the project root. "I" is the QA fixer. Nothing here was checked by a human, and the QA pass is a same-model check, so it does not count as an independent verification pass under 00 §(d).

**Bottom line.**
- 54 findings: 25 from reviewer A (none high) and 29 from reviewer B (one high, QA-B-01).
- 46 were fixed in full. Five were fixed in the report, but a register or digest edit they also asked for was left for the next pass because it falls outside my write scope (QA-A-04, QA-A-16, QA-A-22, QA-A-24, QA-B-12). Two were recorded as QA notes only, because they need a registry reclassification (QA-A-21, QA-B-25). One needed no change (QA-B-29).
- Privacy: a re-scan of the report and all 118 in-scope workflow-2 files found no user identifiers and no absolute paths. The inferred real identity of a third party, which the registers attached to the forum account jleng01, was redacted in 32 lines of 19 files. Every row was kept.
- Found while fixing: the local git index shows that other agents have committed the whole notes folder, the registers, `reconciled/` and the report to the shared repository's main branch (commit 2e40860, 30 Nov 2026 07:25 PT, equal to origin/main as last fetched). The redacted lines therefore remain in the repository history. I made no commit and no push; my edits are uncommitted changes in the working tree.

## 1. Reviewer summaries

### 1.1 Reviewer A (accuracy)

QA reviewer A read the whole report (1,188 lines). It checked the report against 93_claims_ledger.csv, 95_conflicts_register.csv and .md, 94_gaps_registry.csv and .md, 96, 92_merge_log.csv, merge_decisions.csv, the cluster digests, notes 21–27 and 97, and the ledgers. It also checked against primary sources fetched on 2026-11-30 PT.

Register counts, recomputed with Python, all match the generated tables:
- 1,717 claims, the full tag × status table and 28 refuted rows.
- 1,762 gaps with class, status and severity sums, 85 of them high.
- 569 conflicts with status counts; the 65 open rows are exactly E142-X-411 to E142-X-475, and 107 rows have several origins.
- 2,006 map rows, with all per-team columns.
- 493 nulls by topic.
- The inputs table (1,870 / 1,943 / 757 + 32 + 48 = 837 / 498).

Further matches:
- Merge decisions 296/17/279/326 for claims and 490/113 for conflicts.
- 1,846 rows, 1,829 keys and 13 recurring keys.
- Per-cluster shares 35.0/23.5/21.7/2.3/0 and 31.1/28.0/27.4, and the rates 16.5%/1.6% and 16.3%/1.6%.
- The five register SHA-256 values.

No personal data or absolute paths appear in the report.

Primary spot-checks that came out consistent:
- arXiv: the 2302.07211 abstracts say 1/11 in v1 and v2 and 1/12 in v3. The MSP page gives received 20 Feb 2023, published 31 Dec 2023 and exponent 1/12.
- arXiv, Raghavan: the v1/v2/v3 times, no journal reference, and (log log N)^−1 in the abstract.
- arXiv: 2309.02353 and 2406.12290 each have one version and no journal reference, and LSS 2402.17995 v2 has none. 2401.12802 covers 𝔽_p^n only, so Hunter came first for the integers.
- arXiv: Green–Sawhney v2 Prop 9.1 gives the (log X)^{3/4} limit for square differences. Sabatini covers every finite group. Ergezer v1 is dated 31 May 2026.
- Also consistent: the MOR abstract; Lu's 2.22920646813; and Dahia, Fan–Lott, Cao, Karingula–Lovett, Yi–Gill–Bu, the 3SUM preprint and the CLP survey.
- 14 DOIs resolved through Crossref with matching volumes and pages.
- The Zenodo records for Strjker and Kıral.
- OEIS: the b-files A003002–A003005, A051013 and A262347, including the uniqueness set, the base-3 windows, the 56 submultiplicativity failures and the ratio ranges. The licence is CC BY-SA 4.0.
- formal-conjectures: the history of 142.lean (10 commits, c55b4a316a), main at 77fb06af3e, issues #8740/#7590/#7977/#8176, unmerged PRs #2834/#3350, and the SHA-256 of 142.lean and 3.lean.
- teorth problems.yaml at 9ccd48d (#3 "open (Lean)").
- openai/math at 3344da5: the README says 730 manuscripts in 375 families; lean/docs/159.md has the scope note; CONTENTS.md line 3793.
- All constants recomputed with mpmath: K_n, C and C2 values, the class constant 1.175235, the 2-D and 3-D walls, η = 0.0856, 10^{1.97e5} and 10^{1.65e7}.

The cross-cutting resolutions C1–C4 and C6–C22 and the trap list are applied correctly:
- no "1/9 refereed" and no "last edited 4 Apr";
- Raghavan's forms are layered, and 1/11 vs 1/12 is given by version;
- j ≤ 4096/512/64;
- L1/L2/L3 are kept apart;
- vacuity and the r_1 convention are handled.

25 findings remain, none high:
- Medium:
  - EHPS is presented as refereed in the headline, although register E142-X-426 is still open.
  - Section 1 calls both Lean bridges kernel-checked, although bridge (a) has a sorry.
  - "Limit points fill [1/3, 1/2]" is false and distorts ledger row E142-C-0348.
  - The EHPS crossover row compares against Behrend, not base 3.
  - β₅(6) = 11/17 and other adopted cross-model facts have no ledger row.
  - "Moved only in its third decimal" is false.
- Low: wording, dates, citations and stale register rows.

### 1.2 Reviewer B (standards, completeness, privacy)

QA reviewer B read all 1,188 lines of the report and checked them against 00 §0, §(a), §(c) and §(d). It edited no files.

What passes:
- The banner is present and dates are mostly PT.
- There is no "breakthrough", "solves" or "proves #142" language.
- Claim tags and a pass log are present, and P10 is honestly marked not run.
- All ten classes appear. Every class, status and severity cell in §15 matches a recount of 94_gaps_registry.csv: 1,762 rows, 85 high, 1,237 open and 13 unknown.
- These counts all match: the claims ledger (1,717 rows; 1,029 / 300 / 28 / 91 / 269), the conflicts (569; 65 open), the merge log (2,006 rows and every per-collection cell) and the null searches (493).
- All 13 named reasoning modes are present: 11 in §11, plus corecursive deduplication in §14 and recursive self-awareness in §17. All 19 zones have substantive content.
- Present: the portals (§10), the five teams' dedup (§14, with Grok flagged as a blindspot), the registry links, the handoffs (§18) and the user decisions (§18.1).
- All 144 relative links resolve, and all 41 tables are well-formed GFM.

Privacy scan of 119 files (the report, every file in reconciled/ including tools/, notes 25, 26a, 26b, 27 and 92–97):
- No drive-letter or user-profile paths.
- No operating-system user name, user's name, GitHub handle or e-mail address.
- The report's statement that it "contains no personal data and no absolute paths" holds.
- The only pattern matches are third-party names, a third-party GitHub handle and a public university URL (QA-B-29).
- Indirect or third-party privacy issues remain (QA-B-11, QA-B-12, QA-B-18).

Main defects:
- The AI-contribution statement fills in a human role, which the standards forbid (QA-B-01).
- "1,250 open" actually counts open plus unknown (QA-B-02).
- The abstract says that the existence of a formula "reduces to" regular variation, and several "no literature" or "nobody" statements are unhedged (QA-B-03, QA-B-04).
- A priority claim: "the first" Avoider–Enforcer data (QA-B-05).
- The bottom line omits the refuted and unchecked counts (QA-B-06).
- Several headline claims have no falsifier (QA-B-07), and several imported claims carry no grade (QA-B-08).
- No section is labelled limitations or threats to validity (QA-B-09).
- §18.1 omits the fidelity sign-off decision (QA-B-10).
- The registers repeat a third party's inferred identity (QA-B-11).
- Files the report links contain absolute local paths that no registry row covers (QA-B-12).
- About 30 cited works are missing from §20 (QA-B-13).
- Low-severity formatting and navigation items: an emphasis-rendering bug at line 602 (confirmed with GitHub's Markdown API), an unnumbered Conclusion and one wrong cross-reference.

## 2. Findings and outcomes

Section numbers in the "Location" column are the report's numbers after this pass: the Conclusion became §19, Methods §20 and References §21. "Outside write scope" means the change would edit a register, digest or note that this QA role was not assigned to edit except for privacy fixes. Each such item is listed in section 4.

| ID | Reviewer | Severity | Location | Problem | Outcome |
|---|---|---|---|---|---|
| QA-A-01 | A | medium | abstract; §3.2; §11.2; §12 Everything; §18.1 | EHPS's 2.220039 is called refereed, but EHPS is arXiv v1 only and "to appear" per author pages, with no DOI (register E142-X-426, open) | Fixed. The abstract says "lies between" and adds "Duke Math. J., to appear" per two author pages, unpublished, no DOI, and that the refereed Behrend constant is 2.354820. §3.2 says "accepted-but-unpublished record (register E142-X-426, open)". §11.2 and §12 say "refereed and accepted-unpublished". §18.1 says "EHPS 2.220039 as accepted-unpublished". |
| QA-A-02 | A | medium | §1, third paragraph | Both Lean bridges are called kernel-checked, but bridge (a) has a `sorry` (gluing lemma A3) | Fixed. Bridge (b) is now described as kernel-checked with QDT as a hypothesis and no `sorry`. Bridge (a) is described as kernel-checked except for the `sorry`'d A3, which is a paper proof of this dossier, unreviewed. |
| QA-A-03 | A | medium | §5 Precedents; §10 table, ℤ/Nℤ sum-free row | "Limit points fill [1/3, 1/2]" is false: the limit set is {1/3} ∪ {(p+1)/(3p) : p ≡ 2 mod 3} | Fixed in both places. §5 now gives the Diananda–Yap and Green–Ruzsa description and cites arXiv:math/0307142. I read that arXiv record on 30 Nov to confirm the title and authors. |
| QA-A-04 | A | medium | §7 crossover table | The 10^5416 and 10^274 crossovers are against Behrend's torus construction, not base 3, which contradicts the L = 219.72 crossover | Partly fixed. In the report, the row is relabelled and tagged numerical_approximation (local-CLT heuristic; E142-C-0723, unverified), and a base-3 row for EHPS's explicit formula is added (L = 219.72, N ≈ 10^66.1; E142-C-0716). Not fixed: the same mislabel at reconciled/R_k3-lower_digest.md §1.5 (line 110), which is outside write scope. |
| QA-A-05 | A | medium | §3.7; §14.1; §14.2 | β₅(6) = 11/17 and the OEIS licence are stated as fact without a claims-ledger row | Fixed, using the reviewer's alternative. Both facts are marked as recorded in the merge log only (XMC-C-046 for 11/17). The licence is tagged documentary and primary (re-read by reviewer A). A QA note in §14.2 gives the recomputed counts: 1,389 of 1,546 adopted map rows and 51 of 53 adopted new-to-us rows have no global ID. Adding the ledger rows is outside write scope. |
| QA-A-06 | A | medium | §11.11 | "The construction constant moved only in its third decimal" is false: it moved from 2.354820 to 2.220039 in 2024 | Fixed. The premise is corrected. The conjecture that the upper side is the more active frontier was re-examined and withdrawn: both sides moved, and in refereed or accepted terms the lower side moved more. A dated correction note is in the text. The conjecture about where a qualitative surprise is likelier is kept. |
| QA-A-07 | A | low | abstract; §15 heading | "1,250 open" counts open plus unknown | Fixed together with QA-B-02. The abstract now says "1,237 open and 13 of unknown status" and the heading says "1,250 open or unknown". I recounted both from 94_gaps_registry.csv. |
| QA-A-08 | A | low | §2.2 | "Not yet written in Lean anywhere" overgeneralises | Fixed with the reviewer's wording (E142-C-0074; E142-C-1031). |
| QA-A-09 | A | low | §12 Bizarre | The Er97c forcing convention rests on one aggregator | Fixed. The text now names Er75b, ErGr79, Er80 and Er81, and Er97c only per one aggregator (E142-X-449, open). |
| QA-A-10 | A | low | §7 | Wrong ledger ID for the refuted "asymptotic champion" claim | Fixed. The text cites E142-C-1442 and E142-C-0812 as refuted and E142-C-0722 as the corrected crossover. |
| QA-A-11 | A | low | §4.1 | "15 GiB" against 14.3 GiB elsewhere | Fixed: "14.3 GiB of peak memory". |
| QA-A-12 | A | low | §4.4 | Strjker's Lean v2 is called "kernel-checked" without saying who ran the check | Fixed. The text now says "kernel-checked only according to the author's own log (no CI; not replayed by anyone else)". |
| QA-A-13 | A | low | §3.2 table; §4 table | UTC dates are shown as PT | Fixed. EHPS: 17 Jun 2024 PT (18 Jun UTC). Lu: 22 Nov 2026 PT (23 Nov UTC). LaVerdi: 25 Nov 2026 18:04 PT (26 Nov UTC), from ledger row E142-C-0028. The ledger does not record the time zone of the Pollard–Codex date, so a QA note in the table says the PT date is unverified. |
| QA-A-14 | A | low | §3.6; §8 | The Cariboni b-file is misdated 2018 | Fixed. The text now says the b-file is undated and its companion maximal-span file is dated 2 Sep 2018. §8 says "Cariboni's b-file". |
| QA-A-15 | A | low | §6; §11.4 | The two sections give different Lemma G pair counts, and §6 gives no domain | Fixed. §6 gives N ≤ 72, 70 and 69, cites E142-C-0765 and mentions note 91's 11,653 pairs. §11.4 gives both counts. I wrote "a separate re-check on an independent code path" instead of "independent", because both checks are Claude-lane code. |
| QA-A-16 | A | low | §13.2 (also the generated §13.4 and §15.1 tables) | Stale open rows: E142-X-419, E142-X-460, E142-G-0862 and E142-G-0674 | Partly fixed. §13.2 now says which rows are settled elsewhere, and that with E142-X-470 at least three of the 65 "open" conflicts are settled. Not fixed: the register rows themselves, which are outside write scope. The generated tables still list them. |
| QA-A-17 | A | low | §5; §12 All | The BLS and MOR results are described wrongly | Fixed. BLS give 2^{O(r_k)} along infinitely many n. MOR give the sharp count for k ≥ 5 along infinitely many n, and 2^{O(r_k)} for all n. |
| QA-A-18 | A | low | §1; §11.8 | The vacuity argument is called a proof, and the Avoider–Enforcer data are called "the first" | Fixed together with QA-B-05. The vacuity result is now "an argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not read)". The Avoider–Enforcer data are described as not found in print by one search (§1) and, to our knowledge after one search, not published (§11.8). No priority claim remains. |
| QA-A-19 | A | low | §12 Weird; §1 | "Beat base 3 from N = 51,219" suggests every larger N, and §1 omits "Behrend-type" | Fixed. The text now says "first beat base 3 at N = 51,219 (and, among the families checked, at every N only from about 2.3·10⁸)". §1 says "first Behrend-type construction". |
| QA-A-20 | A | low | §12 Psycho | The other-family error range omits Codex/Astra's 0% | Fixed. All five rates are listed, followed by "the pattern is mixed". |
| QA-A-21 | A | low | §15.1, row E142-G-0001 | Printed errors in a preprint are classed "bug" | Not fixed in the registry: outside write scope, and regenerating §15 would need the report's ephemeral generator. A QA note in §15.1 gives the counts after reclassification (bug 16, none high; error 268, four high; issue 295), merged with QA-B-25. |
| QA-A-22 | A | low | §10 table, 𝔽_p^n row | The δ/n window [0.1727, log 2) is inconsistent with the row | Partly fixed. The report now gives [0.1726, 0.6161], and 0.6156 if 555tery's block holds, rounded outward from my recomputation: −ln 0.8414343723 = 0.172647, ln(1/√(7/24)) = 0.616072 and ln(1/√(73/250)) = 0.615501. Not fixed: the same cell in reconciled/R_analogues-connections_digest.md (line 36), outside write scope. |
| QA-A-23 | A | low | §1 | formal_status and formalized are conflated | Fixed. The text now says "formal_status 'unformalized' (no formal proof) and formalized 'yes' (a formal statement exists)". |
| QA-A-24 | A | low | §4.1 | `docs/159.md` should be `lean/docs/159.md` | Partly fixed: the report is corrected. Not fixed: reconciled/R_formal-ai_digest.md, outside write scope. |
| QA-A-25 | A | low | §3.2 | The name variant Strjker/Strijker is not mentioned | Fixed at the first mention, from ledger row E142-C-0081. |
| QA-B-01 | B | high | §20, AI-contribution statement | A model filled in a human role ("wrote the standards documents") | Fixed with the reviewer's wording. The statement now says the user "supplied the standards documents, which are themselves AI-assisted working documents (00, open item 14)", and that the user should state their own roles. |
| QA-B-02 | B | medium | abstract; §15 heading | Same as QA-A-07 | Fixed (see QA-A-07). |
| QA-B-03 | B | medium | abstract; §5 heading | "Reduces to regular variation" overstates what is proved | Fixed. The abstract uses the reviewer's sentence. I refined the §5 heading to "…; for Hardy-field formulas, regular variation is a necessary first condition", so that necessity is claimed only where it is proved. |
| QA-B-04 | B | medium | §1; §5; §10 portal table; §19 | Absence claims are unhedged | Fixed at all four listed places; the abstract is covered by QA-B-03. I also hedged the same pattern in §12 Nothing ("were found"). |
| QA-B-05 | B | medium | §1; §11.8 | Priority claim ("the first") | Fixed (see QA-A-18). |
| QA-B-06 | B | medium | abstract; §1 | The refuted and unchecked counts are omitted | Fixed. The abstract adds "(28 refuted; 360 unverified or not checked)". §1 lists all five statuses, and a new sentence points to §11.4, §13.3 and §16. |
| QA-B-07 | B | medium | §17.4 | Several headline claims have no falsifier | Fixed. Seven rows were added: Strjker; the human bound for k ≥ 4; certification above N = 186; β₅(6); Avoider–Enforcer; bridge (b); #7590 as the first report. |
| QA-B-08 | B | medium | §3.1, §3.2, §3.4, §3.6, §3.7, §7, §8.3, §10 | Imported claims carry no grade | Fixed at every listed item. Where only a human preprint's statement or introduction was read, I graded it *Unverified* (proof not checked). This follows the report's own §4 convention, where statement-only reads are Unverified, rather than the reviewer's example of *Partly*. Hunter is graded *Partly* (paper read, constant recomputed). |
| QA-B-09 | B | medium | §17.4; §17.5 | No section is labelled limitations or threats to validity | Fixed: both headings renamed. |
| QA-B-10 | B | medium | §18.1 | The fidelity sign-off and the timestamp and preregistration decisions are missing | Fixed: both decisions appended. |
| QA-B-11 | B | medium | registers and reconciled files | The registers repeat a third party's inferred real name next to the forum handle | Fixed. The redaction covers 32 lines in 19 workflow-2 files: the reviewer's 27 lines, plus 5 lines with the same inference where the handle is not on the same line. The name and the hints that identify the person were replaced by "a named researcher (inference unverified)" or "[name]", each followed by "redacted 2026-11-30". Every row was kept and no CSV changed shape. §18.1 records the redaction and leaves the user free to keep or reverse it. Details are in section 3. |
| QA-B-12 | B | medium | §18.1; out-of-scope files | Linked out-of-scope files contain absolute local paths, and §18.1 understates this | Partly fixed. §18.1 is rewritten, and it adds the git finding that the whole dossier, this report included, is committed on main at 2e40860. Not fixed: the registry concern row, which is outside write scope, and the files themselves, which are out of scope and which the coordinator scrubs. |
| QA-B-13 | B | medium | §21 references | About 30 works cited in the body are missing from the references | Fixed. An "Other works cited" table now lists 30 works, with identifiers and read status taken from the claims-ledger rows it cites. A QA note lists the §10-table works that still have no row. |
| QA-B-14 | B | low | report line 2 | The author line lacks the role | Fixed: "(workflow 2, report writer; QA findings applied by the workflow-2 QA fixer)". |
| QA-B-15 | B | low | §1; §2.3; §20 | Some dates are given in UTC only | Fixed: "14 May 2026 PT (15 May UTC)" and "03:28 PT (11:28 UTC)". |
| QA-B-16 | B | low | twelve listed lines | Tags outside D§5.1 are used ("derived", "heuristic", "speculation", "reported") | Fixed at every listed line. For consistency I also changed "label *reported*" to "GLM-vocabulary label *reported*" at its three occurrences (§3.2, the §4 table and §4.4). The EHPS-type crossover row now uses the ledger's tag. |
| QA-B-17 | B | low | §17.5 pass table | P5 counts self-checks, and there is no date or model column | Fixed. The P5 cell is rewritten (self-checks only; reviewer A's 14 Crossref checks noted as a same-model check), and a "Date and model" column is added. |
| QA-B-18 | B | low | §4.2; §12 Creepy; §14.3; §15.1 prose; §18.1 | Attributions to the user's account tie the user's identity to actions that are not yet confirmed | Fixed. All five places now use neutral wording and cite registry rows E142-G-0665, -0681, -0686, -0689 and -0690. §18.1 lists as a user decision the repository name that some registry rows still give with the account name removed. |
| QA-B-19 | B | low | title | The title can be read as a negative result | Fixed: "Erdős #142 remains open: no asymptotic formula for r_k(N) is known". |
| QA-B-20 | B | low | §1; §12 Unknown | The site's status pause is stated as settled fact although the register treats it as a moving target | Fixed, with one refinement: the 6 October post is cited as pausing statuses and new proof claims, as note 01 read it on 29 Nov, next to the "Comments (1)" and "Proof claims (0)" links seen on 29 Nov (00 open item 5; E142-X-534, moving target). |
| QA-B-21 | B | low | §1 | Wrong cross-reference | Fixed: now "section 13.2". |
| QA-B-22 | B | low | Conclusion | The Conclusion is unnumbered | Fixed. The Conclusion is now §19, Methods §20 and References §21, and the one cross-reference ("section 20") is updated. |
| QA-B-23 | B | low | §13.3, row E142-C-1317 | Unescaped asterisks render as emphasis | Fixed in the report by escaping them. The generator `fill_tables.py` was in another session's ephemeral scratchpad and could not be changed; §20 warns that a re-run would undo the fix. |
| QA-B-24 | B | low | §11.11 | "Sixteen analogues" should be fifteen | Fixed. |
| QA-B-25 | B | low | registry rows E142-G-0001, -0005, -0012, -0013 and -0015 | Rows that are not code defects are classed "bug" | Not fixed in the registry: outside write scope. A QA note in §15.1 covers it (see QA-A-21), with counts computed from 94_gaps_registry.csv. |
| QA-B-26 | B | low | §20 Deviations | The ledger's status vocabulary and its missing BS-B04 fields are not listed as deviations | Fixed. |
| QA-B-27 | B | low | §18 | No seat is assigned the high-severity replays | Fixed. The Neon note now covers the 555tery and OpenAI replays by a non-GPT, non-Claude family. The GLM and OpenCode note covers re-closing Ergezer's chunks with DRAT (SP-17). |
| QA-B-28 | B | low | §21, erdosproblems.com row | The site is not cited in its recommended format | Fixed: "T. F. Bloom, Erdős Problem #142, https://www.erdosproblems.com/142, accessed 2026-11-29 PT", in the format recorded in note 01. |
| QA-B-29 | B | low | scan result | Pattern matches that are false positives only | No change needed. My own scan reproduced the result: 119 files and 23 hits, every one a third-party substring or a public URL. |

## 3. Privacy fixes in workflow-2 files

### 3.1 Scans

In-scope files:
- the report;
- every file under `research_notes/Erdős 142 Opus research dossier/reconciled/`, including `tools/`;
- notes 25, 26a, 26b and 27;
- notes 92 to 97;
- this file, once written.

Patterns searched:
- drive-letter paths and user-profile folders;
- e-mail addresses;
- the operating-system user name;
- the owner's name, surname and GitHub handle.

The script read the identifiers at run time from the environment and from the project's agent file. They were never typed and were masked in the output.

Results:
- Before any edit: 119 files, 23 hits. All 23 are false positives: a third-party GitHub handle, a third party's name, a mathematician's surname, and a public university URL with a "users" path segment. This matches reviewer B.
- After every edit, with this file written: the same 23 hits and no others, in 120 files.
- Separately, I scanned for the inferred surname, leaving out the hyphenated "Leng–Sah–Sawhney" form. Before the redaction it occurred 71 times in 46 lines: 32 lines tied it to the forum account, and the other 14 cite the mathematician's published work (the LSS paper in other spellings, his equidistribution result and a shifted-prime result).
- After the redaction only those 14 lines remain (16 uses). None is near the handle, and no first-name hint remains near the handle.

### 3.2 Redaction of the forum account's inferred identity (QA-B-11)

How the redaction was made:
- Only exact substring replacements, 19 rules in all.
- Each replacement records "redacted 2026-11-30" in place.
- Every row was kept.
- Each CSV was parsed before and after; row count and column count were unchanged.
- The handle itself is public and stays, as the dossier's own rule asks ("write 'the forum user jleng01'", register E142-X-425).
- These identifying hints were also removed: a first-name form of address, "an LSS co-author", "a Leng–Sah–Sawhney co-author", and the surname-possessive phrases attached to the forum question.

| File | Lines changed | Replacements | SHA-256 before (first 16) | SHA-256 after (first 16) |
|---|---|---:|---|---|
| `reconciled/BG_claims.csv` | 196 | 2 | `091021e3300a39d4` | `76000e020e1d657e` |
| `reconciled/BG_conflicts.csv` | 52 | 1 | `e2cc4e5c7f7d89f7` | `9af33d2dec543004` |
| `reconciled/BG_gaps.csv` | 95 | 1 | `2ee3ea57215de8cd` | `71ccb70247d185c3` |
| `reconciled/FA_claims.csv` | 34 | 3 | `bfc4c0ede35531e3` | `a94ebf56b645116d` |
| `reconciled/FA_gaps.csv` | 62 | 1 | `4430c02e88f03812` | `f81c0fd9115e73ae` |
| `reconciled/ML_claims.csv` | 146 | 2 | `80517921b5b9e764` | `d18f4cbfba3935f9` |
| `reconciled/merge_decisions.csv` | 127, 128, 357, 884 | 10 | `c06a891c285951de` | `038136778efe2b5a` |
| `reconciled/R_beliefs-blockbusting_digest.md` | 149 | 1 | `5b0bc037413fac9b` | `76bfcd695cf57ff7` |
| `reconciled/XCA_gaps.csv` | 47 | 1 | `1c5a2616c5c9a77a` | `1c76a18da8c17c05` |
| `reconciled/XCA_map.csv` | 63 | 1 | `679a2ca57811afb8` | `d01054816d084131` |
| `reconciled/XM_codex-astra.md` | 36 | 1 | `78067a580debfead` | `159b5e104d16e08f` |
| `reconciled/XOO_gaps.csv` | 20, 128 | 2 | `05ac846c8e315866` | `4efc83b9eaabbbca` |
| `reconciled/XOO_map.csv` | 13, 49 | 3 | `0caaa0d7f59822d2` | `06c8fe8d5ea4246c` |
| `92_merge_log.csv` | 63, 1706, 1742 | 4 | `d89c077d97b61046` | `851a78cbf6011500` |
| `93_CLAIMS.md` | 1532, 1533 | 3 | `65454db81e5997ed` | `2ec6f8efde742199` |
| `93_claims_ledger.csv` | 1274, 1275 | 5 | `9f214fb048255e32` | `4db0650f6cc837d7` |
| `94_gaps_registry.csv` | 288, 289, 290, 657, 1619 | 5 | `8d8542d061f50fef` | `ac083c483114a358` |
| `95_conflicts_register.csv` | 426 | 1 | `58bd7edee9b67b0b` | `ac60aece0f24ed78` |
| `95_conflicts_register.md` | 3882 | 1 | `1b8359a9ef01fb96` | `583f89efbd01258a` |

Paths in the table are relative to `research_notes/Erdős 142 Opus research dossier/`. The full post-redaction hashes of the four registers that the report hashes are in the report's §20 "QA pass" paragraph. 96_null_search_register.md is unchanged.

Side effects:
- The "SHA-256 at read time" input table in 94 §1 now describes the pre-redaction versions of BG_gaps.csv, FA_gaps.csv, XCA_gaps.csv and XOO_gaps.csv.
- The register files' modification times now show 07:36 PT.

### 3.3 Absolute paths and identifiers in my scope

There were none to fix: no absolute path and no personal identifier of the user appears in any in-scope file, this one included.

## 4. Left for the coordinator or the next pass

Non-privacy edits to workflow-2 files, all outside this role's write scope:
- reconciled/R_k3-lower_digest.md §1.5, line 110: relabel the EHPS-type crossover row as "against Behrend's torus construction" (QA-A-04).
- reconciled/R_analogues-connections_digest.md, line 36: the δ/n cell for 𝔽_p^n, p large, should read [0.1726, 0.6161] (QA-A-22).
- reconciled/R_formal-ai_digest.md: `docs/159.md` should read `lean/docs/159.md` (QA-A-24).
- 94_gaps_registry.csv: reclassify E142-G-0001, -0005 and -0013 as error and E142-G-0012 and -0015 as issue, with a dated note that keeps each origin's class; then regenerate the §15 tables (QA-A-21, QA-B-25).
- 95_conflicts_register.csv and 94_gaps_registry.csv: record that E142-X-419 is settled by E142-C-1471 and E142-X-460 by E142-X-100, and that E142-G-0862 and E142-G-0674 are partly superseded by 26b §1.5 (QA-A-16).
- 93_claims_ledger.csv: add rows for adopted merge-log facts the report states, at least β₅(6) = 11/17 (XMC-C-046) and the OEIS licence (QA-A-05).
- 94_gaps_registry.csv: add one concern row listing the out-of-scope files with absolute paths below, without the path strings (QA-B-12).

Out-of-scope files, for the coordinator's scrub (read-only counts, taken today):
- Absolute local paths:
  - 00 (lines 11–15 and 19); 05 (line 3); 09 (line 7); 24 (line 10).
  - V_beliefs-games (4), V_blockbusting (7), V_computation-lit (9), V_computation (155), V_critique (88), V_extra-construction-frontier-compute (11), V_extra-ratio-question-and-erdos-sources (19) and V_structure-variants (13).
  - X_codex_astra_top_level (668) and X_other_opus_dossier (4, 11, 554).
  - Lines 2, 4 and 6 of three logs under erdos142-opus-computation/cross_model_audit/: logs/half_extension_py39.log, verify_rerun/codex_half/half_py39.log and verify_rerun/codex_p19/p19_py39.log.
- The forum account's inferred identity: notes 01, 04, 08a, 12, 14, 22 and 91; the ledgers V_blockbusting, V_critique, V_openai-2026-preprint and V_sources; X_codex_astra_top_level. That is 1 to 5 occurrences per file. Note 91 is outside both my list and the coordinator's list as given to me.
- Repository history: earlier versions of every redacted file are in commits up to 2e40860.

Report and tooling:
- The generator `fill_tables.py` should escape Markdown characters (QA-B-23).
- The table generator and the assertion script should be re-run against the post-redaction registers. Both are ephemeral and belong to another session.
- The PT date of the Pollard–Codex Diderot record needs its time zone (QA-A-13).
- The §10-table works without a reference row need identifiers (QA-B-13).

User decisions added to report §18.1:
- the statement-fidelity sign-off;
- timestamps and preregistration;
- whether to keep the identity redaction;
- whether the repository name that some registry rows mention should also be removed.

## 5. Checks after editing

- Report structure:
  - 42 tables, all well-formed: the original 41 plus "Other works cited".
  - 147 relative links, all resolving now that this file exists.
  - No unescaped asterisk pairs between alphanumerics.
  - No drive-letter path.
- Every edited passage was re-read in context after editing.
- Counts that the QA pass added or changed were recomputed from the registers. These include 1,237/13, 28/91/269, 1,389/1,546 and 51/53, the class counts after reclassification, and the Lemma G domains.
- Constants were recomputed with Python: the δ/n bounds, 2^219.72 ≈ 10^66.14, and the PT conversions of 18 Jun 2024 05:53 UTC, 23 Nov 2026 06:09 UTC and 30 Nov 2026 11:28 UTC.
- Report SHA-256: before this pass `7f0623d5d2f2fc192ed81528601eefe77b70e6827d1af2f63dfd91ecc856a968`. The final value after this pass is recorded in the QA fixer's return message; it is not repeated here, because writing it here would change the file it describes.

## 6. Method and provenance

**Evidence.**
- The registers and notes named above, read as data.
- The local git index, read with `ls-files`, `log`, `status` and `ls-tree`. I ran no fetch and made no commit.
- One primary web read: the arXiv abstract page of math/0307142, on 30 Nov 2026 PT. No personal data was sent.
- No other model's code was run.

**Scripts.** All are standard-library Python 3.12, run with `-I`. They live in my session scratchpad, not in the project, so the hashes identify them but do not preserve them.
- `privacy_scan.py` `4e17531d1da0969df7f051b4b638856d9f397286e0133d4ac6826b08e7277ca9`
- `name_scan.py` `bdf5e83ef714f014071d44fcdda8bb7ccbd27a75e99339b30c3f3bd8e8c596e6`
- `handle_scan.py` `e23f138d5142cbc2ded21e7d6e219c5393e558b9d561afcdcb6bf7c0121f9e62`
- `redact_identity.py` `f7623ab9723cf58afba9e1a93028b2dbec7aea640d282bfca66a2cdb0ced2fee`
- `path_count.py` `67735240c7272a00a27c3b4610b2e5f4cf0196037c5f653d45fcdac13b1ffbdf`
- `mergelog_check.py` `2350d3ae84c463518bbd42f91313680996758c0a2fe51ec9f58283c21bc710b4`
- `ref_ids.py` `6c5c63eb8b90373d594f00e563f217b844e4e403e404237a0f49a38a57ddf45f`
- `check_report.py` `067f0abc7f736a278ae8c1b6f93b4e2cd0c092dda25bbb9ddf2a17fb7c02bd7d`

**Deviations from the reviewers' suggested texts.** I changed four suggested texts, each for a reason given in its row:
- the §5 heading (QA-B-03);
- the site-status sentence (QA-B-20);
- "independent" re-check, which became "separate ... on an independent code path" (QA-A-15);
- the grade for statement-only human preprints (QA-B-08).

Reviewer B framed the identity redaction (QA-B-11) as a user decision. I made it because this role's task text directs the removal of personal identifiers from these files, and because it follows the dossier's own resolution in E142-X-425. The user can reverse it from the repository history.
