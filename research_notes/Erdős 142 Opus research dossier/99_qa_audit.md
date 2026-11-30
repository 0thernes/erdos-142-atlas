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
| QA-A-04 | A | medium | §7 crossover table | The 10^5416 and 10^274 crossovers are against Behrend's torus construction, not base 3, which contradicts the L = 219.72 crossover | Partly fixed. In the report, the row is relabelled and tagged numerical_approximation (local-CLT heuristic; E142-C-0723, unverified), and a base-3 row for EHPS's explicit formula is added (L = 219.72, N ≈ 10^66.1; E142-C-0716). Not fixed: the same mislabel at reconciled/R_k3-lower_digest.md §1.5 (line 110), which is outside write scope. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
| QA-A-05 | A | medium | §3.7; §14.1; §14.2 | β₅(6) = 11/17 and the OEIS licence are stated as fact without a claims-ledger row | Fixed, using the reviewer's alternative. Both facts are marked as recorded in the merge log only (XMC-C-046 for 11/17). The licence is tagged documentary and primary (re-read by reviewer A). A QA note in §14.2 gives the recomputed counts: 1,389 of 1,546 adopted map rows and 51 of 53 adopted new-to-us rows have no global ID. Adding the ledger rows is outside write scope. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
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
| QA-A-16 | A | low | §13.2 (also the generated §13.4 and §15.1 tables) | Stale open rows: E142-X-419, E142-X-460, E142-G-0862 and E142-G-0674 | Partly fixed. §13.2 now says which rows are settled elsewhere, and that with E142-X-470 at least three of the 65 "open" conflicts are settled. Not fixed: the register rows themselves, which are outside write scope. The generated tables still list them. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
| QA-A-17 | A | low | §5; §12 All | The BLS and MOR results are described wrongly | Fixed. BLS give 2^{O(r_k)} along infinitely many n. MOR give the sharp count for k ≥ 5 along infinitely many n, and 2^{O(r_k)} for all n. |
| QA-A-18 | A | low | §1; §11.8 | The vacuity argument is called a proof, and the Avoider–Enforcer data are called "the first" | Fixed together with QA-B-05. The vacuity result is now "an argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not read)". The Avoider–Enforcer data are described as not found in print by one search (§1) and, to our knowledge after one search, not published (§11.8). No priority claim remains. |
| QA-A-19 | A | low | §12 Weird; §1 | "Beat base 3 from N = 51,219" suggests every larger N, and §1 omits "Behrend-type" | Fixed. The text now says "first beat base 3 at N = 51,219 (and, among the families checked, at every N only from about 2.3·10⁸)". §1 says "first Behrend-type construction". |
| QA-A-20 | A | low | §12 Psycho | The other-family error range omits Codex/Astra's 0% | Fixed. All five rates are listed, followed by "the pattern is mixed". |
| QA-A-21 | A | low | §15.1, row E142-G-0001 | Printed errors in a preprint are classed "bug" | Not fixed in the registry: outside write scope, and regenerating §15 would need the report's ephemeral generator. A QA note in §15.1 gives the counts after reclassification (bug 16, none high; error 268, four high; issue 295), merged with QA-B-25. [Closed in the finalize pass, 2026-11-30 PT: see §7.5; the class table now shows error 268 with two high rows.] |
| QA-A-22 | A | low | §10 table, 𝔽_p^n row | The δ/n window [0.1727, log 2) is inconsistent with the row | Partly fixed. The report now gives [0.1726, 0.6161], and 0.6156 if 555tery's block holds, rounded outward from my recomputation: −ln 0.8414343723 = 0.172647, ln(1/√(7/24)) = 0.616072 and ln(1/√(73/250)) = 0.615501. Not fixed: the same cell in reconciled/R_analogues-connections_digest.md (line 36), outside write scope. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
| QA-A-23 | A | low | §1 | formal_status and formalized are conflated | Fixed. The text now says "formal_status 'unformalized' (no formal proof) and formalized 'yes' (a formal statement exists)". |
| QA-A-24 | A | low | §4.1 | `docs/159.md` should be `lean/docs/159.md` | Partly fixed: the report is corrected. Not fixed: reconciled/R_formal-ai_digest.md, outside write scope. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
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
| QA-B-12 | B | medium | §18.1; out-of-scope files | Linked out-of-scope files contain absolute local paths, and §18.1 understates this | Partly fixed. §18.1 is rewritten, and it adds the git finding that the whole dossier, this report included, is committed on main at 2e40860. Not fixed: the registry concern row, which is outside write scope, and the files themselves, which are out of scope and which the coordinator scrubs. [Closed in the finalize pass, 2026-11-30 PT: see §7.5; FV-01 and FV-02 in §8 complete it.] |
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
| QA-B-23 | B | low | §13.3, row E142-C-1317 | Unescaped asterisks render as emphasis | Fixed in the report by escaping them. The generator `fill_tables.py` was in another session's ephemeral scratchpad and could not be changed; §20 warns that a re-run would undo the fix. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
| QA-B-24 | B | low | §11.11 | "Sixteen analogues" should be fifteen | Fixed. |
| QA-B-25 | B | low | registry rows E142-G-0001, -0005, -0012, -0013 and -0015 | Rows that are not code defects are classed "bug" | Not fixed in the registry: outside write scope. A QA note in §15.1 covers it (see QA-A-21), with counts computed from 94_gaps_registry.csv. [Closed in the finalize pass, 2026-11-30 PT: see §7.5.] |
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

**Status after the finalize pass (2026-11-30 PT).** The register, digest and tooling items above were done in the finalize pass, and the out-of-scope scrub by the finalize privacy pass; §7 lists every edit and what is still open.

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

## 7. Finalize pass (2026-11-30 PT)

Prepared by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT. This section was generated by `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_qa_section.py` from the logs and checker runs it cites; its narrative paragraphs are fixed text.

**What this pass did.** It made the register, digest and report edits that §4 left for the next pass, closed the residue that the synthesis rows SY-G-001, SY-G-003 and SY-G-033 prescribe, preserved the report's generators in the project and re-synchronised the report. Rules followed: nothing was deleted, and every changed row keeps its text and carries a dated note beginning '[Finalize pass 2026-11-30 PT'; every number written was computed by a script and asserted against its source; only files in the three dossier folders were edited; no git command that changes state was run; no other model's code was run; nothing was fetched from the web.

**A process hazard found during the pass.** While this pass's first script was still untracked, another agent's repository maintenance (a reset to origin/main and a rebase, visible in the local reflog, read only) removed it for a moment and restored it double-encoded: its UTF-8 bytes were read as code page 437 and written back as UTF-8, and that copy was committed (commit a1d03aa). The script was restored from a master copy in the session scratchpad. Every script and log this pass wrote is now pure ASCII, with non-ASCII characters written as escapes, so that re-encoding cannot change them. A scan of the three dossier folders for the typical double-encoding marks found no other damaged file.

### 7.1 Generators preserved in the project

The four report scripts were copied from the report writer's ephemeral scratchpad into `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/`. Changes: a banner and author line; default paths that resolve from the script's own location (no absolute path remains); `fill_tables.py` regenerates existing GEN blocks, escapes asterisks (QA-B-23) and names the scripts by project path; `count_registers.py` puts the banner keys first and prints when no output path is given; `assert_numbers.py` builds every phrase whose number changed from the computed value and checks that stale phrases are gone; `check_tables.py` is unchanged apart from its default path. A fifth script, `sync_report_prose.py`, makes the anchored prose edits of §7.4.

| Script | SHA-256 of the scratchpad original | Preserved as | SHA-256 now |
|---|---|---|---|
| fill_tables.py | `3bca8761e095a44d4c2efa629c3aa4e5236a92e0681c4718d696f76ce4e40b46` | `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/fill_tables.py` | `848ffe9ce68f308bbb189faa2cbdac29466461ae72231e88d9b177d7e469b999` |
| count_registers.py | `a62112c19dcd3a319bb8798b0ae62ee15b457bcd2076c64edac9c1858d1eea68` | `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/count_registers.py` | `7820e74003e9c0e66e7b12a90b85ed915dc67199aa5c9c59aef3646e39e5f8f6` |
| check_tables.py | `41437a2a2de8d98bf68f5b3645438275423ba73e42d8ba167665f93ff758829e` | `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/check_tables.py` | `ff103f02bcdecb4fdc6e5ea1fcbc0fd6a99487ef1d51c9ab1c6ec081843dc807` |
| assert_numbers.py | `a3fa1c2f0fb30d843a72d00af7e3c5580f2f57855a5fef20d1135ec985efbda9` | `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/assert_numbers.py` | `3f4789ad2377950574fa050c817e6d69f748168ee7475eeb6ef6590376b985d7` |

The finalize scripts are `reconciled/tools/finalize_registers.py`, `reconciled/tools/finalize_text.py`, `reconciled/tools/report/sync_report_prose.py` and this generator; their current hashes are in §7.9. The hashes stored in the first two scripts' logs are those of the versions that made the edits; the scripts were revised afterwards (a deterministic §8 table in 94, an anchor fix, ASCII escapes and the banner on line 1), and a re-run of the final versions changes nothing (§7.8).

### 7.2 Register edits

`reconciled/tools/finalize_registers.py` (log `finalize_registers_log.json`) applied 130 edits. Each CSV record was rewritten in its own quoting style and line terminator; every other record of every file was verified to be byte-identical, and the md digests keep their CRLF line endings. Before editing, regenerating the md sections from the unedited CSVs reproduced the existing files exactly, and M2's own `severity_for()` reproduced every stored severity; severity was then recomputed with it for each row whose class or status changed. Rows of a merged group were kept at one status so that a re-run of merge_gaps.py would not fail. The merged registers record a few decisions that their cluster files do not (the class changes, E142-G-0862, E142-X-419, E142-X-460 and E142-X-470), as M1 and M2 did; after any re-run of merge_claims.py or merge_gaps.py, re-run finalize_registers.py.

| File | Rows before | Rows after | Rows changed | Rows added or line ending | SHA-256 before (16) | SHA-256 after (16) |
|---|---|---|---|---|---|---|
| `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv` | 1762 | 1764 | 16 | 2 | `ac083c483114a358` | `2b807f976b82cfbf` |
| `research_notes/Erdős 142 Opus research dossier/95_conflicts_register.csv` | 569 | 569 | 8 | 0 | `ac60aece0f24ed78` | `8bbffdb49a7534ff` |
| `research_notes/Erdős 142 Opus research dossier/93_claims_ledger.csv` | 1717 | 1719 | 3 | 2 | `4db0650f6cc837d7` | `e6745c6f39ecabbd` |
| `research_notes/Erdős 142 Opus research dossier/92_merge_log.csv` | 2006 | 2006 | 2 | 0 | `851a78cbf6011500` | `ff1feb8381e22cac` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/CO_conflicts.csv` | 50 | 50 | 2 | 0 | `8c002dea1be8700f` | `65c285490e8339fa` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/SC_conflicts.csv` | 61 | 61 | 1 | 0 | `4ed4e56d62409f96` | `53400a6ad0620be9` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XG1_conflicts.csv` | 28 | 28 | 2 | 0 | `2b9684e93ddef3f0` | `9d1b2a7fda9cbf94` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XG2_conflicts.csv` | 47 | 47 | 2 | 0 | `c01b34a26a00cdd5` | `e0fa1ce765510053` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XCA_conflicts.csv` | 24 | 24 | 1 | 0 | `2435fd6da6f44c57` | `7098e820d5335007` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XNE_conflicts.csv` | 33 | 33 | 1 | 0 | `20df309863332b4a` | `26bc28c24686ca9b` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/CO_gaps.csv` | 98 | 98 | 2 | 0 | `6fa64a5cea927344` | `05a9c69ef2644f24` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XG2_gaps.csv` | 198 | 198 | 2 | 0 | `1f73da773678cbfc` | `976c195fbfe88c1f` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XNE_gaps.csv` | 96 | 96 | 4 | 0 | `550929eb70d7bf2a` | `c334f90797c2d0f3` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XCA_gaps.csv` | 89 | 89 | 1 | 0 | `1c76a18da8c17c05` | `a91136e391503708` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/FV_claims.csv` | 43 | 43 | 1 | 0 | `18a5a1b50e637dd8` | `c366c78d1d8c5c3d` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/FV_gaps.csv` | 28 | 28 | 1 | 0 | `12967bd63a85f6a9` | `01c554a4e9db23d0` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/FV_conflicts.csv` | 12 | 12 | 1 | 0 | `ee55d196aa0533a7` | `7e4219194a0ca9c4` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/AC_claims.csv` | 219 | 219 | 1 | 0 | `0b9de06e76d2c9e6` | `8736a4daaa750c85` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/SY_gaps.csv` | 36 | 36 | 3 | 0 | `e5d58ac031b664fd` | `31e041e78e6e7729` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/UP_gaps.csv` | 104 | 104 | 1 | 0 | `d88215d9cd4a0a96` | `a33032414a5187dc` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/SC_gaps.csv` | 118 | 118 | 1 | 0 | `8ce132981dbfdf27` | `1e428be3fab63823` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/CO_claims.csv` | 214 | 214 | 1 | 0 | `e4dbf68bfd249bd9` | `908bc94226c064b1` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/BG_conflicts.csv` | 53 | 53 | 1 | 0 | `9af33d2dec543004` | `42544334913a3153` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XG2_map.csv` | 517 | 517 | 1 | 0 | `ac4229b65700c740` | `937ee7217e505cb9` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XNE_map.csv` | 253 | 253 | 1 | 0 | `b421502e8fd30d2f` | `b96a6f91e2e58acf` |
| `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md` |  |  | regenerated | CRLF | `967c562e2be45baf` | `e5a5bfe049374e78` |
| `research_notes/Erdős 142 Opus research dossier/95_conflicts_register.md` |  |  | regenerated | CRLF | `583f89efbd01258a` | `3b49aeac93d0f213` |
| `research_notes/Erdős 142 Opus research dossier/93_CLAIMS.md` |  |  | regenerated | CRLF | `2ec6f8efde742199` | `03166f6bf35edc1f` |

Every applied edit (appended notes and inserted qualifiers shortened; the CSVs hold the full text):

| File | Row | Field | Before → after | Reason |
|---|---|---|---|---|
| 94_gaps_registry.csv | E142-G-0001 | class | bug → error | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0001 | detail | appended: [Finalize pass 2026-11-30 PT: class bug -> error (QA-A-21, QA-B-25): printed errors in a preprint are errors, not code defects; under the user's defi… | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0005 | class | bug → error | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0005 | detail | appended: [Finalize pass 2026-11-30 PT: class bug -> error (QA-A-21, QA-B-25): a missing 3 <= k hypothesis in a formal statement is an error in the statement,… | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0013 | class | bug → error | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0013 | detail | appended: [Finalize pass 2026-11-30 PT: class bug -> error (QA-A-21, QA-B-25): a theorem printed false in a preprint is an error, not a code defect; under the… | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0012 | class | bug → issue | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0012 | detail | appended: [Finalize pass 2026-11-30 PT: class bug -> issue (QA-A-21, QA-B-25): a misnamed formal variant is a naming issue, not a code defect; under the user's… | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0012 | severity_reason | Open error in another model's files; it matters wherever the report cites them. → Open; linked to a 91 sub-problem. | severity rule for the new class |
| 94_gaps_registry.csv | E142-G-0015 | class | bug → issue | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0015 | detail | appended: [Finalize pass 2026-11-30 PT: class bug -> issue (QA-A-21, QA-B-25): a definitional degeneracy of Z/NZ (two conventions that disagree for even N) is… | QA-A-21, QA-B-25 |
| 94_gaps_registry.csv | E142-G-0862 | status | open → fixed | status open -> fixed (QA-A-16) |
| 94_gaps_registry.csv | E142-G-0862 | severity | high → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0862 | severity_reason | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0862 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed (QA-A-16). The gap as titled is closed by note 26b §1.4-§1.6: Kiral's three errata to Raghavan v3… | status open -> fixed (QA-A-16) |
| 94_gaps_registry.csv | E142-G-0674 | detail | appended: [Finalize pass 2026-11-30 PT: status reviewed (QA-A-16) and kept open. Partly superseded by note 26b §1.4-§1.6: Example 3.1 was checked (26b E2), the… | status reviewed (QA-A-16) and kept open |
| 94_gaps_registry.csv | E142-G-0024 | status | open → fixed | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0024 | severity | high → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0024 | severity_reason | Note 23 still states the refereed-only threshold as j <= 2048; the correct value is 4096. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0024 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. Note 23 now carries a dated inline correction next to each statement of j <= 2048, and the origin… | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0023 | status | open → fixed | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0023 | severity | high → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0023 | severity_reason | A cross-cutting resolution quotes a superseded threshold that the report writer is likely to reuse. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0023 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. Every register statement of 52,406 as the first win of the centred even-m sphere now carries the… | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0349 | status | open → fixed | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0349 | severity | medium → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0349 | severity_reason | Open; linked to a 91 sub-problem. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0349 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. FV-C-036 (ledger E142-C-0647) is marked refuted, FV-G-026 (E142-G-0713) refuted and FV-X-012 reso… | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0713 | status | open → refuted | status open -> refuted (SY-G-001): the grammar contains Maz… |
| 94_gaps_registry.csv | E142-G-0713 | severity | medium → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0713 | severity_reason | Open concern; affects secondary claims or process rather than a headline statement. → Closed (refuted); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0713 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> refuted (SY-G-001): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor d… | status open -> refuted (SY-G-001): the grammar contains Maz… |
| 94_gaps_registry.csv | E142-G-0032 | status | open → fixed | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0032 | severity | medium → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0032 | severity_reason | Open error in another model's files; it matters wherever the report cites them. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0032 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. AC-C-021 in reconciled/AC_claims.csv and its ledger row E142-C-0141 now carry glm_label verified… | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0350 | status | open → fixed | status open -> fixed |
| 94_gaps_registry.csv | E142-G-0350 | severity | medium → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0350 | severity_reason | Open; linked to a 91 sub-problem. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0350 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. The stale cluster rows now carry dated statuses: conflicts CO-X-035, SC-X-022, XG1-X-009, XG2-X-0… | status open -> fixed |
| 94_gaps_registry.csv | E142-G-1334 | status | open → fixed | status open -> fixed (SY-G-033, SY-X-010) |
| 94_gaps_registry.csv | E142-G-1334 | severity | medium → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-1334 | severity_reason | Open; linked to a 91 sub-problem. → Closed (fixed); kept for the record. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-1334 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed (SY-G-033, SY-X-010). The values now have this dossier's own exact checks: beta_3(19..26) = 8/27 (… | status open -> fixed (SY-G-033, SY-X-010) |
| 94_gaps_registry.csv | E142-G-0361 | status | open → accepted | status open -> accepted (SY-G-033, SY-X-004) |
| 94_gaps_registry.csv | E142-G-0361 | severity | medium → low | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0361 | severity_reason | Open; linked to a 91 sub-problem. → Accepted limitation; nothing pending. | severity rule for the new status |
| 94_gaps_registry.csv | E142-G-0361 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> accepted (SY-G-033, SY-X-004). Our records are settled by note 27 (E142-C-0458; E142-X-001). The Codex c… | status open -> accepted (SY-G-033, SY-X-004) |
| 94_gaps_registry.csv | E142-G-1759 | detail | inserted: [Finalize pass 2026-11-30 PT: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0… | E142-G-0023 |
| 94_gaps_registry.csv | E142-G-1763 | (row) | new row: concern / accepted / Absolute local paths in out-of-scope files that the report links (QA-B-12) | QA-B-12 |
| 94_gaps_registry.csv | E142-G-1764 | (row) | new row: concern / fixed / Inferred real identity of a forum account in older files (redacted 2026-11-30) | identity redaction |
| 95_conflicts_register.csv | E142-X-419 | status | open → resolved | QA-A-16 |
| 95_conflicts_register.csv | E142-X-419 | resolution | appended: [Finalize pass 2026-11-30 PT (QA-A-16): settled for side B by ledger row E142-C-1471 (UP-C-044, confirmed against arXiv:2302.07211v3 pp. 5-6), which… | QA-A-16 |
| 95_conflicts_register.csv | E142-X-419 | evidence | appended: ; E142-C-1471 (UP-C-044) | QA-A-16 |
| 95_conflicts_register.csv | E142-X-460 | status | open → resolved | QA-A-16 |
| 95_conflicts_register.csv | E142-X-460 | resolution | appended: [Finalize pass 2026-11-30 PT (QA-A-16): settled by E142-X-100. Green-Sawhney's exponent-3/4 barrier (arXiv:2411.17448v2 §9, Prop 9.1) concerns square… | QA-A-16 |
| 95_conflicts_register.csv | E142-X-460 | evidence | appended: ; E142-X-100 | QA-A-16 |
| 95_conflicts_register.csv | E142-X-470 | status | open → resolved | duplicate of E142-X-286 |
| 95_conflicts_register.csv | E142-X-470 | resolution | appended: [Finalize pass 2026-11-30 PT: same subject as E142-X-286, which is resolved: Proc. Roy. Soc. Edinburgh Sect. A 65(4) (1961), per the Cambridge articl… | duplicate of E142-X-286 |
| 95_conflicts_register.csv | E142-X-470 | evidence | appended: ; E142-X-286 | duplicate of E142-X-286 |
| 95_conflicts_register.csv | E142-X-286 | resolution | appended: [Finalize pass 2026-11-30 PT: the duplicate row E142-X-470 (origin SC-X-035, 1961 or 1962) is now closed as resolved by this row.] | cross-reference |
| 95_conflicts_register.csv | E142-X-001 | resolution | appended: [Finalize pass 2026-11-30 PT: the origin rows CO-X-035, SC-X-022, XG1-X-009, XG2-X-020, XCA-X-010 and XNE-X-001 are now closed as resolved in their c… | SY-G-033 |
| 95_conflicts_register.csv | E142-X-539 | resolution | appended: [Finalize pass 2026-11-30 PT: the origin rows CO-X-037 and XG1-X-011 are now closed as equivocations in their cluster files, with the date (SY-G-033)… | SY-G-033 |
| 95_conflicts_register.csv | E142-X-216 | resolution | appended: [Finalize pass 2026-11-30 PT: the origin row FV-X-012 in reconciled/FV_conflicts.csv is now closed as resolved, with the date (SY-G-001).] | SY-G-001 |
| 95_conflicts_register.csv | E142-X-102 | side_b | inserted: [Finalize pass 2026-11-30 PT: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0… | E142-G-0023 |
| 93_claims_ledger.csv | E142-C-0141 | glm_label | proof-checked → verified | SY-G-003 |
| 93_claims_ledger.csv | E142-C-0141 | correction_note | appended: [Finalize pass 2026-11-30 PT (SY-G-003, SY-C-010): glm_label proof-checked -> verified. No formal proof of Kelley-Meka exists (LeanAPAP's integer the… | SY-G-003 |
| 93_claims_ledger.csv | E142-C-0647 | verify_status | unverified → refuted | SY-G-001 |
| 93_claims_ledger.csv | E142-C-0647 | correction_note | appended: [Finalize pass 2026-11-30 PT (SY-G-001): unverified -> refuted. the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor di… | SY-G-001 |
| 93_claims_ledger.csv | E142-C-0848 | statement | inserted: [Finalize pass 2026-11-30 PT: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0… | E142-G-0023 |
| 93_claims_ledger.csv | E142-C-1718 | (row) | new row: beta_5(6) = 11/17: the largest density of an infinite 0/1 word with no five ones at positions x, x+d, ..., x+4d for any 1 <= d <= 6 is exactly 11/17.… | QA-A-05 |
| 93_claims_ledger.csv | E142-C-1719 | (row) | new row: The OEIS (sequence data and b-files, for example A003002-A003005) is made available under the Creative Commons Attribution-ShareAlike 4.0 licence (CC… | QA-A-05 |
| 92_merge_log.csv | XG2-C-155 | reason | inserted: [Finalize pass 2026-11-30 PT: for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0023)] | E142-G-0023 |
| 92_merge_log.csv | XNE-C-167 | reason | inserted: [Finalize pass 2026-11-30 PT: for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0023)] | E142-G-0023 |
| CO_conflicts.csv | CO-X-035 | status | open → resolved | SY-G-033 |
| CO_conflicts.csv | CO-X-035 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> resolved (SY-G-033, SY-X-004). Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (numerical, ex… | SY-G-033 |
| CO_conflicts.csv | CO-X-037 | status | open → equivocation | SY-G-033 |
| CO_conflicts.csv | CO-X-037 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> equivocation (SY-G-033, SY-X-009). Note 27 (PL-X-002): Neon's word has no affine image of the Cantor set… | SY-G-033 |
| SC_conflicts.csv | SC-X-022 | status | open → resolved | SY-G-033 |
| SC_conflicts.csv | SC-X-022 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> resolved (SY-G-033, SY-X-004). Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (numerical, ex… | SY-G-033 |
| XG1_conflicts.csv | XG1-X-009 | status | moving-target → resolved | SY-G-033 |
| XG1_conflicts.csv | XG1-X-009 | resolution | appended: [Finalize pass 2026-11-30 PT: status moving-target -> resolved (SY-G-033, SY-X-004). Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (nume… | SY-G-033 |
| XG1_conflicts.csv | XG1-X-011 | status | open → equivocation | SY-G-033 |
| XG1_conflicts.csv | XG1-X-011 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> equivocation (SY-G-033, SY-X-009). Note 27 (PL-X-002): Neon's word has no affine image of the Cantor set… | SY-G-033 |
| XG2_conflicts.csv | XG2-X-020 | status | open → resolved | SY-G-033 |
| XG2_conflicts.csv | XG2-X-020 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> resolved (SY-G-033, SY-X-004). Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (numerical, ex… | SY-G-033 |
| XG2_conflicts.csv | XG2-X-046 | resolution | appended: [Finalize pass 2026-11-30 PT: the centred even-digit sphere's 52,406 holds for bottom or symmetric windows; with an arbitrary translate its first win… | E142-G-0023 |
| XCA_conflicts.csv | XCA-X-010 | status | moving-target → resolved | SY-G-033 |
| XCA_conflicts.csv | XCA-X-010 | resolution | appended: [Finalize pass 2026-11-30 PT: status moving-target -> resolved (SY-G-033, SY-X-004). Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (nume… | SY-G-033 |
| XNE_conflicts.csv | XNE-X-001 | status | open → resolved | SY-G-033 |
| XNE_conflicts.csv | XNE-X-001 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> resolved (SY-G-033, SY-X-004). Note 27 settles beta_3(D) = 8/27 exactly for 19 <= D <= 26 (numerical, ex… | SY-G-033 |
| CO_gaps.csv | CO-G-051 | status | open → fixed | SY-G-033 |
| CO_gaps.csv | CO-G-051 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed, matching registry row E142-G-1459, which M2 fixed on 2026-11-30: note 27 recomputed beta_3(D) = 8… | SY-G-033 |
| CO_gaps.csv | CO-G-093 | status | open → fixed | SY-G-033 |
| CO_gaps.csv | CO-G-093 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed, matching registry row E142-G-0518, which M2 fixed on 2026-11-30: note 27 has been on disk since 2… | SY-G-033 |
| XG2_gaps.csv | XG2-G-002 | status | open → fixed | SY-G-033 |
| XG2_gaps.csv | XG2-G-002 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed, matching registry row E142-G-1459, which M2 fixed on 2026-11-30: note 27 recomputed beta_3(D) = 8… | SY-G-033 |
| XG2_gaps.csv | XG2-G-192 | status | open → fixed | SY-G-033 |
| XG2_gaps.csv | XG2-G-192 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed, matching registry row E142-G-0798, which M2 fixed on 2026-11-30: note 27 adds this dossier's own… | SY-G-033 |
| XNE_gaps.csv | XNE-G-096 | status | open → fixed | SY-G-033 |
| XNE_gaps.csv | XNE-G-096 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed, matching registry row E142-G-1524, which M2 fixed on 2026-11-30: note 27 has been on disk since 2… | SY-G-033 |
| XNE_gaps.csv | XNE-G-082 | status | open → fixed | SY-G-033 |
| XNE_gaps.csv | XNE-G-082 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed, matching registry row E142-G-0572, which M2 fixed on 2026-11-30: beta_3(20..26) = 8/27 is recompu… | SY-G-033 |
| XNE_gaps.csv | XNE-G-042 | status | open → fixed | SY-G-033 |
| XNE_gaps.csv | XNE-G-042 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed (SY-G-033, SY-X-010). The values now have this dossier's own exact checks: beta_3(19..26) = 8/27 (… | SY-G-033 |
| XNE_gaps.csv | XNE-G-036 | detail | inserted: [Finalize pass 2026-11-30 PT: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0… | E142-G-0023 |
| XCA_gaps.csv | XCA-G-047 | status | open → accepted | SY-G-033 |
| XCA_gaps.csv | XCA-G-047 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> accepted (SY-G-033, SY-X-004). Our records are settled by note 27 (E142-C-0458; E142-X-001). The Codex c… | SY-G-033 |
| FV_claims.csv | FV-C-036 | verify_status | unverified → refuted | SY-G-001 |
| FV_claims.csv | FV-C-036 | correction_note | appended: [Finalize pass 2026-11-30 PT (SY-G-001): unverified -> refuted. the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor di… | SY-G-001 |
| FV_gaps.csv | FV-G-026 | status | open → refuted | SY-G-001 |
| FV_gaps.csv | FV-G-026 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> refuted (SY-G-001): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor d… | SY-G-001 |
| FV_conflicts.csv | FV-X-012 | status | open → resolved | SY-G-001 |
| FV_conflicts.csv | FV-X-012 | resolution | appended: [Finalize pass 2026-11-30 PT: status open -> resolved (SY-G-001): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor… | SY-G-001 |
| AC_claims.csv | AC-C-021 | glm_label | proof-checked → verified | SY-G-003 |
| AC_claims.csv | AC-C-021 | correction_note | appended: [Finalize pass 2026-11-30 PT (SY-G-003, SY-C-010): glm_label proof-checked -> verified. No formal proof of Kelley-Meka exists (LeanAPAP's integer the… | SY-G-003 |
| SY_gaps.csv | SY-G-001 | status | open → fixed | E142-G-0349 |
| SY_gaps.csv | SY-G-001 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. FV-C-036 (ledger E142-C-0647) is marked refuted, FV-G-026 (E142-G-0713) refuted and FV-X-012 reso… | E142-G-0349 |
| SY_gaps.csv | SY-G-003 | status | open → fixed | E142-G-0032 |
| SY_gaps.csv | SY-G-003 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. AC-C-021 in reconciled/AC_claims.csv and its ledger row E142-C-0141 now carry glm_label verified… | E142-G-0032 |
| SY_gaps.csv | SY-G-033 | status | open → fixed | E142-G-0350 |
| SY_gaps.csv | SY-G-033 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. The stale cluster rows now carry dated statuses: conflicts CO-X-035, SC-X-022, XG1-X-009, XG2-X-0… | E142-G-0350 |
| UP_gaps.csv | UP-G-042 | status | open → fixed | E142-G-0024 |
| UP_gaps.csv | UP-G-042 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. Note 23 now carries a dated inline correction next to each statement of j <= 2048, and the origin… | E142-G-0024 |
| SC_gaps.csv | SC-G-109 | status | open → fixed | E142-G-0023 |
| SC_gaps.csv | SC-G-109 | detail | appended: [Finalize pass 2026-11-30 PT: status open -> fixed. Every register statement of 52,406 as the first win of the centred even-m sphere now carries the… | E142-G-0023 |
| CO_claims.csv | CO-C-108 | statement | inserted: [Finalize pass 2026-11-30 PT: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0… | E142-G-0023 |
| BG_conflicts.csv | BG-X-025 | side_b | inserted: [Finalize pass 2026-11-30 PT: 52,406 holds for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0… | E142-G-0023 |
| XG2_map.csv | XG2-C-155 | evidence | inserted: [Finalize pass 2026-11-30 PT: for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0023)] | E142-G-0023 |
| XNE_map.csv | XNE-C-167 | our_reference | inserted: [Finalize pass 2026-11-30 PT: for bottom or symmetric windows; with an arbitrary translate the first win is 51,219 (E142-X-103, E142-G-0023)] | E142-G-0023 |

Decisions worth stating:
- E142-G-0862 is fixed because the gap it names (no check beyond one counterexample) was closed by note 26b; Kıral's claim itself stays unverified, and that residue is carried by E142-G-0674 (kept open, with a dated note on what 26b superseded) and E142-G-0861.
- E142-G-1334 (XNE-G-042) is fixed: β₃(19..26), β₅(6) and β₄(7..8) now have this dossier's own exact checks and β₄(9..10) is derived; E142-G-0361 (XCA-G-047) is accepted, because the Codex corpus's interval contains the value and is another model's file.
- E142-G-1763 (absolute paths, QA-B-12) is accepted with medium severity: the prose files are scrubbed and the three raw logs stay as pinned evidence until the user decides. E142-G-1764 (identity redaction in older files) is fixed, reversible from history, and the decision is the user's.
- The OEIS licence conflict asked for by the task already exists as E142-X-383 (resolved), so no conflict row was added; the licence now has ledger row E142-C-1719.
- The 52,406 qualifier was added wherever a register row, merge-log reason or map row stated 52,406 as the first win without saying that it holds for bottom or symmetric windows only; conflict sides that quote the disputed value inside a row that already resolves it were left as quotes, except E142-X-102 and its origin BG-X-025, which got the qualifier as an editorial bracket.

### 7.3 Dated corrections in notes and digests

`reconciled/tools/finalize_text.py` (log `finalize_text_log.json`) appended 22 dated corrections inside the lines they correct, so that no sentence was deleted and no line number moved (registers cite note lines by number), and replaced 2 bare `docs/159.md` paths; two of the corrections cite the new ledger rows in the consensus table of note 92, whose generator (merge_claims.py) still has the old fallback text. Numbers in the corrections were computed and asserted against ledger rows E142-C-0574, E142-C-0783, E142-C-0706 and E142-C-0716.

| File:line | Reason | Inserted text (shortened) |
|---|---|---|
| `23_ratio_question_and_erdos_sources.md`:17 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the refereed-only threshold is j ≤ 4096 (k ≥ 4097), because the published Bloom–Sisask exposition states 1/12 and 1… |
| `23_ratio_question_and_erdos_sources.md`:29 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the published version states 1/12; 1/11 is only in the arXiv v1 and v2 abstracts (E142-X-212; ledger E142-C-0116).]… |
| `23_ratio_question_and_erdos_sources.md`:58 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the journal version states 1/12, so this row is the Kelley–Meka row above: k ≥ 4097 and j ∈ [3, 4096]; E142-X-212]** |
| `23_ratio_question_and_erdos_sources.md`:64 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the refereed-only answer is j ≤ 4096: the published Essential Number Theory version states 1/12, so the clause 'j ∈… |
| `23_ratio_question_and_erdos_sources.md`:69 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the refereed version uses 4096, with upper density ≥ 1/4094; E142-X-212.]** |
| `23_ratio_question_and_erdos_sources.md`:82 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: refereed j ≤ 4096; E142-X-212.]** |
| `23_ratio_question_and_erdos_sources.md`:394 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the refereed-only threshold is j ≤ 4096; E142-X-212.]** |
| `23_ratio_question_and_erdos_sources.md`:416 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: the refereed version is 4097/4096; E142-X-212.]** |
| `23_ratio_question_and_erdos_sources.md`:420 | E142-G-0024 | **[Correction, Finalize pass 2026-11-30 PT: refereed [3, 4096]; E142-X-212.]** |
| `25_formal_variants_fidelity_bridge.md`:225 | SY-G-001 | **[Correction, Finalize pass 2026-11-30 PT: refuted (SY-G-001): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, wi… |
| `25_formal_variants_fidelity_bridge.md`:225 | SY-G-001 | **[closed 2026-11-30: vacuous, not too weak; SY-G-001, E142-X-216]** |
| `25_formal_variants_fidelity_bridge.md`:482 | SY-G-001 | **[Correction, Finalize pass 2026-11-30 PT: refuted (SY-G-001; FV-G-026 now refuted): the grammar contains Mazzanti's basis (binary pow, truncated subtraction… |
| `25_formal_variants_fidelity_bridge.md`:500 | SY-G-001 | **[Correction, Finalize pass 2026-11-30 PT: resolved (SY-G-001; FV-X-012 now resolved): the grammar contains Mazzanti's basis (binary pow, truncated subtractio… |
| `25_formal_variants_fidelity_bridge.md`:504 | SY-G-001 | **[Correction, Finalize pass 2026-11-30 PT: not this grammar: the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with… |
| `25_formal_variants_fidelity_bridge.md`:519 | SY-G-001 | **[Update, Finalize pass 2026-11-30 PT: settled by SY-C-001 (E142-C-0644): the grammar expresses r_k itself, so the patched statement is vacuous.]** |
| `97_synthesis_reasoning_modes.md`:616 | SY-G-001 | [Finalize pass 2026-11-30 PT: 4.7% after FV-C-036 was closed as refuted (SY-G-001)] |
| `reconciled/R_k3-lower_digest.md`:110 | QA-A-04 | **[Finalize pass 2026-11-30 PT (QA-A-04): this row compares EHPS-type blocks against Behrend's torus construction, not against the base-3 set]** |
| `reconciled/R_k3-lower_digest.md`:110 | QA-A-04 | (numerical_approximation, local-CLT heuristic; E142-C-0723, unverified); against the base-3 set, EHPS's explicit lower-bound formula wins only from L = log₂N =… |
| `reconciled/R_analogues-connections_digest.md`:36 | QA-A-22 | **[Finalize pass 2026-11-30 PT (QA-A-22): read δ/n ∈ [0.1726, 0.6161], or [0.1726, 0.6156] if 555tery's block lemma holds: the lower end is −ln J_∞ = 0.172647… |
| `reconciled/R_formal-ai_digest.md`:78 | QA-A-24 | [Finalize pass 2026-11-30 PT (QA-A-24): the path is lean/docs/159.md in openai/math, corrected here and in §7.] |
| `reconciled/R_formal-ai_digest.md`:78 | QA-A-24 | docs/159.md -> lean/docs/159.md |
| `reconciled/R_formal-ai_digest.md`:187 | QA-A-24 | docs/159.md -> lean/docs/159.md |
| `92_cross_model_dedup.md`:144 | QA-A-05 | [Finalize pass 2026-11-30 PT: ledger row E142-C-1718 added] |
| `92_cross_model_dedup.md`:145 | QA-A-05 | [Finalize pass 2026-11-30 PT: ledger row E142-C-1719 added] |

### 7.4 Report re-synchronisation

`reconciled/tools/report/sync_report_prose.py` made 26 anchored edits to the report in 2 runs (log `sync_report_prose_log.json`): 25 in the first run, 1 in run 2 (the later run rewrote the new §20 paragraph after note 92's consensus cells were added); `fill_tables.py` then regenerated all 10 GEN blocks, including the §20 hash table with the final register hashes. QA notes resolved, each now a one-line record in place: §13.2 (stale open rows), §14.2 (adopted facts without ledger rows), §15.1 (five rows misclassified as bugs) and §20 (the generator not re-run; asterisk escaping). Also updated: the author line, the abstract's and §1's counts, §3.7 and §14.1 (ledger rows for β₅(6) and the OEIS licence), the §13 and §15 headings, the §13.1 Rankin row, §13.4, §14's merge summary, §15's build summary and §15.1, the §17.2 formal-variants share, §17.5's P9 row, two privacy sentences in §18.1, and a new §20 paragraph on this pass. Report SHA-256 before the pass `2980b85addfceb2209443f40b8fb9054be485f44d681c854a43509b87735cd0c`, after the last prose edit `100246b57cdebbe5323afeb6d41c3c74d602524e3d802feb3ea03f8f27113ed8`, final `292258ffc2f1259ae21fc7553255bf7e5024894c792ff7250d821f30da6fe481`; the first run's log entry was rebuilt from the first generation of this section (99_qa_audit.md section 7.4 as first generated, which quoted the run-1 log), because the second run had overwritten the log.

| Run | Kind | Anchor (start) | Result |
|---|---|---|---|
| 1 | sub | Prepared for the user by claude-opus-5-5 (workflow 2, report | applied |
| 1 | sub | 1,870 claim rows became 1,717 global claims (28 refuted; 360 | applied |
| 1 | sub | of 1,717 merged claims, 1,029 are confirmed, 300 corrected, | applied |
| 1 | sub | recorded only in merge-log row XMC-C-046, with no claims-led | applied |
| 1 | sub | ## 13. Errors, contradictions and refutations: 569 merged co | applied |
| 1 | sub | \| E142-X-286 vs E142-X-470 \| Rankin's publication year \| 196 | applied |
| 1 | line | The registers are honest about their own residue, and the re | applied |
| 1 | sub | The 65 open conflicts, generated from the CSV; | applied |
| 1 | after | 44 merged groups were split again because their rows disagre | applied |
| 1 | sub | recorded in merge-log rows only, with no claims-ledger row) | applied |
| 1 | tail | **QA note (30 November).** Facts adopted from other teams | applied |
| 1 | sub | \| β₅(6) = 11/17 \| XMC check A (merge-log XMC-C-046 only; no | applied |
| 1 | sub | \| OEIS data are CC BY-SA 4.0 \| glm-a check (merge-log only; | applied |
| 1 | sub | \| the grammar-patched statement is vacuous \| glm-a, note 97 | applied |
| 1 | sub | ## 15. Gaps, holes and blindspots: 1,762 registered rows, 1, | applied |
| 1 | after | 14 statuses were updated from later evidence (notes 25, 27 a | applied |
| 1 | sub | ### 15.1 The 85 high-severity rows | applied |
| 1 | sub | Two uncorrected errors that a report writer would be likely | applied |
| 1 | line | **QA note (30 November): five rows are misclassified as bugs | applied |
| 1 | sub | lowest for the formal-variants note (2.3%) and the plateau n | applied |
| 1 | sub | QA reviewer B's privacy scan of 119 workflow-2 files; | applied |
| 1 | sub | (no registry row lists all of them yet) | applied |
| 1 | sub | (the unredacted lines remain in the repository history and i | applied |
| 1 | after | a re-run of `fill_tables.py` would undo this unless the gene | applied |
| 1 | para | Finalize pass (30 November 2026 PT). | applied |
| 2 | para | Finalize pass (30 November 2026 PT). | replaced |

### 7.5 QA findings and §4 items closed

| Item | Done in this pass |
|---|---|
| QA-A-04 | reconciled/R_k3-lower_digest.md §1.5, line 110: the EHPS-type row is marked as compared against Behrend's torus construction, tagged numerical_approximation (E142-C-0723), and gives the base-3 crossover of EHPS's explicit formula (E142-C-0716). |
| QA-A-05 | Ledger rows E142-C-1718 (β₅(6) = 11/17) and E142-C-1719 (OEIS licence); the report cites them in §3.7, §14.1 and §14.2. No other QA-A finding names an adopted fact without a ledger row; QA-A-03 and QA-A-22 restate content of rows E142-C-0348, E142-C-0706 and E142-C-0065. |
| QA-A-16 | E142-X-419 and E142-X-460 resolved, E142-X-470 resolved by E142-X-286 (cross-referenced), E142-G-0862 fixed, E142-G-0674 reviewed and kept open with a dated note. |
| QA-A-21, QA-B-25 | E142-G-0001, -0005 and -0013 reclassified as error, -0012 and -0015 as issue, each with a dated note that keeps the origin's class; tables regenerated. |
| QA-A-22 | reconciled/R_analogues-connections_digest.md line 36: δ/n window corrected in a dated bracket. |
| QA-A-24 | reconciled/R_formal-ai_digest.md lines 78 and 187: lean/docs/159.md. |
| QA-B-12 | Registry row E142-G-1763 (accepted, medium); report §18.1 updated. |
| QA-B-11 (older files) | Registry row E142-G-1764 (fixed); report §17.5 and §18.1 updated. |
| QA-B-23 | fill_tables.py escapes asterisks and was re-run. |
| §4, report and tooling | Generator and assertion script re-run on the final registers. |
| SY-G-001, SY-G-003, SY-G-033 | Closed in the cluster files and the registers (E142-G-0349, -0032, -0350). |
| E142-G-0023, E142-G-0024 | 52,406 qualified in every register statement; note 23 corrected inline; both fixed. |

### 7.6 Counts after the pass

| Quantity | Value |
|---|---|
| claims ledger rows | 1719 |
| … from the M1 merge | 1717 |
| … added in the finalize pass | 2 |
| claims confirmed | 1031 |
| claims corrected | 300 |
| claims refuted | 29 |
| claims unverified | 90 |
| claims not-checked | 269 |
| gap registry rows | 1764 |
| … from the M2 merge | 1762 |
| … added in the finalize pass | 2 |
| gaps open | 1228 |
| gaps unknown | 13 |
| gaps accepted | 114 |
| gaps fixed | 375 |
| gaps refuted | 34 |
| gaps open or unknown | 1241 |
| gaps severity high | 82 |
| gaps severity medium | 1027 |
| gaps severity low | 655 |
| gaps class bug | 16 |
| gaps class error | 268 |
| gaps class issue | 295 |
| gaps class problem | 75 |
| gaps class concern | 152 |
| gaps class dilemma | 32 |
| gaps class conflict | 19 |
| gaps class gap | 680 |
| gaps class hole | 82 |
| gaps class blindspot | 145 |
| conflicts | 569 |
| conflicts resolved | 413 |
| conflicts open | 62 |
| conflicts source-dependent | 41 |
| conflicts moving-target | 22 |
| conflicts equivocation | 31 |
| merge-log rows | 2006 |

### 7.7 The finalize privacy pass (reported by the privacy-scrub agent)

Another finalize-pass agent scrubbed the workflow-1 files before this pass, with `reconciled/tools/privacy_scrub_w1.py` (log `privacy_scrub_w1_log.json`). Its report, condensed:
- Task A (paths): drive-letter paths and shortened scratchpad references replaced by the placeholders <session scratchpad>/, <project root>/, <user's white-papers folder>/ and <user's repo-checklist folder>/, keeping the rest of each path (and, in note 00, file names, versions and hashes).
- Task B (identity): every known line naming the inferred identity of the forum account, plus the further lines its scan found, now reads 'the forum user jleng01', 'a named researcher' or '[name]', followed by a redaction mark dated 2026-11-30; citations of the LSS paper and of the mathematician's own published work, and the author of Conceptual Blockbusting in note 12, were not touched; the replacements that remove a first-name form of address read 'name redacted 2026-11-30'.
- Method: one rule per line, located between two anchors and checked by SHA-256, so the script stores no path and no name; asserted that line counts, '|' counts and backtick counts did not change and that only the targeted lines changed; a dry run before --apply; a second --apply changes nothing; the three raw logs were not edited and still match their manifests.
- Left unchanged: the raw Python logs under `erdos142-opus-computation/cross_model_audit/` (Python tracebacks with the project-root path; pinned by manifests); false positives in third-party words, public university URLs and one published third-party e-mail address; a file URL of the user-profile kind whose user segment is an ellipsis (V_meaning-logic.md); an untracked bytecode cache (`erdos142-opus-computation/verify_rerun/src/__pycache__/`) that embeds the project-root path; compiler build paths inside the compiled executables (third-party).
- Its own problems: a transient bytecode cache of its script, deleted before the apply run; one judgement call on a sibling-workspace path; the pre-scrub text remains in the repository history; the QA-B-12 registry row and this status update were left for this pass (now done); the remaining 'a leading expert' wording and other forum handles shown as surnames are for the user to decide.

Cross-check from its log: 23 path replacements in 14 files, 35 identity replacements in 17 files, 53 lines in 27 files changed in all; its post-apply scan covered 466 text files with 0 decode errors, and each of the 3 raw logs matches its manifest: True. This pass did not re-run that script. Its own scan of the 47 files it wrote or regenerated (identifiers read at run time, never written) found 0 user identifiers, absolute paths or e-mail addresses, and 3 'users' path segments, all in public university URLs (third-party, as in QA-B-29).

### 7.8 Generator and checker outputs (fresh runs)

`check_tables.py` on the report:

```
tables 42 bad rows 0
```

`assert_numbers.py` on the report and the registers:

```
OK  | in-prose: True | value-match: True | 1,870 claim rows became 1,717 global claims (1,719 ledger rows after the finalize pass; 29 refuted; 359 unverified or not checked)
OK  | in-prose: True | value-match: True | 837 conflict rows became 569 conflicts (62 still open)
OK  | in-prose: True | value-match: True | 1,943 gap rows became a 1,762-row registry (1,764 rows after the finalize pass; 1,228 open and 13 of unknown status, 82 high severity)
OK  | in-prose: True | value-match: True | 498 null searches became 493
OK  | in-prose: True | value-match: True | of the 1,719 claims in the ledger (1,717 merged and 2 added in the finalize pass), 1,031 are confirmed, 300 corrected, 29 refuted, 90 unverified and 2
OK  | in-prose: True | value-match: True | claims-ledger row E142-C-1718, added in the finalize pass from merge-log row XMC-C-046
OK  | in-prose: True | value-match: True | 569 merged conflicts, 62 still open
OK  | in-prose: True | value-match: True | **837 input rows became 569 global conflicts**, of which 107 were built from two or more origins, after 490 merge and 113 keep-apart decisions
OK  | in-prose: True | value-match: True | The 62 open conflicts, generated from the CSV
OK  | in-prose: True | value-match: True | so 62 conflicts remain open
OK  | in-prose: True | value-match: True | the duplicate row E142-X-470, kept apart by the merge, said "open" until the finalize pass closed it as resolved by E142-X-286 | resolved |
OK  | in-prose: True | value-match: True | 1,870 cluster claim rows became 1,717 global claims after 296 claim-merge decisions (17 on identical normalised keys, 279 on reviewed near-duplicates)
OK  | in-prose: True | value-match: True | The finalize pass of 30 November added 2 ledger rows for adopted facts that this report states (E142-C-1718 and E142-C-1719)
OK  | in-prose: True | value-match: True | six mappers produced 2,006 map rows
OK  | in-prose: True | value-match: True | claims-ledger row E142-C-1719, added in the finalize pass; register E142-X-383
OK  | in-prose: True | value-match: True | 1,389 of the 1,546 adopted map rows, and 51 of the 53 adopted "new-to-us" rows, still carry no global claim ID
OK  | in-prose: True | value-match: True | | β₅(6) = 11/17 | E142-C-1718 (XMC check A; merge-log XMC-C-046) |
OK  | in-prose: True | value-match: True | | OEIS data are CC BY-SA 4.0 | E142-C-1719 (glm-a check; register E142-X-383) |
OK  | in-prose: True | value-match: True | 0% (Codex/Astra)
OK  | in-prose: True | value-match: True | 3.2% (the other Claude lane)
OK  | in-prose: True | value-match: True | 9.8% (GLM)
OK  | in-prose: True | value-match: True | 11.9% (Neon)
OK  | in-prose: True | value-match: True | 14.0% (MiniMax)
OK  | in-prose: True | value-match: True | ## 15. Gaps, holes and blindspots: 1,764 registered rows, 1,241 open or unknown, 82 high severity
OK  | in-prose: True | value-match: True | 1,943 phase-1 rows from 21 register files were merged into **1,762 registry rows**, of which 348 rows were folded into 140 hand-reviewed groups
OK  | in-prose: True | value-match: True | 25 rows of the GLM findings register
OK  | in-prose: True | value-match: True | 2 rows were added for critique-90 items
OK  | in-prose: True | value-match: True | reclassified 5 rows, updated 9 statuses and added 2 rows (1,764 rows in all)
OK  | in-prose: True | value-match: True | 88 "see also" links
OK  | in-prose: True | value-match: True | all 57 sub-problems
OK  | in-prose: True | value-match: True | ### 15.1 The 82 high-severity rows
OK  | in-prose: True | value-match: True | reclassified E142-G-0001, E142-G-0005 and E142-G-0013 as errors and E142-G-0012 and E142-G-0015 as issues
OK  | in-prose: True | value-match: True | were high until the finalize pass corrected them in place and closed their rows (E142-G-0024, E142-G-0023)
OK  | in-prose: True | value-match: True | 16.5% corrected and 1.6% refuted among the 1,846 claim rows
OK  | in-prose: True | value-match: True | (16.3% and 1.6% among all 1,870)
OK  | in-prose: True | value-match: True | beliefs and blockbusting (35.0%)
OK  | in-prose: True | value-match: True | the k = 3 lower bounds (23.5%)
OK  | in-prose: True | value-match: True | ratio cluster (21.7%)
OK  | in-prose: True | value-match: True | formal-variants note (4.7%, after the finalize pass closed FV-C-036 as refuted)
OK  | in-prose: True | value-match: True | plateau note (0%)
OK  | in-prose: True | value-match: True | analogues (31.1%)
OK  | in-prose: True | value-match: True | structure and critique (28.0%)
OK  | in-prose: True | value-match: True | imported upper bounds (27.4%)
OK  | in-prose: True | value-match: True | 1,829 distinct keys in 1,846 claim rows
OK  | in-prose: True | value-match: True | only 13 recurred
OK  | in-prose: True | value-match: True | the 32 rows of critique 90's contradiction table and the 48 conflict rows
OK  | in-prose: True | value-match: True | bring the conflict inputs to the 837 of section 13
OK  | in-prose: True | value-match: True | the finalize privacy pass of the workflow-1 files (registry E142-G-1763, E142-G-1764)
OK  | in-prose: True | value-match: True | (registry row E142-G-1763 since the finalize pass;
OK  | in-prose: True | value-match: True | redacted by the finalize privacy pass on 30 November, registry E142-G-1764)
OK  | in-prose: True | value-match: True | **Finalize pass (30 November 2026 PT).**
OK  | stale phrase absent: True | 65 still open
OK  | stale phrase absent: True | 1,762 registered rows
OK  | stale phrase absent: True | 1,250 open or unknown
OK  | stale phrase absent: True | The 85 high-severity rows
OK  | stale phrase absent: True | 1,237 open and 13
OK  | stale phrase absent: True | of 1,717 merged claims
OK  | stale phrase absent: True | 28 refuted; 360
OK  | stale phrase absent: True | formal-variants note (2.3%)
OK  | stale phrase absent: True | no ledger row)
OK  | stale phrase absent: True | merge-log only; no ledger row
OK  | stale phrase absent: True | is for the next registry pass
OK  | stale phrase absent: True | left to the next ledger pass
OK  | stale phrase absent: True | no registry row lists all of them yet
OK  | stale phrase absent: True | still says "open"
shares {'codex': 0.0, 'opus': 3.2, 'glm': 9.8, 'neon': 11.9, 'mcode': 14.0} corr {'BG': 35.0, 'LO': 23.5, 'KR': 21.7, 'FV': 4.7, 'PL': 0.0} unv {'AC': 31.1, 'SC': 28.0, 'IU': 27.4} keys 1829 1846 13
51 of 51 count checks passed; 14 of 14 stale phrases absent
ALL OK
```

`finalize_registers.py --check-md` and `--dry-run` (summary lines):

```
md reproduction: {'94': True, '95': True, '93': True} | severity rule mismatches: 0 []
{"claims": {"not-checked": 269, "confirmed": 1031, "corrected": 300, "unverified": 90, "refuted": 29}, "claims_total": 1719, "gaps_total": 1764, "gaps_status": {"open": 1228, "accepted": 114, "fixed": 375, "refuted": 34, "unknown": 13}, "gaps_class": {"error": 268, "bug": 16, "issue": 295, "problem": 75, "concern": 152, "dilemma": 32, "conflict": 19, "gap": 680, "hole": 82, "blindspot": 145}, "gaps_severity": {"high": 82, "medium": 1027, "low": 655}, "conflicts_total": 569, "conflicts_status": {"resolved": 413, "open": 62, "source-dependent": 41, "moving-target": 22, "equivocation": 31}}
edits applied in memory: 0
md changes: {'94': False, '95': False, '93': False}
```

`finalize_text.py --dry-run`: 22 corrections present, 0 to apply. `sync_report_prose.py --dry-run`: 25 edits present, 0 to apply. `count_registers.py`: `ok 1719 1764 569 498 493 2006`.

### 7.9 Hashes of the files this pass wrote or regenerated

| File | SHA-256 |
|---|---|
| `research_notes/Erdős 142 Opus research dossier/92_merge_log.csv` | `ff1feb8381e22cac0654fa0ea1c261ac46ee5702aa7fa1ce22281f4e49e61a69` |
| `research_notes/Erdős 142 Opus research dossier/93_claims_ledger.csv` | `e6745c6f39ecabbd0bc16653e8fa9c59f4d9401ddb090f9216191031d3393f8f` |
| `research_notes/Erdős 142 Opus research dossier/93_CLAIMS.md` | `03166f6bf35edc1fe8baf42db2a8243368ae6076461ae70f6a5a1b4489b3c7b7` |
| `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv` | `2b807f976b82cfbf3ad345de0dbfd9581c8e30ad963b674488d6e2304f31be46` |
| `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md` | `e5a5bfe049374e7819bbcde63c424eb884503440c1d84b3d628d8a751070e280` |
| `research_notes/Erdős 142 Opus research dossier/95_conflicts_register.csv` | `8bbffdb49a7534ffd38abc3d30d4689b10a82223e31851b48efc7e7c1e5fa53c` |
| `research_notes/Erdős 142 Opus research dossier/95_conflicts_register.md` | `3b49aeac93d0f213748038e83d9c398ea2815c5d13b097e1e26c1f5ce6570773` |
| `research_notes/Erdős 142 Opus research dossier/96_null_search_register.md` | `01753c99228e842886f905937b2f1c80cb36ddde30e633b91eb676d382b2ee19` |
| `research_notes/Erdős 142 Opus research dossier/92_cross_model_dedup.md` | `d76f058b4566535a41ef9864e80219f9b0316ed35754956d1c0317d484a19f80` |
| `research_notes/Erdős 142 Opus research dossier/23_ratio_question_and_erdos_sources.md` | `938c147607e2fcd2b8aa2d61d011a1ae41d90452417d90762f05dca47878f6ee` |
| `research_notes/Erdős 142 Opus research dossier/25_formal_variants_fidelity_bridge.md` | `10ca98ea3e72f3c5a5b5da99be7ca6ef3326d9d0ff1d1d867f04f7dd10d27db5` |
| `research_notes/Erdős 142 Opus research dossier/97_synthesis_reasoning_modes.md` | `ba6a677dea72dd79627ac50c55e64a26d45f5d2b65d94cd97adcdd26d61c577e` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/R_k3-lower_digest.md` | `d3ba9076f4cc62f2ae4eeadb63674822872acb67a9424c3ffb5e0721635866ab` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/R_analogues-connections_digest.md` | `a5e0b9101204e988dada2b69b8a9bdaf129dccf8f3b929ac24e66e43e01be0dc` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/R_formal-ai_digest.md` | `0e08f4f3e8325a24e11b731b3f83cd7d6f127cc00dac8dfa19b501e97a7ce0ab` |
| `reports/Erdős 142 Opus research dossier.md` | `292258ffc2f1259ae21fc7553255bf7e5024894c792ff7250d821f30da6fe481` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_registers.py` | `a5e8bf01eecd11d8a557c8260986f96880ae37d86393f50644e6c3e8a2dd6563` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_registers_log.json` | `cef2d1bbbca7672abd48563edad0da61110508ebcf5ad9527252962b6dbb672e` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_text.py` | `45e7e4cdffa0dd2f3bfa5a0850dc15f94f5cc0711d5f0f7b215d834755caa1ea` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_text_log.json` | `ca8b889d86da51f50d99a27f5c63da092d4dd2c7ccc60a9b8ec83d4bc42130e8` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/assert_numbers.py` | `3f4789ad2377950574fa050c817e6d69f748168ee7475eeb6ef6590376b985d7` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/check_tables.py` | `ff103f02bcdecb4fdc6e5ea1fcbc0fd6a99487ef1d51c9ab1c6ec081843dc807` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/count_registers.py` | `7820e74003e9c0e66e7b12a90b85ed915dc67199aa5c9c59aef3646e39e5f8f6` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/fill_tables.py` | `848ffe9ce68f308bbb189faa2cbdac29466461ae72231e88d9b177d7e469b999` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/sync_report_prose.py` | `14b9ca85b49ae31d441b54f9ae368c7527595c25d9486f024be67547b5c7458b` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/sync_report_prose_log.json` | `1d8c174957affe1bd1b61433f4e1343136b983104ec3ed99827dfc2694c5bf51` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_qa_section.py` (this generator) | `ea83f2b4028bcac533d2101e0938d982252c144af93bfb70529e8c55c4766ea3` |

The hash of this file is not given here, because writing it would change it.

### 7.10 Remaining known issues

- Cross-cutting resolution C19 still says 52,406: it is text in the workflow-2 task, not a project file.
- Ledger row E142-C-0461 (CO-C-166, DL-C-003: other teams' 8/27 claim) still says not-checked although note 27 confirms the value; a next ledger pass should mark it confirmed.
- SY-G-004 stays open: the reconcilers map the other models' label vocabulary differently.
- The merge-log rows behind the two new ledger rows were not re-linked; 1,389 of 1,546 adopted map rows still carry no global claim ID.
- A re-run of merge_claims.py or merge_gaps.py would drop the decisions recorded only in the merged registers and regenerate 92's consensus table with its old fallback text; re-run finalize_registers.py and finalize_text.py afterwards. merge_gaps.py also re-reads the GLM FINDINGS.tsv, which other agents keep changing.
- The 'SHA-256 at read time' input tables in 94 §1 and 96 §1 describe the cluster files as merged, before this pass (and partly before the QA redaction); the row counts in 93 §1.1 and 95 §1 are unchanged.
- Note 90's contradiction row C-31 still reads open; note 90 was not edited (its merged row E142-X-001 is resolved).
- E142-G-0674 stays open: Kıral's claim needs a human or non-Claude check; E142-G-0861 likewise.
- Privacy, for the user: the three raw logs (E142-G-1763), the untracked bytecode cache, the repository history that holds the pre-scrub and pre-redaction texts and the corrupted first copy of finalize_registers.py, the 'a leading expert' wording and the other forum handles shown as surnames.
- Report QA notes still open: the time zone of the Pollard–Codex record date (QA-A-13) and the §10 works without a reference row (QA-B-13). Report §18.1 still cites commit 2e40860 as the state of the shared repository; other agents have committed since.
- Other agents commit and push this folder on their own schedule and their maintenance can rewrite untracked files; future agents writing here should keep master copies and verify hashes after writing.

## 8. Finalize fixes (2026-11-30 PT)

Prepared by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT. This section was generated by `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes.py` from its edits and fresh checker runs; its narrative paragraphs are fixed text.

**What this pass did.** The workflow's final verification read the report (SHA-256 `292258ffc2f1259a`) and this file (`ed3d8c560addbb78`) in full, recounted the register counts, re-checked primary sources and reported 13 findings: 2 medium and 11 low. This pass applied all of them as exact, anchored edits to files in the three dossier folders: the report, the gap registry and five cluster gap files, note 97, this file and the report scripts. Every number written was computed by the script from the registers, the privacy-scrub log or read-only git, and asserted; `assert_numbers.py` was extended to the corrected passages and re-run. Nothing was deleted: every changed register row keeps its text and carries a dated note beginning '[Finalize pass 2026-11-30 PT', and every closed finding keeps its row. No git command that changes state was run (git was used only for status, grep, check-ignore, ls-files, log, rev-parse and hash-object); no other model's code was run; nothing was fetched from the web. Two earlier runs of the script in the same session were rolled back from master copies of the files taken before the pass: the first stopped at the re-run check of sync_report_prose.py (the author line was not yet listed as superseded), and the second appended the FV-01 note to E142-G-1763 a second time because the note named the moving HEAD commit; the note now names none and is rewritten, never added, on a re-run.

**Tool revisions.** Three earlier finalize scripts were made safe to re-run after this pass, each with a dated note in its docstring: `reconciled/tools/finalize_registers.py` (add_row accepts later dated notes and 'See also' links on its new rows; put_tail keeps 94 §9), `reconciled/tools/report/sync_report_prose.py` (its four passages rewritten here, the author line among them, are logged as superseded) and `reconciled/tools/finalize_qa_section.py` (a re-run keeps this section). The hashes in §7.1 and §7.9 of these scripts and of `assert_numbers.py` are superseded by §8.8.

### 8.1 Findings and outcomes

| ID | Severity | Location | Problem | Outcome |
|---|---|---|---|---|
| FV-01 | medium | report §18.1 (public repository and privacy); registry E142-G-1763 | The paragraph said committed files carry absolute local paths and counted the three cross-model-audit logs among them, but the logs match the repository's `*.log` ignore rule and were never committed, and the main branch already holds the scrubbed prose files. | Fixed. Before editing, read-only git showed that each of the three logs matches `.gitignore:22` (`*.log`), is unknown to `git ls-files` and appears in no commit (`git log --all`), and that `git grep` finds drive-letter paths in 0 files of the three dossier folders at HEAD (3649ea1) and in 14 files at the pre-scrub commit 68c2e6c. The sentence now uses the verifier's text, and E142-G-1763 carries a dated note with the same fact. |
| FV-02 | medium | 94_gaps_registry.csv E142-G-0287, -0289, -0656, -0658, -0659, -0667, -0669, -0672; report §15.1 | The eight older privacy rows whose files the finalize privacy pass scrubbed were still open and high, with no dated note or link to E142-G-1763 or E142-G-1764, which overstated the open privacy items. | Fixed. Six rows set to fixed and two reviewed and kept open (other forum handles shown as surnames, and the characterisation of forum users, stay with the user), each with a dated note; severity recomputed with M2's `severity_for()`; 8 'See also' links added in both directions with E142-G-1763 and E142-G-1764; the six single-member origin rows closed in BG, KR, LO, SC and XOO_gaps.csv with the same note (beyond the verifier's fix, so that a re-run of merge_gaps.py keeps the status); 94_gaps_registry.md regenerated with a bullet and §9; the report's tables and counts regenerated: high severity 82 -> 76, open 1,228 -> 1,222, finalize-pass status updates 9 -> 15, 'see also' links 88 -> 96. |
| FV-03 | low | report §1 table (k = 3 lower bound); §11.10 | EHPS's 2.220039 was presented as the refereed or baseline constant; EHPS is arXiv v1 only (register E142-X-426, open) and the refereed constant is Behrend's 2.354820. | Fixed with the verifier's wording; the constants were recomputed here: 2√(2 ln 2) = 2.354820, 2√(ln(24/7)) = 2.220039 and 2√(ln(250/73)) = 2.219010. |
| FV-04 | low | report §20, delivery sentence and QA paragraph | After the regenerated hash table, the delivery sentence claimed the registers still had the listed hashes and that the scripts were not preserved, and the QA paragraph called superseded hashes current. | Fixed. The delivery sentence now says that the registers were then at their delivery-time versions, that four of them changed later (first 16 hex digits of the earlier hashes in §3.2) and that 96 is unchanged (one commit, cffba7a at 2026-11-30T06:21:09-08:00, before delivery, and the working copy equals it), and that adapted copies of the scripts are preserved; the QA paragraph's hashes are marked superseded. The verifier's text was refined to name 96 as unchanged. |
| FV-05 | low | report §17.2 | The unverified-or-not-checked ranking left out note 97's own rows (SY, 29.2%) and the post-snapshot delta (DL, all six rows), which also tie with the plateau note at 0% corrected or refuted. | Fixed. The shares were computed from the 15 reconciled claim files and checked against count_registers.py; assert_numbers.py now asserts both rankings over every claim file. 97 §(j.2) carries a dated note. Refined wording: 'note 97's own rows' in both lists. |
| FV-06 | low | report §18, Fable/Opus handoff | The handoff still assigned the note-25 grammar rows and the duplicate Rankin rows, which the finalize pass had closed. | Fixed with the verifier's wording, citing SY-G-002 (dedup keys) next to SY-G-004 (label mappings), because both rows are open. |
| FV-07 | low | report §15.1 prose | It said the finalize pass corrected C19's 52,406 in place; C19 is workflow task text and still says 52,406. | Fixed with the verifier's wording; assert_numbers.py checks the new phrase and its condition. |
| FV-08 | low | report §13.1, row E142-X-018, -039 | The status cell said source-dependent; both register rows are resolved. | Fixed; both rows read resolved in 95_conflicts_register.csv (asserted). |
| FV-09 | low | report §9.1 | The kernel checks load Mathlib oleans built in another agent's workspace (fork-only commit b33be91), not rebuilt and not integrity-checked (E142-G-0712); the report did not say so. | Fixed with the verifier's wording; note 25 §5 and registry E142-G-0712 support it (no Lean was run in this pass). |
| FV-10 | low | report §18.1 | The repository state was stale (2e40860 called equal to origin/main; 'the whole notes folder'), and the finalize files were untracked or uncommitted. | Fixed: 'first observed at commit 2e40860 ...; other agents have committed since', 'the notes folder', and a sentence generated from `git status` at 10:33 PT (11 untracked files, 18 tracked files with uncommitted edits; §8.6). |
| FV-11 | low | report §6, §11.6, §12 Psycho | Three absence claims were stated as fact although they rest on limited searches recorded as nulls in 96. | Fixed: the three absence claims now cite their null-search groups, linked as 96 T10 and 96 T08 (the verifier's text, with links). |
| FV-12 | low | 99_qa_audit.md §2, Outcome cells of nine findings | Findings closed in the finalize pass (listed in §7.5) still read 'Not fixed' or 'Partly fixed', and QA-A-21's cell gave four high errors. | Fixed: '[Closed in the finalize pass, 2026-11-30 PT: see §7.5.]' appended to the nine Outcome cells, keeping their text; QA-A-21's adds error 268 with two high rows, and QA-B-12's points to FV-01 and FV-02. |
| FV-13 | low | report §21, QA note under 'Other works cited' | Works named in the section 10 tables still had no reference row. | Fixed: 11 rows added to 'Other works cited' from claims-ledger rows E142-C-0308, E142-C-0309, E142-C-0323, E142-C-0324, E142-C-0339, E142-C-0349, E142-C-0365, E142-C-0366, E142-C-0581, E142-C-1412, E142-C-1418, every identifier asserted against its row; 'identifier not recorded' where the ledger has none; the QA note replaced by a dated closure line. |

No finding was left unfixed. Deviations from the verifier's suggested texts are named in the Outcome column (FV-02, FV-04, FV-05, FV-06, FV-10, FV-11).

### 8.2 Register edits

| Registry or cluster row | Field | Old | New | Reason or note (shortened) |
|---|---|---|---|---|
| E142-G-0658 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main b… |
| E142-G-0658 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/BG_gaps.csv BG-G-111 | status | open | fixed | origin of E142-G-0658 (FV-02) |
| E142-G-0658 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0667 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main b… |
| E142-G-0667 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/KR_gaps.csv KR-G-086 | status | open | fixed | origin of E142-G-0667 (FV-02) |
| E142-G-0667 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0669 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main b… |
| E142-G-0669 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/LO_gaps.csv LO-G-094 | status | open | fixed | origin of E142-G-0669 (FV-02) |
| E142-G-0669 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0672 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main b… |
| E142-G-0672 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/SC_gaps.csv SC-G-106 | status | open | fixed | origin of E142-G-0672 (FV-02) |
| E142-G-0672 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0289 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main… |
| E142-G-0289 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/XOO_gaps.csv XOO-G-127 | status | open | fixed | origin of E142-G-0289 (FV-02) |
| E142-G-0289 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-0656 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main… |
| E142-G-0656 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/BG_gaps.csv BG-G-094 | status | open | fixed | origin of E142-G-0656 (FV-02) |
| E142-G-0656 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-0287 | detail (note) |  |  | Finalize pass 2026-11-30 PT: status reviewed (FV-02) and kept open. The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the mai… |
| E142-G-0287 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-0659 | detail (note) |  |  | Finalize pass 2026-11-30 PT: status reviewed (FV-02) and kept open. The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the mai… |
| E142-G-0659 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-1763 | detail (note) |  |  | Finalize pass 2026-11-30 PT (FV-01): the three raw logs named above match the repository's *.log ignore rule (.gitignore line 22), are untracked and appear in no commit (read-only git check, 2026-11-30 PT), so their pro… |

94_gaps_registry.md: §2, §3.10, §4 and §5 regenerated with finalize_registers.gen_94(); a bullet and §9 added.

### 8.3 Report, note and section 2 edits

| File | Kind | Anchor or row (start) | Result | Finding |
|---|---|---|---|---|
| research_notes/Erdős 142 Opus research dossier/97_synthesis_reasoning_modes.md | insert | (j.2) Corrected or refuted, by cluster | applied | FV-05 |
| reports/Erdős 142 Opus research dossier.md | sub | Prepared for the user by claude-opus-5-5 (workflow 2, report writer; Q | applied | FV-all |
| reports/Erdős 142 Opus research dossier.md | count | (1,764 rows after the finalize pass; 1,222 open and 13 of unknown stat | applied | FV-02 |
| reports/Erdős 142 Opus research dossier.md | count | ## 15. Gaps, holes and blindspots: 1,764 registered rows, 1,235 open o | applied | FV-02 |
| reports/Erdős 142 Opus research dossier.md | count | the finalize pass of 30 November reclassified 5 rows, updated 15 statu | applied | FV-02 |
| reports/Erdős 142 Opus research dossier.md | count | ### 15.1 The 76 high-severity rows | applied | FV-02 |
| reports/Erdős 142 Opus research dossier.md | sub | \| k = 3 lower bound, N·exp(−(C+o(1))√ln N) \| C = 2.220039 (EHPS, "Duke | applied | FV-03 |
| reports/Erdős 142 Opus research dossier.md | sub | and the lower constant is 2.220039 or 2.219010 depending on whether on | applied | FV-03 |
| reports/Erdős 142 Opus research dossier.md | sub | The question has essentially no literature of its own, and no version | applied | FV-11 |
| reports/Erdős 142 Opus research dossier.md | sub | and "Behrend is sharp" has no published heuristic model at all; lower- | applied | FV-11 |
| reports/Erdős 142 Opus research dossier.md | sub | Folklore without a model: "Behrend is sharp" has no published heuristi | applied | FV-11 |
| reports/Erdős 142 Opus research dossier.md | sub | against a prebuilt Mathlib `0df444a` (formal-conjectures' pinned build | applied | FV-09 |
| reports/Erdős 142 Opus research dossier.md | sub | \| resolved / source-dependent by version \| | applied | FV-08 |
| reports/Erdős 142 Opus research dossier.md | sub | were high until the finalize pass corrected them in place and closed t | applied | FV-07 |
| reports/Erdős 142 Opus research dossier.md | sub | and lowest for the formal-variants note (4.7%, after the finalize pass | applied | FV-05 |
| reports/Erdős 142 Opus research dossier.md | sub | Close the note-25 rows that still call the grammar patch too weak, har | applied | FV-06 |
| reports/Erdős 142 Opus research dossier.md | sub | The local git index shows that other agents have committed the whole n | applied | FV-10 |
| reports/Erdős 142 Opus research dossier.md | sub | Committed files carry absolute local paths in note 00's source table, | applied | FV-01 |
| reports/Erdős 142 Opus research dossier.md | sub | ; the five register files above still had the hashes listed. Both scri | applied | FV-04 |
| reports/Erdős 142 Opus research dossier.md | sub | That redaction changed four of the hashed registers, which now have th | applied | FV-04 |
| reports/Erdős 142 Opus research dossier.md | sub | **Other works cited** (added in QA on 30 November; identifiers and rea | applied | FV-13 |
| reports/Erdős 142 Opus research dossier.md | insert | \| Green–Ruzsa, sum-free sets in abelian groups \| [arXiv:math/0307142]( | applied | FV-13 |
| reports/Erdős 142 Opus research dossier.md | sub | QA note: other works named in the section 10 tables (the square-differ | applied | FV-13 |
| reports/Erdős 142 Opus research dossier.md | paragraph | Finalize fixes (30 November 2026 PT). | applied | FV-all |
| reports/Erdős 142 Opus research dossier.md | sentence | When the finalize pass ended (`git status` read on 30 November 2026 at | applied | FV-10 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-A-04 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-A-05 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-A-16 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-A-21 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-A-22 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-A-24 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-B-12 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-B-23 | applied | FV-12 |
| research_notes/Erdős 142 Opus research dossier/99_qa_audit.md | cell | QA-B-25 | applied | FV-12 |

Then `fill_tables.py` re-filled the generated blocks of the report (the gap class table, the high-severity table and the §20 hash table changed).

### 8.4 Counts after the fixes

| Quantity | Before this pass | After |
|---|---|---|
| gap registry rows | 1764 | 1764 |
| gaps open | 1228 | 1222 |
| gaps unknown | 13 | 13 |
| gaps accepted | 114 | 114 |
| gaps fixed | 375 | 381 |
| gaps refuted | 34 | 34 |
| gaps open or unknown | 1241 | 1235 |
| gaps severity high | 82 | 76 |
| gaps severity medium | 1027 | 1027 |
| gaps severity low | 655 | 661 |
| high rows that are concerns or dilemmas | 48 | 43 |
| class error: rows / high | 268 / 2 | 268 / 2 |
| 'see also' links (from the merge) | 88 (88) | 96 (88) |
| finalize-pass status updates | 9 | 15 |
| claims ledger rows | 1719 | 1719 |
| conflicts | 569 | 569 |
| conflicts open | 62 | 62 |

### 8.5 Checker outputs (fresh runs)

`check_tables.py` on the report:

```
tables 42 bad rows 0
```

`assert_numbers.py` on the report and the registers:

```
OK  | in-prose: True | value-match: True | 1,870 claim rows became 1,717 global claims (1,719 ledger rows after the finalize pass; 29 refuted; 359 unverified or not checked)
OK  | in-prose: True | value-match: True | 837 conflict rows became 569 conflicts (62 still open)
OK  | in-prose: True | value-match: True | 1,943 gap rows became a 1,762-row registry (1,764 rows after the finalize pass; 1,222 open and 13 of unknown status, 76 high severity)
OK  | in-prose: True | value-match: True | 498 null searches became 493
OK  | in-prose: True | value-match: True | of the 1,719 claims in the ledger (1,717 merged and 2 added in the finalize pass), 1,031 are confirmed, 300 corrected, 29 refuted, 90 unverified and 2
OK  | in-prose: True | value-match: True | claims-ledger row E142-C-1718, added in the finalize pass from merge-log row XMC-C-046
OK  | in-prose: True | value-match: True | 569 merged conflicts, 62 still open
OK  | in-prose: True | value-match: True | **837 input rows became 569 global conflicts**, of which 107 were built from two or more origins, after 490 merge and 113 keep-apart decisions
OK  | in-prose: True | value-match: True | The 62 open conflicts, generated from the CSV
OK  | in-prose: True | value-match: True | so 62 conflicts remain open
OK  | in-prose: True | value-match: True | the duplicate row E142-X-470, kept apart by the merge, said "open" until the finalize pass closed it as resolved by E142-X-286 | resolved |
OK  | in-prose: True | value-match: True | 1,870 cluster claim rows became 1,717 global claims after 296 claim-merge decisions (17 on identical normalised keys, 279 on reviewed near-duplicates)
OK  | in-prose: True | value-match: True | The finalize pass of 30 November added 2 ledger rows for adopted facts that this report states (E142-C-1718 and E142-C-1719)
OK  | in-prose: True | value-match: True | six mappers produced 2,006 map rows
OK  | in-prose: True | value-match: True | claims-ledger row E142-C-1719, added in the finalize pass; register E142-X-383
OK  | in-prose: True | value-match: True | 1,389 of the 1,546 adopted map rows, and 51 of the 53 adopted "new-to-us" rows, still carry no global claim ID
OK  | in-prose: True | value-match: True | | β₅(6) = 11/17 | E142-C-1718 (XMC check A; merge-log XMC-C-046) |
OK  | in-prose: True | value-match: True | | OEIS data are CC BY-SA 4.0 | E142-C-1719 (glm-a check; register E142-X-383) |
OK  | in-prose: True | value-match: True | 0% (Codex/Astra)
OK  | in-prose: True | value-match: True | 3.2% (the other Claude lane)
OK  | in-prose: True | value-match: True | 9.8% (GLM)
OK  | in-prose: True | value-match: True | 11.9% (Neon)
OK  | in-prose: True | value-match: True | 14.0% (MiniMax)
OK  | in-prose: True | value-match: True | ## 15. Gaps, holes and blindspots: 1,764 registered rows, 1,235 open or unknown, 76 high severity
OK  | in-prose: True | value-match: True | 1,943 phase-1 rows from 21 register files were merged into **1,762 registry rows**, of which 348 rows were folded into 140 hand-reviewed groups
OK  | in-prose: True | value-match: True | 25 rows of the GLM findings register
OK  | in-prose: True | value-match: True | 2 rows were added for critique-90 items
OK  | in-prose: True | value-match: True | reclassified 5 rows, updated 15 statuses and added 2 rows (1,764 rows in all)
OK  | in-prose: True | value-match: True | 96 "see also" links (88 from the merge and 8 added in the finalize pass)
OK  | in-prose: True | value-match: True | all 57 sub-problems
OK  | in-prose: True | value-match: True | ### 15.1 The 76 high-severity rows
OK  | in-prose: True | value-match: True | reclassified E142-G-0001, E142-G-0005 and E142-G-0013 as errors and E142-G-0012 and E142-G-0015 as issues
OK  | in-prose: True | value-match: True | were high until the finalize pass added dated corrections next to every j ≤ 2048 in note 23 and the window qualifier to every register statement of 52
OK  | in-prose: True | value-match: True | 16.5% corrected and 1.6% refuted among the 1,846 claim rows
OK  | in-prose: True | value-match: True | (16.3% and 1.6% among all 1,870)
OK  | in-prose: True | value-match: True | beliefs and blockbusting (35.0%)
OK  | in-prose: True | value-match: True | the k = 3 lower bounds (23.5%)
OK  | in-prose: True | value-match: True | ratio cluster (21.7%)
OK  | in-prose: True | value-match: True | formal-variants note (4.7%, after the finalize pass closed FV-C-036 as refuted)
OK  | in-prose: True | value-match: True | and, at 0%, the plateau note, note 97's own rows and the post-snapshot delta
OK  | in-prose: True | value-match: True | the share of claims corrected or refuted was highest for beliefs and blockbusting (35.0%), the k = 3 lower bounds (23.5%) and the k ≥ 4 and ratio clus
OK  | in-prose: True | value-match: True | analogues (31.1%)
OK  | in-prose: True | value-match: True | structure and critique (28.0%)
OK  | in-prose: True | value-match: True | imported upper bounds (27.4%)
OK  | in-prose: True | value-match: True | the share unverified or not checked was highest for the six-row post-snapshot delta (all six rows), analogues (31.1%), note 97's own rows (29.2%), str
OK  | in-prose: True | value-match: True | 1,829 distinct keys in 1,846 claim rows
OK  | in-prose: True | value-match: True | only 13 recurred
OK  | in-prose: True | value-match: True | the 32 rows of critique 90's contradiction table and the 48 conflict rows
OK  | in-prose: True | value-match: True | bring the conflict inputs to the 837 of section 13
OK  | in-prose: True | value-match: True | the finalize privacy pass of the workflow-1 files (registry E142-G-1763, E142-G-1764)
OK  | in-prose: True | value-match: True | the earlier versions remain in the repository history (registry row E142-G-1763)
OK  | in-prose: True | value-match: True | Three cross-model-audit logs still hold the project-root path in Python tracebacks
OK  | in-prose: True | value-match: True | redacted by the finalize privacy pass on 30 November, registry E142-G-1764)
OK  | in-prose: True | value-match: True | **Finalize pass (30 November 2026 PT).**
OK  | stale phrase absent: True | 65 still open
OK  | stale phrase absent: True | 1,762 registered rows
OK  | stale phrase absent: True | 1,250 open or unknown
OK  | stale phrase absent: True | The 85 high-severity rows
OK  | stale phrase absent: True | 1,237 open and 13
OK  | stale phrase absent: True | of 1,717 merged claims
OK  | stale phrase absent: True | 28 refuted; 360
OK  | stale phrase absent: True | formal-variants note (2.3%)
OK  | stale phrase absent: True | no ledger row)
OK  | stale phrase absent: True | merge-log only; no ledger row
OK  | stale phrase absent: True | is for the next registry pass
OK  | stale phrase absent: True | left to the next ledger pass
OK  | stale phrase absent: True | no registry row lists all of them yet
OK  | stale phrase absent: True | still says "open"
OK  | stale phrase absent: True | the share unverified or not checked was highest for analogues
OK  | stale phrase absent: True | and the plateau note (0%)
OK  | stale phrase absent: True | corrected them in place and closed their rows
OK  | stale phrase absent: True | equal to origin/main as last fetched
OK  | stale phrase absent: True | Committed files carry absolute local paths
OK  | stale phrase absent: True | (registry row E142-G-1763 since the finalize pass;
OK  | stale phrase absent: True | still had the hashes listed
OK  | stale phrase absent: True | which now have these SHA-256 values
OK  | stale phrase absent: True | has no published heuristic model
OK  | stale phrase absent: True | The question has essentially no literature of its own
OK  | stale phrase absent: True | resolved / source-dependent by version
OK  | stale phrase absent: True | found outside the project and used read-only
OK  | stale phrase absent: True | Close the note-25 rows
OK  | stale phrase absent: True | still have no row here
OK  | stale phrase absent: True | depending on whether one admits an unreplayed Lean proof
OK  | stale phrase absent: True | per author pages; no DOI) |
OK  | stale phrase absent: True | have committed the whole notes folder
shares {'codex': 0.0, 'opus': 3.2, 'glm': 9.8, 'neon': 11.9, 'mcode': 14.0} corr {'BG': 35.0, 'LO': 23.5, 'KR': 21.7, 'FV': 4.7, 'PL': 0.0, 'SY': 0.0, 'DL': 0.0} unv {'AC': 31.1, 'SC': 28.0, 'IU': 27.4, 'SY': 29.2, 'DL': 100.0} keys 1829 1846 13
ranks: unverified ['DL', 'AC', 'SY', 'SC', 'IU'] corrected ['BG', 'LO', 'KR'] zero-corrected ['DL', 'PL', 'SY'] lowest non-zero FV | see-also links 96 of which from the merge 88 | raw logs kept 3
54 of 54 count checks passed; 31 of 31 stale phrases absent
ALL OK
```

Re-run checks of the earlier finalize scripts (summary lines):

```
finalize_registers.py --check-md: md reproduction: {'94': True, '95': True, '93': True} | severity rule mismatches: 0 []
finalize_registers.py --dry-run: edits applied in memory: 0
finalize_registers.py --dry-run: md changes: {'94': False, '95': False, '93': False}
finalize_text.py --dry-run: 22 corrections present, 0 to apply
sync_report_prose.py --dry-run: {'present': 21, 'superseded': 4}
count_registers.py: ok 1719 1764 569 498 493 2006
```

### 8.6 Repository state when the pass ended

`git status` (read only) on 30 November 2026 at 10:33 PT; HEAD 3649ea1, origin/main as last fetched 3649ea1. The raw logs kept by the finalize privacy pass: ignored by `.gitignore:22`, untracked, in no commit. Drive-letter paths in the three dossier folders: 0 files at HEAD and in the tracked working tree, 14 files at 68c2e6c.

| State | File |
|---|---|
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_qa_section.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_text.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_text_log.json |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes_log.json |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/assert_numbers.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/check_tables.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/count_registers.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/fill_tables.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/sync_report_prose.py |
| untracked | research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/sync_report_prose_log.json |
| modified (M) | reports/Erdős 142 Opus research dossier.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/23_ratio_question_and_erdos_sources.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/25_formal_variants_fidelity_bridge.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/92_cross_model_dedup.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv |
| modified (M) | research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/97_synthesis_reasoning_modes.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/99_qa_audit.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/BG_gaps.csv |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/KR_gaps.csv |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/LO_gaps.csv |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/R_analogues-connections_digest.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/R_formal-ai_digest.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/R_k3-lower_digest.md |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/SC_gaps.csv |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/XOO_gaps.csv |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_registers.py |
| modified (M) | research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_registers_log.json |

### 8.7 Privacy scan of the files this pass wrote

16 files scanned (identifiers read at run time from the environment and the agent file, never written): 0 user identifiers, 0 drive-letter paths, 0 e-mail addresses, 0 'users' path segments, of which 0 in public university URLs (third-party).

### 8.8 Hashes of the files this pass wrote or regenerated

| File | SHA-256 before this pass | SHA-256 after |
|---|---|---|
| `reports/Erdős 142 Opus research dossier.md` | `292258ffc2f1259ae21fc7553255bf7e5024894c792ff7250d821f30da6fe481` | `3f168800d67855c564acebcedd546b41e5c9eeb44d86bc7a9e03c374569ccbbd` |
| `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv` | `2b807f976b82cfbf3ad345de0dbfd9581c8e30ad963b674488d6e2304f31be46` | `3cadccab938b95fde25ceb50ac935fdad1eaa666a741e05b4b77f7b6ecd4b54a` |
| `research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md` | `e5a5bfe049374e7819bbcde63c424eb884503440c1d84b3d628d8a751070e280` | `fd424c37bdb7982d91a6aa07a1d5aa80237b688f9051404afcebfacfc280f6a3` |
| `research_notes/Erdős 142 Opus research dossier/97_synthesis_reasoning_modes.md` | `ba6a677dea72dd79627ac50c55e64a26d45f5d2b65d94cd97adcdd26d61c577e` | `4ebd4d5c0655bb1bc782602491b0917dc4ce241ab78bd7b61eb4cb3455919acb` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/BG_gaps.csv` | `71ccb70247d185c37d987452d76ba287572f912eeea486da005129c3a0051284` | `52de91901e2e875b3da490dea3e73f3952b3c04e748630f5400813e8f5641376` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/KR_gaps.csv` | `38750649fe81ad022788abbef19ef110c67f3f4995e3e24b16f362e303ff9d10` | `81d32f445009ec6eca583db383fe30c420e25ef78dc1ba5fda994d4a25cd3e93` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/LO_gaps.csv` | `35de65106c05d117bbd7851595a4877d3590e95af51cce8ddd2016fcf9ad829d` | `6038766d73349dbccb9ae03a65ac70713da4e83f51e949009ed7148d57889df5` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/SC_gaps.csv` | `1e428be3fab638232fca98b6f01dd18fc5a3ddda0939298922f0a25be28a78c5` | `94464ae7cad45c8d4d5058d38f9935a9fc021707ab4fc3a6bf8eff95a3eb4b45` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/XOO_gaps.csv` | `4efc83b9eaabbbca7b02c0b9a9fb6d3b094074661604c35e03d6c8b170f3fb85` | `72d9996d51a2c51560f9b013220b2eb1d3ddc271511a9332007f1f2d0a4b2357` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_qa_section.py` | `ea83f2b4028bcac533d2101e0938d982252c144af93bfb70529e8c55c4766ea3` | `87391ebc88fa3e09ce55bb33612585b053d5fa14eb90d34b0f198bb4f56ae9c0` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_registers.py` | `a5e8bf01eecd11d8a557c8260986f96880ae37d86393f50644e6c3e8a2dd6563` | `11564d5126e202f81274f9c0a5646078ec8cc4555c5ebf29423632475265d20c` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes.py` | `(new)` | `90826817cc21df3fd49a9a9cc3c092fe889672d0e01f693d681b9073409e198e` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/assert_numbers.py` | `3f4789ad2377950574fa050c817e6d69f748168ee7475eeb6ef6590376b985d7` | `6ccfff568255f7774053670f0833cb4f9696d854994b909759844186e7c5364f` |
| `research_notes/Erdős 142 Opus research dossier/reconciled/tools/report/sync_report_prose.py` | `14b9ca85b49ae31d441b54f9ae368c7527595c25d9486f024be67547b5c7458b` | `773c5076a3f12d4386cb4e9defc3fe6b82eb176a5460639035fde5ec5ca67fca` |

This file's own hash and the log's are not given here, because writing them would change them; the log `reconciled/tools/finalize_verifier_fixes_log.json` records this file's hash.

### 8.9 Remaining known issues

- The Pollard–Codex record date: the Diderot record shows no time zone, so the PT date in the report stays a QA note (QA-A-13).
- Cross-cutting resolution C19 still says 52,406; it is workflow task text, not a project file.
- Ledger row E142-C-0461 still says not-checked although note 27 confirms the value; SY-G-004 (label mappings) and SY-G-002 (dedup keys) stay open; 1,389 of 1,546 adopted map rows still carry no global claim ID.
- Open for a human or a non-Claude check: E142-G-0674 and E142-G-0861 (Kıral), E142-G-0712 (olean integrity of the shared Mathlib build).
- For the user: E142-G-0287 and E142-G-0659 (other forum handles shown as surnames; how older notes characterise forum users), E142-G-1763 (the three raw logs are git-ignored and untracked, so a forced add would publish their paths), the repository history that holds pre-scrub and pre-redaction texts, and the untracked bytecode cache.
- The 'SHA-256 at read time' input tables in 94 §1 and 96 §1 now also predate this pass's edits of five cluster gap files.
- Re-run order: merge_gaps.py, then finalize_registers.py, then this script. finalize_qa_section.py now keeps this section, but its fixed text in §7.10 predates these fixes (its QA-B-13 and 2e40860 items are closed here).
- Other agents commit and push these folders on their own schedule; §8.6 lists what was uncommitted when this pass ended. Keep master copies and verify hashes after writing.

