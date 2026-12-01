AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, merger M2 (gap registry and null-search register)), 2026-11-30 PT.

# 94 · Gap registry of the Erdős #142 dossier (merged and deduplicated)

**What this is.** One registry of every gap, hole, blindspot, error, bug, issue, problem, concern, dilemma and conflict that the workflow-2 reconciliation files registered, merged across clusters, plus the rows that GLM's live findings register and critique 90 contain and no phase-1 row covered. The sibling file `94_gaps_registry.csv` has no banner; the two lines above apply to it. It holds the full text of every row; the tables below shorten next steps. Paths are relative to the project root. Nothing here was checked by a human.

**Bottom line.**
- 1943 phase-1 gap rows from 21 files became 1735 rows: 348 rows merged into 140 groups (hand-reviewed near-duplicates; 0 exact-duplicate groups found). Every merged row keeps every member's text and origin.
- 25 rows of GLM's FINDINGS.tsv that no phase-1 row lists were imported, marked 'imported from GLM (unverified)'; one more (X16) maps to an existing row.
- 2 rows were added from critique 90 (§4 F11 and §7 item 7), the only 90 items no phase-1 row registered.
- Total: **1764 rows** (1762 from the M2 merge and 2 added in the finalize pass, §8), of which 1235 are open or unknown and **76 are high severity**. All ten classes are present.
- Sub-problems of 91 without a linked row: none.
- 14 statuses were updated from later evidence (notes 25, 27 and 97); disagreements between same-subject rows were kept as separate rows with 'See also' links (88 links).
- Finalize pass (2026-11-30 PT): 5 rows reclassified, 9 statuses updated and 2 rows added, each with a dated note in the row (§8).
- Finalize fixes (2026-11-30 PT; verifier findings FV-01 and FV-02): 6 statuses updated, 2 rows reviewed and kept open, 8 'See also' links added and a note added to E142-G-1763, each dated in the row (§9).

## 1. How it was built

Run of `research_notes/Erdős 142 Opus research dossier/reconciled/tools/merge_gaps.py` started 2026-11-30 05:51:16 PT (standard-library Python 3.12). Inputs, with SHA-256 at read time:

| Input (relative path) | Rows | SHA-256 (first 16) |
|---|---|---|
| research_notes/Erdős 142 Opus research dossier/reconciled/AC_gaps.csv | 118 | f8eede6e29e40abd |
| research_notes/Erdős 142 Opus research dossier/reconciled/BG_gaps.csv | 146 | 2ee3ea57215de8cd |
| research_notes/Erdős 142 Opus research dossier/reconciled/CO_gaps.csv | 98 | 6fa64a5cea927344 |
| research_notes/Erdős 142 Opus research dossier/reconciled/DL_gaps.csv | 6 | bd8f82a47e0ac8a7 |
| research_notes/Erdős 142 Opus research dossier/reconciled/FA_gaps.csv | 105 | 4430c02e88f03812 |
| research_notes/Erdős 142 Opus research dossier/reconciled/FV_gaps.csv | 28 | 12967bd63a85f6a9 |
| research_notes/Erdős 142 Opus research dossier/reconciled/IL_gaps.csv | 30 | df92423e4eb71727 |
| research_notes/Erdős 142 Opus research dossier/reconciled/IU_gaps.csv | 28 | d044f6a657fdd801 |
| research_notes/Erdős 142 Opus research dossier/reconciled/KR_gaps.csv | 136 | 38750649fe81ad02 |
| research_notes/Erdős 142 Opus research dossier/reconciled/LO_gaps.csv | 121 | 35de65106c05d117 |
| research_notes/Erdős 142 Opus research dossier/reconciled/ML_gaps.csv | 115 | 38e6fc357e2355ad |
| research_notes/Erdős 142 Opus research dossier/reconciled/PL_gaps.csv | 18 | 6d3b60d09db1ee31 |
| research_notes/Erdős 142 Opus research dossier/reconciled/SC_gaps.csv | 118 | 8ce132981dbfdf27 |
| research_notes/Erdős 142 Opus research dossier/reconciled/SY_gaps.csv | 36 | e5d58ac031b664fd |
| research_notes/Erdős 142 Opus research dossier/reconciled/UP_gaps.csv | 104 | d88215d9cd4a0a96 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XCA_gaps.csv | 89 | 1c5a2616c5c9a77a |
| research_notes/Erdős 142 Opus research dossier/reconciled/XG1_gaps.csv | 114 | 18f203d554c555ab |
| research_notes/Erdős 142 Opus research dossier/reconciled/XG2_gaps.csv | 198 | 1f73da773678cbfc |
| research_notes/Erdős 142 Opus research dossier/reconciled/XMC_gaps.csv | 82 | f5a26218088815c2 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XNE_gaps.csv | 96 | 550929eb70d7bf2a |
| research_notes/Erdős 142 Opus research dossier/reconciled/XOO_gaps.csv | 157 | 05ac846c8e315866 |
| FINDINGS.tsv | 257 | 16da750327e42236 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XM_glm_findings_idmap.csv | 257 | 4a065cfe0d4670df |
| research_notes/Erdős 142 Opus research dossier/90_completeness_critique.md |  | 9bbca38eaebbdfc2 |
| research_notes/Erdős 142 Opus research dossier/91_subproblems_attack_plans.md |  | 77bd3deb843ad52a |

Steps:
1. Load all 21 `<PREFIX>_gaps.csv` files and check headers, classes and statuses (no invalid value was found).
2. Apply 14 status updates from evidence that postdates the phase-1 row (evidence order: a later note over an earlier one). The old status and the evidence are written into the row's detail (table in §6).
3. Merge exact duplicates (same class, title and detail after normalisation). None existed.
4. Merge hand-reviewed near-duplicates. Candidates came from a scratch session: TF-IDF cosine similarity of title plus detail (494 pairs at 0.25 or more, or 0.10 or more with a shared source), pairs that cite the same critique-90 item, GLM finding or other-model gap number, and rows that cite each other. The 173 candidate components were read in full; about 970 weaker pairs were read grouped by their shared reference, or (209 pairs without one) by title. A merge needs the same subject, the same class, the same status and no contradiction in substance. The decisions are hard-coded in the script (`MERGE_GROUPS`).
5. Keep apart, with a 'See also' link: rows on one subject that differ in class, status or substance; an umbrella row and one of its items; and per-artifact process rows (one ledger's stale cache, one cluster's tool failures or labels, one file's absolute path), because each names a different file to fix.
6. Map GLM's FINDINGS.tsv: a phase-1 row maps a GLM finding when its `glm_finding_ids` or origin lists it. Unmapped findings become rows titled '[Imported from GLM (unverified)]' with GLM's class and status and our cross-model verdict from `XM_glm_findings_idmap.csv`.
7. Check critique 90 (§2 coverage matrix, §3 reasoning modes, §4 register, §6 unverified claims, §7 unchecked items, §8 process holes) and 91 (57 sub-problems); add rows for uncovered 90 items.
8. Assign severity with `severity_for()` (rules below), then global IDs ordered by class (as listed in 00 §0), severity, status and first member.

Severity rules, in order (fixed and refuted rows are low; accepted rows are low unless they touch privacy or public files; rows imported from GLM are at most medium):
- **high** (open or unknown only): a curated list of subjects whose resolution changes what the report may state as fact or that need the user's decision first (`HIGH_IDS` in the script): how the k = 3 upper and lower records may be stated (Raghavan, Kıral, EHPS venue, 555tery, Strjker); how OpenAI family 159 may be cited; the uncertified exact-value frontier; #142's central open sub-questions (regular variation, existence of θ_k, the ratio question, the order of magnitude, the formula class, method limits, a negative answer); the vacuous formal statement and the pending fidelity sign-off; open reporting decisions; the absence of any human specialist; two uncorrected errors the report writer is likely to reuse. Also high: privacy or security matters in files that are or may become public, and crawler-policy or licence concerns.
- **medium**: other open bugs, errors, conflicts, holes, dilemmas, problems and concerns; open gaps linked to a 91 sub-problem or in this dossier's own coverage; imported GLM rows of a substantive class.
- **low**: closed rows; accepted limitations; open framing-level items inside other models' files.

## 2. Counts

### 2.1 By class

| Class | Rows | Open or unknown | High |
|---|---|---|---|
| bug | 16 | 9 | 0 |
| error | 268 | 96 | 2 |
| issue | 295 | 173 | 2 |
| problem | 75 | 58 | 6 |
| concern | 152 | 122 | 33 |
| dilemma | 32 | 24 | 10 |
| conflict | 19 | 8 | 2 |
| gap | 680 | 557 | 7 |
| hole | 82 | 69 | 13 |
| blindspot | 145 | 119 | 1 |
| **total** | 1764 | 1235 | 76 |

### 2.2 By status

| Status | Rows |
|---|---|
| open | 1222 |
| unknown | 13 |
| accepted | 114 |
| fixed | 381 |
| refuted | 34 |
| **total** | 1764 |

### 2.3 By severity

| Severity | Rows |
|---|---|
| high | 76 |
| medium | 1027 |
| low | 661 |
| **total** | 1764 |

### 2.4 Class by status

| Class | open | unknown | accepted | fixed | refuted |
|---|---|---|---|---|---|
| bug | 9 | 0 | 1 | 6 | 0 |
| error | 96 | 0 | 4 | 167 | 1 |
| issue | 171 | 2 | 36 | 80 | 6 |
| problem | 57 | 1 | 16 | 1 | 0 |
| concern | 121 | 1 | 15 | 11 | 4 |
| dilemma | 24 | 0 | 8 | 0 | 0 |
| conflict | 8 | 0 | 6 | 1 | 4 |
| gap | 551 | 6 | 7 | 107 | 9 |
| hole | 68 | 1 | 7 | 4 | 2 |
| blindspot | 117 | 2 | 14 | 4 | 8 |

### 2.5 Rows by source

| Source prefix | Registry rows containing it |
|---|---|
| AC | 117 |
| BG | 143 |
| CO | 98 |
| DL | 6 |
| FA | 105 |
| FV | 28 |
| IL | 30 |
| IU | 28 |
| KR | 135 |
| LO | 121 |
| ML | 115 |
| PL | 18 |
| SC | 118 |
| SY | 36 |
| UP | 104 |
| XCA | 86 |
| XG1 | 113 |
| XG2 | 193 |
| XMC | 82 |
| XNE | 96 |
| XOO | 154 |
| critique-90 | 2 |
| finalize-pass | 2 |
| glm-import | 25 |

Phase-1 rows by file (before merging): AC 118, BG 146, CO 98, DL 6, FA 105, FV 28, IL 30, IU 28, KR 136, LO 121, ML 115, PL 18, SC 118, SY 36, UP 104, XCA 89, XG1 114, XG2 198, XMC 82, XNE 96, XOO 157.

## 3. Coverage checks

### 3.1 Critique 90, §4 deduplicated gap register (64 items)

A registry row covers an item when one of its members cites it in its origin (or '(90 X)' in its detail). Rows added by M2 are marked '(added by M2)'.

| Item | 90 class | Item (shortened) | Registry rows |
|---|---|---|---|
| A1 | problem | Existence of theta_k; regular variation r_k(2N)/r_k(N) -> 2 | E142-G-0582, E142-G-0583 |
| A2 | problem | The ratio question r_k/r_(k+1) -> 0 | E142-G-0581, E142-G-1083 |
| A3 | gap | Upgrade the sparse-defect result from logarithmic to natural density | E142-G-1485 |
| A4 | gap | No lower-bound analogue of Raghavan's iteration; no account of when Behrend sets are optimal | E142-G-0907, E142-G-1124, E142-G-1627 |
| A5 | blindspot | No probabilistic or heuristic model predicts beta_3 | E142-G-0025, E142-G-0968, E142-G-1631 |
| A6 | gap | No method-limit theorem for 3-APs | E142-G-0580, E142-G-0856, E142-G-0907, E142-G-1494 |
| A7 | gap | Uniformity in k and joint (k, N) regimes | E142-G-1090 |
| A8 | gap | No 4-AP-free construction beats the 3-AP-free bound | E142-G-1077, E142-G-1078, E142-G-1147, E142-G-1154, E142-G-1223 |
| A9 | gap | No exact-constant transfer [N] <-> Z_N; even-modulus conventions | E142-G-0334, E142-G-0587, E142-G-1128, E142-G-1483 |
| A10 | gap | Proof complexity and certificate size of exact values | E142-G-0929 |
| A11 | gap | No joint analysis with #201, #1178, #1186 | E142-G-0917, E142-G-1088 |
| A12 | issue | Unverified premises: torus-slice wall; diagonal-model theorem | E142-G-0293, E142-G-0698, E142-G-0948, E142-G-1121, E142-G-1140, E142-G-1446 |
| A13 | gap | Finite-field (cap-set) base unknown; late-November records unrefereed | E142-G-0254, E142-G-0864, E142-G-1152, E142-G-1549 |
| A14 | gap | MOR has no counting version for m-subsets (Q7.1 open) | E142-G-0602, E142-G-0885, E142-G-1199 |
| A15 | gap | First failure of Szekeres's conjecture; Er97c variants | E142-G-0986, E142-G-1101 |
| B1 | blindspot | No systematic arXiv and citation scan, June to November 2026 | E142-G-1509, E142-G-1510, E142-G-1661, E142-G-1664 |
| B2 | gap | Venue status unpinned (EHPS, Raghavan, BS 1/9, LSS, MOR, Fox-Hunter, Korsky) | E142-G-0733, E142-G-0857, E142-G-0863, E142-G-1218, E142-G-1470, E142-G-1479, E142-G-1509, E142-G-1511 |
| B3 | gap | Peluse's surveys never used | E142-G-0916, E142-G-0923, E142-G-1509 |
| B4 | issue | Ledger findings not merged back into the notes | E142-G-0290, E142-G-0529, E142-G-0540, E142-G-0551, E142-G-0949, E142-G-0974, E142-G-1440, E142-G-1504, E142-G-1505 |
| B5 | blindspot | Never searched: MathSciNet, zbMATH, non-English, Soviet-era, Lean Zulip, Mathstodon | E142-G-1023, E142-G-1252, E142-G-1641, E142-G-1652, E142-G-1663 |
| B6 | gap | Items opened only by title or snippet | E142-G-0942, E142-G-1001, E142-G-1133, E142-G-1211, E142-G-1258, E142-G-1425, E142-G-1428, E142-G-1435, E142-G-1637, E142-G-1668 |
| B7 | hole | No human specialist consulted (pass P10) | E142-G-1540 |
| C1 | hole | Finite results without checkable certificates | E142-G-0787, E142-G-1538, E142-G-1548, E142-G-1553, E142-G-1557 |
| C2 | gap | r_3(187..211) single-source; r_3(212) open; a(116) draft | E142-G-0858, E142-G-0984, E142-G-1537, E142-G-1538 |
| C3 | gap | No super-Behrend search; no EHPS-block optimisation | E142-G-0918, E142-G-0944, E142-G-0970, E142-G-0993, E142-G-1121 |
| C4 | conflict | Crossover estimates unreconciled (C-09) | E142-G-0851 |
| C5 | issue | Refuted small-N conclusions; no minimum-sample policy | E142-G-0509, E142-G-0997 |
| C6 | gap | Data never checked against OEIS or primary files | E142-G-0298, E142-G-0988, E142-G-1216 |
| C7 | gap | Ergezer's Zenodo artifacts not replayed | E142-G-0982, E142-G-1538, E142-G-1548 |
| D1 | hole | No team build or kernel replay of OpenAI family 159 | E142-G-1012, E142-G-1539, E142-G-1543 |
| D2 | gap | No version-aligned bridge extremalNumber -> maxCard -> variants.lower | E142-G-1013, E142-G-1160 |
| D3 | conflict | formal-conjectures internally inconsistent (erdos_3 vs variants.lower) | E142-G-0837, E142-G-1014 |
| D4 | gap | No non-vacuous formal variants proposed | E142-G-1015, E142-G-1016 |
| D5 | gap | OpenAI Theorem 1.1 unread by any human | E142-G-0859, E142-G-1546, E142-G-1636 |
| D6 | concern | 'AI audits work' ignores counterexamples | E142-G-0730, E142-G-0797 |
| D7 | gap | Is #142 among the 68 FrontierMath Erdos problems? | E142-G-1031 |
| D8 | gap | Toolchain risks unassessed | E142-G-0705 |
| E1 | gap | Er97c pp. 50-52 and Va99 §1.27 unverified | E142-G-0591, E142-G-0927, E142-G-1091, E142-G-1092 |
| E2 | gap | Er76g omitted from note 01 | E142-G-1091 |
| E3 | issue | Identity behind the account jleng01 unconfirmed | E142-G-0287, E142-G-0288, E142-G-0656, E142-G-0659 |
| E4 | gap | FAQ and pre-freeze forum AI rules unread | E142-G-0595, E142-G-1025 |
| E5 | gap | Leads in note 01 not followed | E142-G-0991, E142-G-1093, E142-G-1100, E142-G-1108, E142-G-1118, E142-G-1567 |
| F1 | hole | 00's required artifacts absent (index, CLAIMS.md, gap register, sign-off, prereg, DEVIATIONS, run log, MANIFEST) | E142-G-0860, E142-G-1468, E142-G-1574 |
| F2 | conflict | No meta-ledger reconciles the ledgers | E142-G-0290, E142-G-0529 |
| F3 | issue | Stale caches treated as live evidence | E142-G-0499, E142-G-0534, E142-G-0550, E142-G-0696 |
| F4 | issue | Tooling failures shaped coverage silently | E142-G-0341, E142-G-0355, E142-G-0470, E142-G-0590, E142-G-0612, E142-G-0639, E142-G-0641, E142-G-0642, E142-G-0723 |
| F5 | concern | Correlated verifiers | E142-G-0695, E142-G-0700, E142-G-0707, E142-G-0714, E142-G-0725, E142-G-0729, E142-G-0734, E142-G-0737, E142-G-1558 |
| F6 | issue | Labels used inconsistently ([PROVEN] for preprints) | E142-G-0291, E142-G-0330, E142-G-0507, E142-G-0515, E142-G-0516, E142-G-0523, E142-G-0535, E142-G-0543, E142-G-0549, E142-G-0552 |
| F7 | issue | Corecursive deduplication never executed | E142-G-0296, E142-G-0528, E142-G-0539, E142-G-0551, E142-G-0561 |
| F8 | issue | Facts found in one file reported unknown in another | E142-G-0508, E142-G-0538, E142-G-1449, E142-G-1496 |
| F9 | concern | The shared folder kept changing | E142-G-0660, E142-G-0702, E142-G-0704 |
| F10 | gap | Other models' artifacts unaudited | E142-G-0304, E142-G-1005, E142-G-1040, E142-G-1185, E142-G-1228, E142-G-1459 |
| F11 | issue | No file 11, unexplained | E142-G-0401 (added by M2) |
| G1 | concern | erdosproblems.com robots.txt; crawler workarounds | E142-G-0595, E142-G-0657, E142-G-0663, E142-G-0666, E142-G-0668, E142-G-0670, E142-G-0671, E142-G-0676 |
| G2 | concern | Internal absolute paths in ledgers and X files | E142-G-0658, E142-G-0660, E142-G-0667, E142-G-0669, E142-G-0672 |
| G3 | dilemma | Identifiers and third-party material in a public repository | E142-G-0664 |
| G4 | concern | Identifiable forum users characterised | E142-G-0287, E142-G-0659, E142-G-0673 |
| G5 | dilemma | Agent rules treat an unrefereed preprint as binding | E142-G-0806, E142-G-0809, E142-G-0811, E142-G-0814 |
| H1 | gap | Contemplation absent | E142-G-0968, E142-G-1186, E142-G-1499 |
| H2 | gap | Abduction thin and single-sourced | E142-G-0025, E142-G-0968 |
| H3 | gap | Game theory informal (swarm, prize, benchmarks) | E142-G-0593, E142-G-0708, E142-G-0710, E142-G-0960, E142-G-1455 |
| H4 | gap | Dilemma analysis almost absent | E142-G-0817, E142-G-1456 |
| H5 | gap | No measured error rate per file and lane | E142-G-0510, E142-G-1034, E142-G-1500 |
| H6 | gap | Descriptors 'irrational', 'psycho', 'creepy' thin | E142-G-1457 |

### 3.2 Critique 90, §2 coverage matrix: the 'missing' facets

Each 'Missing' bullet of 90 §2, with the rows that cover it (via the §4 item 90 itself links, a row citing that descriptor, or a named row).

| Descriptor | Missing facet | Covered via | Registry rows |
|---|---|---|---|
| everything | a single synthesis or index | F1, H1 | E142-G-0860, E142-G-0968, E142-G-1186, E142-G-1468, E142-G-1499, E142-G-1574 |
| everything | MathSciNet/zbMATH and non-English literature | B5 | E142-G-1023, E142-G-1252, E142-G-1641, E142-G-1652, E142-G-1663 |
| everything | human experts | B7 | E142-G-1540 |
| everything | other models' artifacts (only Codex and opus-dossier audited) | F10 | E142-G-0304, E142-G-1005, E142-G-1040, E142-G-1185, E142-G-1228, E142-G-1459 |
| anything | an argued recommendation of an admissible formula class | desc:anything, D4 | E142-G-1015, E142-G-1016, E142-G-1544 |
| anything | the #765 precedent (explicit answer plus negated variant), never developed | D4 | E142-G-1015, E142-G-1016 |
| all | 'all N' versus 'infinitely many n' (MOR Lemma 4.2) | desc:all | E142-G-1188 |
| all | joint (k, N) limits | A7 | E142-G-1090 |
| all | no dilemma analysis | H4 | E142-G-0817, E142-G-1456 |
| nothing | a dated register of null searches | desc:nothing | E142-G-1458, E142-G-1462, E142-G-1486, E142-G-1670 |
| opposite | a theorem bounding what methods can achieve for 3-APs | A6 | E142-G-0580, E142-G-0856, E142-G-0907, E142-G-1494 |
| opposite | a lower-bound analogue of Raghavan's iteration | A4 | E142-G-0907, E142-G-1124, E142-G-1627 |
| opposite | the proof complexity of exact values | A10 | E142-G-0929 |
| distorted | literature on [N]^d | ids:LO-G-021 | E142-G-1129 |
| distorted | even moduli and 2-torsion conventions | A9 | E142-G-0334, E142-G-0587, E142-G-1128, E142-G-1483 |
| distorted | the restricted-difference paper 2605.13628, mis-described | ids:SC-G-040 | E142-G-0248 |
| weird / bizarre / strange / unusual | the four words used as synonyms | ids:BG-G-124 | E142-G-0297 |
| weird / bizarre / strange / unusual | several 'weird' findings refuted | C5 | E142-G-0509, E142-G-0997 |
| weird / bizarre / strange / unusual | no look-elsewhere check for 'strange coincidences' | ids:SC-G-066 | E142-G-1581 |
| unknown | no systematic sweep for unknown unknowns | B1 | E142-G-1509, E142-G-1510, E142-G-1661, E142-G-1664 |
| insane | none of 12's ideas executed (EHPS-block optimisation, super-Behrend search) | C3, desc:insane | E142-G-0918, E142-G-0944, E142-G-0970, E142-G-0993, E142-G-1121 |
| psycho | base rates for 'stuck' beliefs | ids:BG-G-018, ids:BG-G-059 | E142-G-0699, E142-G-1628 |
| psycho | Green's reversal on W(3,r) | ids:BG-G-059 | E142-G-0699 |
| psycho | sycophancy inside this dossier | ids:BG-G-123, ids:FA-G-086 | E142-G-0709, E142-G-1457 |
| psycho | a model of adversarial actors (proof-claim spam, benchmark gaming) | ids:BG-G-123, H3 | E142-G-0593, E142-G-0708, E142-G-0710, E142-G-0960, E142-G-1455, E142-G-1457 |
| psycho | the dossier's own 'psycho/creepy' labelling of identifiable users | G4 | E142-G-0287, E142-G-0659, E142-G-0673 |
| creepy | a consolidated provenance graph of correlated checks | F5, new:BOLTON | E142-G-0695, E142-G-0700, E142-G-0707, E142-G-0714, E142-G-0725, E142-G-0729, E142-G-0734, E142-G-0737, E142-G-1360, E142-G-1558 |
| uncanny valley | nobody searched inside the valley | desc:uncanny valley | E142-G-0970 |
| uncanny valley | crossover numbers never reconciled | C4 | E142-G-0851 |
| nonsense | a concrete non-vacuous formal variant | D4, desc:nonsense | E142-G-1015, E142-G-1016 |
| illogical | a cross-file logic audit of 'derived here' claims | desc:illogical, ids:CO-G-071, ids:CO-G-050 | E142-G-0303, E142-G-1557, E142-G-1576 |
| irrational | whether the limiting constant could be irrational or non-computable | desc:irrational, ids:ML-G-019 | E142-G-0928, E142-G-1662 |
| irrational | effective values of the Kelley-Meka and Raghavan constants | ids:UP-G-007 | E142-G-0928 |
| irrational | the irrationality of the swarm and its incentives | H3 | E142-G-0593, E142-G-0708, E142-G-0710, E142-G-0960, E142-G-1455 |
| unreasonable | a value-of-information analysis | desc:unreasonable | E142-G-0969, E142-G-1186 |
| unreasonable | what Er97c's $500 and $1000 offers literally said | E1 | E142-G-0591, E142-G-0927, E142-G-1091, E142-G-1092 |

### 3.3 Critique 90, §3 reasoning modes: 'what is missing'

| Mode | Missing | Covered via | Registry rows |
|---|---|---|---|
| Metacognition | not applied to the ledgers themselves | F2, H5 | E142-G-0290, E142-G-0510, E142-G-0529, E142-G-1034, E142-G-1500 |
| Contemplation | no synthesis of what would settle #142 | H1 | E142-G-0968, E142-G-1186, E142-G-1499 |
| Correlation | claims not cross-linked; correlation of evidence sources not modelled | F7, F5 | E142-G-0296, E142-G-0528, E142-G-0539, E142-G-0551, E142-G-0561, E142-G-0695, E142-G-0700, E142-G-0707, E142-G-0714, E142-G-0725, E142-G-0729, E142-G-0734, E142-G-0737, E142-G-1558 |
| Inductive | refuted inductions; no minimum-sample policy | C5 | E142-G-0509, E142-G-0997 |
| Deductive | vacuous deductions (09's plateau lemma; the E4 identity) | C-23 | E142-G-0247, E142-G-0249 |
| Abductive | thin; 08b's Bayesian table structurally flawed | H2, A5 | E142-G-0025, E142-G-0968, E142-G-1631 |
| Logic / reason | finite and infinite vdW conflated (fixed by the ledger) | ids:ML-G-086 | E142-G-0232 |
| Game theory | no formal model of the swarm, prize and benchmark incentives | H3 | E142-G-0593, E142-G-0708, E142-G-0710, E142-G-0960, E142-G-1455 |
| Inference | [PROVEN] applied inconsistently | F6 | E142-G-0291, E142-G-0330, E142-G-0507, E142-G-0515, E142-G-0516, E142-G-0523, E142-G-0535, E142-G-0543, E142-G-0549, E142-G-0552 |
| Contrast / comparative | ledger-added portals not integrated | B4, ids:AC-G-108 | E142-G-0290, E142-G-0529, E142-G-0540, E142-G-0551, E142-G-0949, E142-G-0974, E142-G-1440, E142-G-1504, E142-G-1505 |
| Corecursive deduplication | not executed | F7 | E142-G-0296, E142-G-0528, E142-G-0539, E142-G-0551, E142-G-0561 |
| Recursive self-awareness | no measured error rate per lane; ledger errors not ledgered | H5 | E142-G-0510, E142-G-1034, E142-G-1500 |
| Conceptual blockbusting | no idea run to a falsification | C3, ids:BG-G-046 | E142-G-0918, E142-G-0944, E142-G-0970, E142-G-0993, E142-G-1121 |
| Leapfrogging / portals | model-theory, quantum, statistical-physics, economics portals unsearched; ledger additions not merged | ids:AC-G-097, ids:AC-G-098, ids:AC-G-108 | E142-G-1440, E142-G-1624, E142-G-1625 |

### 3.4 Critique 90, §6 critical claims still unverified

| Item | Claim (shortened) | Registry rows |
|---|---|---|
| U-01 | OpenAI Theorem 1.1 for all k >= 3: unrefereed, unread by humans | E142-G-0859, E142-G-1536, E142-G-1546 |
| U-02 | Kernel acceptance of OpenAI's L2 result (third-party runs only) | E142-G-1539 |
| U-03 | Raghavan's 1/6 - o(1): unrefereed | E142-G-0863, E142-G-1536 |
| U-04 | Bloom-Sisask 1/9 (arXiv only); 5/41 announced | E142-G-0646, E142-G-1084, E142-G-1511 |
| U-05 | Venue status: EHPS, LSS (k >= 5), MOR | E142-G-0733, E142-G-0857, E142-G-1218, E142-G-1470, E142-G-1479 |
| U-06 | r_3(187..211); r_3(212); A003004 a(116) | E142-G-0517, E142-G-0858, E142-G-0984, E142-G-1537 |
| U-07 | Cap-set constants 2.2292, 2.2296, 2.2203, 2.2208 | E142-G-0864, E142-G-0865, E142-G-1152, E142-G-1549 |
| U-08 | Single-implementation or uncertified computations | E142-G-0303, E142-G-0997, E142-G-1193, E142-G-1459, E142-G-1553, E142-G-1557 |
| U-09 | Novelty of four derived results | E142-G-0698, E142-G-0948, E142-G-1083, E142-G-1140 |
| U-10 | Regular variation of r_k is open (no source either way) | E142-G-0582 |
| U-11 | Bridge extremalNumber -> maxCard -> variants.lower | E142-G-1013 |
| U-12 | Identity of the account jleng01 | E142-G-0287, E142-G-0656, E142-G-0659 |
| U-13 | Er97c pp. 50-52 and Va99 §1.27 | E142-G-0927, E142-G-1091 |
| U-14 | Hunter's (1 - eta) c_k remark | E142-G-1079 |
| U-15 | Extraordinary OpenAI November 2026 items (omega = 9/4, VP != VNP, 3SUM/APSP) | E142-G-0697 |
| U-16 | Kiral, Pollard-Codex and Dahia (other lanes' items) | E142-G-0674, E142-G-0862 |
| U-17 | erdosproblemaday side claims | E142-G-1230 |

### 3.5 Critique 90, §7 items still unchecked

| Item | Unchecked | Covered via | Registry rows |
|---|---|---|---|
| 1 | arXiv 23-24 Nov and a systematic June-November 2026 scan; citation graphs | B1, ids:KR-G-092 | E142-G-1110, E142-G-1509, E142-G-1510, E142-G-1661, E142-G-1664 |
| 2 | venue status of EHPS, Raghavan, BS 1/9, LSS, MOR, Fox-Hunter, Korsky | B2, U-05 | E142-G-0733, E142-G-0857, E142-G-0863, E142-G-1218, E142-G-1470, E142-G-1479, E142-G-1509, E142-G-1511 |
| 3 | Xie 2610.17090, 2608.19525, Peluse 2509.22962 and her Bourbaki expose | B3, B6 | E142-G-0916, E142-G-0923, E142-G-0942, E142-G-1001, E142-G-1133, E142-G-1211, E142-G-1258, E142-G-1425, E142-G-1428, E142-G-1435, E142-G-1509, E142-G-1637, E142-G-1668 |
| 4 | Ergezer's artifacts; chunk reconciliation; the A003004 draft | C7, C2, C-10 | E142-G-0858, E142-G-0982, E142-G-0984, E142-G-1509, E142-G-1537, E142-G-1538, E142-G-1548 |
| 5 | late-November cap-set entries (Lu, LaVerdi, Holden) | A13, ids:AC-G-005 | E142-G-0254, E142-G-0864, E142-G-0866, E142-G-1152, E142-G-1549 |
| 6 | strict OpenAI comparator replay; Lean issue #16877; lake check in v4.35 | D1, D8 | E142-G-0705, E142-G-1012, E142-G-1539, E142-G-1543 |
| 7 | Epoch's audit data and Bolton Bailey's tracker (#8013) | new:BOLTON, ids:FA-G-066 | E142-G-1360, E142-G-1464 |
| 8 | #142 among the 68 FrontierMath Erdos problems; AI runs July-November 2026 | D7 | E142-G-1031 |
| 9 | Lean Zulip, Mathstodon and non-English discussion | B5 | E142-G-1023, E142-G-1252, E142-G-1641, E142-G-1652, E142-G-1663 |
| 10 | other models' outputs (GLM, Neon 4, mcode-lab, root files) | F10 | E142-G-0304, E142-G-1005, E142-G-1040, E142-G-1185, E142-G-1228, E142-G-1459 |

### 3.6 Critique 90, §8 process holes

| Process hole | Covered via | Registry rows |
|---|---|---|
| No reconciliation layer | F2, B4 | E142-G-0290, E142-G-0529, E142-G-0540, E142-G-0551, E142-G-0949, E142-G-0974, E142-G-1440, E142-G-1504, E142-G-1505 |
| Evidence hygiene (stale caches, unrecorded coverage limits, [PROVEN] for preprints) | F3, F4, F6 | E142-G-0291, E142-G-0330, E142-G-0341, E142-G-0355, E142-G-0470, E142-G-0499, E142-G-0507, E142-G-0515, E142-G-0516, E142-G-0523, E142-G-0534, E142-G-0535, E142-G-0543, E142-G-0549, E142-G-0550, E142-G-0552, E142-G-0590, E142-G-0612, E142-G-0639, E142-G-0641, E142-G-0642, E142-G-0696, E142-G-0723 |
| Correlated verification | F5 | E142-G-0695, E142-G-0700, E142-G-0707, E142-G-0714, E142-G-0725, E142-G-0729, E142-G-0734, E142-G-0737, E142-G-1558 |
| Policy and privacy | G1, G2, G3, G4 | E142-G-0287, E142-G-0595, E142-G-0657, E142-G-0658, E142-G-0659, E142-G-0660, E142-G-0663, E142-G-0664, E142-G-0666, E142-G-0667, E142-G-0668, E142-G-0669, E142-G-0670, E142-G-0671, E142-G-0672, E142-G-0673, E142-G-0676 |
| A mutable shared state | F9 | E142-G-0660, E142-G-0702, E142-G-0704 |
| No human in the loop | B7 | E142-G-1540 |

### 3.7 Critique 90, §5 contradictions (reference only)

Contradictions are conflicts; they belong to the conflict registers of the clusters and of the workflow-2 conflict merger. The table shows which of them registry rows also cite.

| Item | Contradiction (shortened) | Registry rows citing it |
|---|---|---|
| C-01 | Bloom-Sisask exposition: 1/11 in arXiv v1-v2, 1/12 in v3 and ENT | E142-G-0245, E142-G-0258 |
| C-02 | Raghavan v3 Thm 1.4 log log power | E142-G-0257 |
| C-03 | Last edit of /142 (stale caches) | E142-G-0499, E142-G-0534, E142-G-0550 |
| C-04 | 1/9 called refereed | E142-G-0194, E142-G-0196, E142-G-0811 |
| C-05 | CLP's EHPS constant 1.848 (typo) | none (conflict registers only) |
| C-06 | Dyadic criterion for #3 is an equivalence | none (conflict registers only) |
| C-07 | Green-Sawhney barrier exponent | E142-G-0856, E142-G-1552 |
| C-08 | r_1 = 0 versus r_1 = N | E142-G-0140, E142-G-0307 |
| C-09 | Crossover estimates | E142-G-0851 |
| C-10 | Ergezer computation granularity | E142-G-1509, E142-G-1538 |
| C-11 | Rankin's exponent | E142-G-0119, E142-G-0157 |
| C-12 | Prize payer; second $10000 problem | E142-G-0508, E142-G-0927, E142-G-1496 |
| C-13 | Er80/Er81/Er97c seen or not | E142-G-1091 |
| C-14 | Forum fetch 200 versus 403 | E142-G-0657, E142-G-0663, E142-G-0670 |
| C-15 | Green's survey; Gowers 1998; OpenAI Lean built | none (conflict registers only) |
| C-16 | JLLOS exponent | none (conflict registers only) |
| C-17 | OpenAI release counts | E142-G-0784 |
| C-18 | Cap-set lower bound values | E142-G-0160, E142-G-0254, E142-G-0784, E142-G-0815, E142-G-1152, E142-G-1620 |
| C-19 | 'Behrend shape' equivocation | E142-G-0339, E142-G-0501 |
| C-20 | variants.bloom_sisask; #7590/#7977 | E142-G-0219, E142-G-0220 |
| C-21 | /3 edit dates; eta bound | E142-G-0163 |
| C-22 | Status of #3 given four ways | E142-G-0808 |
| C-23 | Submultiplicativity; plateau lemma | E142-G-0247, E142-G-0249 |
| C-24 | EHPS to triangle removal; Kalai | E142-G-0199, E142-G-0200 |
| C-25 | 01 row 17; #139/#142 edit gap | none (conflict registers only) |
| C-26 | Dybizbanski's remark versus GGK | E142-G-0211, E142-G-1580 |
| C-27 | 'AI audits work' | E142-G-0730, E142-G-0797 |
| C-28 | robots.txt; release before replay | E142-G-0663 |
| C-29 | Green's list; lim J(p) | E142-G-0508, E142-G-0538, E142-G-1449 |
| C-30 | Closed items kept for the record | none (conflict registers only) |
| C-31 | delta_3(19) | E142-G-1459 |
| C-32 | Attribution of ERDOS_142.md | E142-G-0363, E142-G-0450 |

Result: 64 of 64 §4 items covered (F11 by a row added here); every §2, §3, §6, §7 and §8 item has at least one row. 'Covered' can mean partly covered: the row may treat only part of the item.

### 3.8 Sub-problems of 91

Every registry row lists its linked sub-problems; 57 of 57 sub-problems link to at least one row. None is without a row.

| Sub-problem | Tier | Title | Rows | Linked registry rows |
|---|---|---|---|---|
| E142-SP-01 | T5 | Lean: #3(k) ⇒ `erdos_142.variants.lower` by dyadic block gluing | 13 | E142-G-0082, E142-G-0218, E142-G-0366, E142-G-0624, E142-G-0818, E142-G-0832, E142-G-0837, E142-G-1014, E142-G-1049, E142-G-1190, E142-G-1285, E142-G-1547 … |
| E142-SP-02 | T5 | Lean bridge H4: OpenAI `QuantitativeDensityBound` ⇒ FC `variants.lower` | 15 | E142-G-0012, E142-G-0082, E142-G-0140, E142-G-0162, E142-G-0521, E142-G-0832, E142-G-0837, E142-G-0848, E142-G-1013, E142-G-1160, E142-G-1285, E142-G-1323 … |
| E142-SP-03 | T5 | Strict independent replay of the OpenAI family-159 Lean | 34 | E142-G-0115, E142-G-0264, E142-G-0375, E142-G-0392, E142-G-0393, E142-G-0403, E142-G-0705, E142-G-0711, E142-G-0712, E142-G-0759, E142-G-0764, E142-G-0768 … |
| E142-SP-04 | T5 | Well-posedness kit: non-vacuous formal variants of #142 | 68 | E142-G-0005, E142-G-0012, E142-G-0056, E142-G-0094, E142-G-0101, E142-G-0113, E142-G-0222, E142-G-0282, E142-G-0292, E142-G-0307, E142-G-0311, E142-G-0313 … |
| E142-SP-05 | T5 | The weak ratio theorem: write-up, uniform form, thresholds, novelty | 32 | E142-G-0024, E142-G-0119, E142-G-0172, E142-G-0173, E142-G-0277, E142-G-0359, E142-G-0379, E142-G-0399, E142-G-0561, E142-G-0581, E142-G-0611, E142-G-0615 … |
| E142-SP-06 | T5 | The additive gap r_{k+1}(N) − r_k(N) diverges on a density-one set [D-here, new] | 6 | E142-G-0324, E142-G-0611, E142-G-1111, E142-G-1547, E142-G-1565, E142-G-1653 |
| E142-SP-07 | T5 | "No formula of type X": exclusion theorems as negated variants | 10 | E142-G-0056, E142-G-0731, E142-G-0807, E142-G-0831, E142-G-1015, E142-G-1041, E142-G-1046, E142-G-1277, E142-G-1545, E142-G-1605 |
| E142-SP-08 | T5 | The diagonal model: Behrend shape both ways in Z_p^n with ln p ≍ n | 8 | E142-G-0293, E142-G-0466, E142-G-0698, E142-G-0883, E142-G-0948, E142-G-1063, E142-G-1157, E142-G-1631 |
| E142-SP-09 | T5 | Certified recomputation of the exact-value frontier | 36 | E142-G-0367, E142-G-0377, E142-G-0513, E142-G-0517, E142-G-0651, E142-G-0748, E142-G-0752, E142-G-0979, E142-G-0984, E142-G-0985, E142-G-0989, E142-G-1074 … |
| E142-SP-10 | T5 | Szekeres at n = 6: is r₃(365) > 64? (And is r₅(469) > 256?) | 7 | E142-G-0144, E142-G-0346, E142-G-0986, E142-G-1101, E142-G-1307, E142-G-1555, E142-G-1760 |
| E142-SP-11 | T5 | Doubling minima sit at 2·T_n: test r₃(244) = 47 [OBS, new] | 5 | E142-G-0144, E142-G-0509, E142-G-0987, E142-G-1101, E142-G-1555 |
| E142-SP-12 | T5 | Replay the late-November cap-set certificates | 15 | E142-G-0047, E142-G-0207, E142-G-0244, E142-G-0254, E142-G-0694, E142-G-0805, E142-G-0864, E142-G-1010, E142-G-1138, E142-G-1152, E142-G-1183, E142-G-1257 … |
| E142-SP-13 | T5 | Finite-range densities δ₃(D): verify 8/27, extend, compress, prove PoC ≤ Δ | 113 | E142-G-0006, E142-G-0026, E142-G-0033, E142-G-0035, E142-G-0036, E142-G-0067, E142-G-0068, E142-G-0069, E142-G-0078, E142-G-0151, E142-G-0153, E142-G-0301 … |
| E142-SP-14 | T4 | Line-by-line verification of Raghavan (and of the Kıral claim) | 50 | E142-G-0001, E142-G-0013, E142-G-0022, E142-G-0041, E142-G-0100, E142-G-0112, E142-G-0118, E142-G-0121, E142-G-0146, E142-G-0174, E142-G-0256, E142-G-0351 … |
| E142-SP-15 | T4 | Exact counts of optimized Behrend and EHPS sets: oscillation and the crossover | 27 | E142-G-0023, E142-G-0128, E142-G-0299, E142-G-0468, E142-G-0475, E142-G-0511, E142-G-0577, E142-G-0592, E142-G-0761, E142-G-0773, E142-G-0826, E142-G-0851 … |
| E142-SP-16 | T4 | Certified upper bounds for r₃ at moderate N, and the window-LP dead end | 12 | E142-G-0135, E142-G-0381, E142-G-0578, E142-G-0983, E142-G-1008, E142-G-1267, E142-G-1276, E142-G-1303, E142-G-1304, E142-G-1321, E142-G-1333, E142-G-1518 |
| E142-SP-17 | T4 | Close r₃(212) and replay the Ergezer campaign | 14 | E142-G-0050, E142-G-0063, E142-G-0155, E142-G-0651, E142-G-0805, E142-G-0858, E142-G-0937, E142-G-0982, E142-G-0983, E142-G-1282, E142-G-1291, E142-G-1537 … |
| E142-SP-18 | T4 | Beat 7/24: numerical optimization of the EHPS building block | 31 | E142-G-0044, E142-G-0316, E142-G-0373, E142-G-0623, E142-G-0701, E142-G-0943, E142-G-0944, E142-G-0976, E142-G-0993, E142-G-1050, E142-G-1051, E142-G-1054 … |
| E142-SP-19 | T4 | The EHPS premises, and the torus-slice wall as a theorem for a precise class | 18 | E142-G-0335, E142-G-0373, E142-G-0504, E142-G-0907, E142-G-0975, E142-G-0976, E142-G-1057, E142-G-1121, E142-G-1140, E142-G-1143, E142-G-1153, E142-G-1207 … |
| E142-SP-20 | T4 | The convexity wall: a shape barrier for convex-potential slice constructions | 10 | E142-G-0137, E142-G-0907, E142-G-0908, E142-G-0940, E142-G-1133, E142-G-1134, E142-G-1145, E142-G-1566, E142-G-1627, E142-G-1693 |
| E142-SP-21 | T4 | Hunter's (1−η)·c_k improvement for k ≥ 4 | 7 | E142-G-0059, E142-G-0338, E142-G-1079, E142-G-1080, E142-G-1223, E142-G-1326, E142-G-1451 |
| E142-SP-22 | T4 | A 4-AP construction beating the inherited EHPS constant | 11 | E142-G-0213, E142-G-0931, E142-G-0993, E142-G-1077, E142-G-1078, E142-G-1147, E142-G-1154, E142-G-1223, E142-G-1340, E142-G-1451, E142-G-1685 |
| E142-SP-23 | T4 | Explicit lower-order terms in EHPS, and an infinite-set version | 4 | E142-G-1122, E142-G-1123, E142-G-1126, E142-G-1207 |
| E142-SP-24 | T4 | Structure of extremal sets: counts, uniqueness islands, the echo, commitment | 32 | E142-G-0043, E142-G-0087, E142-G-0088, E142-G-0104, E142-G-0131, E142-G-0346, E142-G-0362, E142-G-0387, E142-G-0604, E142-G-0622, E142-G-0647, E142-G-0853 … |
| E142-SP-25 | T4 | The regime k ≫ ln N, and the threshold k_{1/2}(N) | 4 | E142-G-0944, E142-G-0947, E142-G-0962, E142-G-1090 |
| E142-SP-26 | T4 | The √N scale: is the hitting number f(n², n) ~ n, ~2n, or in between? | 1 | E142-G-0947 |
| E142-SP-27 | T4 | Exact formulas when N is linear in k | 3 | E142-G-0991, E142-G-0992, E142-G-1230 |
| E142-SP-28 | T4 | Measure the per-step density-increment cost on Behrend-type sets | 7 | E142-G-0105, E142-G-0294, E142-G-0295, E142-G-1155, E142-G-1233, E142-G-1302, E142-G-1676 |
| E142-SP-29 | T4 | Fully explicit constants and thresholds for KM, BS and Raghavan | 13 | E142-G-0146, E142-G-0703, E142-G-0738, E142-G-0859, E142-G-0928, E142-G-0994, E142-G-1017, E142-G-1021, E142-G-1068, E142-G-1084, E142-G-1197, E142-G-1204 … |
| E142-SP-30 | T4 | Proof complexity of exact values | 8 | E142-G-0084, E142-G-0085, E142-G-0929, E142-G-0990, E142-G-1162, E142-G-1333, E142-G-1594, E142-G-1700 |
| E142-SP-31 | T4 | Lean: O'Bryant/Rankin lower bounds for all k | 10 | E142-G-0338, E142-G-0597, E142-G-1018, E142-G-1075, E142-G-1120, E142-G-1132, E142-G-1147, E142-G-1156, E142-G-1326, E142-G-1332 |
| E142-SP-32 | T4 | [N] versus Z/MZ: an exact-constant transfer | 7 | E142-G-0015, E142-G-0334, E142-G-0587, E142-G-1009, E142-G-1128, E142-G-1226, E142-G-1692 |
| E142-SP-33 | T3 | Bad doubling scales: from logarithmic to natural density | 34 | E142-G-0111, E142-G-0234, E142-G-0246, E142-G-0284, E142-G-0364, E142-G-0388, E142-G-0582, E142-G-0618, E142-G-0728, E142-G-0729, E142-G-0740, E142-G-0774 … |
| E142-SP-34 | T3 | Uniform doubling: is liminf_N r₃(2N)/r₃(N) > 1? | 13 | E142-G-0030, E142-G-0077, E142-G-0247, E142-G-0582, E142-G-0601, E142-G-0930, E142-G-0999, E142-G-1081, E142-G-1187, E142-G-1324, E142-G-1331, E142-G-1349 … |
| E142-SP-35 | T3 | The liminf of the additive gap | 4 | E142-G-0598, E142-G-0611, E142-G-1062, E142-G-1653 |
| E142-SP-36 | T3 | The ratio question in F_p^n: where it is provable, and the case F₅^n [D-here, new] | 7 | E142-G-0635, E142-G-0870, E142-G-0871, E142-G-0919, E142-G-1078, E142-G-1082, E142-G-1135 |
| E142-SP-37 | T3 | The (p, n) twilight regime | 2 | E142-G-0883, E142-G-1157 |
| E142-SP-38 | T3 | A density-increment barrier theorem for r₃ | 14 | E142-G-0105, E142-G-0126, E142-G-0294, E142-G-0480, E142-G-0580, E142-G-0620, E142-G-0856, E142-G-1233, E142-G-1343, E142-G-1494, E142-G-1506, E142-G-1627 … |
| E142-SP-39 | T3 | Method test-bed: how far can analytic increments go in F_q^n? | 10 | E142-G-0352, E142-G-0580, E142-G-0635, E142-G-0856, E142-G-0923, E142-G-1072, E142-G-1237, E142-G-1301, E142-G-1313, E142-G-1431 |
| E142-SP-40 | T3 | Protocol portal: number-on-forehead protocols as constructions | 3 | E142-G-0918, E142-G-0945, E142-G-0974 |
| E142-SP-41 | T3 | Supersaturation: the minimal 3-AP count at density α | 5 | E142-G-0605, E142-G-0914, E142-G-1197, E142-G-1198, E142-G-1698 |
| E142-SP-42 | T3 | Sharp transference to sparse random hosts | 7 | E142-G-0606, E142-G-0885, E142-G-0939, E142-G-0941, E142-G-1199, E142-G-1212, E142-G-1268 |
| E142-SP-43 | T3 | Counting AP-free sets for k = 3, 4 at every n (MOR Q7.1) | 28 | E142-G-0031, E142-G-0052, E142-G-0075, E142-G-0241, E142-G-0371, E142-G-0602, E142-G-0603, E142-G-0617, E142-G-0630, E142-G-0631, E142-G-0750, E142-G-0757 … |
| E142-SP-44 | T3 | Sister problems: #201, #1186 and #1178 | 11 | E142-G-0610, E142-G-0917, E142-G-0966, E142-G-1087, E142-G-1088, E142-G-1089, E142-G-1211, E142-G-1341, E142-G-1433, E142-G-1440, E142-G-1655 |
| E142-SP-45 | T3 | LeanAPAP: Kelley–Meka, then Raghavan, in Lean | 18 | E142-G-0032, E142-G-0114, E142-G-0309, E142-G-0391, E142-G-0397, E142-G-0768, E142-G-0769, E142-G-1017, E142-G-1019, E142-G-1173, E142-G-1235, E142-G-1332 … |
| E142-SP-46 | T3 | Infinite 3-AP-free sets: the best liminf \|A ∩ [N]\|/r₃(N) | 4 | E142-G-0607, E142-G-1123, E142-G-1158, E142-G-1567 |
| E142-SP-47 | T2 | Raise the k = 3 upper exponent above 1/6 (target 1/5) | 8 | E142-G-0583, E142-G-0646, E142-G-0650, E142-G-0674, E142-G-0726, E142-G-0833, E142-G-1350, E142-G-1510 |
| E142-SP-48 | T2 | Regular variation H1: r_k(2N) ~ 2·r_k(N) | 38 | E142-G-0031, E142-G-0342, E142-G-0398, E142-G-0544, E142-G-0582, E142-G-0583, E142-G-0589, E142-G-0600, E142-G-0614, E142-G-0616, E142-G-0618, E142-G-0644 … |
| E142-SP-49 | T2 | OpenAI Theorem 1.1: human verification and an explicit ε_k | 37 | E142-G-0386, E142-G-0632, E142-G-0662, E142-G-0718, E142-G-0720, E142-G-0735, E142-G-0750, E142-G-0758, E142-G-0760, E142-G-0763, E142-G-0817, E142-G-0838 … |
| E142-SP-50 | T2 | A power-of-two transition: r₄ = o(r₅) from an exponent above 1/3 | 7 | E142-G-0581, E142-G-0634, E142-G-0820, E142-G-0931, E142-G-0950, E142-G-1279, E142-G-1281 |
| E142-SP-51 | T2 | Stability and inverse theorems for near-extremal 3-AP-free sets | 7 | E142-G-0131, E142-G-0600, E142-G-0604, E142-G-0972, E142-G-1124, E142-G-1265, E142-G-1621 |
| E142-SP-52 | T1 | Existence and value of θ₃ | 33 | E142-G-0025, E142-G-0036, E142-G-0229, E142-G-0240, E142-G-0583, E142-G-0589, E142-G-0614, E142-G-0627, E142-G-0650, E142-G-0699, E142-G-0811, E142-G-0816 … |
| E142-SP-53 | T1 | A Behrend-shape upper bound r₃(N) ≤ N·exp(−c√log N) | 5 | E142-G-0583, E142-G-0585, E142-G-0891, E142-G-1503, E142-G-1686 |
| E142-SP-54 | T1 | A super-Behrend construction (θ₃ < 1/2) | 10 | E142-G-0138, E142-G-0583, E142-G-0585, E142-G-0623, E142-G-0944, E142-G-0970, E142-G-0975, E142-G-1145, E142-G-1343, E142-G-1659 |
| E142-SP-55 | T1 | r₃ = o(r₄) | 10 | E142-G-0400, E142-G-0581, E142-G-0615, E142-G-0633, E142-G-0820, E142-G-0931, E142-G-0942, E142-G-1081, E142-G-1279, E142-G-1317 |
| E142-SP-56 | T1 | A negative answer: no asymptotic formula in a fixed class (H5) | 20 | E142-G-0056, E142-G-0132, E142-G-0230, E142-G-0287, E142-G-0595, E142-G-0649, E142-G-0807, E142-G-0826, E142-G-0881, E142-G-0921, E142-G-0930, E142-G-1045 … |
| E142-SP-57 | T1 | The asymptotic formula itself | 17 | E142-G-0036, E142-G-0102, E142-G-0103, E142-G-0343, E142-G-0396, E142-G-0579, E142-G-0584, E142-G-0614, E142-G-0648, E142-G-1186, E142-G-1280, E142-G-1292 … |

### 3.9 GLM's FINDINGS.tsv

- File: `FINDINGS.tsv` (another model's register, read as data). Rows: 257. Last modified 2026-11-30 01:22:10 PT; read by this script at 2026-11-30 05:51:16 PT. M2 first inspected it at 2026-11-30 05:06:28 PT, when its modification time was already 01:22:10 PT. GLM rows added after this read are not covered.
- 'Gap-type' is read broadly: every FINDINGS row carries one of the ten classes, so all rows were mapped.
- Mapped through phase-1 rows: 231; mapped by M2 to an existing row: 1 (X16); imported as new rows: 25.

Imported rows (marked '[Imported from GLM (unverified)]'):

| Registry row | GLM id | Class | GLM status | Finding |
|---|---|---|---|---|
| E142-G-0116 | B01 | error | open | 'r_3 ~ N/log N' not known; upper vs lower conflated. |
| E142-G-0117 | B23 | error | open | 'Behrend is N^{1-o(1)}' misread as density. |
| E142-G-0285 | X32 | error | fixed | 'Shape pinned down' too strong; window allows no limit. |
| E142-G-0457 | B16 | issue | open | Roth/Szemeredi constants historical. |
| E142-G-0458 | S17 | issue | open | Set vs multiset not stated. |
| E142-G-0459 | X13 | issue | open | ai.viXra weak venue. |
| E142-G-0460 | X17 | issue | open | 1.1M lines not human-read. |
| E142-G-0461 | X21 | issue | open | License choice. |
| E142-G-0462 | X25 | issue | open | Model version drift. |
| E142-G-0496 | AS17 | issue | accepted | Exactly {1,2}, {1,3}, {1,4} up to dilation attain the six-term two-step minimum 4/5. |
| E142-G-0652 | AS01 | problem | accepted | Every prime k has exact two-step densities and a unique primitive minimizing pair {1,k}. |
| E142-G-0653 | AS16 | problem | accepted | Every odd prime p gives a composite length p+1 with two-step minimum (p-1)/p. |
| E142-G-0775 | C27 | concern | open | Behrend normalized constant 2.45-10.97; 22 local maxima. |
| E142-G-0776 | M07 | concern | open | RG fixed point not computed. |
| E142-G-0777 | M30 | concern | open | Scale-change cost delta(L_D)/beta(D). |
| E142-G-0778 | X01 | concern | open | AI-proof ecosystem trust crisis. |
| E142-G-0779 | X06 | concern | open | Public myths. |
| E142-G-0780 | X19 | concern | open | Proof-claim economy. |
| E142-G-0781 | X24 | concern | open | Source staleness. |
| E142-G-0782 | X27 | concern | open | AI disclosure. |
| E142-G-0828 | X26 | dilemma | open | Speed vs 10-pass. |
| E142-G-0836 | AS14 | dilemma | accepted | Prime and composite progression lengths have different worst two-step families already at k=4. |
| E142-G-0843 | S08 | conflict | open | 'asymptotic far out of reach' vs the ask; order-of-magnitude called 'much more reasonable'. |
| E142-G-0844 | X14 | conflict | open | Formal vs informal credit. |
| E142-G-0855 | AS02 | conflict | refuted | Consecutive steps always minimize at fixed cardinality is false already for triples and two steps. |

### 3.10 The ten classes

bug: 16, error: 268, issue: 295, problem: 75, concern: 152, dilemma: 32, conflict: 19, gap: 680, hole: 82, blindspot: 145. No class is empty, so no blindspot row was needed for an empty class.

## 4. High-severity rows with next steps

76 rows, ordered by class. The reason column gives the rule that fired.

| ID | Class | Status | Title | Next step | Reason |
|---|---|---|---|---|---|
| E142-G-0001 | error | open | [G58] Raghavan v3 printed errors | All three confirmed (21 Q1; XOO-P5); v3 unchanged; erratum sent (R003). | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-0022 | error | open | Raghavan v3 Lemma 4.4: the written proof does not support its error terms | Note it in any write-up that cites Raghavan. Outreach to the author is the user's decision, and the user writes it (00 §(c)). | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-0287 | issue | open | Identity behind the account jleng01 is asserted without evidence | Refer to 'account jleng01' only. \\|\\| FA-G-061: Write 'the account jleng01'; no identity claims. \\|\\| SC-G-108: Refer to the account name only. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0288 | issue | open | Forum account named as a person without verification | Write 'the forum user jleng01'. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0580 | problem | open | No method-limit theorem for 3-APs | Transplant the obstruction to Bohr sets; test first in F_q^n (SP-39). | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0581 | problem | open | The ratio question is open for every fixed k | See the sub-problem chain SP-05, SP-50, SP-55. | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0582 | problem | open | Regular variation of r_k is open | Look for an AP-specific near-lossless gluing inequality r(lambda N) >= (lambda - o(1)) r(N), or for extremizer information on typical dyadic scales; record any literature hit in ML nulls. \\|\\| CO-G-055: None computational; it is the regular-variation sub-proble… | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0583 | problem | open | Existence of theta_k is open and independent of RV | Narrow the window from either side (SP-47, SP-53, SP-54) or prove oscillation of lambda_3 (SP-56). \\|\\| SC-G-086: As 91 SP-52 and SP-48. \\|\\| XCA-G-009: Close the window [1/12 refereed (1/6 preprint), 1/2] or show no limit exists. \\|\\| XOO-G-013: None (open). \\|\\| XO… | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0584 | problem | open | The asymptotic formula itself and the order of magnitude are open | Climb the precision ladder rung by rung, each rung stated formally (SP-04). | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0585 | problem | open | [G12] Order of magnitude unknown | None (open mathematics). | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0655 | concern | open | Raghavan's preprint unrefereed | Line-by-line check by a non-Claude lane and a human specialist; watch for a journal version. \\|\\| SC-G-072: Line-by-line verification by a human specialist; check Kiral's other errata. | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-0657 | concern | open | robots.txt of erdosproblems.com | User decision: human fetches only, or the teorth database. | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0659 | concern | open | Characterising identifiable forum users | User decision on how public files name forum users. \\|\\| KR-G-071: Do not name identities without confirmation. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0660 | concern | open | The shared folder kept changing; our files are now public | Decision for the user: whether to scrub absolute paths and how to handle the public copies. CO files use project-relative paths only. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0661 | concern | open | Our notes are in the public repository, committed by other agents | User decision: keep, scrub or remove our folders in the public repository; decide whether later files should be published. \\|\\| XCA-G-060: User decision. \\|\\| XG1-G-101: user decision; keep our new files free of personal data | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0662 | concern | open | The formal proof certifies a different, earlier route than the written paper | Cite the route difference whenever citing the Lean. | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-0663 | concern | open | erdosproblems.com disallows AI crawlers | Human fetch of /142, /3, /history/142, /latex/142 and the FAQ; use the teorth database otherwise. | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0664 | concern | open | Third-party OpenAI material in a public repository | User decision; link by commit SHA instead of copying. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0665 | concern | open | Model-authored upstream outreach (#8740) | User to confirm authorship and decide on follow-ups. \\|\\| XOO-G-133: User decides whether to amend the pin. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0666 | concern | open | Crawler-policy workarounds on erdosproblems.com | Decision for the user (human fetches or the teorth DB). | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0668 | concern | open | Crawler policy of erdosproblems.com | User decision: human fetches or the teorth database only. | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0670 | concern | open | Several lanes reached erdosproblems.com despite robots.txt | Use human-fetched pages and the teorth database. | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0671 | concern | open | Crawler-policy workarounds in the ledgers | Decision for the user: human-fetched pages plus the teorth database. | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0673 | concern | open | Identifiable forum users described in note 13 | Decision for the user: redact names in the report. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0674 | concern | open | Kıral's AI-generated removal of the log log loss is unverified | Human check of the two-case split and the local Chang lemma; an independent non-Claude check; specialist review. \\|\\| XOO-G-080: Specialist review (91 SP-14). | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-0675 | concern | open | 555tery's constant has no independent kernel replay | Pinned sandboxed replay by a non-Claude lane (user approval). | Bears on how the k = 3 lower record (EHPS, 555tery, Strjker) may be stated; the report must label it. |
| E142-G-0676 | concern | open | erdosproblems.com crawler policy | User decision; human fetches; cite the teorth YAML. | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0677 | concern | open | Prompt-injection text in OpenAlex API responses | Never comply; send no personal data. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0678 | concern | open | Personal identifiers in public repository files | User decision: scrub or keep. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0679 | concern | open | Absolute local path in a public seat file | Owning lane replaces it with a placeholder. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0680 | concern | open | Personal data in a public repository | User decision; nothing is repeated in our files. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0681 | concern | open | Outbound actions from the owner's accounts | Ask the user whether these were authorised. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0682 | concern | open | Instruction surfaces and an ablated model with push rights | User decision (repository hygiene). | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0683 | concern | open | Personal identifiers in public files | User decides whether to scrub. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0684 | concern | open | Third-party manuscript redistributed | User decides; link instead of copying (00 §(e)). | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0685 | concern | open | Agent edits and pushes in a second public repository | User reviews the second repository. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0686 | concern | open | External timestamping without a recorded user choice | User confirms consent. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0687 | concern | open | Privacy: Neon files carry the user's personal details in author headers, and committed build artifacts embed absolute local paths including the OS user-profile… | the user decides on redaction or history rewriting; never copy these details | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0688 | concern | open | [XOO finding] Personal data in public files | Raise with the user; remove third-party e-mail and message IDs if the repo is public. | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0689 | concern | open | [XOO finding] Public history rewrite of a shared multi-agent repository | User decision on the GitHub Support request (G74). | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0690 | concern | open | [XOO finding] Irreversible external e-mail under the user's name | User decides on any follow-up (withdraw point 4). | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0691 | concern | open | [XOO finding] Copyright: arXiv non-exclusive PDFs were committed before the purge | Link by arXiv ID instead of copying (00 §(e)). | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0692 | concern | unknown | LINK_STATUS lists erdosproblems.com pages as 'fetched' | use teorth YAML or recorded fetches | Crawler-policy or licence matter that needs the user's decision before publication. |
| E142-G-0805 | dilemma | open | Replaying third-party certificates means running or re-implementing untrusted code | User decides: sandboxed replay, re-implementation from text by a non-Claude lane, or citing as 'claimed'. \\|\\| SY-G-023: User approval of a sandbox (WSL or Docker) | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0806 | dilemma | open | Which frontier to report: refereed or latest unrefereed | User decides; BG files show all layers with labels. \\|\\| SY-G-020: User decision | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0807 | dilemma | open | Acceptance criteria for 'an asymptotic formula' | SP-04 (e) and SP-56 fix an explicit class before any claim. \\|\\| SY-G-019: User decision (and FC maintainers via the user) | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0808 | dilemma | open | Layered status wording for #3 | Suggested: 'Lean-proved per third-party replays; paper claim unrefereed'; user decides. | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0809 | dilemma | open | Which lower constant is 'the record' | User decision; meanwhile report the layered status. \\|\\| LO-G-104: User decision; until then report layered status. | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0810 | dilemma | open | How the final report should present Kıral | The user decides; the report should keep both the grade and the caveats. | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0811 | dilemma | open | Which upper exponent to report as current for k = 3 | Report all three with their evidence level (as ML_claims.csv does). \\|\\| SC-G-110: Decision for the user: layered wording (refereed / preprint / Lean-checked). | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0812 | dilemma | open | Public repository, privacy and third-party material | User decision (scrub, make private or leave; a history rewrite is irreversible) | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0813 | dilemma | open | Outreach | User decision | Privacy or security matter in files that are or may become public; needs the user's decision. |
| E142-G-0814 | dilemma | open | Agent rules hard-code an unrefereed preprint as the frontier | The user decides the house rule; layered wording is recommended. | A reporting decision that belongs to the user (00 §0, rule order) and is still open. |
| E142-G-0837 | conflict | open | formal-conjectures marks erdos_3 solved but keeps variants.lower open | Deliver SP-01 or SP-02; any upstream note is the user's decision and the user writes it (00 §(c)); issue #8740 already asks. \\|\\| ML-G-011: Formalize #3(k) => variants.lower by dyadic block gluing (SP-01) and/or the OpenAI bridge (SP-02); any PR text is for the… | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-0838 | conflict | open | #3 status: teorth 'open (Lean)' vs formal-conjectures 'solved'; OpenAI paper all-k claim vs weaker Lean bound | keep both statuses (epistemic distinction) | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-0856 | gap | open | No method-limit theorem for 3-APs | Transplant Green-Sawhney's obstruction to Bohr sets; test in F_q^n first. \\|\\| LO-G-072: Cross-link to the k = 3 upper-bound cluster. \\|\\| SC-G-067: Pursue a density-increment barrier theorem for r_3. \\|\\| UP-G-004: Define a class of Bohr-set increment arguments an… | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-0857 | gap | open | EHPS acceptance has no journal record | Re-check the Duke forthcoming list periodically. \\|\\| KR-G-006: Check the Duke advance-publication list. \\|\\| UP-G-079: Check the Duke advance publications. | Bears on how the k = 3 lower record (EHPS, 555tery, Strjker) may be stated; the report must label it. |
| E142-G-0858 | gap | open | r_3(212), r_3(213), r_3(214) unknown; a(44) in {212,...,215} | Close T1c by cube-and-conquer with AP-indexed window cardinalities; search for a 44-set in [1,213] and [1,214]. | The exact-value frontier (N above 186, r_3(212)) rests on uncertified or single-source data. |
| E142-G-0859 | gap | open | OpenAI Theorem 1.1 unread by any human | SP-49: dependency map, chapter verdicts by different model families, final human pass. \\|\\| KR-G-001: Dependency map of the 198-page paper; extract eps_3, eps_4 (human plus AI-assisted reading). \\|\\| KR-G-014: Chapter-by-chapter verification with different model… | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-0860 | gap | open | Statement-fidelity sign-off pending | User reviews the fidelity rows. | Statement fidelity of the formal #142: claims of formal progress must be checked against it. |
| E142-G-0861 | gap | open | Kıral's black-box dependencies unverified | A line-by-line check of Raghavan Lemma 4.5 and of Kıral §5–§6 by a non-Claude family or a human (SP-14). \\|\\| XOO-G-081: Audit the black boxes. | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-0863 | gap | open | Raghavan's 1/6 is unrefereed and not verified line by line | Check line by line (Theorem 1.5 in F_q^n first), then a human specialist (00 pass P10); re-check the venue periodically. | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-1536 | hole | open | Raghavan and OpenAI claims used as frontier without verification | Line-by-line verification (91 SP-14) and human reading of OpenAI 159 (SP-49) by other clusters. | Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it. |
| E142-G-1537 | hole | open | No certificates for any exact value above N = 186 | Certified recomputation (incremental SAT with symmetry breaking, DRAT -> LRAT -> cake_lpr), first N <= 190, then 187..211; a second lane re-checks with a different solver. \\|\\| UP-G-099: Certified recomputation (SP-09). | The exact-value frontier (N above 186, r_3(212)) rests on uncertified or single-source data. |
| E142-G-1538 | hole | open | Ergezer campaign: uncertified verdicts, sample-of-a-sample coverage, single-witness split | Re-close the 25 MIP-only chunks with DRAT; test witness invariance with a second 43-witness; extend the broad pass. \\|\\| SC-G-032: Certified replay of the campaign; close T1c. | The exact-value frontier (N above 186, r_3(212)) rests on uncertified or single-source data. |
| E142-G-1539 | hole | open | No team kernel replay of OpenAI family 159 | Strict replay in a Linux sandbox with user approval: build from source at 3344da5 without precompiled artifacts and without lake update; comparator with nanoda or external kernels; #print axioms for manuscriptReciprocalProgressionTheorem and manuscriptQuantit… | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-1540 | hole | open | No human specialist consulted | User decision to contact specialists (user writes all outreach). \\|\\| KR-G-090: User's decision. \\|\\| UP-G-072: Specialist review of the ladder and of Raghavan (outreach is the user's to write). | No human specialist has checked anything (00 pass P10); every confirmation here is model-made. |
| E142-G-1541 | hole | open | No independent kernel replay of 555tery | Sandboxed replay at b5741cbf under Lean v4.36.0 and v4.33.1 by a human or a non-Claude model, pasting #print axioms; needs the user's approval (toolchain download). \\|\\| LO-G-097: Independent replay at b5741cbf in a sandbox with the user's approval (no toolchai… | Bears on how the k = 3 lower record (EHPS, 555tery, Strjker) may be stated; the report must label it. |
| E142-G-1542 | hole | open | Strjker block condition not proved by this workflow | Re-implement the full cell-triple check from the certificate format (exact LP or Farkas certificates). \\|\\| LO-G-098: Re-implement the block check from the certificate format. | Bears on how the k = 3 lower record (EHPS, 555tery, Strjker) may be stated; the report must label it. |
| E142-G-1543 | hole | open | QuantitativeDensityTheorem (L2) is not a Comparator target | Write a Mathlib-only Comparator challenge for QDT; bridge to FC maxCard. \\|\\| SC-G-075: Write a Mathlib-only comparator challenge for it. | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-1544 | hole | open | The formula class ('explicit') is undefined | Write an argued recommendation of a class with a membership test (known shapes inside, r itself outside), for the user to decide. \\|\\| XOO-G-001: Define an admissible class (08a Q3) and test that known shapes are inside and r itself is outside; reframed by G68… | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |
| E142-G-1545 | hole | open | The headline Lean statement is trivially closable (benchmark-gaming hazard) | Screen every claimed 'formal proof of #142' against this; prefer answer-free variants (SP-04). \\|\\| SC-G-113: Propose non-vacuous variants (theta exists, liminf/limsup, negated variants) via the user. \\|\\| XG1-G-018: define a growth-meaningful formula class \\|\\| XG… | Statement fidelity of the formal #142: claims of formal progress must be checked against it. |
| E142-G-1546 | hole | open | OpenAI Theorem 1.1 unread by any human | Human verification and an explicit eps_k. | Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited. |
| E142-G-1547 | hole | open | No human and no non-Claude check of any dossier-derived theorem | 91 s5 cross-family pairings; a specialist pass (P10) arranged by the user | No human and no non-Claude model has checked any theorem this dossier derived; such results must be reported as unreviewed. |
| E142-G-1548 | hole | open | Certificates and artifacts not replayed | Sandboxed replays with the user's approval. | The exact-value frontier (N above 186, r_3(212)) rests on uncertified or single-source data. |
| E142-G-1618 | blindspot | open | A negative answer to #142 is rarely considered | Fix a function class and look for constraints the Codex countermodel violates. \\|\\| XOO-G-019: Pursue the Hardy-field refutation route (22 Q1). | Central open sub-question of #142 itself; the report must state it as open, with its exact form. |

## 5. All rows, by class

Columns: ID; severity; status; title; member rows (phase-1 local IDs, or the import or critique source); next step (shortened; the CSV has the full text); linked sub-problems.

### 5.1 bug (16 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0002 | medium | open | rk_exact.c does not flush BASE rows | CO-G-029 | Add fflush after BASE rows (code owner); not done here (write scope). |  |
| E142-G-0003 | medium | open | C2 sandwich code computes Lcyc with N <= D instead of N <= D+1 | CO-G-061 | Change the range to D+2 and rerun (code owner); claims already corrected 2026-11-30 in CO claims. |  |
| E142-G-0004 | medium | open | C2's prefix brute-force check covers less than stated and its docstring claims a check it does not do | CO-G-062 | Fix the docstring and the stated range (code owner); claims corrected 2026-11-30. |  |
| E142-G-0006 | medium | open | E19: run log reports 'done' for crashed runs | XG1-G-067, XG2-G-160 | log exit status | SP-13 |
| E142-G-0007 | medium | open | Dedupe engine misattributes seats | XG2-G-191 | Add the GR prefix rule. |  |
| E142-G-0008 | medium | open | frontier.json ships empty frontier lists | XMC-G-057 | Fix the loops or drop the lists. |  |
| E142-G-0009 | medium | open | mcode_selftest.py cannot run | XMC-G-058 | Fix the call. |  |
| E142-G-0010 | medium | open | _fix_newlines.py is self-mangled | XMC-G-059 | Delete or fix; never rewrite copies of other lanes' code. |  |
| E142-G-0011 | medium | open | witness_211_audit never verifies a witness (found_in_repo never set; substring match on '211,') | XNE-G-067 | none |  |
| E142-G-0014 | low | accepted | rk_exact.c crashes under -O3 -march=native without -Wa,-muse-unaligned-vector-move | CO-G-028 | Keep the -Wa flag and the -O2 cross-check in the README; diagnose only if results ever differ. |  |
| E142-G-0016 | low | fixed | E21: pushed Lean file with a false decide theorem | XG1-G-070 | none |  |
| E142-G-0017 | low | fixed | B1: NumPy boolean-mask out= writes to a copy | XMC-G-027 | None (fixed by MCode before the snapshot). |  |
| E142-G-0018 | low | fixed | B2: weight-scale omission in the potential recursion | XMC-G-028 | None (fixed by MCode). |  |
| E142-G-0019 | low | fixed | B3: half-period difference omitted in cap_3(Z_p) | XMC-G-029 | None. |  |
| E142-G-0020 | low | fixed | F01 End-site unblocked filter omission in DFS maximal-set enumerator (probe_opposite_duals.py) | XNE-G-001 | none |  |
| E142-G-0021 | low | fixed | F04 Uninitialized root capacity in enumerate_all_extremizers_3 (probe_spinglass_fourier_games.py) | XNE-G-004 | none |  |

### 5.2 error (268 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0001 | high | open | [G58] Raghavan v3 printed errors | XOO-G-059 | All three confirmed (21 Q1; XOO-P5); v3 unchanged; erratum sent (R003). | SP-14 |
| E142-G-0005 | medium | open | erdos_142 lacks 3 <= k; k = 0, 1, 2 are degenerate | XG1-G-017, XG1-G-020, XNE-G-002 | upstream patch (user's call); see GR32 \\|\\| XG1-G-020: upstream patch \\|\\| XNE-G-002: upstream fix by the FC maintainers; any outreach is the user's decision | SP-04 |
| E142-G-0013 | medium | open | [R2-R02] Raghavan Thm 4.9 false as printed | XOO-G-085 | Confirmed (21 Q1); fix not yet in the arXiv record. | SP-14 |
| E142-G-0022 | high | open | Raghavan v3 Lemma 4.4: the written proof does not support its error terms | IU-G-003 | Note it in any write-up that cites Raghavan. Outreach to the author is the user's decision, and the user writes it (00 §(c)). | SP-14 |
| E142-G-0023 | low | fixed | Cross-cutting C19 quotes a superseded first-win threshold | SC-G-109 | Report writer: use 51,219 with the window caveat. | SP-15 |
| E142-G-0024 | low | fixed | Note 23 D2 gives the refereed-only ratio answer as j ≤ 2048 | UP-G-042 | The ratio cluster's reconciliation must correct note 23's D1/D2 rows (this cluster records the fix). | SP-05 |
| E142-G-0025 | medium | open | 08b's Bayesian section is structurally flawed | BG-G-056 | A non-Claude lane rebuilds the table as a partition over (theta_lo, theta_hi) with a stated prior and only discriminating evidence. | SP-52 |
| E142-G-0026 | medium | open | GLM's 'state growth ~1.44x per D' is wrong | CO-G-078, XG1-G-051, XG2-G-155 | Flag to the GLM lane through the report; do not edit its files. \\|\\| XG1-G-051: correct the forecast \\|\\| XG2-G-155: Fix D15. | SP-13 |
| E142-G-0027 | medium | open | plby Erdos140 header names 'Zachary Kelley' | FA-G-017 | The user may report upstream; cite the correct name in all our text. |  |
| E142-G-0028 | medium | open | MOR v1 reference [10] has the wrong arXiv ID | IU-G-009 | Record it; a correction would come from the MOR authors (outreach is the user's call). |  |
| E142-G-0029 | medium | open | ATLAS.md mislabels 555tery's constant base | LO-G-101 | Report to the user. |  |
| E142-G-0030 | medium | open | 91 SP-34 gloss: liminf r_3(2N)/r_3(N) > 1 called 'a positive lower Matuszewska index' | ML-G-111 | Rename SP-34's gloss in the final report; independent check of the index claim. | SP-34 |
| E142-G-0031 | medium | open | Note 09 inference: regular variation would upgrade counting to all n | SC-G-048 | Have a non-Claude lane check the derivation; correct the report wording. | SP-43; SP-48 |
| E142-G-0032 | low | fixed | AC-C-021 labels Kelley-Meka proof-checked | SY-G-003 | Relabel at merge | SP-45 |
| E142-G-0033 | medium | open | FINDINGS D01 misstates the extent of the R-Z table | XCA-G-065, XG1-G-092 | Owning lane corrects D01. \\|\\| XG1-G-092: correct D01; re-scope B043 and Neon's beta_4 claims | SP-13 |
| E142-G-0034 | medium | open | lab/out/beta3.csv 'period' column holds reduced denominators | XCA-G-066 | Do not take periods from that CSV. |  |
| E142-G-0035 | medium | open | E1: beta_3(14..18) = 6/19 presented as new exact certificates | XG1-G-049 | relabel as replication; drop 'new' | SP-13 |
| E142-G-0036 | medium | open | E2: 'D1 and D2 give O-C1, the cleanest route to #142' | XG1-G-050, XG2-G-154 | rewrite §3.4: D1 = O-C1 at D-scale; neither is #142 \\|\\| XG2-G-154: Rewrite as 'D1 is a reformulation of O-C1'. | SP-52; SP-57; SP-13 |
| E142-G-0037 | medium | open | E4: Salem-Spencer limit set misdescribed | XG1-G-052, XG2-G-151 | fix text and test \\|\\| XG2-G-151: Fix text and the test (the test currently enforces the error). |  |
| E142-G-0038 | medium | open | E5: random-heuristic exponent and numbers | XG1-G-053 | replace M11 and the AGENTS trap numbers |  |
| E142-G-0039 | medium | open | E6: R(3,k) ~ k^2/log k with constant 1 labelled verified | XG1-G-054, XG2-G-146 | replace B035 and the PORTALS row \\|\\| XG2-G-146: Fix; keep as an example of a 'matching bound' that is not matching. |  |
| E142-G-0040 | medium | open | E7: Sanders 2011 exponent 5 labelled verified | XG1-G-055 | replace B006 and ATLAS §4.1 |  |
| E142-G-0041 | medium | open | E9: label inflation (verified / proof-checked / computer-assisted) | XG1-G-057, XG2-G-144 | apply GLM's own tier rule (lower label wins) \\|\\| XG2-G-144: Relabel paper-only; keep the conflict (CP01). | SP-14 |
| E142-G-0042 | medium | open | E12: '#142 is a Pi^0_2 arithmetic statement' | XG1-G-060, XG2-G-152 | fix M16 |  |
| E142-G-0043 | medium | open | E13: saturation counting assumes k-1 completions per pair | XG1-G-061 | fix ATLAS §8.1 | SP-24 |
| E142-G-0044 | medium | open | E14: stale 'best construction constant 2.667' | XG1-G-062, XG2-G-156 | update M15/P12 \\|\\| XG2-G-156: Update; keep EHPS as the refereed record. | SP-18 |
| E142-G-0045 | medium | open | E25a: Kakeya 'real case open' | XG1-G-074, XG2-G-147 | replace B040 \\|\\| XG2-G-147: Restrict to n>=4. |  |
| E142-G-0046 | medium | open | E25b: DHJ 'Polymath 2016, Annals 2017' | XG1-G-075 | replace B039 |  |
| E142-G-0047 | medium | open | E25c: cap-set lower base '2.2^n (Edell)' | XG1-G-076 | replace B032 | SP-12 |
| E142-G-0048 | medium | open | E25d: van der Waerden 'exponential bounds' | XG1-G-077 | replace B038 |  |
| E142-G-0049 | medium | open | E25e: OEIS licence 'CC-BY-NC 4.0' | XG1-G-078, XG2-G-145 | fix AGENTS and C13; add attribution \\|\\| XG2-G-145: Correct the licence notes before any public packaging. |  |
| E142-G-0050 | medium | open | E25f: 'S(K) not tabulated' | XG1-G-079, XG2-G-149 | cite A065825 \\|\\| XG2-G-149: Close C03; cite A065825. | SP-17 |
| E142-G-0051 | medium | open | E25g: 'Gowers c_k not explicit' | XG1-G-080, XG2-G-148 | close B15 |  |
| E142-G-0052 | medium | open | E25h: 'containers / flag algebras not tried' | XG1-G-081, XG2-G-182 | reword M13 | SP-43 |
| E142-G-0053 | medium | open | E26: Plan-mode report is stale and loose | XG1-G-082, XG2-G-178 | treat the report as a dated snapshot \\|\\| XG2-G-178: Superseded by the atlas only for the frontier. |  |
| E142-G-0054 | medium | open | E28: SECURITY.md says 'no personal data' | XG1-G-084 | user decision |  |
| E142-G-0055 | medium | open | E30: misattribution between seats | XG1-G-086 | correct Neon's report |  |
| E142-G-0056 | medium | open | P10 'faithful formalization' is vacuous in substance (Mazzanti) | XG1-G-087 | replace the grammar by a growth-meaningful class (e.g. real exp-log terms) and test membership; tell the Astra seat (grammar_nonvacuity) | SP-04; SP-07; SP-56 |
| E142-G-0057 | medium | open | Random heuristic exponent and the 0.003 figure | XG2-G-150 | Replace exponent and number. |  |
| E142-G-0058 | medium | open | 'Unattackable' dated to 1980 | XG2-G-153 | Fix M19; human re-read of Er97c (23). |  |
| E142-G-0059 | medium | open | Hunter cited for the k-AP staircase | XG2-G-157 | Cite Rankin/O'Bryant for the staircase; Hunter for a sketched constant gain. | SP-21 |
| E142-G-0060 | medium | open | Grok GR16 mis-locates the Cao bound | XG2-G-173 | Correct GR16/CP17; keep the derived sharper bound as a separate derived claim. |  |
| E142-G-0061 | medium | open | Grok GR17 dual window missing a log | XG2-G-175 |  |  |
| E142-G-0062 | medium | open | 'teorth freeze' conflates venues | XG2-G-179 |  |  |
| E142-G-0063 | medium | open | Ill-posed C22 | XG2-G-180 |  | SP-17 |
| E142-G-0064 | medium | open | B20 wrong for k>=5 | XG2-G-181 |  |  |
| E142-G-0065 | medium | open | S20 contradicts S19 | XG2-G-183 |  |  |
| E142-G-0066 | medium | open | Our 08b still says deletion gives n^{-2/3} | XG2-G-193 | Merge the ledger correction into the report. |  |
| E142-G-0067 | medium | open | Table 1 gives alpha(5,5)=4/5; the value is 2/3 | XMC-G-042 | Correct WP Table 1 (L132) and regenerate the tables from data. | SP-13 |
| E142-G-0068 | medium | open | False novelty claims | XMC-G-043 | Relabel as certified replications; keep (5,6) as new to our knowledge. | SP-13 |
| E142-G-0069 | medium | open | (F1) is false, and G1, G2, C1 and §6 inherit the error | XMC-G-044 | Replace with C2 Corollary B. | SP-13 |
| E142-G-0070 | medium | open | Theorem 1 proof step (ii) is invalid | XMC-G-045 | Use the max-cycle-mean argument. |  |
| E142-G-0071 | medium | open | Missing credit for Theorem 1 and Remark 2.1 | XMC-G-046 | Credit R-Z and Raff. |  |
| E142-G-0072 | medium | open | The literature layer table is stale and misattributed | XMC-G-047 | Rewrite with per-k bounds and source status. |  |
| E142-G-0073 | medium | open | F3 is a misattributed self-error | XMC-G-048 | Retract the attribution. |  |
| E142-G-0074 | medium | open | Reference errors | XMC-G-049 | Correct refs 11, 13, 14 and 15. |  |
| E142-G-0075 | medium | open | Pollard-Codex transcription errors | XMC-G-050 | Use the wording of V22-19. | SP-43 |
| E142-G-0076 | medium | open | Quote misdated | XMC-G-051 | Attribute to Er97c p.51. |  |
| E142-G-0077 | medium | open | Doubling deficit mislabelled as conjectural | XMC-G-052 | Relabel. | SP-34 |
| E142-G-0078 | medium | open | Plateau reported as [13,16] instead of [13,18] | XMC-G-053 | Correct the text. | SP-13 |
| E142-G-0079 | medium | open | Independence overclaims | XMC-G-055 | Describe M1 as a port of the Codex algorithm. |  |
| E142-G-0080 | medium | open | (F1) of section 3.7 has the wrong threshold for even p | XMC-G-072 | Correct the threshold. |  |
| E142-G-0081 | medium | open | F06 Stale frontier and wrong arXiv ID in a prior status.md of the user's unsolved-mathematics repository (owner handle redacted) | XNE-G-006 | the user decides whether to edit the external file; cite C1, C2, C3, C13 |  |
| E142-G-0082 | medium | open | F07 Stale @[category research open] tag on erdos_142.variants.lower (formal-conjectures) | XNE-G-007 | bridge lemma maxCard = extremalNumber for k >= 2, then re-tag (10) | SP-01; SP-02 |
| E142-G-0083 | medium | open | Lee-Yang zeros misread: they approach z = 0 from the left half-plane, not the positive real axis | XNE-G-050 | our dossier uses the corrected statement; correction of Neon's file is the user's call |  |
| E142-G-0084 | medium | open | SA2 = 2N/3 claim false at N = 4, 5; LP1 column hard-coded; float LP values labelled 'Exact' | XNE-G-051 | relabel numerical_approximation; drop the identity | SP-30 |
| E142-G-0085 | medium | open | 'Lean-proved SoS2(H_3(N)) >= N/2' is not a kernel-checked statement | XNE-G-052 | formalize the relaxation or relabel as informal | SP-30 |
| E142-G-0086 | medium | open | Module headers claim 'zero-Classical.choice' while Neon's own axiom output shows Classical.choice in those modules | XNE-G-053 | fix headers |  |
| E142-G-0087 | medium | open | C12/F27 spectral-inversion ranges misreported; N = 20 and N = 32 rows omitted from the table | XNE-G-054 | report full per-N table | SP-24 |
| E142-G-0088 | medium | open | 'Outer quartiles up to 1.80x centre' is not the maximum (2.917 at N = 9; 0.8 at N = 20) | XNE-G-055 | report the range per N | SP-24 |
| E142-G-0089 | medium | open | Sidon F(N) = sqrt(N) + O(N^(1/4)) stated as 'exact'; the two-sided error is open (Erdős #30) | XNE-G-056 | none |  |
| E142-G-0090 | medium | open | Arithmetical-hierarchy and effectivity slips: Pi0_2 strict cut, Delta0_3 limit constant, 'PSPACE', 'ergodic proofs can never' | XNE-G-057 | none |  |
| E142-G-0091 | medium | open | Stale omega < 2.371552 (best known 2.371177, arXiv:2608.16884) | XNE-G-058 | none |  |
| E142-G-0092 | medium | open | Sárközy tunnel misattributions: Green-Sawhney bound misdescribed; 0.7334 credited to Ruzsa instead of Beigel-Gasarch/Lewko; 2026 claims omitted | XNE-G-059 | none |  |
| E142-G-0093 | medium | open | Overreach in MASTER: x+2z=3y 'true regime Behrend-type'; F1-obstruction 'theorem'; MCMC 'ergodicity breaking' | XNE-G-060 | relabel as speculation |  |
| E142-G-0094 | medium | open | Upstream proposal says r 1 N = 0 for formal-conjectures (it is N); same error as FC issue #8176 | XNE-G-061 | do not file as written; any filing is the user's decision | SP-04 |
| E142-G-0095 | medium | open | Upstream proposal's '0 ~ 0' loophole is moot | XNE-G-062 | drop the item |  |
| E142-G-0096 | medium | open | Stale internal state: MASTER 17 theorems/5 modules, F20 13/17 choice-free, F30 'Theta(sqrt N) open' vs CLAIMS (23 theorems; 15/23; C18) | XNE-G-064 | none |  |
| E142-G-0097 | medium | open | 'Salem-Spencer' misnomer for the base-3 {0,1}-digit set, shared across lanes | XNE-G-065 | use 'base-3 (Erdős-Turán/Szekeres) set' |  |
| E142-G-0098 | medium | open | P3A docstring typo: limsup 1.54856207 at (3^(j+1)-1)/2 | XNE-G-068 | none |  |
| E142-G-0099 | medium | open | The definability 'chain' F1 c ... c F6 is not nested | XNE-G-085 | none |  |
| E142-G-0100 | medium | open | [R2-R03] Raghavan Lemma 4.4 typo | XOO-G-086 | Confirmed 2026-11-30 (XOO-P5). | SP-14 |
| E142-G-0101 | medium | open | [XOO finding] Vacuity finding overclaims its kernel-checked scope | XOO-G-106 | Relabel FO01/S02 as 'documented convention'; keep G68. | SP-04 |
| E142-G-0102 | medium | open | [XOO finding] Pi_1 independence statement is wrong | XOO-G-108 | Correct the sentence in any merged text. | SP-57 |
| E142-G-0103 | medium | open | [XOO finding] L3 classified Sigma_4 instead of Pi_3 | XOO-G-110 | Use Pi_3 in merged tables. | SP-57 |
| E142-G-0104 | medium | open | [XOO finding] O5 overgeneralises non-nesting to 'inductive constructions cannot be asymptotically optimal' | XOO-G-112 | Restrict the statement to the k=3 data. | SP-24 |
| E142-G-0105 | medium | open | [XOO finding] Dimension-budget splits contradict the papers | XOO-G-113 | Keep the 1/beta column; drop the splits or re-derive them from the papers. | SP-28; SP-38 |
| E142-G-0106 | medium | open | [XOO finding] E7 adjacent-ratio ranges misreported | XOO-G-114 | Report exact minima. |  |
| E142-G-0107 | medium | open | [XOO finding] E4 range for k=5 overstated | XOO-G-115 | State J per k. |  |
| E142-G-0108 | medium | open | [XOO finding] Ledger size misreported (46 vs 47) | XOO-G-116 | Correct the counts. |  |
| E142-G-0109 | medium | open | [XOO finding] E10 docstring points to the wrong section | XOO-G-117 | Fix the docstring. |  |
| E142-G-0110 | medium | open | [XOO finding] alpha_(1/2) misstated | XOO-G-118 | Use 0.5639. |  |
| E142-G-0111 | medium | open | [XOO finding] N02 ramp model violates the digit-product inequality | XOO-G-119 | Replace the N02 model by 22 D6 in merged text. | SP-33 |
| E142-G-0112 | medium | open | [XOO finding] Erratum to a paper author included a non-error | XOO-G-120 | If the user follows up, withdraw point 4. | SP-14 |
| E142-G-0113 | medium | open | [XOO finding] Fork commit b33be91 presented as an upstream commit | XOO-G-129 | Pin upstream c55b4a316a (or main d0fda09) in any merged text and in follow-ups to #8740. | SP-04 |
| E142-G-0114 | medium | open | [XOO finding] Our ledger V_k3-upper V24 counted a commented-out sorry | XOO-G-142 | Correct V24 in the reconciled ledger. | SP-45 |
| E142-G-0115 | medium | open | [XOO finding] Patch count ~25 vs 27 | XOO-G-148 | Use 27. | SP-03 |
| E142-G-0116 | medium | open | [Imported from GLM (unverified)] 'r_3 ~ N/log N' not known; upper vs lower conflated. | GLM FINDINGS B01 | correct statement |  |
| E142-G-0117 | medium | open | [Imported from GLM (unverified)] 'Behrend is N^{1-o(1)}' misread as density. | GLM FINDINGS B23 | clarify |  |
| E142-G-0118 | low | accepted | Raghavan v3 Theorem 4.9 is false as printed | IU-G-005 | Keep as an erratum. | SP-14 |
| E142-G-0119 | low | accepted | Rankin exponent misprints outside the project | KR-G-114 | Flag every occurrence. | SP-05 |
| E142-G-0120 | low | accepted | E1: no false claim in the stored Codex artefacts | XMC-G-030 | None. |  |
| E142-G-0121 | low | accepted | F08 Abstract vs Theorem 1.4 exponent mismatch (Raghavan arXiv:2603.27045v3) | XNE-G-008 | cite Theorem 1.4 with the abstract caveat (C3) | SP-14 |
| E142-G-0122 | low | fixed | 06 §4 'lower deficiency <= 0.1194 n' lacks the log 4 unit | AC-G-030 | Fix recorded 2026-11-30 in AC_claims AC-C-072 (own recomputation). |  |
| E142-G-0123 | low | fixed | 06 comparative table shows Bloom-Sisask 1/9 as the [N] 3-AP upper bound | AC-G-044 | Fix recorded 2026-11-30 in AC_claims AC-C-022, AC-C-023, AC-C-111; note text unchanged. |  |
| E142-G-0124 | low | fixed | 06 comparative table: outdated corner, square-difference and missing rows | AC-G-045 | Fix recorded 2026-11-30 in AC_claims and the AC digest table; note text unchanged. |  |
| E142-G-0125 | low | fixed | 07 claims EHPS gives slightly better removal-lemma lower bounds | AC-G-068 | Fix recorded 2026-11-30 in AC_claims AC-C-139 and AC-C-140 (abstract re-checked); note text unchanged. |  |
| E142-G-0126 | low | fixed | Expert expectations promoted to theorems (08b) | BG-G-054 | None; keep the 'expectation' label. | SP-38 |
| E142-G-0127 | low | fixed | F6 and F7 use incompatible idealisations | BG-G-055 | None. |  |
| E142-G-0128 | low | fixed | Leading-term numerology used for concrete N (08b) | BG-G-057 | None. | SP-15 |
| E142-G-0129 | low | fixed | Secondary-source errors propagated (Woozle) | BG-G-058 | None. |  |
| E142-G-0130 | low | fixed | Game-theory section blurred benchmarks | BG-G-060 | None. |  |
| E142-G-0131 | low | fixed | Doubling non sequitur in 12 Q2 | BG-G-078 | Do not propagate; see the doubling-literature gap. | SP-24; SP-51 |
| E142-G-0132 | low | fixed | False equivalence for the renormalization inequality (I-19) | BG-G-079 | None. | SP-56 |
| E142-G-0133 | low | fixed | Hasty generalization: 'extremal sets are not self-similar' | BG-G-080 | None. |  |
| E142-G-0134 | low | fixed | Invalid proof that an AP maximises 3-APs | BG-G-081 | None. |  |
| E142-G-0135 | low | fixed | Wrong side of the inequality for finite windows | BG-G-082 | None. | SP-16 |
| E142-G-0136 | low | fixed | Version and attribution errors in 12 | BG-G-083 | None. |  |
| E142-G-0137 | low | fixed | Shape conflated with constant (I-45) | BG-G-085 | None. | SP-20 |
| E142-G-0138 | low | fixed | Argument from ignorance (super-Behrend profile) | BG-G-086 | None. | SP-54 |
| E142-G-0139 | low | fixed | Two greedy processes conflated | BG-G-087 | None. |  |
| E142-G-0140 | low | fixed | Definitional error r_1 = 0 | BG-G-088 | Bridges must assume k >= 2. | SP-02 |
| E142-G-0141 | low | fixed | Category error: 'complex k' as a 3-AP | BG-G-089 | None. |  |
| E142-G-0142 | low | fixed | Wrong citation for Beck's W*(k) | BG-G-093 | None. |  |
| E142-G-0143 | low | fixed | Minor slips in 12 | BG-G-095 | None. |  |
| E142-G-0144 | low | fixed | 91 and 03 call Wroblewski's lower bounds unwitnessed and quote r_3(247) >= 48 | CO-G-015 | Fixed 2026-11-30 in CO claims (record-witness and doubling-pattern rows); source notes unchanged by rule. The report should use a(48) <= 245. | SP-10; SP-11 |
| E142-G-0145 | low | fixed | C1 says increments were checked for all four b-files; structure.py checks only k = 3, 4, 5 | CO-G-031 | Fixed 2026-11-30 (k = 6 verified; CO claims row on b-file consistency). |  |
| E142-G-0146 | low | fixed | C1 used the abstract's weaker Raghavan bound for its crossovers | CO-G-037 | Fixed 2026-11-30 in CO claims (upper-raghavan-thm14 and upper-crossovers rows); C1 unchanged. | SP-14; SP-29 |
| E142-G-0147 | low | fixed | C1 headline 6 lumps Kelley-Meka with the (ln N)^(1/9) bound | CO-G-038 | Fixed 2026-11-30 in CO claims (upper-deficits row). |  |
| E142-G-0148 | low | fixed | C1 numeric and wording errors found by V_computation | CO-G-042 | Fixed 2026-11-30 in the corresponding CO claims rows; C1 unchanged. |  |
| E142-G-0149 | low | fixed | C1 claims that fit models K and R contradict nothing proven | CO-G-043 | Fixed 2026-11-30 (CO claim fits-vs-theorems, verify_status refuted). |  |
| E142-G-0150 | low | fixed | C1's 'Szekeres-forever' inference does not follow | CO-G-044 | Fixed 2026-11-30 (CO claim szekeres-forever-inference). |  |
| E142-G-0151 | low | fixed | C2's period_check_D19.py was described as computing exact maxima | CO-G-063 | Fixed 2026-11-29 by V_cross's MILP; CO claim D19-periodic. | SP-13 |
| E142-G-0152 | low | fixed | C2 says the 2024 addendum 'misses' orbits and presents R-Z quasi-periods as a new result | CO-G-066 | Fixed 2026-11-30 in CO claims (addendum-comparison, quasi-periods). |  |
| E142-G-0153 | low | fixed | C2 equality statement for PoC = Delta was imprecise | CO-G-067 | Fixed 2026-11-30 (CO claim PoC-le-Delta). | SP-13 |
| E142-G-0154 | low | fixed | 05 errors corrected by V_computation-lit | CO-G-087 | Fixed 2026-11-30 in the corresponding CO claims rows; note 05 unchanged. |  |
| E142-G-0155 | low | fixed | Note 21 says Ergezer's DRAT proofs certify a CNF with window constraints | CO-G-090 | Fixed 2026-11-30 (CO claim r3(212)-certificates); note 21 unchanged. | SP-17 |
| E142-G-0156 | low | fixed | Note 21 found 'no source' for Ergezer's 2026-08-24 date | CO-G-091 | Fixed 2026-11-30 (CO claim r3(212)-dates). |  |
| E142-G-0157 | low | fixed | Rankin exponent 1/(k−1) in note 10 §4 | FA-G-035 | Fixed 2026-11-30 in FA claims (refuted row kept with correction); note 10 unchanged. |  |
| E142-G-0158 | low | fixed | Note 10's #7977 counts | FA-G-036 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0159 | low | fixed | Note 10's '7 semantic changes in 15 months' | FA-G-037 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0160 | low | fixed | Note 10's stale cap-set record 2.2203 | FA-G-038 | Fixed 2026-11-30 in FA claims; cite with dates. |  |
| E142-G-0161 | low | fixed | Note 10's Hales authorship and Lean-trust nuances | FA-G-039 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0162 | low | fixed | Note 10's bridge wording | FA-G-040 | Fixed 2026-11-30 in FA claims. | SP-02 |
| E142-G-0163 | low | fixed | Note 14's η margin '1 + η ≤ 8/7, margin perhaps 1/7' | FA-G-041 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0164 | low | fixed | Note 14's fidelity sub-point 'stronger than arbitrarily long' | FA-G-042 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0165 | low | fixed | Note 14's 'two human-written prompts' | FA-G-043 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0166 | low | fixed | Note 14's dating of the $5M Simons contribution | FA-G-044 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0167 | low | fixed | Note 14's §11 details | FA-G-045 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0168 | low | fixed | Note 14's 'the same list appears on /3' | FA-G-046 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0169 | low | fixed | Note 14's 'no human expositions' | FA-G-047 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0170 | low | fixed | Note 14's 'unverified attribution' (matweb) | FA-G-048 | Fixed 2026-11-30 in FA claims and conflicts. |  |
| E142-G-0171 | low | fixed | Note 10 omits issue #7590 and credits #7977 with finding the falsity | FA-G-052 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0172 | low | fixed | Note 23's refereed-only threshold j ≤ 2048 | IU-G-010, KR-G-096, ML-G-109 | Fixed in the reconciled layer 2026-11-30 (IU-C-040, IU-C-042, KR-C-057); note 23 itself is unchanged. The final report must use 4096. \\|\\| KR-G-096: None. \\|\\| ML-G-109: Fixed 2026-11-30 in ML_claims.csv… | SP-05 |
| E142-G-0173 | low | fixed | Note 23's 'Bloom–Sisask exposition: exponent 1/11, ENT' | IU-G-011, KR-G-103 | Fixed in the reconciled layer 2026-11-30 (IU-C-034, IU-C-044). \\|\\| KR-G-103: None. | SP-05 |
| E142-G-0174 | low | fixed | Note 02 row 15 uses Raghavan's abstract form | IU-G-012 | Fixed in the reconciled layer 2026-11-30 (IU-C-057); the final report should cite v3 Theorem 1.4. | SP-14 |
| E142-G-0175 | low | fixed | Note 04 OEIS ratio ranges for r_4/r_5 and r_5/r_6 | KR-G-097 | None. |  |
| E142-G-0176 | low | fixed | Note 23 small-N statement 'r_3/r_4 between 0.57 and 0.75 for N <= 142' | KR-G-098 | None. |  |
| E142-G-0177 | low | fixed | Note 04 attributes the double-log k = 4 bound to Gowers 1998 | KR-G-099 | None. |  |
| E142-G-0178 | low | fixed | Note 04 calls correct Green-survey text an extraction artefact | KR-G-100 | None. |  |
| E142-G-0179 | low | fixed | Note 23 names Er76g as the earliest print of the ratio question | KR-G-102 | None. |  |
| E142-G-0180 | low | fixed | Note 23's negative-citation sentence | KR-G-104 | None. |  |
| E142-G-0181 | low | fixed | Note 23 copies Green's EHPS value 2.218 three times | KR-G-105 | None. |  |
| E142-G-0182 | low | fixed | Note 01: #139 edited 41 s after #142 | KR-G-106 | None. |  |
| E142-G-0183 | low | fixed | Note 01: V1 added the Er80/Va99 sentence | KR-G-107 | None. |  |
| E142-G-0184 | low | fixed | Note 01: no one asserted Behrend is sharp | KR-G-108 | None. |  |
| E142-G-0185 | low | fixed | Note 01 fidelity row for 142.lean | KR-G-109 | None. |  |
| E142-G-0186 | low | fixed | Note 23 method: the Rényi scans have no text layer | KR-G-111 | None. |  |
| E142-G-0187 | low | fixed | Note 04: LSS general-k 'accepted' | KR-G-112 | None. |  |
| E142-G-0188 | low | fixed | PRN and FP labelled preprints | KR-G-120 | None. |  |
| E142-G-0189 | low | fixed | Note 04 quotes the site's paraphrase as Erdős's Er80 sentence | KR-G-121 | None. |  |
| E142-G-0190 | low | fixed | Note 01: site 'widened the scope' of the remark | KR-G-122 | None. |  |
| E142-G-0191 | low | fixed | Note 23 takeaway: 'only appearances are AI-generated documents' | KR-G-124 | None. |  |
| E142-G-0192 | low | fixed | Note 23: growing-k regime 'unexplored' | KR-G-126 | None. |  |
| E142-G-0193 | low | fixed | Note 23: F_5^n baseline 3^n | KR-G-127 | None. |  |
| E142-G-0194 | low | fixed | Refereed window stated as [1/9, 1/2] | LO-G-026 | fixed 2026-11-30 in this reconciliation (note not edited): corrected in LO_claims (C2). |  |
| E142-G-0195 | low | fixed | Raghavan's bound quoted in the abstract form only | LO-G-027 | fixed 2026-11-30 in this reconciliation (note not edited): both forms recorded with versions (C3). |  |
| E142-G-0196 | low | fixed | Ledger calls Bloom-Sisask 1/9 refereed | LO-G-028 | fixed 2026-11-30 in this reconciliation (note not edited): 1/9 is arXiv-only (C2). |  |
| E142-G-0197 | low | fixed | Misquote of Green's inequality (03 L42) | LO-G-031 | fixed 2026-11-30 in this reconciliation (note not edited): re-checked 2026-11-30; quote with [sic]. |  |
| E142-G-0198 | low | fixed | Hunter Prop. 1.2 missing sqrt(D) (03 L46) | LO-G-032 | fixed 2026-11-30 in this reconciliation (note not edited): sqrt(D) (V3). |  |
| E142-G-0199 | low | fixed | EHPS -> triangle-removal records (03 L393, L431) | LO-G-033 | fixed 2026-11-30 in this reconciliation (note not edited): refuted (V19). |  |
| E142-G-0200 | low | fixed | Criticism of Kalai (03 L468) | LO-G-034 | fixed 2026-11-30 in this reconciliation (note not edited): refuted (V14). |  |
| E142-G-0201 | low | fixed | 'Different normalization must be in use' (03 L432, L474) | LO-G-035 | fixed 2026-11-30 in this reconciliation (note not edited): V18. |  |
| E142-G-0202 | low | fixed | 'AI distortion risk' list mostly wrong (03 L496) | LO-G-036 | fixed 2026-11-30 in this reconciliation (note not edited): only c = 7/24 is an AI error. |  |
| E142-G-0203 | low | fixed | 'Same bound for all finite abelian groups' (03 L108) | LO-G-037 | fixed 2026-11-30 in this reconciliation (note not edited): cyclic bound via [ceil(N/2)] embedding. |  |
| E142-G-0204 | low | fixed | w(3,k) versus w(k;3) conflation; Cao omitted (03 L426) | LO-G-038 | fixed 2026-11-30 in this reconciliation (note not edited): V22. |  |
| E142-G-0205 | low | fixed | Sabatini flagged as a construction lead (03 L505) | LO-G-039 | fixed 2026-11-30 in this reconciliation (note not edited): V21. |  |
| E142-G-0206 | low | fixed | Erdos-Turan credit tagged [PROVEN] (03 L29) | LO-G-040 | fixed 2026-11-30 in this reconciliation (note not edited): downgraded to documentary. |  |
| E142-G-0207 | low | fixed | F_3^n figures presented as current (03 L227-231, L410) | LO-G-041 | fixed 2026-11-30 in this reconciliation (note not edited): moving target recorded with dates. | SP-12 |
| E142-G-0208 | low | fixed | Closed-form crossover arithmetic slightly off | LO-G-042 | fixed 2026-11-30 in this reconciliation (note not edited): V23 values. |  |
| E142-G-0209 | low | fixed | Peluse survey year | LO-G-043 | fixed 2026-11-30 in this reconciliation (note not edited): Crossref re-check 2026-11-30. |  |
| E142-G-0210 | low | fixed | Duke venue treated as an unconfirmed AI claim | LO-G-044 | fixed 2026-11-30 in this reconciliation (note not edited): V9; re-checked 2026-11-30. |  |
| E142-G-0211 | low | fixed | Exact-value range stated as N <= 186 | LO-G-045 | fixed 2026-11-30 in this reconciliation (note not edited): C14 applied. |  |
| E142-G-0212 | low | fixed | Combinatorial degenerations presented as new | LO-G-079 | fixed 2026-11-30 in this reconciliation (note not edited): recorded in LO_claims. |  |
| E142-G-0213 | low | fixed | 24's 4-AP takeaway contradicts its table | LO-G-087 | fixed 2026-11-30 in this reconciliation (note not edited): corrected statement in LO_claims. | SP-22 |
| E142-G-0214 | low | fixed | 24 understates GGK's problem | LO-G-088 | fixed 2026-11-30 in this reconciliation (note not edited): V16. |  |
| E142-G-0215 | low | fixed | Misworded 2-D window | LO-G-091 | fixed 2026-11-30 in this reconciliation (note not edited): 'the best 2-D block has area in [7/24, 2/5]'. |  |
| E142-G-0216 | low | fixed | EPS cousin clause misplaced | LO-G-092 | fixed 2026-11-30 in this reconciliation (note not edited): V05. |  |
| E142-G-0217 | low | fixed | 08a: 'no 2^(o(N)) algorithm known' (refuted) | ML-G-069 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0218 | low | fixed | 08a: 'same file' and unargued 'strictly harder' (erdos_3 vs variants.lower) | ML-G-070 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-01 |
| E142-G-0219 | low | fixed | 08a: variants.bloom_sisask 'removed' (false presupposition) | ML-G-071 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0220 | low | fixed | 08a: #7590 fixed by #7990 (commit says Fixes #7977) | ML-G-072 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0221 | low | fixed | 08a: bug chronology omits the k <= 1 falsity | ML-G-073 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0222 | low | fixed | 08a: 'negative answer cannot be expressed' (overstated) | ML-G-074 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-04 |
| E142-G-0223 | low | fixed | 08a: 'k = 3 beyond every log power since 2020' | ML-G-076 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0224 | low | fixed | 08a: hierarchy implications without premises | ML-G-077 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0225 | low | fixed | 08a: (W3), (W4) attributed to Wilf | ML-G-078 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0226 | low | fixed | 08a: Wilf's growth restriction misapplied | ML-G-079 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0227 | low | fixed | 08a: 'pi(x) has both' against the poly(log N) benchmark | ML-G-080 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0228 | low | fixed | 08a: (W2) glossed as sublinear | ML-G-081 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0229 | low | fixed | 08a: 'the constant in any formula is limit-computable' | ML-G-082 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-52 |
| E142-G-0230 | low | fixed | 08a: Hardy field 'equivalently' o-minimal | ML-G-083 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-56 |
| E142-G-0231 | low | fixed | 08a: HIS85 directions attributed backwards | ML-G-084 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0232 | low | fixed | 08a: vdW 'provable in RCA0' without the finite/infinite distinction | ML-G-086 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0233 | low | fixed | 08a: Friedman's conjecture read as about proofs | ML-G-087 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0234 | low | fixed | 08a: 'Q6 shows the bad set is log-sparse' | ML-G-090 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-33 |
| E142-G-0235 | low | fixed | 08a: H6 'the one level' where the domain matters | ML-G-091 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0236 | low | fixed | 08a: ThreeAPFree wording backwards | ML-G-092 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0237 | low | fixed | 22: MOR Theorem 1.9 said to extend BHMNW to all n | ML-G-094 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0238 | low | fixed | 22: BLS M(n) transcribed with multiplication by log^(3k) n | ML-G-095 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0239 | low | fixed | 22: counter-model a = 0.5 example misreported | ML-G-096 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0240 | low | fixed | 22: independence example said to lie 'within the known window' | ML-G-097 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-52 |
| E142-G-0241 | low | fixed | 22: 'Lane V9 found no public record' of Pollard-Codex (stale) | ML-G-099 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-43 |
| E142-G-0242 | low | fixed | 22: sister problems irregular 'for a different reason' | ML-G-100 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0243 | low | fixed | 22: 'Eremenko's survey' | ML-G-101 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0244 | low | fixed | 22: cap-set capacity bounds outdated | ML-G-102 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-12 |
| E142-G-0245 | low | fixed | Ledger V_meaning-logic B-02 addendum: arXiv v2 of 2302.07211 said to state 1/12 | ML-G-108 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0246 | low | fixed | 91 SP-33 framing: natural density 0 called 'a step toward H1' | ML-G-110 | Fixed 2026-11-30 in ML_conflicts.csv; file 91 left unchanged. | SP-33 |
| E142-G-0247 | low | fixed | Plateau-propagation lemma is vacuous | SC-G-028 | Fixed 2026-11-29 by ledger V11; claim kept with verify_status corrected. | SP-34 |
| E142-G-0248 | low | fixed | arXiv:2605.13628 mis-described | SC-G-040 | Fixed 2026-11-29 by ledger V17; canonical statement in SC claims. |  |
| E142-G-0249 | low | fixed | Submultiplicativity claimed true on all data to 211 | SC-G-051 | Fixed 2026-11-29 by ledger V10; re-checked 2026-11-30 from the live b-file; claim kept as refuted. |  |
| E142-G-0250 | low | fixed | Elkin's gain described as a log^(1/4) improvement | SC-G-053 | Fixed 2026-11-29 by ledger V06. |  |
| E142-G-0251 | low | fixed | Trivial counting sandwich attributed to MOR eq. (1) | SC-G-054 | Fixed 2026-11-29 by ledger V02. |  |
| E142-G-0252 | low | fixed | Lewko's square-difference exponent omitted | SC-G-055 | Fixed 2026-11-29 by ledger V15. |  |
| E142-G-0253 | low | fixed | #645 credited to Alweiss | SC-G-056 | Fixed 2026-11-29 by ledger V24. |  |
| E142-G-0254 | low | fixed | Cap-set capacity lower bound 2.2180 stale | SC-G-057 | Fixed 2026-11-29 by ledger V20; cite with dates (moving target). | SP-12 |
| E142-G-0255 | low | fixed | MOR's intersecting-families citation inherited | SC-G-058 | Fixed 2026-11-29 by ledger omission 12; corrected attribution in SC claims. |  |
| E142-G-0256 | low | fixed | 02 gives Raghavan's Theorem 1.4 domain as Z/NZ with N odd, without version | UP-G-037 | Fixed in the reconciled layer 2026-11-30 PT; note 02 itself is unchanged. | SP-14 |
| E142-G-0257 | low | fixed | V_k3-upper V21 calls Wikipedia's (log log N)^{−1/6} wrong | UP-G-038 | Fixed 2026-11-30 PT (refuted row in UP_claims). |  |
| E142-G-0258 | low | fixed | 02 and V_k3-upper V11 say the exposition's arXiv v2 states 1/12 | UP-G-039 | Fixed 2026-11-30 PT. |  |
| E142-G-0259 | low | fixed | 02: "1/11 existed only in arXiv v1" | UP-G-040 | Fixed 2026-11-30 PT. |  |
| E142-G-0260 | low | fixed | 90 §0 frames 1/11 as the answer ("two ledgers are wrong to say 1/12") | UP-G-041 | Fixed 2026-11-30 PT (UP_conflicts). |  |
| E142-G-0261 | low | fixed | Mis-paraphrases and a numbering slip in 02 | UP-G-043 | Fixed 2026-11-30 PT in UP_claims. |  |
| E142-G-0262 | low | fixed | Heuristic arithmetic slips in 02 | UP-G-044 | Fixed 2026-11-30 PT in UP_claims. |  |
| E142-G-0263 | low | fixed | 02 calls Raghavan's paper a "24-page student paper" without a source | UP-G-045 | Do not repeat; recorded as unverified 2026-11-30 PT. |  |
| E142-G-0264 | low | fixed | 02 says the OpenAI Lean covers only the reciprocal-sum consequence | UP-G-053 | Fixed 2026-11-30 PT. | SP-03 |
| E142-G-0265 | low | fixed | 21 reads Hunter's homepage numbering as drifted | UP-G-054 | Fixed 2026-11-30 PT. |  |
| E142-G-0266 | low | fixed | 21 says Strjker's provenance is undisclosed | UP-G-055 | Fixed 2026-11-30 PT. |  |
| E142-G-0267 | low | fixed | 21 says Cao has "Theorem 1.1 and Theorem 2.1" | UP-G-056 | Fixed 2026-11-30 PT. |  |
| E142-G-0268 | low | fixed | 21's Strjker scale figures came from a rounded ΔC | UP-G-057 | Fixed 2026-11-30 PT. |  |
| E142-G-0269 | low | fixed | 21 reads OEIS's "last modified" footer as the entry's date | UP-G-058 | Fixed 2026-11-30 PT. |  |
| E142-G-0270 | low | fixed | 21 lists the corners paper with four authors | UP-G-059 | Fixed 2026-11-30 PT. |  |
| E142-G-0271 | low | fixed | 21 D10 summarises the Bourbaki exposé by its table's last row | UP-G-060 | Fixed 2026-11-30 PT. |  |
| E142-G-0272 | low | fixed | X_codex treats Bloom-Sisask 1/9 as published and unconditional | XCA-G-074 | Fixed 2026-11-30 in this map (rows E04, E20, R02, R18, F36; XCA-X-001). |  |
| E142-G-0273 | low | fixed | X_codex V10 wrongly reports a paywall | XCA-G-075 | Fixed 2026-11-30 in this map (row R22; XCA-X-008). |  |
| E142-G-0274 | low | fixed | E10: T2 (log-power) treated as open in the original text | XG1-G-058 | credit Kelley-Meka |  |
| E142-G-0275 | low | fixed | E11: original T-multiplicative definition had o(1) in the exponent | XG1-G-059 | none |  |
| E142-G-0276 | low | fixed | E22: schema violations of the ten-class / nine-label rules | XG1-G-071 | none |  |
| E142-G-0277 | low | fixed | E23: B028/B029 misstatements | XG1-G-072 | none | SP-05 |
| E142-G-0278 | low | fixed | Inventory flagged refs 14-16 as looks-right | XMC-G-081 | Fixed 2026-11-30 in this map. |  |
| E142-G-0279 | low | fixed | F09 Factor-of-2 crossover scale mistake in initial P3C Behrend dimension-jump formula | XNE-G-009 | none |  |
| E142-G-0280 | low | fixed | [G36] Lab note misprint 1.2920 | XOO-G-036 | Self-corrected (value 1.2915202, XOO-R). |  |
| E142-G-0281 | low | fixed | [G47] O3 table off by one | XOO-G-047 | Self-corrected (XOO-R confirms the current table). |  |
| E142-G-0282 | low | fixed | [G68] F1 presented as a hole | XOO-G-069 | Reclassification done; seats FO01 and FINDINGS S02 still say 'hole'/'proof-checked'. | SP-04 |
| E142-G-0283 | low | fixed | [XOO finding] Inventory (our side) called the prize inversion unsupported | XOO-G-155 | Withdrawn by our side 2026-11-30; keep row. |  |
| E142-G-0284 | low | fixed | [XOO finding] Inventory (our side) said N02 'nearly' satisfies the product inequality | XOO-G-156 | Corrected 2026-11-30; keep row. | SP-33 |
| E142-G-0285 | low | fixed | [Imported from GLM (unverified)] 'Shape pinned down' too strong; window allows no limit. | GLM FINDINGS X32 | correct |  |
| E142-G-0286 | low | refuted | F05 16.60% analytical understatement of the 'Salem-Spencer' base-3 limsup (sibling audit of Opus E6) | XNE-G-005 | keep as a refuted cross-model claim |  |

### 5.3 issue (295 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0012 | medium | open | [G03] variants.lower misnamed | XOO-G-003 | Await maintainer response on formal-conjectures #8740 item 2. | SP-02; SP-04 |
| E142-G-0015 | low | accepted | F03 Cyclic Z/NZ even-modulus wraparound degeneracy (Def A: d != 0 vs Def B: 3 distinct elements) | XNE-G-003 | state the convention whenever Z/NZ values are quoted | SP-32 |
| E142-G-0287 | high | open | Identity behind the account jleng01 is asserted without evidence | ML-G-030, FA-G-061, SC-G-108 | Refer to 'account jleng01' only. \\|\\| FA-G-061: Write 'the account jleng01'; no identity claims. \\|\\| SC-G-108: Refer to the account name only. | SP-56 |
| E142-G-0288 | high | open | Forum account named as a person without verification | XCA-G-046 | Write 'the forum user jleng01'. |  |
| E142-G-0289 | low | fixed | [XOO finding] Forum handle mapped to a real name by inference | XOO-G-127 | Keep [UNVERIFIED]. |  |
| E142-G-0290 | medium | open | Ledger corrections never merged back into notes 06 and 07 | AC-G-058 | This reconciliation records every correction (AC CSVs, 2026-11-30); the final report must use the corrected statements; notes stay unchanged as evidence. |  |
| E142-G-0291 | medium | open | Inconsistent labels for unrefereed preprints in 06 and 07 | AC-G-059 | Use the claim_tag/qualifier scheme of AC_claims for all statements. |  |
| E142-G-0292 | medium | open | 07's resolution limit reads like a structural theorem | AC-G-103 | Keep it labelled [INFERENCE]. | SP-04 |
| E142-G-0293 | medium | open | Diagonal-model theorem (Z_p^n, ln p ~ n, Behrend shape both ways) may be folklore | AC-G-113 | Literature search (EG follow-ups, papers citing EHPS); one-page write-up reviewed by another family. | SP-08 |
| E142-G-0294 | medium | open | F6/F7 are one model's numerology | BG-G-011 | Search for published versions; label both as numerology everywhere (done in BG claims). | SP-28; SP-38 |
| E142-G-0295 | medium | open | Density-increment bookkeeping was a toy model | BG-G-038 | Measure per-step costs on explicit Behrend-type sets (I-05 falsifier). | SP-28 |
| E142-G-0296 | medium | open | Corecursive deduplication never executed (until workflow 2) | BG-G-114, ML-G-059 | Merge BG keys with the other clusters' keys in the final register. \\|\\| ML-G-059: Cross-cluster merge in the final report. |  |
| E142-G-0297 | medium | open | Weird, bizarre, strange and unusual used as synonyms | BG-G-124 | Tag angles by kind; estimate how many coincidences of that kind one would expect by chance. |  |
| E142-G-0298 | medium | open | C2's A066369 b-file was synthesized, not downloaded | CO-G-020 | Download the real A066369 b-file and diff entries 23-35. |  |
| E142-G-0299 | medium | open | Behrend first win is relative to a searched m-window and to the bottom window | CO-G-032 | Re-run the corner-family certification with arbitrary translates and a provably sufficient m-range. | SP-15 |
| E142-G-0300 | medium | open | C1 fitting ignores plateau dependence | CO-G-039 | Use change-point models for plateau lengths, or fit on jump points only. |  |
| E142-G-0301 | medium | open | Remaining Raff-Zeilberger entries and other C2 extensions not done | CO-G-058 | Run the independent DP for the listed (k, D) and compare with R-Z. | SP-13 |
| E142-G-0302 | medium | open | Certificates store recipes, not certificates | CO-G-064 | Store h or its SHA-256 and span in each record. |  |
| E142-G-0303 | medium | open | SCALE_COMPARISON's unconditional log-density theorem checked only by one reader | CO-G-071 | Independent written proof check by a different model family or a human. | SP-13 |
| E142-G-0304 | medium | open | Reduced fractions lose quasi-period information | CO-G-076, XCA-G-044 | Report unreduced P/Q with the transient n0 (C2 suggestion 1). \\|\\| XCA-G-044: Keep both forms in any table. |  |
| E142-G-0305 | medium | open | Pollard-Codex manuscript cited under two URLs | CO-G-077 | Unify the citation in the report; state its verification status. |  |
| E142-G-0306 | medium | open | Model attribution of shared-repository commits rests on messages only | DL-G-006 | Record model attribution in each seat's files at write time (00 §(c) AI-use disclosure), and do not infer it from authorship metadata. |  |
| E142-G-0307 | medium | open | erdos_142 and isTheta lack 3 <= k | FA-G-011, ML-G-016, XOO-G-004 | Part of an SP-04 proposal; upstream change is the user's call. \\|\\| ML-G-016: Any bridge or variant should assume 3 <= k (or k >= 2 for bridges). \\|\\| XOO-G-004: Propose 3 <= k upstream (or document dege… | SP-04 |
| E142-G-0308 | medium | open | Mathlib rothNumberNat docstring is stale | FA-G-019, ML-G-015 | Upstream docstring fix (user's call). \\|\\| ML-G-015: Record only; a Mathlib PR is the user's decision. |  |
| E142-G-0309 | medium | open | apap README stale and Integer statement quantifies an unused C | FA-G-020 | None for us; cite the Lean statement, not the README. | SP-45 |
| E142-G-0310 | medium | open | OpenAI labeling misleads about what is formalized | FA-G-021 | Always cite docs/159.md and the three layers (L1/L2/L3) when citing family 159. |  |
| E142-G-0311 | medium | open | Other lanes pin formal-conjectures at a non-upstream commit | FA-G-083, FV-G-015, XG1-G-088, XG2-G-172 | Pin upstream SHAs only (c55b4a3 for 142.lean; d0fda09 for main). \\|\\| FV-G-015: Cite upstream d0fda09 instead (contents identical) \\|\\| XG1-G-088: pin an upstream SHA \\|\\| XG2-G-172: Pin upstream d0fda09 o… | SP-04 |
| E142-G-0312 | medium | open | Note 10 and V_formal-ai lack the standard banner and author line; note 10 dates in UTC | FA-G-088 | Reconciled files comply; the notes are not edited. |  |
| E142-G-0313 | medium | open | variants.lower is misnamed and is not a #142 question | FV-G-005 | The user decides whether to support the rename proposed in issue #8740 | SP-04 |
| E142-G-0314 | medium | open | FC leng_sah_sawhney is research solved on a preprint for k ≥ 6 | FV-G-013 | Mention in any FC outreach (the user's decision) |  |
| E142-G-0315 | medium | open | FC erdos_3.variants.three is attributed to an unrefereed preprint | FV-G-014 | Cite Kelley–Meka as the refereed source in any outreach |  |
| E142-G-0316 | medium | open | 555tery six-kernel step compares the file with itself | IL-G-004 | Replay with a separate short Challenge file containing only the target statement. | SP-18 |
| E142-G-0317 | medium | open | 555tery pins and toolchains | IL-G-005 | Record the exact Mathlib commit for any replay; commit manifests. |  |
| E142-G-0318 | medium | open | Cairn record stale | IL-G-006 | Re-read C-58 before citing its status; cite b5741cbf with the caveat. |  |
| E142-G-0319 | medium | open | Note 24 novelty wording needs correction | IL-G-013 | Carry the corrections into the report; keep note 24 unchanged (append-only). |  |
| E142-G-0320 | medium | open | Claims outside arXiv | IL-G-015 | Include GitHub, Zenodo and Cairn Commons in every frontier sweep. |  |
| E142-G-0321 | medium | open | Full-library build failed at the pin | IL-G-019 | Inspect the failing module and confirm it is unrelated to Erdos142. |  |
| E142-G-0322 | medium | open | Licence and policy text | IL-G-025 | Link, do not copy, the Lean file. |  |
| E142-G-0323 | medium | open | Strjker Lean main theorem is existential | IL-G-027 | Quote the formal statement, not the README headline. |  |
| E142-G-0324 | medium | open | Duplicate 'new' derivations of the density-one additive gap | IU-G-016 | Merge into one entry with Lemma G as primary (dedupe lane). | SP-06 |
| E142-G-0325 | medium | open | erdosproblems.com/142 omits Er75b and Er76g and attributes the remark to Erdős | KR-G-057 | User's decision whether to contact the maintainers. |  |
| E142-G-0326 | medium | open | /prizes/10000 serves a stale April-2026 rendering of #142 | KR-G-078 | Cite the live page with date. |  |
| E142-G-0327 | medium | open | The site links a 'sorry' Comparator challenge as the formalised proof of #3 | KR-G-079 | Explain in the report. |  |
| E142-G-0328 | medium | open | teorth DB field naming: formal_status versus formalized | KR-G-081 | Explain the fields. |  |
| E142-G-0329 | medium | open | Definitions of r_k drift between maximum and maximum + 1 in Erdős's papers | KR-G-082 | State the convention in every exact claim. |  |
| E142-G-0330 | medium | open | [PROVEN] labels attached to preprints and to negative string searches | KR-G-087 | Label discipline in the report. |  |
| E142-G-0331 | medium | open | Crossref title for Szemerédi 1975 drops 'no' | KR-G-115 | None (report to Crossref if the user wishes). |  |
| E142-G-0332 | medium | open | 'Quasipolynomial' means different objects in LSS and in OpenAI/Bloom | KR-G-116 | Glossary entry. |  |
| E142-G-0333 | medium | open | Raghavan's abstract is weaker than Theorem 1.4; note 14 quotes the abstract | KR-G-118 | k = 3 upper cluster. |  |
| E142-G-0334 | medium | open | 3-AP conventions in groups | LO-G-025 | Tabulate the convention of every cited group bound. | SP-32 |
| E142-G-0335 | medium | open | Wall labelled a theorem though its constant cap is heuristic | LO-G-069 | Prove the slice-measure upper bound. | SP-19 |
| E142-G-0336 | medium | open | EHPS-grid statistics not reproducible as stated | LO-G-089 | Record the grid convention and re-run. |  |
| E142-G-0337 | medium | open | GLM files call 2.667 the best constant | LO-G-102 | Report to the user. |  |
| E142-G-0338 | medium | open | BOUND_ZOO B015 credits the k-AP staircase to Hunter 2024 | LO-G-103, XG1-G-056 | Report to the user. \\|\\| XG1-G-056: cite the shape to Rankin/O'Bryant; tag Hunter v3 §5.2 as an unproved remark | SP-21; SP-31 |
| E142-G-0339 | medium | open | 'Behrend shape' equivocation | LO-G-117 | Style rule: say which. |  |
| E142-G-0340 | medium | open | Issue #8176 remains open with an r_1 = 0 error and local agent paths | ML-G-014 | None for this team beyond recording it; any comment on the issue is the user's decision. | SP-04 |
| E142-G-0341 | medium | open | Tool failures shaped coverage | ML-G-061 | Record coverage limits per claim (done in ML_claims.csv correction notes). |  |
| E142-G-0342 | medium | open | 91 SP-04/07/48 and DE-08 overstate the Codex countermodel's scope | ML-G-112 | Check the Codex Phi/U model against exact (P3) or cite D6 instead. | SP-48 |
| E142-G-0343 | medium | open | Site wording 'much more reasonably' versus the true distance of Theta from present knowledge | ML-G-115 | Report the precision ladder explicitly. | SP-57 |
| E142-G-0344 | medium | open | Authorship of lab/neon_plateau_replay unclear | PL-G-008 | The owning lane states the author in the README. |  |
| E142-G-0345 | medium | open | Neon wording overstates what was computed and the label | PL-G-009 | The owning lane rewords; our dossier uses 'numerical (exact)'. | SP-13 |
| E142-G-0346 | medium | open | The 'echo' of plateau counts is overstated and unexplained | SC-G-008 | Test at the next Szekeres point (N = 365) once counts are computable; otherwise retire the claim. | SP-24; SP-10 |
| E142-G-0347 | medium | open | 'Every provable recursion' overgeneralises beta-blindness | SC-G-049 | Reword as 'every recursion listed here'. |  |
| E142-G-0348 | medium | open | Headline 4 ('every neighbour function is a shadow of r_k') overstates equivalence | SC-G-050 | Reword item by item with the proved relation. |  |
| E142-G-0349 | low | fixed | Note 25 rows still say the GLM grammar may be too weak | SY-G-001 | At merge: mark FV-C-036 refuted, FV-G-026 refuted with the date and SY-C-001, FV-X-012 resolved; keep the rows | SP-04 |
| E142-G-0350 | low | fixed | Stale rows after note 27 and the XMC check | SY-G-033 | Close at merge with the date and the settling evidence | SP-13 |
| E142-G-0351 | medium | open | Raghavan v3 statement-level defects | UP-G-003 | Specialist confirmation that the repairs (almost-periods in kT − kT; additive codimension) leave Theorem 1.4 intact. | SP-14 |
| E142-G-0352 | medium | open | Finite-field normalisations differ in q-uniformity | UP-G-017 | Tabulate the q-dependence of each statement. | SP-39 |
| E142-G-0353 | medium | open | erdosproblems.com lags the literature | UP-G-025 | Cite the teorth YAML for status; any note to the maintainers is the user's to write. |  |
| E142-G-0354 | medium | open | 21's "Bull. AMS survey stale on arrival" rests on arXiv v1 only | UP-G-064 | Read the published text. |  |
| E142-G-0355 | medium | open | Tool failures limited coverage | UP-G-073 | Re-run citation listings later or with an API key (no personal data); record coverage per claim. |  |
| E142-G-0356 | medium | open | "verified" in the GLM bound register covers arXiv-only results | UP-G-087 | The GLM lane would add a venue column (not this lane's file). |  |
| E142-G-0357 | medium | open | Kıral's other same-day manuscript not assessed | UP-G-088 | Assess for a pattern of unreviewed AI output. |  |
| E142-G-0358 | medium | open | Unrefereed preprint called a theorem; conditional results not tabulated | XCA-G-039 | Owning lane relabels; our dossier cites 'Raghavan v3 (15 May 2026), Theorem 1.4, unrefereed' and keeps a conditional-results table. | SP-14 |
| E142-G-0359 | medium | open | Robustness of the separation not stated by source status | XCA-G-040 | Report all three tiers. | SP-05 |
| E142-G-0360 | medium | open | Statements weaker than the evidence | XCA-G-043 | Our dossier uses the stronger wording; the owning lane may update. | SP-13 |
| E142-G-0361 | low | accepted | D=19 interval stale after Neon's exact value | XCA-G-047 | Owning lane adds a dated note; our dossier records 8/27 as another model's result pending note 27. | SP-13 |
| E142-G-0362 | medium | open | Half-extension table mixes PoC = 0 and PoC > 0 rows | XCA-G-051 | List the 9 failing cases explicitly. | SP-24 |
| E142-G-0363 | medium | open | Model attribution unreliable | XCA-G-057, CO-G-072 | One-line provenance header per file (model ID, date). \\|\\| CO-G-072: Record attribution as 'inferred' in the report. |  |
| E142-G-0364 | medium | open | Window-theorem engine credited only to Pollard-Codex | XCA-G-062 | Credit BLS and MOR. | SP-33 |
| E142-G-0365 | medium | open | Astra A2 relies on Raghavan v3 without status | XCA-G-079 | Tier by source status. | SP-14 |
| E142-G-0366 | medium | open | variants.lower uses 1 < k while the main statement uses none | XG1-G-021 | unify; see XG1 gap on variants.lower vs erdos_3 | SP-01 |
| E142-G-0367 | medium | open | 43-witness at N = 211 not rechecked | XG1-G-041 | check a 43-element witness for [211] | SP-09 |
| E142-G-0368 | medium | open | E15: stale 'D = 19 open', 'beta computed only to D = 13', 'I_3 to N = 32 new' | XG1-G-063 | sweep stale statements | SP-13 |
| E142-G-0369 | medium | open | E16: 'corecursive dedupe discovered the state-space identity' | XG1-G-064 | credit C2/OEIS A051013; drop 'discovered' | SP-13 |
| E142-G-0370 | medium | open | E20a: proposed patch adds a custom axiom | XG1-G-068 | drop the axiom | SP-04 |
| E142-G-0371 | medium | open | GLM never cites OEIS A051013 | XG1-G-093, XG2-G-186 | cite A051013 | SP-43 |
| E142-G-0372 | medium | open | ATLAS says the finite-range model 'can distinguish the candidate truths at small D' | XG1-G-094 | delete the claim | SP-13 |
| E142-G-0373 | medium | open | 555tery 'proof-checked' rests on another model's local replay | XG1-G-096 | label reported until an independent replay | SP-18; SP-19 |
| E142-G-0374 | medium | open | C16's beta_3(27) interval superseded inside the GLM repo (unverified) | XG1-G-099 | record as moving target; replay | SP-13 |
| E142-G-0375 | medium | open | B014 source path looks local | XG1-G-102 | cite openai/math with commit | SP-03 |
| E142-G-0376 | medium | open | Neon 'beta_4(7..10) = 6/11' partly not new (outside XG1 sections; kept so it is not lost) | XG1-G-103 | re-scope the novelty claim | SP-13 |
| E142-G-0377 | medium | open | B047 describes our own computation with muddled wording | XG1-G-104 | reword: replication to N = 152, not an extension | SP-09 |
| E142-G-0378 | medium | open | ASB09 duplicates B052 in the same register | XG1-G-106 | merge | SP-13 |
| E142-G-0379 | medium | open | B028 does not state its dependence on an unrefereed preprint | XG1-G-107 | add the dependency | SP-05 |
| E142-G-0380 | medium | open | Formal-patch wording | XG2-G-184 |  | SP-04 |
| E142-G-0381 | medium | open | Non-nested LP 'non-monotonicity' | XG2-G-185 | Recheck nesting. | SP-16 |
| E142-G-0382 | medium | open | Kiral date given without a time zone | XG2-G-194, XOO-G-144 | Write '28 Nov 2026 21:31 PT (29 Nov 05:31 UTC)'. \\|\\| XOO-G-144: Write 'created 28 Nov 2026 PT (29 Nov UTC)'. | SP-14 |
| E142-G-0383 | medium | open | 'V(3,D) = I_3(2D) verified across two engines' is true by construction | XNE-G-066 | none | SP-13 |
| E142-G-0384 | medium | open | Published beta values (Raff-Zeilberger 2009/2010) presented as 'extended exact' without attribution | XNE-G-072 | attribute R-Z | SP-13 |
| E142-G-0385 | medium | open | 'Non-Cantor optimum' framing at D = 19 omits that C_3 mod 27 is also optimal | XNE-G-081 | none | SP-13 |
| E142-G-0386 | medium | open | Erdős #3 stated as 'proved' without the teorth 'open (Lean)' qualifier | XNE-G-086 | use C13 wording | SP-49 |
| E142-G-0387 | medium | open | [G25] Extremizers do not nest | XOO-G-025 | Overgeneralised: for k=4,5 optimal halves extend (C2 Table B); restrict to k=3, m<=20. | SP-24 |
| E142-G-0388 | medium | open | [G32] Natural density version not proved | XOO-G-032 | Answered negatively in the elementary class (N02/G49; 22 D6); 22 D5: natural density 0 for all eps is equivalent to H1. | SP-33 |
| E142-G-0389 | medium | open | [G43] variants.three redundant | XOO-G-043 | Upstream decision. | SP-04 |
| E142-G-0390 | medium | open | [G53] No non-vacuous upstream variant | XOO-G-054 | Partly addressed by #8740 (ratio variant only). | SP-04 |
| E142-G-0391 | medium | open | [G60] LeanAPAP README vs Lean | XOO-G-061, XOO-G-099 | README is internally mixed (1/12 source, 1/9 content) (XOO-P6). \\|\\| XOO-G-099: One-sided: the README itself also states 1/12 in 'The source' (XOO-P6). | SP-45 |
| E142-G-0392 | medium | open | [G76] openai/math patches fail on Windows | XOO-G-077 | Document platform requirements for any replay. | SP-03 |
| E142-G-0393 | medium | open | [G77] AINTLIB path with ':' (Linux-only) | XOO-G-078 | Not checked by us; verify the dependency tree. | SP-03 |
| E142-G-0394 | medium | open | [R2-R04] O(L(sigma)) ill-typed | XOO-G-087 | Confirmed 2026-11-30 (XOO-P5). | SP-14 |
| E142-G-0395 | medium | open | [XOO finding] F8/G11 never retracted after G68 | XOO-G-107 | Retract or reword F8/G11 and FO01. | SP-04 |
| E142-G-0396 | medium | open | [XOO finding] 'Uncanny inversion' contradicts the lane's own table | XOO-G-109 | Drop or restate (only explicit-constant versions are testable). | SP-57 |
| E142-G-0397 | medium | open | [XOO finding] LeanAPAP README finding is one-sided | XOO-G-122 | Reword R2-L02/G60. | SP-45 |
| E142-G-0398 | medium | open | [XOO finding] Subadditivity-oscillation statement imprecise | XOO-G-149 | Use 22 Q1's statement. | SP-48 |
| E142-G-0399 | medium | open | [XOO finding] Preprint-dependent statement labelled 'TRUE in the literature' | XOO-G-151 | Label conditional. | SP-05 |
| E142-G-0400 | medium | open | [XOO finding] r3/r4 range stated for all N<=142 | XOO-G-154 | State the range. | SP-55 |
| E142-G-0401 | medium | open | The 0x/1x note series has no file 11, and nothing explains why | 90_completeness_critique.md §4 F11 | State in the report or index that number 11 was never assigned, or restore the missing note. |  |
| E142-G-0402 | medium | unknown | Flaky leanchecker read of a present core olean | FV-G-011 | Re-run on a clean toolchain install and watch for intermittent read failures |  |
| E142-G-0403 | medium | unknown | F11 98-module opaque machine-generated Lean architecture (openai/math) | XNE-G-011 | inspect during an independent replay | SP-03 |
| E142-G-0404 | low | open | Dedup keys are free text | SY-G-002 | Normalise keys (canonical bound shapes in ASCII, arXiv identifier plus version, theorem number, natural-log constants) and run a fuzzy-match pass before the report |  |
| E142-G-0405 | low | open | glm_label mappings differ across reconcilers | SY-G-004 | One mapping table in the final report; relabel mechanically |  |
| E142-G-0406 | low | open | 'Strategic r_3' depends on the rule convention | SY-G-026 | Restate with lower and upper thresholds; compute the monotone version |  |
| E142-G-0407 | low | open | Symbol alpha means four things in the merged packet | XCA-G-041 | Rename in any merged text (beta_k(D) for the slope; a or theta for exponents). |  |
| E142-G-0408 | low | open | PDF text layer loses mathematics and diacritics | XCA-G-048 | Render pages; cite the markdown. |  |
| E142-G-0409 | low | open | Other lanes re-announce known 6/19 values as new | XCA-G-064 | Record them as confirmations. |  |
| E142-G-0410 | low | open | Byte-identical copies counted as evidence | XCA-G-067 | Hash-dedupe evidence before counting it. |  |
| E142-G-0411 | low | open | LSS k >= 5 bound called a theorem without status | XCA-G-071 | Label preprint for k >= 6. |  |
| E142-G-0412 | low | open | Bloom-Sisask 1/9 without preprint status | XCA-G-072 | Label preprint; refereed record 1/12. |  |
| E142-G-0413 | low | open | Astra seat files changed after both inventories | XCA-G-081 | Re-inventory before any merge back. |  |
| E142-G-0414 | low | open | Model-name collisions around 'Astra' and 'GPT 6.2' | XCA-G-085 | Never equate external model credits with the project seat. |  |
| E142-G-0415 | low | open | E17: inflated coverage counts | XG1-G-065, XG2-G-161 | report 20 zones; regenerate counts \\|\\| XG2-G-161: Report 20 zone entries. |  |
| E142-G-0416 | low | open | E27: Kalai 2009 poll fractions | XG1-G-083 | quote counts as on the page |  |
| E142-G-0417 | low | open | Other models' local files tiered as primary sources | XG1-G-095 | re-tier as leads / W |  |
| E142-G-0418 | low | open | Edge identity credited to the X reader, though C2 had it first (inside our dossier) | XG1-G-100 | credit C2 in the final report |  |
| E142-G-0419 | low | open | N-flow lineage in ATLAS §2.1 is wrong | XG1-G-108 | use the 02 table |  |
| E142-G-0420 | low | open | Speculation stated as fact: 'exponent = binary information content of k; constant = sphere-packing constant' | XG1-G-109 | tag speculation |  |
| E142-G-0421 | low | open | Weak inference: 'no smooth decay of beta_3(D) means the N-limit may fail (T4)' | XG1-G-110 | drop or tag speculation |  |
| E142-G-0422 | low | open | Tables generated from literals in a script that seats edit | XG1-G-112 | treat the TSV/CSV as data with a schema test |  |
| E142-G-0423 | low | open | Dedupe engine reports a 'fixed point' without merging anything | XG1-G-113, XG2-G-164 | test on known duplicates (e.g. ASB09/B052) \\|\\| XG2-G-164: Use structured dedup keys. |  |
| E142-G-0424 | low | open | Drifting counts across files | XG2-G-162 | Generate counts. |  |
| E142-G-0425 | low | open | Category-theory language without definitions | XG2-G-163 | Mark as metaphor. |  |
| E142-G-0426 | low | open | Seat file timestamps ahead of the local clock | XG2-G-171 | Store UTC plus local time. |  |
| E142-G-0427 | low | open | Grok GR15 over-reads Raghavan Thm 1.5 | XG2-G-174 |  |  |
| E142-G-0428 | low | open | Grok GR48 understates the Kelley-Meka rule | XG2-G-176 |  |  |
| E142-G-0429 | low | open | Plan-mode report OpenAI counts | XG2-G-177 |  |  |
| E142-G-0430 | low | open | 'Unsound' wording and misdescription of the Codex chain | XMC-G-054 | Say 'incomplete' and describe Codex's exact fallback. |  |
| E142-G-0431 | low | open | Scripts rewritten after their outputs; layout mismatch | XMC-G-062 | Re-run and pin. |  |
| E142-G-0432 | low | open | Copies of other lanes' files were LF-normalised | XMC-G-063 | Cite the originals. |  |
| E142-G-0433 | low | open | Checklist internal contradictions | XMC-G-069 | Correct the checklist. |  |
| E142-G-0434 | low | open | Two divergent mcode-lab versions | XMC-G-070 | Pin versions by hash; this map records both. |  |
| E142-G-0435 | low | open | New section 3.7 defects | XMC-G-071 | Editorial fixes. |  |
| E142-G-0436 | low | open | Specific-heat 'peaks' sit at the scan edge beta = -2 for many N | XNE-G-070 | widen the scan grid |  |
| E142-G-0437 | low | open | Omissions: cyclic drop 6->5 at 16->17; unique palindromic optimum at N = 30 | XNE-G-071 | none |  |
| E142-G-0438 | low | open | I_3(N) and maximum-set counts to N = 52 equal OEIS A051013 (to n = 80) and A262347 (to n = 140); 'extended to N = 52' omits this | XNE-G-073 | attribute OEIS |  |
| E142-G-0439 | low | open | The saturation problem is Larsson's (CANT 2009, item 2009.4.1); sqrt(2n/3) and mu(4^t) <= 2^t are known, yet Neon labels C01/C18 class (B) 'new' and calls it 'Opposite Erdős #142' | XNE-G-074 | attribute Larsson; keep only the general-N bridge as possibly new |  |
| E142-G-0440 | low | open | Model identity not recorded: three self-names and no model ID, version or interface | XNE-G-076 | record as 'self-described Gemini 4 Neon; model ID unknown' |  |
| E142-G-0441 | low | open | k = 3 window [1/6, 1/2] stated without the preprint caveat and the log log loss | XNE-G-083 | state both windows |  |
| E142-G-0442 | low | open | 'Adversarial strictness test' proves one false inequality only | XNE-G-084 | none |  |
| E142-G-0443 | low | open | ID namespace collision: Neon CLAIMS C01-C21 vs GLM FINDINGS C01-C28 vs seats CONFLICTS C01-C08 | XNE-G-088 | qualify IDs (e.g. 'Neon C16') |  |
| E142-G-0444 | low | open | [G69] #8176 item 1 stale | XOO-G-070 | Confirmed (#8176 open; fix landed upstream in c55b4a316a, PR #7990, 2026-11-23); 'b33be91' is a fork commit. |  |
| E142-G-0445 | low | open | [G74] Support request needs owner's session | XOO-G-075 | Owner decision. |  |
| E142-G-0446 | low | open | [XOO finding] MANIFEST.sha256 stale | XOO-G-121 | Owner lane regenerates the manifest. |  |
| E142-G-0447 | low | open | [XOO finding] '#140-for-all-k' wording | XOO-G-124 | Reword. |  |
| E142-G-0448 | low | open | [XOO finding] Elkin factor wording | XOO-G-125 | Reword. |  |
| E142-G-0449 | low | open | [XOO finding] O'Bryant log base unstated | XOO-G-126 | State base 2. |  |
| E142-G-0450 | low | open | [XOO finding] Attribution by git is impossible | XOO-G-136 | Record model IDs in file headers (00 §(c)). |  |
| E142-G-0451 | low | open | [XOO finding] 'Negative control' framing of isAPOfLengthFree_zero | XOO-G-139 | Rename in docs. |  |
| E142-G-0452 | low | open | [XOO finding] Inventory snapshot is stale (moving target) | XOO-G-145 | Pin by hash in the final report. |  |
| E142-G-0453 | low | open | [XOO finding] FO12 labels the two subsequential values 'verified' as the whole picture | XOO-G-146 | Rename to 'subsequence values'; add limsup. |  |
| E142-G-0454 | low | open | [XOO finding] 'Finite-field model lacks an asymptotic' imprecise | XOO-G-150 | Reword. |  |
| E142-G-0455 | low | open | [XOO finding] BLS venue stale | XOO-G-152 | Use the journal reference. |  |
| E142-G-0456 | low | open | [XOO finding] Priority claim in a dossier | XOO-G-153 | Drop the priority wording. |  |
| E142-G-0457 | low | open | [Imported from GLM (unverified)] Roth/Szemeredi constants historical. | GLM FINDINGS B16 | check |  |
| E142-G-0458 | low | open | [Imported from GLM (unverified)] Set vs multiset not stated. | GLM FINDINGS S17 | define |  |
| E142-G-0459 | low | open | [Imported from GLM (unverified)] ai.viXra weak venue. | GLM FINDINGS X13 | label |  |
| E142-G-0460 | low | open | [Imported from GLM (unverified)] 1.1M lines not human-read. | GLM FINDINGS X17 | review |  |
| E142-G-0461 | low | open | [Imported from GLM (unverified)] License choice. | GLM FINDINGS X21 | MIT/CC |  |
| E142-G-0462 | low | open | [Imported from GLM (unverified)] Model version drift. | GLM FINDINGS X25 | pin |  |
| E142-G-0463 | low | accepted | 07 inferences (c) and (f) must not be promoted to findings | AC-G-104 | Kept as derived/not-checked in AC_claims. |  |
| E142-G-0464 | low | accepted | 07 weird angle 4 (midpoint degeneration vs midpoint-free sets) is numerology | AC-G-105 | Keep tagged speculation; out of conclusions. |  |
| E142-G-0465 | low | accepted | Name clash: external 'GPT 6 Astra' versus this project's 'Astra 6.2' | AC-G-110, FA-G-084 | Always write the full external name. \\|\\| FA-G-084: Documented trap; check context of every '142' hit. |  |
| E142-G-0466 | low | accepted | Reverse-engineered confirmation | BG-G-091 | Label as consistency checks (done in BG claims). | SP-08 |
| E142-G-0467 | low | accepted | C1 timing and cost measures are noisy | CO-G-026 | Report node counts with thread counts; never compare SAT node counts across runs. |  |
| E142-G-0468 | low | accepted | Behrend values beyond 10^18 are local-CLT approximations | CO-G-033 | Label every value beyond 10^18 numerical_approximation (done in CO claims). | SP-15 |
| E142-G-0469 | low | accepted | Uniqueness statements concern periodic optima only | CO-G-074 | Phrase uniqueness as 'periodic optima' in the report. | SP-13 |
| E142-G-0470 | low | accepted | Tool failures limited coverage | FA-G-087 | Recorded per claim in correction notes; the OpenAI paper was read via its LaTeX source by V_openai. |  |
| E142-G-0471 | low | accepted | Regularity-notion mismatch in Raghavan's citation of Schoen–Sisask Prop 5.3 | IU-G-004 | None needed beyond recording it. | SP-14 |
| E142-G-0472 | low | accepted | Raghavan v3 O(L(σ′)) notational slip | IU-G-006 | Read it as O(log σ′). | SP-14 |
| E142-G-0473 | low | accepted | LSS k-range split matters for refereed bookkeeping | KR-G-117 | None. |  |
| E142-G-0474 | low | accepted | Gaussian estimates at 10^65 and 10^100 | LO-G-019 | Labelled numerical_approximation in LO_claims. |  |
| E142-G-0475 | low | accepted | Crossover claims without family and convention | LO-G-116 | Rule for the report. | SP-15 |
| E142-G-0476 | low | accepted | Pre-asymptotic data are useless for RV | ML-G-057 | Do not fit asymptotics to N <= 211. |  |
| E142-G-0477 | low | accepted | CRLF trap in Neon's JSONL | PL-G-007 | Normalize line endings before hashing (done in run_pipeline.py). |  |
| E142-G-0478 | low | accepted | Builds are not byte-identical | PL-G-010 | Add -Wl,--no-insert-timestamp if identical builds are wanted. |  |
| E142-G-0479 | low | accepted | Negative runs used a 1,000-round cap | PL-G-015 | None needed. |  |
| E142-G-0480 | low | accepted | The 1/3–1/4 bookkeeping reconstruction is 02's own | UP-G-050 | Keep it, labelled heuristic. | SP-38 |
| E142-G-0481 | low | accepted | "One node, many roles" (Bloom) is opinion | UP-G-051 | Keep it, labelled opinion. |  |
| E142-G-0482 | low | accepted | teorth formal_status 'unformalized' vs formalized 'yes' | XG1-G-024 | document the schema |  |
| E142-G-0483 | low | accepted | Existential reading 'exists f, r ~ f' is trivially true | XG1-G-026 | keep | SP-04 |
| E142-G-0484 | low | accepted | Four targets conflated (exponent, constant, bounded multiplicative, relative) | XG1-G-029 | keep |  |
| E142-G-0485 | low | accepted | Small-D fits cannot discriminate exponents | XG2-G-124 | Do not fit; prove. | SP-13 |
| E142-G-0486 | low | accepted | beta_3 computation cost | XG2-G-125 | Use the compiled verifiers. |  |
| E142-G-0487 | low | accepted | Redundant 'new certificates' for beta_3(14..18) | XG2-G-158 | Record the plateau mechanism instead. | SP-13 |
| E142-G-0488 | low | accepted | FINDINGS id gap GR23 | XG2-G-170 | Keep the MERGE_LOG note next to the table. |  |
| E142-G-0489 | low | accepted | I1: 3 of 19 recorded witnesses not tight | XMC-G-022 | None. |  |
| E142-G-0490 | low | accepted | I2: the stored verifier cannot detect a suboptimal witness | XMC-G-023 | Add a tightness test if tightness is ever claimed. |  |
| E142-G-0491 | low | accepted | F13 Ambiguity between r_k(N) and Erdős's 1980 convention (smallest size forcing an AP) | XNE-G-013 | state the convention in exact tables |  |
| E142-G-0492 | low | accepted | [R2-K03] Kıral Remark 4.7 cites missing repository | XOO-G-082 | Confirmed 2026-11-30 (XOO-P3: 1 file, no related identifiers). | SP-14 |
| E142-G-0493 | low | accepted | [R2-R01] Raghavan abstract weaker than Thm 1.4 | XOO-G-084 | Confirmed (C3; XOO-P4 for MOR). | SP-14 |
| E142-G-0494 | low | accepted | [R2-P06] Pollard-Codex author metadata mismatch | XOO-G-094 | Confirmed; explained by the page's contribution note (XOO-P9). |  |
| E142-G-0495 | low | accepted | [R2-P07] MOR cite the weaker Raghavan form | XOO-G-095 | Confirmed 2026-11-30 (XOO-P4). | SP-14 |
| E142-G-0496 | low | accepted | [Imported from GLM (unverified)] Exactly {1,2}, {1,3}, {1,4} up to dilation attain the six-term two-step minimum 4/5. | GLM FINDINGS AS17 | 179 primitive pairs plus the large-step proof |  |
| E142-G-0497 | low | fixed | Green's published function-field Sarkozy paper reportedly misstates assumptions | AC-G-019 | Fixed 2026-11-29 by V_analogues V31: arXiv v4 (5 May 2017) incorporates Sauermann's corrections; cite v4. |  |
| E142-G-0498 | low | fixed | 06 omits 'for infinitely many N' in Green's corner bound | AC-G-029 | Fix recorded 2026-11-30 in AC_claims AC-C-068; note text unchanged. |  |
| E142-G-0499 | low | fixed | V_connections cited a stale /142 page (last edited 4 Apr 2026) | AC-G-109 | Fixed by C8 (recorded 2026-11-30 in AC_conflicts). |  |
| E142-G-0500 | low | fixed | Raghavan's finite-field 1/5 'puzzle' | BG-G-032 | None. |  |
| E142-G-0501 | low | fixed | 'Behrend shape' used in two senses (08b) | BG-G-053 | Keep the distinction in the final report. |  |
| E142-G-0502 | low | fixed | No arithmetical classification in 08b | BG-G-061 | None. |  |
| E142-G-0503 | low | fixed | Minor imprecisions in 08b | BG-G-062 | None. |  |
| E142-G-0504 | low | fixed | Hidden premises and certainty inflation (I-07) | BG-G-084 | Independent check of note 24's proofs. | SP-19 |
| E142-G-0505 | low | fixed | Inflated modal words in 12 | BG-G-090 | None. |  |
| E142-G-0506 | low | fixed | Unlabelled speculation (sweep could have found EHPS) | BG-G-092 | None. |  |
| E142-G-0507 | low | fixed | [PROVEN] attached to unrefereed preprints | BG-G-113 | Use claim_tag plus qualifier everywhere. |  |
| E142-G-0508 | low | fixed | Facts known in one file reported unknown in another | BG-G-115 | None. |  |
| E142-G-0509 | low | fixed | No minimum-sample policy for small-N inductions | BG-G-128, CO-G-096, SC-G-052, SY-G-014 | Adopt a minimum number of informative data points per claimed pattern. \\|\\| CO-G-096: Adopt a rule: state the number of informative data points with every small-N regularity. \\|\\| SC-G-052: Adopt a writt… | SP-11 |
| E142-G-0510 | low | fixed | No error rate measured per lane | BG-G-129 | Track per-lane error rates in the final report. |  |
| E142-G-0511 | low | fixed | V_beliefs-games M08 relies on invalid GGK figures | BG-G-143 | Do not reuse the figure. | SP-15 |
| E142-G-0512 | low | fixed | Notation collision W(3,r) / W(3;r) | BG-G-144 | Name the object every time. |  |
| E142-G-0513 | low | fixed | C1's growth-factor extrapolation to N = 212 is order-of-magnitude only | CO-G-027 | Fixed 2026-11-30 in CO claims (cost-growth row); C1 unchanged. | SP-09 |
| E142-G-0514 | low | fixed | C1 over-claims: 'rare and often unique', first win 'sampled only', k = 4 bold claim | CO-G-045 | Fixed 2026-11-30 in CO claims; C1 unchanged. |  |
| E142-G-0515 | low | fixed | C2 tag inflation and over-generalisation | CO-G-065 | Fixed 2026-11-30 in CO claims (tags and statuses); C2 unchanged. |  |
| E142-G-0516 | low | fixed | 05 tag inflation | CO-G-088 | Fixed 2026-11-30: CO claims use 'documentary' with source tiers. |  |
| E142-G-0517 | low | fixed | Cross-cutting C14 and 90 U-06 repeat the coarse single-source wording | CO-G-092 | Fixed 2026-11-30 in CO claims (exact-provenance row); conflict row kept. | SP-09 |
| E142-G-0518 | low | fixed | Note 27 absent at reconciliation time | CO-G-093 | The report writer should merge note 27's verdict into CO-C rows on delta_3(19..26). | SP-13 |
| E142-G-0519 | low | fixed | Note 14's E_k table labels 1/9 as 'Refereed or older' | FA-G-034 | Fixed 2026-11-30 in FA claims (E_k row); note 14 itself unchanged. |  |
| E142-G-0520 | low | fixed | Note 14's novelty wording | FA-G-049 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0521 | low | fixed | Note 14's 'short bridging lemma' | FA-G-050 | Fixed 2026-11-30 in FA claims. | SP-02 |
| E142-G-0522 | low | fixed | Note 14's unreproducible '57 triangular files' | FA-G-051 | Replaced 2026-11-30 by the pattern-dependent counts (FA claim kept unverified). |  |
| E142-G-0523 | low | fixed | [PROVEN] applied to third-party kernel claims and preprints | FA-G-053 | Fixed 2026-11-30 in FA claims via claim_tag, qualifier and glm_label. |  |
| E142-G-0524 | low | fixed | Under-claims in note 10 | FA-G-054 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0525 | low | fixed | Paraphrase drift in note 10 | FA-G-055 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0526 | low | fixed | Overclaims in note 10 §5 | FA-G-056 | Fixed 2026-11-30 in FA claims. |  |
| E142-G-0527 | low | fixed | Note 14 read 142.lean unpinned | FA-G-098 | Pinned 2026-11-29 by V_openai E3 (d0fda09; file at c55b4a3). |  |
| E142-G-0528 | low | fixed | Corecursive deduplication was never executed before workflow 2 | KR-G-088 | Global merge in the final report. |  |
| E142-G-0529 | low | fixed | Ledger corrections were never merged back into notes 01, 04 and 23 | KR-G-089 | Report uses the corrected claims. |  |
| E142-G-0530 | low | fixed | 04 Table A header 'S_k <= ... (constructions)' should read 'published constructions' | KR-G-095 | None. |  |
| E142-G-0531 | low | fixed | Note 04: lower-bound step function tagged PROVEN and 'never' | KR-G-113 | None. |  |
| E142-G-0532 | low | fixed | Note 01: Er81's question written with t instead of c | KR-G-123 | None. |  |
| E142-G-0533 | low | fixed | Note 23 takeaway: 'additive statement now proved' | KR-G-125 | None. |  |
| E142-G-0534 | low | fixed | Stale cache of erdosproblems.com/142 used as live | LO-G-029 | fixed 2026-11-30 in this reconciliation (note not edited): C8 applied; prize facts agree with C10. |  |
| E142-G-0535 | low | fixed | [PROVEN] used for unrefereed preprints | LO-G-046 | fixed 2026-11-30 in this reconciliation (note not edited): LO_claims uses claim_tag plus qualifier. |  |
| E142-G-0536 | low | fixed | Superseded preprints cited as current sources | LO-G-085 | fixed 2026-11-30 in this reconciliation (note not edited): replacement recorded in LO_claims. |  |
| E142-G-0537 | low | fixed | Tags dropped in 24's weird angles | LO-G-090 | fixed 2026-11-30 in this reconciliation (note not edited): tags restored in LO_claims and the digest. |  |
| E142-G-0538 | low | fixed | Within-dossier dedup failure on lim J(p) | LO-G-112 | fixed 2026-11-30 in this reconciliation (note not edited): computed value used. |  |
| E142-G-0539 | low | fixed | Corecursive deduplication not executed | LO-G-113 | fixed 2026-11-30 in this reconciliation (note not edited): executed for this cluster (dedup keys in LO_claims). |  |
| E142-G-0540 | low | fixed | Ledger findings never merged into the notes | LO-G-114 | fixed 2026-11-30 in this reconciliation (note not edited): merged in LO_claims. |  |
| E142-G-0541 | low | fixed | 08a: 'variants.lower is probably stale' tagged [PROVEN] | ML-G-075 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0542 | low | fixed | 08a: '[N] structurally barred from NP-hardness' drops the P != NP condition | ML-G-085 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0543 | low | fixed | 08a: inconsistent evidence labels (Fox-Hunter, BS 1/9 [PROVEN]; Raghavan [UNVERIFIED]) | ML-G-088 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0544 | low | fixed | 08a: '(a)-(d) do not force RV' stated as fact | ML-G-089 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-48 |
| E142-G-0545 | low | fixed | 08a and 22: greedy base-3 oscillation range understated | ML-G-093 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0546 | low | fixed | 22: second-hand forum content tagged [PROVEN] | ML-G-103 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-0547 | low | fixed | Finite-range variant duplicated across lanes under three names | SC-G-017 | Fixed 2026-11-30 by this register (claims SC rows 'finite-range-density' and 'notation-identity'); the sandwich was checked against every C16 value. | SP-13 |
| E142-G-0548 | low | fixed | Framing overclaims in note 13 | SC-G-100 | Fixed 2026-11-29 by the ledger; corrected statements carried in SC claims. |  |
| E142-G-0549 | low | fixed | Epistemic tags misapplied in note 13 | SC-G-101 | Fixed in SC claims (verify_status corrected); report should use the claim_tag scheme of 00. |  |
| E142-G-0550 | low | fixed | Stale cache used as live evidence for /142 | SC-G-104 | Fixed by 90 C-03 and C8; conflict row kept. |  |
| E142-G-0551 | low | fixed | Ledger findings were not merged back into notes 09 and 13 | SC-G-117 | Fixed for this cluster on 2026-11-30 by SC_claims.csv (ledger verdicts applied; notes themselves unchanged). |  |
| E142-G-0552 | low | fixed | [PROVEN] used for page contents, blog statements, abstracts and file contents | UP-G-046 | The reconciled layer uses claim_tag documentary (deviation noted in the digest). |  |
| E142-G-0553 | low | fixed | 02 states "corrected to 1/12 in refereeing" as fact | UP-G-047 | Fixed 2026-11-30 PT. |  |
| E142-G-0554 | low | fixed | 02's headline "best widely accepted: 1/9" understates the November 2026 situation | UP-G-048 | Fixed 2026-11-30 PT (evidence-layers row). |  |
| E142-G-0555 | low | fixed | The 1/7 "natural limit" is the integer exponent; 02's radius-bookkeeping gloss is its own | UP-G-049 | Fixed 2026-11-30 PT. |  |
| E142-G-0556 | low | fixed | 21 tags "the last-week cluster is driven by AI tooling" as [PROVEN] | UP-G-061 | Fixed 2026-11-30 PT. |  |
| E142-G-0557 | low | fixed | 21 tags Raghavan v3 [CONSENSUS] | UP-G-062 | Fixed 2026-11-30 PT. |  |
| E142-G-0558 | low | fixed | 21 tags a derivation as [PROVEN] (documentary) | UP-G-063 | Fixed 2026-11-30 PT. |  |
| E142-G-0559 | low | fixed | 21 Q2 says "EHPS's acceptance" | UP-G-065 | Fixed 2026-11-30 PT (wording). |  |
| E142-G-0560 | low | fixed | UTC dates written as calendar dates in the notes | UP-G-095 | Fixed 2026-11-30 PT in the reconciled layer (PT first, UTC in parentheses). |  |
| E142-G-0561 | low | fixed | Corecursive deduplication never executed; robust thresholds understated | UP-G-098 | Fixed for this cluster 2026-11-30 PT (UP_claims); other clusters pending. | SP-05 |
| E142-G-0562 | low | fixed | Corpus edited during the first audit | XCA-G-058 | Fixed: all 19 files unchanged since 21:38:04 PT and identical to commit 25c8b6b (checked 2026-11-30 00:22 PT). |  |
| E142-G-0563 | low | fixed | X_codex's dating complaint on 'May theorem' withdrawn | XCA-G-076 | Fixed 2026-11-30 (XCA-X-002). | SP-14 |
| E142-G-0564 | low | fixed | d > 0 vs d != 0 convention | XG1-G-023 | record as resolved |  |
| E142-G-0565 | low | fixed | Behrend constant normalization (base 2 vs natural) | XG1-G-048 | keep both normalizations |  |
| E142-G-0566 | low | fixed | E24: unstable bound ids (transient duplicate B048) | XG1-G-073 | namespace ids per file |  |
| E142-G-0567 | low | fixed | Equivocation: 'Cantor' vs 'ternary' at cutoff 19 | XG2-G-187 | Resolved 2026-11-30 by XG2-K2. | SP-13 |
| E142-G-0568 | low | fixed | Inventory V1 used a stale copy of the #142 page | XMC-G-078 | Fixed 2026-11-30 in this map. |  |
| E142-G-0569 | low | fixed | Inventory quoted Raghavan's abstract form only | XMC-G-079 | Fixed 2026-11-30 in this map. |  |
| E142-G-0570 | low | fixed | Inventory 'unique contributions' overstated | XMC-G-080 | Fixed 2026-11-30 in this map. |  |
| E142-G-0571 | low | fixed | Inventory can't-tell rows now resolved | XMC-G-082 | Fixed 2026-11-30 in this map. |  |
| E142-G-0572 | low | fixed | The 'monotone rise' of beta_3(2D)/beta_3(D) depends on the unverified beta_3(20..26) = 8/27 | XNE-G-082 | recompute after SP-13 | SP-13 |
| E142-G-0573 | low | fixed | [XOO finding] Round 1 uses Raghavan's weaker abstract form | XOO-G-123 | Fixed in round 2 (G57); keep row. | SP-14 |
| E142-G-0574 | low | refuted | answer codomain N -> R, not R>=0 | XG1-G-022 | close |  |
| E142-G-0575 | low | refuted | 'b-file CC-BY-NC' (model's issue) | XG1-G-038 | attribute under CC BY-SA 4.0 |  |
| E142-G-0576 | low | refuted | I3: short-witness search bounds not reported as bounds | XMC-G-024 | None. |  |
| E142-G-0577 | low | refuted | F10 Binary Hamming slice (m = 2) and float64 FFT artifact masquerading as Behrend oscillation (sibling audit of Opus E8) | XNE-G-010 | none | SP-15 |
| E142-G-0578 | low | refuted | F12 Non-monotonicity of the affine-L-cut LP hierarchy in cut length L | XNE-G-012 | none | SP-16 |
| E142-G-0579 | low | refuted | [XOO finding] G73's 'no prior note recorded the arithmetical complexity' is false across the project | XOO-G-111 | Cite 08a Q5 as the earlier record; keep G73 as a blindspot row. | SP-57 |

### 5.4 problem (75 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0580 | high | open | No method-limit theorem for 3-APs | AC-G-112 | Transplant the obstruction to Bohr sets; test first in F_q^n (SP-39). | SP-38; SP-39 |
| E142-G-0581 | high | open | The ratio question is open for every fixed k | KR-G-030, XCA-G-036 | See the sub-problem chain SP-05, SP-50, SP-55. | SP-55; SP-50; SP-05 |
| E142-G-0582 | high | open | Regular variation of r_k is open | ML-G-001, CO-G-055, SC-G-003, XCA-G-019, XOO-G-017 | Look for an AP-specific near-lossless gluing inequality r(lambda N) >= (lambda - o(1)) r(N), or for extremizer information on typical dyadic scales; record any literature hit in ML nulls. \\|\\| CO-G-055… | SP-48; SP-33; SP-34 |
| E142-G-0583 | high | open | Existence of theta_k is open and independent of RV | ML-G-002, SC-G-086, XCA-G-009, XCA-G-031, XOO-G-013, XOO-G-014 | Narrow the window from either side (SP-47, SP-53, SP-54) or prove oscillation of lambda_3 (SP-56). \\|\\| SC-G-086: As 91 SP-52 and SP-48. \\|\\| XCA-G-009: Close the window [1/12 refereed (1/6 preprint), 1/… | SP-52; SP-47; SP-54; SP-48; SP-53 |
| E142-G-0584 | high | open | The asymptotic formula itself and the order of magnitude are open | ML-G-007 | Climb the precision ladder rung by rung, each rung stated formally (SP-04). | SP-57 |
| E142-G-0585 | high | open | [G12] Order of magnitude unknown | XOO-G-012 | None (open mathematics). | SP-53; SP-54 |
| E142-G-0586 | medium | open | Is the cap-set capacity strictly below the tri-colored exponent 2.7551? | AC-G-004 | Track post-2026 upper-bound work; record any diagonal-structure method. |  |
| E142-G-0587 | medium | open | Does r_3(Z/NZ)/r_3([N]) converge? | AC-G-013 | Tabulate exact r_3(Z/MZ) for M <= 80 and compare with r_3([M/2]). | SP-32 |
| E142-G-0588 | medium | open | Is the corner capacity of F_2^n x F_2^n strictly below 4? | AC-G-021 | Search 2025-2026 literature on corner capacity; note the CFTZ barrier. |  |
| E142-G-0589 | medium | open | Should lim log(N/r_3(N))/sqrt(log N) exist? | AC-G-037 | Pursue SP-48 / SP-52; record expert opinion if any. | SP-48; SP-52 |
| E142-G-0590 | medium | open | Tool limits shaped 06 and V_analogues coverage | AC-G-063 | Re-read load-bearing survey statements in full text. |  |
| E142-G-0591 | medium | open | PDF fetch timeouts and image-only sources | BG-G-109 | Human or vision reads for images; licensed copies for Erdos sources. |  |
| E142-G-0592 | medium | open | GGK survey has no erratum for the Thm 4.18 statement error | BG-G-140 | User decides whether to contact the authors (user-only outreach). | SP-15 |
| E142-G-0593 | medium | open | openai/math has no public errata channel | FA-G-022 | Treat absence of errata as uninformative; watch history.md. |  |
| E142-G-0594 | medium | open | Nature article paywalled | FA-G-091 | Human access. |  |
| E142-G-0595 | medium | open | erdosproblems.com disallows AI crawlers | FV-G-010, ML-G-028 | A human checks /142, /3, /history/3 and /latex/142 \\|\\| ML-G-028: A human browser read of the thread, Bloom's posts, the Definitions page, /139 and /140, logged with dates. | SP-56 |
| E142-G-0596 | medium | open | Tool failures and caching | IU-G-015 | Retry zbMATH with the documented syntax; prefer live fetches for status claims. |  |
| E142-G-0597 | medium | open | Paywalled primaries limit verification | KR-G-022 | Library or licensed copy of Rankin 1961. | SP-31 |
| E142-G-0598 | medium | open | liminf of the additive gap r_{k+1} - r_k | KR-G-032 | A 'no-burst' lemma or a smarter buffer construction. | SP-35 |
| E142-G-0599 | medium | open | Er77c unreadable: the Rényi archive serves the wrong paper | KR-G-052 | Licensed Springer copy or library. |  |
| E142-G-0600 | medium | open | No AP-specific near-lossless gluing inequality is known | ML-G-003 | State candidate inequalities formally and test them against exact data and against the D6 cliff model (a true inequality must be violated by the model). | SP-48; SP-51 |
| E142-G-0601 | medium | open | Uniform doubling: liminf r_3(2N)/r_3(N) > 1 is open | ML-G-004 | Try multi-scale product constructions or prove r_3(3M) >= (2 + eps) r_3(M) for large M (SP-34 chain). | SP-34 |
| E142-G-0602 | medium | open | Sharp counting at every n for k = 3, 4 (MOR Q7.1) and its relation to RV | ML-G-005, SC-G-001 | Replace MOR's pointwise smoothness by an averaged condition (SP-43 attack idea) and check whether RV suffices. \\|\\| SC-G-001: Look for a supersaturation argument that avoids the alpha < 1/2 hypothesis;… | SP-43 |
| E142-G-0603 | medium | open | Cameron-Erdos for all n open for every k | SC-G-002 | State the exact smoothness needed and test whether averaged (density-one) smoothness suffices. | SP-43 |
| E142-G-0604 | medium | open | No stability or inverse theorem for near-maximum 3-AP-free sets | SC-G-004 | Build invariant tables from exact extremal sets (SP-24) and formulate a falsifiable stability conjecture. | SP-51; SP-24 |
| E142-G-0605 | medium | open | Asymptotics of the supersaturation function s_3(alpha) unknown | SC-G-009 | Narrow the window in 91 SP-41; compare 09's derivation with SP-41's exponent-6 lower end. | SP-41 |
| E142-G-0606 | medium | open | Sparse random asymptotic r_k([n]_p) ~ p r_k(n) open | SC-G-012 | Containers plus supersaturation (SP-41) toward a sharp transference. | SP-42 |
| E142-G-0607 | medium | open | Infinite analogue: best liminf \\|A cap [N]\\|/r_3(N) unknown | SC-G-021 | Glue optimised blocks; look for an obstruction via non-nesting of extremisers. | SP-46 |
| E142-G-0608 | medium | open | Stanley sequences: no sequence proven to have k^2/log k growth | SC-G-023 | Re-run the literature search with dates. |  |
| E142-G-0609 | medium | open | Square-difference exponent unknown (between ~0.7334 and 1) | SC-G-024 | None for #142 directly; keep as analogue. |  |
| E142-G-0610 | medium | open | delta_3 exact value open (Graham's $100) | SC-G-027 | Flag-algebra SDP (sister-problem analysis). | SP-44 |
| E142-G-0611 | medium | open | Is r_{k+1}(N) >= (1+delta) r_k(N) known for any delta > 0? | SC-G-085 | Literature search; check 91's Lemma G by a non-Claude lane. | SP-05; SP-06; SP-35 |
| E142-G-0612 | medium | open | Tool failures shaped coverage | SC-G-103 | Record tool limits per claim; retry Firecrawl after its reset only if needed. |  |
| E142-G-0613 | medium | open | Certificate graphs grow exponentially with D | XCA-G-006 | Compressed certificates (potential families) or compiled solvers; see Neon's Rust/C++ runs to D = 26. | SP-13 |
| E142-G-0614 | medium | open | Should a full-sequence asymptotic be expected at all? | XCA-G-008 | Note 22's equivalence ladder frames it: full regular variation is the crux. | SP-48; SP-52; SP-57 |
| E142-G-0615 | medium | open | Separation: identity of j, a full limit, and the optimal threshold | XCA-G-012 | Name j or prove a full limit for one adjacent pair. | SP-05; SP-55 |
| E142-G-0616 | medium | open | Subsequence route: approximant and density of verified scales | XCA-G-013 |  | SP-48 |
| E142-G-0617 | medium | open | Entropy route: own asymptotic and every scale | XCA-G-014, XCA-G-037 | MOR Q7.1 (k = 3, 4 and all n). | SP-43 |
| E142-G-0618 | medium | open | Pointwise comparison at every D | XCA-G-017, XCA-G-033 |  | SP-33; SP-48 |
| E142-G-0619 | medium | open | Certificates that scale with D | XCA-G-021 |  | SP-13 |
| E142-G-0620 | medium | open | Fourier route accuracy | XCA-G-027 |  | SP-38 |
| E142-G-0621 | medium | open | Register 2: estimate the finite-range slope for arbitrary D | XCA-G-032 |  | SP-13 |
| E142-G-0622 | medium | open | Register 4: recursion that preserves the global maximum affordably | XCA-G-034 |  | SP-24 |
| E142-G-0623 | medium | open | Register 5: a lower construction beating the known scale | XCA-G-035 |  | SP-18; SP-54 |
| E142-G-0624 | medium | open | Register 8: can a proof assistant certify progress? | XCA-G-038 |  | SP-04; SP-01 |
| E142-G-0625 | medium | open | Four-term saturation beyond length 20 | XCA-G-087 |  |  |
| E142-G-0626 | medium | open | Astra's open records on prescribed step lists | XCA-G-088 |  |  |
| E142-G-0627 | medium | open | Conjecture D1 (bounded-difference decay) | XG1-G-002 | treat as a reformulation of O-C1 via the sandwich (XG1 map; Grok GR26 agrees), not as independent evidence | SP-13; SP-52 |
| E142-G-0628 | medium | open | beta extension beyond D = 18 needs more memory | XG1-G-042 | moot for D <= 26 given the 8/27 results; use compiled code beyond | SP-13 |
| E142-G-0629 | medium | open | Lean patch proposed, not accepted upstream | XG2-G-126 | Await maintainers (external). | SP-04 |
| E142-G-0630 | medium | open | All-length sharp counting (relayed from Pollard-Codex) | XMC-G-037 | None. | SP-43 |
| E142-G-0631 | medium | open | MOR Question 7.1, both clauses | XMC-G-039 | Review Pollard-Codex §4. | SP-43 |
| E142-G-0632 | medium | open | [G15] No KM-type bound with explicit exponent for k>=4 | XOO-G-015 | None (open). | SP-49 |
| E142-G-0633 | medium | open | [G20] r3/r4 -> 0 blocked by shape barrier | XOO-G-020 | None (open). | SP-55 |
| E142-G-0634 | medium | open | [G21] Non-power-of-two transitions need constant precision | XOO-G-021 | None (open). | SP-50; SP-05 |
| E142-G-0635 | medium | open | [G30] Finite-field analogue lacks an asymptotic | XOO-G-030 | Capacity exists by Fekete, value unknown (06; 22 Q3). | SP-36; SP-39 |
| E142-G-0636 | medium | open | [G51] O6 index unknown | XOO-G-052 | Refereed-only range j<=4096 (V23-04). | SP-05 |
| E142-G-0637 | medium | unknown | F16 aiXiv identifier collision with arXiv (2611.03316) | XNE-G-016 | locate the aiXiv listing; until then cite the Zenodo DOI only |  |
| E142-G-0638 | low | accepted | Firecrawl credits exhausted for this reconciliation (2026-11-30) | AC-G-064 | None. |  |
| E142-G-0639 | low | accepted | Firecrawl credits exhausted during both ledger checks | BG-G-108 | Record the tool and fetch status per claim (done for BG spot checks). |  |
| E142-G-0640 | low | accepted | This pass did not fetch erdosproblems.com | BG-G-146 | A human re-reads the pages before release. |  |
| E142-G-0641 | low | accepted | Tool failures limited verification coverage | CO-G-094 | Record tool limits per claim (done in CO correction notes). |  |
| E142-G-0642 | low | accepted | Tool failures limited coverage | LO-G-066 | Record tool and fetch status per claim (done in LO_claims for re-checked rows). |  |
| E142-G-0643 | low | accepted | Known dead ends for constructions | LO-G-119 | Do not spend lanes here without a new idea. |  |
| E142-G-0644 | low | accepted | Soft-property proofs of an asymptotic are a dead end | ML-G-006 | Do not spend lanes on soft proofs without a new AP-specific input. | SP-48 |
| E142-G-0645 | low | accepted | Full window graph at D = 27 exceeds the budget | PL-G-003 | Use state compression (minimal automaton, SP-13 (c)) or a reduced certificate. | SP-13 |
| E142-G-0646 | low | accepted | The 5/41 exponent was never written up | UP-G-014 | Nothing unless Raghavan fails; then the authors would have to supply it. | SP-47 |
| E142-G-0647 | low | accepted | Non-optimal substructure in the half-extension game | XG1-G-016 | keep; reproduced in C2 (V_cross-model-audit V31) | SP-24 |
| E142-G-0648 | low | accepted | P1: #142 is open, including k=3 | XMC-G-025 | None. | SP-57 |
| E142-G-0649 | low | accepted | P2: 'asymptotic' does unexamined work | XMC-G-026 | Keep the variants apart (00 §(a)). | SP-04; SP-56 |
| E142-G-0650 | low | accepted | F14 Exponential gap between lower and upper bounds on the deficit exponent alpha_k for every k >= 3 | XNE-G-014 | none (open problem) | SP-47; SP-52 |
| E142-G-0651 | low | accepted | F15 Intractability of computing r_k(N) beyond N ~ 211 (exact) or ~10^3 (heuristic) | XNE-G-015 | SP-09 and SP-17 for exact values | SP-09; SP-17 |
| E142-G-0652 | low | accepted | [Imported from GLM (unverified)] Every prime k has exact two-step densities and a unique primitive minimizing pair {1,k}. | GLM FINDINGS AS01 | composite case split |  |
| E142-G-0653 | low | accepted | [Imported from GLM (unverified)] Every odd prime p gives a composite length p+1 with two-step minimum (p-1)/p. | GLM FINDINGS AS16 | remaining composite lengths |  |
| E142-G-0654 | low | fixed | Forum blocked for 08b (HTTP 403) | BG-G-005 | Future reads of erdosproblems.com by a human only. |  |

### 5.5 concern (152 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0655 | high | open | Raghavan's preprint unrefereed | BG-G-006, SC-G-072 | Line-by-line check by a non-Claude lane and a human specialist; watch for a journal version. \\|\\| SC-G-072: Line-by-line verification by a human specialist; check Kiral's other errata. | SP-14 |
| E142-G-0656 | low | fixed | Identity inferred from a forum handle | BG-G-094 | Write 'the forum user jleng01' unless a human confirms. |  |
| E142-G-0657 | high | open | robots.txt of erdosproblems.com | BG-G-110 | User decision: human fetches only, or the teorth database. |  |
| E142-G-0658 | low | fixed | Internal absolute paths in this cluster's ledgers | BG-G-111 | User decision on redaction before any push; do not edit the ledgers from this lane. |  |
| E142-G-0659 | high | open | Characterising identifiable forum users | BG-G-112, KR-G-071 | User decision on how public files name forum users. \\|\\| KR-G-071: Do not name identities without confirmation. |  |
| E142-G-0660 | high | open | The shared folder kept changing; our files are now public | CO-G-095 | Decision for the user: whether to scrub absolute paths and how to handle the public copies. CO files use project-relative paths only. |  |
| E142-G-0661 | high | open | Our notes are in the public repository, committed by other agents | DL-G-002, XCA-G-060, XG1-G-101, XG2-G-168 | User decision: keep, scrub or remove our folders in the public repository; decide whether later files should be published. \\|\\| XCA-G-060: User decision. \\|\\| XG1-G-101: user decision; keep our new files… |  |
| E142-G-0662 | high | open | The formal proof certifies a different, earlier route than the written paper | FA-G-026 | Cite the route difference whenever citing the Lean. | SP-49 |
| E142-G-0663 | high | open | erdosproblems.com disallows AI crawlers | FA-G-059 | Human fetch of /142, /3, /history/142, /latex/142 and the FAQ; use the teorth database otherwise. |  |
| E142-G-0664 | high | open | Third-party OpenAI material in a public repository | FA-G-081 | User decision; link by commit SHA instead of copying. |  |
| E142-G-0665 | high | open | Model-authored upstream outreach (#8740) | FA-G-082, XOO-G-133 | User to confirm authorship and decide on follow-ups. \\|\\| XOO-G-133: User decides whether to amend the pin. | SP-04 |
| E142-G-0666 | high | open | Crawler-policy workarounds on erdosproblems.com | KR-G-085 | Decision for the user (human fetches or the teorth DB). |  |
| E142-G-0667 | low | fixed | Absolute local path in a ledger's text | KR-G-086 | Decision for the user (redact before any push). |  |
| E142-G-0668 | high | open | Crawler policy of erdosproblems.com | LO-G-030 | User decision: human fetches or the teorth database only. |  |
| E142-G-0669 | low | fixed | Internal absolute paths in inputs | LO-G-094 | User decision (files not edited by this cluster). |  |
| E142-G-0670 | high | open | Several lanes reached erdosproblems.com despite robots.txt | ML-G-062 | Use human-fetched pages and the teorth database. |  |
| E142-G-0671 | high | open | Crawler-policy workarounds in the ledgers | SC-G-105 | Decision for the user: human-fetched pages plus the teorth database. |  |
| E142-G-0672 | low | fixed | Absolute local paths in note 09 and both ledgers | SC-G-106 | Decision for the user (redaction in a future commit); this register uses project-relative paths only. |  |
| E142-G-0673 | high | open | Identifiable forum users described in note 13 | SC-G-107 | Decision for the user: redact names in the report. |  |
| E142-G-0674 | high | open | Kıral's AI-generated removal of the log log loss is unverified | UP-G-002, XOO-G-080 | Human check of the two-case split and the local Chang lemma; an independent non-Claude check; specialist review. \\|\\| XOO-G-080: Specialist review (91 SP-14). | SP-14; SP-47 |
| E142-G-0675 | high | open | 555tery's constant has no independent kernel replay | UP-G-070 | Pinned sandboxed replay by a non-Claude lane (user approval). |  |
| E142-G-0676 | high | open | erdosproblems.com crawler policy | UP-G-084 | User decision; human fetches; cite the teorth YAML. |  |
| E142-G-0677 | high | open | Prompt-injection text in OpenAlex API responses | UP-G-085 | Never comply; send no personal data. |  |
| E142-G-0678 | high | open | Personal identifiers in public repository files | XCA-G-059 | User decision: scrub or keep. |  |
| E142-G-0679 | high | open | Absolute local path in a public seat file | XCA-G-077 | Owning lane replaces it with a placeholder. |  |
| E142-G-0680 | high | open | Personal data in a public repository | XG2-G-166 | User decision; nothing is repeated in our files. |  |
| E142-G-0681 | high | open | Outbound actions from the owner's accounts | XG2-G-167 | Ask the user whether these were authorised. |  |
| E142-G-0682 | high | open | Instruction surfaces and an ablated model with push rights | XG2-G-188 | User decision (repository hygiene). |  |
| E142-G-0683 | high | open | Personal identifiers in public files | XMC-G-064 | User decides whether to scrub. |  |
| E142-G-0684 | high | open | Third-party manuscript redistributed | XMC-G-065 | User decides; link instead of copying (00 §(e)). |  |
| E142-G-0685 | high | open | Agent edits and pushes in a second public repository | XMC-G-066 | User reviews the second repository. |  |
| E142-G-0686 | high | open | External timestamping without a recorded user choice | XMC-G-067 | User confirms consent. |  |
| E142-G-0687 | high | open | Privacy: Neon files carry the user's personal details in author headers, and committed build artifacts embed absolute local paths including the OS user-profile name; pushed to a p… | XNE-G-077 | the user decides on redaction or history rewriting; never copy these details |  |
| E142-G-0688 | high | open | [XOO finding] Personal data in public files | XOO-G-130 | Raise with the user; remove third-party e-mail and message IDs if the repo is public. |  |
| E142-G-0689 | high | open | [XOO finding] Public history rewrite of a shared multi-agent repository | XOO-G-131 | User decision on the GitHub Support request (G74). |  |
| E142-G-0690 | high | open | [XOO finding] Irreversible external e-mail under the user's name | XOO-G-132 | User decides on any follow-up (withdraw point 4). |  |
| E142-G-0691 | high | open | [XOO finding] Copyright: arXiv non-exclusive PDFs were committed before the purge | XOO-G-134 | Link by arXiv ID instead of copying (00 §(e)). |  |
| E142-G-0692 | high | unknown | LINK_STATUS lists erdosproblems.com pages as 'fetched' | XG1-G-105 | use teorth YAML or recorded fetches |  |
| E142-G-0693 | medium | open | 2026 constants make several table rows weaker than they look | AC-G-043 | Show refereed and claimed values in separate columns. |  |
| E142-G-0694 | medium | open | AI and certificate claims are 'confirmed' only as documentary | AC-G-061 | Keep claim_tag documentary/reported for these; never promote to proven without a replay. | SP-12 |
| E142-G-0695 | medium | open | Correlated verification: one model family wrote, checked and now reconciles these notes | AC-G-062 | Route checks of Claude-derived or Claude-credited items to non-Claude lanes; build a provenance graph. |  |
| E142-G-0696 | medium | open | The /721 'last edited 04 Apr 2026' may come from a stale cache | AC-G-083 | Have a human fetch /721 and record the live edit date. |  |
| E142-G-0697 | medium | open | Many 2026 portal results are unrefereed and may change | AC-G-102 | Re-check versions before any release. |  |
| E142-G-0698 | medium | open | Novelty claims rest on short searches | BG-G-035 | Systematic literature search (arXiv, MathSciNet/zbMATH, Google Scholar) before any novelty statement; say 'to our knowledge'. | SP-08 |
| E142-G-0699 | medium | open | Selection effects in the belief record | BG-G-059 | Add counter-instances and a base rate before using the stuckness argument. | SP-52 |
| E142-G-0700 | medium | open | Correlated verification in this cluster | BG-G-116 | Route BG-derived claims to a non-Claude lane (91 pairings). |  |
| E142-G-0701 | medium | open | 08b's c* credence undercut by 555tery | BG-G-134 | Independent replay of 555tery's commit by a non-Claude, non-GLM lane; update the belief table. | SP-18 |
| E142-G-0702 | medium | open | finalize.py would sweep verifier folders into C1's manifest | CO-G-030 | Exclude verify_rerun before any re-finalize. |  |
| E142-G-0703 | medium | open | Uncanny-valley tables use placeholder constants and drop o(1) terms | CO-G-035 | Carry the qualifier in every headline; replace placeholders by explicit constants when SP-29 delivers them. | SP-29 |
| E142-G-0704 | medium | open | Scripts write outputs next to themselves in shared folders | CO-G-059 | Run only on copies; add explicit --out paths (code owners). |  |
| E142-G-0705 | medium | open | Toolchain risks around the replay | FA-G-005 | Skip lake update; use the committed manifest; build on Linux; if a v4.35 port is feasible, run lake check --paranoid. | SP-03 |
| E142-G-0706 | medium | open | plby #140 statement written by the prover | FA-G-018 | A third-party statement (FC file) before relying on #140's formal status. |  |
| E142-G-0707 | medium | open | Correlated verifiers | FA-G-058, SY-G-015 | R6 provenance graph; count model families, not agents. \\|\\| SY-G-015: Add a checking-families column to the merged claims register |  |
| E142-G-0708 | medium | open | Benchmark and evaluator entanglement | FA-G-085 | Model the incentives (R6); score only non-vacuous variants. |  |
| E142-G-0709 | medium | open | Abliterated models in the ensemble | FA-G-086 | Log base model, modification and checkpoint at run time (00 §(c)). |  |
| E142-G-0710 | medium | open | Trophy incentives around Erdős problems | FA-G-100 | Model in the R6 game-theory work (speculative). |  |
| E142-G-0711 | medium | open | Lean soundness incidents of 2026 | FA-G-102 | Note the toolchain version with every formal citation. | SP-03 |
| E142-G-0712 | medium | open | Correlated verification environment | FV-G-004 | Rebuild Mathlib from source, or replay on another machine with a different model family | SP-03 |
| E142-G-0713 | low | refuted | The grammar-patched statement may be unsatisfiable for grammar reasons | FV-G-026 | A human ruling on the answer class; try to express N·2^(−c·√log₂ N) in the grammar | SP-04 |
| E142-G-0714 | medium | open | Correlated AI verification of imported claims | IL-G-007, LO-G-100 | Seek a human or a different model family for replays and review. \\|\\| LO-G-100: Seek a human or a different model family for replays. |  |
| E142-G-0715 | medium | open | '555tery's constant' is not a block property | IL-G-024 | Always quote it as the theorem's constant, not the block's. |  |
| E142-G-0716 | medium | open | Moving targets | IL-G-028 | Pin commits and dates in every citation. |  |
| E142-G-0717 | medium | open | Correlated verification: a Claude lane checked Claude-generated mathematics | IU-G-002 | Route the SP-14 and SP-06 checks to Astra, Neon or a human (91 lane table). | SP-14 |
| E142-G-0718 | medium | open | For k ≥ 4, the exclusion of polylogarithmic formulas rests only on an unread Lean development | IU-G-018 | A human reading of the OpenAI Lean logarithmic bound (SP-49), or a human proof of r_k ≪ N/(log N)^B for all B for some k ≥ 4. | SP-49 |
| E142-G-0719 | medium | open | Kıral posted a second AI manuscript the same day | IU-G-021 | A quick quality check of the #1181 manuscript (out of #142 scope). |  |
| E142-G-0720 | medium | open | AI-manuscript error base rate in the same release | KR-G-017 | Watch history.md; independent review. | SP-49 |
| E142-G-0721 | medium | open | Verification channels suspended | KR-G-018 | Use other venues (Lean Zulip, MathOverflow) if the user chooses. |  |
| E142-G-0722 | medium | open | AI-era third-party pages propagate stale #142 facts | KR-G-077 | Treat as weak sources only. |  |
| E142-G-0723 | medium | open | Tool failures limited coverage without per-claim records | KR-G-083 | Record coverage limits per claim (done in KR nulls). |  |
| E142-G-0724 | medium | open | AI-summarised search output distorted sources | KR-G-084 | Never treat search summaries as evidence. |  |
| E142-G-0725 | medium | open | Correlated verifiers | KR-G-091 | Cross-family checks. |  |
| E142-G-0726 | medium | open | Stated method limits versus the ratio route | KR-G-119 | Track as an expectation, not a theorem. | SP-47 |
| E142-G-0727 | medium | open | OpenAI 159 cites only Behrend for lower bounds | LO-G-081 | Cross-link to the formal/AI cluster. |  |
| E142-G-0728 | medium | open | Cliff counter-model verified only to 1.2*10^7 and only for k = 3-type inequalities | ML-G-053 | Extend to k >= 4 (r_k(5N) >= 3 r_k(N) caps cliffs at log(5/3)) and to a proof for all n. | SP-33; SP-48 |
| E142-G-0729 | medium | open | Correlated derivations inflate confidence | ML-G-056 | Count genuinely independent checks; get a non-Claude family or a human to check D3-D5 and P1-P2. | SP-33 |
| E142-G-0730 | medium | open | AI audits of formal statements are uneven | ML-G-113 | Treat AI audit output as leads. |  |
| E142-G-0731 | medium | open | Benchmark loophole exercised by an AI system on this very problem | ML-G-114 | Keep the fake-proof screen (SP-07) and the vacuity check (T-01) in the report. | SP-07 |
| E142-G-0732 | medium | open | Common-mode formulation risk | PL-G-004 | Independent check of the definitions by a human, or a formal statement of the reduction. | SP-13 |
| E142-G-0733 | medium | open | Key 2026 results are unrefereed preprints | SC-G-033 | Venue sweep (90 R1 Q2). |  |
| E142-G-0734 | medium | open | Correlated verification | SC-G-102 | Route key derived claims to a different model family or a human specialist (pass P10). |  |
| E142-G-0735 | medium | open | Verification capacity against the inflow of AI preprints | SY-G-017 | Prioritise checks by downstream use; publish cheap certificates | SP-14; SP-49 |
| E142-G-0736 | medium | open | Synthesis vacuity | SY-G-029 | A non-Claude reviewer judges what is new |  |
| E142-G-0737 | medium | open | Correlated verification: Claude-lineage authors and checkers | UP-G-071 | Route checks to non-Claude lanes and to human experts; count the genuinely independent checks. | SP-14 |
| E142-G-0738 | medium | open | 91 SP-05 compares constants using Raghavan's internal c | UP-G-096 | Clarify in the reconciliation of 91. | SP-05; SP-29 |
| E142-G-0739 | medium | open | Shared outputs overwritten in place | XCA-G-050 | Run only on copies. |  |
| E142-G-0740 | medium | open | AI citing AI | XCA-G-061 | Human review of the engine; cite the published BLS/MOR sources for it. | SP-33 |
| E142-G-0741 | medium | open | Preprint hard-coded as binding frontier in agent rules | XCA-G-063 | User decision; label tiers in agent rules. |  |
| E142-G-0742 | medium | open | Astra's B044 rests partly on our C2 checkpoint | XCA-G-080 | Cite V50 as the independent check. |  |
| E142-G-0743 | medium | open | Slow variation untestable at small D | XG1-G-007 | keep | SP-48 |
| E142-G-0744 | medium | open | State-space growth and pure-Python infeasibility beyond D~18 (as forecast by GLM) | XG1-G-008 | correct the numbers; use a compiled solver | SP-13 |
| E142-G-0745 | medium | open | Bound zoo may be stale; the field moved fast in 2026 | XG1-G-047 | date every row |  |
| E142-G-0746 | medium | open | Correlated verification inside the GLM repo | XG1-G-097 | mark which checks are kernel, certificate or primary-source |  |
| E142-G-0747 | medium | open | Moving target: GLM files changed after the X snapshot | XG1-G-098 | re-diff before the final report |  |
| E142-G-0748 | medium | open | Canonical lab depends on other models' folders | XG1-G-111 | vendor pinned copies with hashes | SP-09 |
| E142-G-0749 | medium | open | Correlated 'cross-model' confirmations | XG2-G-165 | Tag correlated rows; count only primary sources, certificates or exact recomputation. |  |
| E142-G-0750 | medium | open | C3: unstable 2026 manuscript landscape | XMC-G-015 | Line-by-line reviews. | SP-14; SP-49; SP-43 |
| E142-G-0751 | medium | open | Review request: five claims to attack | XMC-G-041 | User decides whether to answer the public issue. |  |
| E142-G-0752 | medium | open | Correlated verification | XMC-G-056 | A replication by a different model family, or a formal certificate checker. | SP-09 |
| E142-G-0753 | medium | open | AI-authored public outreach | XMC-G-068 | User confirms whether it was authorised. |  |
| E142-G-0754 | medium | open | Code executed in place in shared folders | XMC-G-075 | Run other lanes' code only on copies outside their folders. |  |
| E142-G-0755 | medium | open | Upstream proposal says it was 'pushed to' a differently named repository; any upstream filing is a publishing action | XNE-G-063 | user decision |  |
| E142-G-0756 | medium | open | Correlated verification: the 'independent' beta verifier is by the same model with the same certificate idea, and several cross-checks reuse sibling data | XNE-G-078 | count as one lane; seek a non-Gemini replay | SP-13 |
| E142-G-0757 | medium | open | Pollard-Codex (AI-written, unreviewed) cited as an established result | XNE-G-087 | label as UNVERIFIED: AI-written | SP-43 |
| E142-G-0758 | medium | open | [G07] OpenAI paper vs Lean fidelity | XOO-G-007 | Keep paper-only vs kernel-checked labels separate (C13). | SP-49 |
| E142-G-0759 | medium | open | [G08] OpenAI Lean not multi-kernel replayed | XOO-G-008 | Independent replay with nanoda and lean4checker (91 SP-03). | SP-03 |
| E142-G-0760 | medium | open | [G09] OpenAI proof unrefereed | XOO-G-009 | Human verification of Thm 1.1 (91 SP-49). | SP-49 |
| E142-G-0761 | medium | open | [G26] Behrend sawtooth | XOO-G-026 | Exact recount (91 SP-15); 22 Q1 forbids upward swings of r_k's density along doubling chains. | SP-15 |
| E142-G-0762 | medium | open | [G37] Codex certificates are a moving target | XOO-G-037 | Pin by hash; still 24 rows at the inventory snapshot (C2 hash d2268688...). | SP-13 |
| E142-G-0763 | medium | open | [G52] O6 all-k depends on OpenAI eps_k | XOO-G-053 | SP-49. | SP-49 |
| E142-G-0764 | medium | open | [G54] All Lean single-kernel | XOO-G-055 | Replay before any release (OWED-1). | SP-03 |
| E142-G-0765 | medium | open | [G59] Kıral depends on unaudited Raghavan black boxes | XOO-G-060 | Specialist audit (91 SP-14). | SP-14 |
| E142-G-0766 | medium | open | [G64] Purged files still reachable | XOO-G-065 | Owner decides on the Support request (G74); the shared local clone still holds them via the reflog (X_other). |  |
| E142-G-0767 | medium | open | [G70] Erratum sent on standing instruction | XOO-G-071 | Point 4 of the erratum is not an error (C3). | SP-14 |
| E142-G-0768 | medium | open | [G75] Shared-machine build contention | XOO-G-076 | Coordinate heavy builds across lanes. | SP-03; SP-45 |
| E142-G-0769 | medium | open | [G78] Windows Lean memory | XOO-G-079 | Operational; not checked by us. | SP-03; SP-45 |
| E142-G-0770 | medium | open | [R2-P01] Pollard-Codex unreviewed | XOO-G-089 | Diderot page: 'awaits independent mathematical review' (XOO-P9). | SP-43 |
| E142-G-0771 | medium | open | [R2-P03] Where Pollard escapes MOR's obstacle | XOO-G-091 | Consistent with 22 Q2 ladder; expert check. | SP-43 |
| E142-G-0772 | medium | open | [XOO finding] Extraordinary OpenAI claims cited without checks | XOO-G-128 | Cite only as documentary existence. |  |
| E142-G-0773 | medium | open | [XOO finding] E8 sawtooth rests on float64 counts | XOO-G-147 | Exact recount (SP-15). | SP-15 |
| E142-G-0774 | medium | open | [XOO finding] Convergent derivations presented as convergence | XOO-G-157 | Count as one result. | SP-33 |
| E142-G-0775 | medium | open | [Imported from GLM (unverified)] Behrend normalized constant 2.45-10.97; 22 local maxima. | GLM FINDINGS C27 | fit |  |
| E142-G-0776 | medium | open | [Imported from GLM (unverified)] RG fixed point not computed. | GLM FINDINGS M07 | numerics |  |
| E142-G-0777 | medium | open | [Imported from GLM (unverified)] Scale-change cost delta(L_D)/beta(D). | GLM FINDINGS M30 | control |  |
| E142-G-0778 | medium | open | [Imported from GLM (unverified)] AI-proof ecosystem trust crisis. | GLM FINDINGS X01 | provenance |  |
| E142-G-0779 | medium | open | [Imported from GLM (unverified)] Public myths. | GLM FINDINGS X06 | myth-busting |  |
| E142-G-0780 | medium | open | [Imported from GLM (unverified)] Proof-claim economy. | GLM FINDINGS X19 | mechanism |  |
| E142-G-0781 | medium | open | [Imported from GLM (unverified)] Source staleness. | GLM FINDINGS X24 | dates |  |
| E142-G-0782 | medium | open | [Imported from GLM (unverified)] AI disclosure. | GLM FINDINGS X27 | label |  |
| E142-G-0783 | medium | accepted | F19 Unformed company-name entity risk (legal and attribution hygiene; name redacted) | XNE-G-019 | none |  |
| E142-G-0784 | low | accepted | Moving targets need snapshot dates | AC-G-065 | Always cite with access date and commit/edit date. |  |
| E142-G-0785 | low | accepted | Descriptor-driven brief invites framing as content | BG-G-131 | Keep angles tagged as speculation. |  |
| E142-G-0786 | low | accepted | Model common-mode in all bounded-difference checks | CO-G-046 | Keep the R-Z cross-check; add a graph-free check of one larger case. | SP-13 |
| E142-G-0787 | low | accepted | D = 19 results rest on HiGHS solver verdicts | CO-G-060 | Re-prove a sample with an exact branch-and-bound log or a proof-producing solver. | SP-13 |
| E142-G-0788 | low | accepted | Computation was not blind | PL-G-006 | A blind replication by a party that has not seen the numbers. |  |
| E142-G-0789 | low | accepted | Overreading the plateau as progress on #142 | PL-G-014 | Keep the variant named wherever the plateau is cited. | SP-13 |
| E142-G-0790 | low | accepted | 2,071 non-math/CS sweep hits discarded by category | UP-G-083 | Spot-check a sample. |  |
| E142-G-0791 | low | accepted | Small-D fits cannot discriminate exponents | XG1-G-006 | keep the caveat; it contradicts ATLAS §3.4's 'can distinguish the candidate truths' (conflict XG1-X-014) | SP-13 |
| E142-G-0792 | low | accepted | Small-N exact values are not the asymptotic | XG1-G-045 | keep |  |
| E142-G-0793 | low | accepted | C2: terminology collision with O'Bryant's r_{k,D} | XMC-G-014 | Add a glossary entry. |  |
| E142-G-0794 | low | accepted | F17 Self-referential AI-generated proof + AI-generated review laundering | XNE-G-017 | label both as AI-written and unreviewed | SP-14 |
| E142-G-0795 | low | accepted | F18 Hallucination amplification and duplicate work across concurrent AI agents | XNE-G-018 | agreement between models is not confirmation (00 §(d)) |  |
| E142-G-0796 | low | accepted | F20 Single-kernel Lean 4 reliance on massive Mathlib imports | XNE-G-020 | rebuild and run comparator/nanoda in a non-Gemini lane |  |
| E142-G-0797 | low | fixed | 'AI audits work' ignored counterexamples | FA-G-057 | Counterexamples added 2026-11-30 in FA claims; the general concern about unreviewed AI audits remains. |  |
| E142-G-0798 | low | fixed | Exactness of 8/27 rests on other models' tooling | XG2-G-192 | Note 27. | SP-13 |
| E142-G-0799 | low | fixed | [G39] EHPS constant not verified from PDF | XOO-G-039 | Closed in round 2; our C5: 2*sqrt(ln(24/7)) = 2.220039 (2.666539 base 2). |  |
| E142-G-0800 | low | fixed | [G40] O'Bryant formula via secondary summary | XOO-G-040 | Closed in round 2; our V23-01 read the arXiv abstract. |  |
| E142-G-0801 | low | fixed | [G44] BLS reading unverified | XOO-G-044 | Closed in round 2 (R2-B01); our 22 Q2 finds three causes, not only irregularity. | SP-43 |
| E142-G-0802 | low | refuted | Salem-Spencer 'two-limit' count (GLM framing) | XG1-G-010 | rename to 'subsequence values'; keep 'no constant C' |  |
| E142-G-0803 | low | refuted | E20b: the inventory's concern that the P10 grammar is too weak (patched statement possibly stronger than #142) | XG1-G-069 | none | SP-04 |
| E142-G-0804 | low | refuted | C1: the local function is a shadow with no converse | XMC-G-013 | Cite C2 Theorem A. | SP-48 |
| E142-G-1763 | medium | accepted | Absolute local paths in out-of-scope files that the report links (QA-B-12) | QA-B-12 | User decision: keep the three raw logs as pinned evidence, or regenerate them on a path-neutral machine and update their manifests; and whether to rewrite the repository history (report §18.1). |  |
| E142-G-1764 | low | fixed | Inferred real identity of a forum account in older files (redacted 2026-11-30) | 99_qa_audit.md §4 | User decision: keep or reverse the redaction, and whether to purge the earlier versions from the repository history (report §18.1). |  |

### 5.6 dilemma (32 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0805 | high | open | Replaying third-party certificates means running or re-implementing untrusted code | AC-G-116, SY-G-023 | User decides: sandboxed replay, re-implementation from text by a non-Claude lane, or citing as 'claimed'. \\|\\| SY-G-023: User approval of a sandbox (WSL or Docker) | SP-12; SP-03; SP-17 |
| E142-G-0806 | high | open | Which frontier to report: refereed or latest unrefereed | BG-G-141, SY-G-020 | User decides; BG files show all layers with labels. \\|\\| SY-G-020: User decision |  |
| E142-G-0807 | high | open | Acceptance criteria for 'an asymptotic formula' | FA-G-078, SY-G-019 | SP-04 (e) and SP-56 fix an explicit class before any claim. \\|\\| SY-G-019: User decision (and FC maintainers via the user) | SP-04; SP-56; SP-07 |
| E142-G-0808 | high | open | Layered status wording for #3 | FA-G-080 | Suggested: 'Lean-proved per third-party replays; paper claim unrefereed'; user decides. |  |
| E142-G-0809 | high | open | Which lower constant is 'the record' | IL-G-023, LO-G-104 | User decision; meanwhile report the layered status. \\|\\| LO-G-104: User decision; until then report layered status. |  |
| E142-G-0810 | high | open | How the final report should present Kıral | IU-G-024 | The user decides; the report should keep both the grade and the caveats. | SP-14 |
| E142-G-0811 | high | open | Which upper exponent to report as current for k = 3 | ML-G-067, SC-G-110 | Report all three with their evidence level (as ML_claims.csv does). \\|\\| SC-G-110: Decision for the user: layered wording (refereed / preprint / Lean-checked). | SP-14; SP-52 |
| E142-G-0812 | high | open | Public repository, privacy and third-party material | SY-G-021 | User decision (scrub, make private or leave; a history rewrite is irreversible) |  |
| E142-G-0813 | high | open | Outreach | SY-G-022 | User decision |  |
| E142-G-0814 | high | open | Agent rules hard-code an unrefereed preprint as the frontier | UP-G-086 | The user decides the house rule; layered wording is recommended. |  |
| E142-G-0815 | medium | open | Which records to headline: latest claimed or refereed? | AC-G-117 | User chooses; the AC digest shows both columns. |  |
| E142-G-0816 | medium | open | Publishing subjective credences | BG-G-142 | User decides; if kept, label as one model's speculation with the corrected structure. | SP-52 |
| E142-G-0817 | medium | open | Referee the 198 pages or seek a simpler proof | FA-G-079 | User's priority call for SP-49. | SP-49 |
| E142-G-0818 | medium | open | Upstream outreach on the bridges and variants | FV-G-022 | The user decides; outreach text is written by the user (00) | SP-01; SP-04 |
| E142-G-0819 | medium | open | Whether to notify the GGK authors | IL-G-016, LO-G-077 | User decision. |  |
| E142-G-0820 | medium | open | Which k to attack for the ratio question | KR-G-021 | Research choice. | SP-50; SP-55 |
| E142-G-0821 | medium | open | Whether to propose FC variants or PRs | ML-G-068 | User decision. | SP-04 |
| E142-G-0822 | medium | open | Which prize amount to report | SC-G-111 | Decision for the user: report $10000 as displayed, with the Er97c note. |  |
| E142-G-0823 | medium | open | Owner decisions listed by the Plan-mode report | XG2-G-142 | User decides. |  |
| E142-G-0824 | medium | open | D1: exactness versus reach | XMC-G-016 | None. | SP-13 |
| E142-G-0825 | medium | open | D2: publish now or wait for review | XMC-G-017 | User decision. |  |
| E142-G-0826 | medium | open | [G18] Do periodic factors count as a formula? | XOO-G-018 | User/specialist decision on the admissible class. | SP-56; SP-15 |
| E142-G-0827 | medium | open | [G63] Credit among AI manuscripts | XOO-G-064 | Record results, not priority (00 §(a)). |  |
| E142-G-0828 | medium | open | [Imported from GLM (unverified)] Speed vs 10-pass. | GLM FINDINGS X26 | phases |  |
| E142-G-0829 | low | accepted | How to report the state of the art for k >= 4 | KR-G-020 | User's choice for the final report. |  |
| E142-G-0830 | low | accepted | Which telescoping threshold to report | KR-G-128 | None. |  |
| E142-G-0831 | low | accepted | F21 Which function class F defines a legitimate answer to Erdős #142? | XNE-G-021 | user's call; see 08a Q3 | SP-04; SP-07 |
| E142-G-0832 | low | accepted | F22 Zero-Mathlib constructive kernel proofs vs Mathlib analytic bridge | XNE-G-022 | user's call | SP-01; SP-02 |
| E142-G-0833 | low | accepted | F23 Closing the k=3 exponent gap [1/6, 1/2] vs proving slow variation | XNE-G-023 | user's call | SP-47; SP-48 |
| E142-G-0834 | low | accepted | [G45] Multi-agent overlap | XOO-G-045 | Confirmed in round 2; workflow 2 dedup keys address it. |  |
| E142-G-0835 | low | accepted | [G55] Seat ID prefix collision | XOO-G-056 | FO ids in use; workflow 2 maps them. |  |
| E142-G-0836 | low | accepted | [Imported from GLM (unverified)] Prime and composite progression lengths have different worst two-step families already at k=4. | GLM FINDINGS AS14 | general composite formula open |  |

### 5.7 conflict (19 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0837 | high | open | formal-conjectures marks erdos_3 solved but keeps variants.lower open | FA-G-008, ML-G-011, SC-G-114 | Deliver SP-01 or SP-02; any upstream note is the user's decision and the user writes it (00 §(c)); issue #8740 already asks. \\|\\| ML-G-011: Formalize #3(k) => variants.lower by dyadic block gluing (SP-… | SP-01; SP-02 |
| E142-G-0838 | high | open | #3 status: teorth 'open (Lean)' vs formal-conjectures 'solved'; OpenAI paper all-k claim vs weaker Lean bound | XG1-G-027 | keep both statuses (epistemic distinction) | SP-03; SP-49 |
| E142-G-0839 | medium | open | Sanders' log log exponent: 5 or 6 | SC-G-088 | Read Theorem 1.1 of the Annals version (doi:10.4007/annals.2011.174.1.20) and arXiv v1/v3. |  |
| E142-G-0840 | medium | open | E29: structure of the 8/27 optimum at cutoff 19 | XG1-G-085 | replay orbit classification | SP-13 |
| E142-G-0841 | medium | open | ROADMAP rules out peer review | XG2-G-189 | User decides. |  |
| E142-G-0842 | medium | open | F2: OpenAI manuscript versus Lean target | XMC-G-019 | Human verification of Theorem 1.1. | SP-49 |
| E142-G-0843 | medium | open | [Imported from GLM (unverified)] 'asymptotic far out of reach' vs the ask; order-of-magnitude called 'much more reasonable'. | GLM FINDINGS S08 | tier T1-T4 |  |
| E142-G-0844 | medium | open | [Imported from GLM (unverified)] Formal vs informal credit. | GLM FINDINGS X14 | rules |  |
| E142-G-0845 | low | accepted | F1: definitional conflict with O'Bryant's notation | XMC-G-018 | None. |  |
| E142-G-0846 | low | accepted | F4: identifier collision 2611.03316 | XMC-G-021 | None. |  |
| E142-G-0847 | low | accepted | F24 openai/math paper vs Lean code: quasipolynomial claim vs super-polylogarithmic formal theorem | XNE-G-024 | reclassify as gap; keep C13 wording | SP-03; SP-49 |
| E142-G-0848 | low | accepted | F25 openai/math vs formal-conjectures: boundary disagreement at k = 0 and k = 1 | XNE-G-025, XOO-G-005 | state the convention \\|\\| XOO-G-005: Documented (C12); bridges must state k >= 2. | SP-02 |
| E142-G-0849 | low | accepted | [G31] Prize values inconsistent | XOO-G-031 | Explained 2026-11-30: Er81 $10000, Er97c p.51 $1000 (#142) and p.52 $5000 (#3); site shows the highest offer (01 Q3; DB today). |  |
| E142-G-0850 | low | accepted | [G57] Raghavan abstract vs Thm 1.4 | XOO-G-058 | Resolved as version/abstract drift (C3); MOR, KMTT and Cao cite the -1 form (XOO-P4; 21 Q3). | SP-14 |
| E142-G-0851 | low | fixed | Crossover estimates unreconciled (C-09) | LO-G-115 | fixed 2026-11-30 in this reconciliation (note not edited): 24 Q3 and V20; first win 51,219 re-checked 2026-11-30. | SP-15 |
| E142-G-0852 | low | refuted | F3: mis-titled inherited citation of arXiv:2402.17995 | XMC-G-020 | MCode should retract the attribution. |  |
| E142-G-0853 | low | refuted | F26 2:1 boundary-tentacle concentration vs asymptotic equidistribution | XNE-G-026 | none | SP-24 |
| E142-G-0854 | low | refuted | F27 Lower Fourier bias and additive energy vs Kelley-Meka / Roth high-bias necessity | XNE-G-027 | none |  |
| E142-G-0855 | low | refuted | [Imported from GLM (unverified)] Consecutive steps always minimize at fixed cardinality is false already for triples and two steps. | GLM FINDINGS AS02 | retain counterexample {1,3} |  |

### 5.8 gap (680 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-0856 | high | open | No method-limit theorem for 3-APs | BG-G-119, LO-G-072, SC-G-067, UP-G-004 | Transplant Green-Sawhney's obstruction to Bohr sets; test in F_q^n first. \\|\\| LO-G-072: Cross-link to the k = 3 upper-bound cluster. \\|\\| SC-G-067: Pursue a density-increment barrier theorem for r_3. \\|\\|… | SP-38; SP-39 |
| E142-G-0857 | high | open | EHPS acceptance has no journal record | BG-G-139, KR-G-006, UP-G-079 | Re-check the Duke forthcoming list periodically. \\|\\| KR-G-006: Check the Duke advance-publication list. \\|\\| UP-G-079: Check the Duke advance publications. |  |
| E142-G-0858 | high | open | r_3(212), r_3(213), r_3(214) unknown; a(44) in {212,...,215} | CO-G-007 | Close T1c by cube-and-conquer with AP-indexed window cardinalities; search for a 44-set in [1,213] and [1,214]. | SP-17 |
| E142-G-0859 | high | open | OpenAI Theorem 1.1 unread by any human | FA-G-023, KR-G-001, KR-G-014, ML-G-038, UP-G-011, XOO-G-016 | SP-49: dependency map, chapter verdicts by different model families, final human pass. \\|\\| KR-G-001: Dependency map of the 198-page paper; extract eps_3, eps_4 (human plus AI-assisted reading). \\|\\| KR-… | SP-49; SP-29 |
| E142-G-0860 | high | open | Statement-fidelity sign-off pending | FA-G-030 | User reviews the fidelity rows. |  |
| E142-G-0861 | high | open | Kıral's black-box dependencies unverified | IU-G-001, XOO-G-081 | A line-by-line check of Raghavan Lemma 4.5 and of Kıral §5–§6 by a non-Claude family or a human (SP-14). \\|\\| XOO-G-081: Audit the black boxes. | SP-14 |
| E142-G-0862 | low | fixed | Kiral's claim not checked beyond one counterexample | SC-G-118, XCA-G-010, XG1-G-031, XG2-G-004 | Human or non-Claude check of the argument. \\|\\| XCA-G-010: Line-by-line check (91 SP-14). \\|\\| XG1-G-031: line-by-line check (SP-14) \\|\\| XG2-G-004: Specialist line-by-line review (human). | SP-14 |
| E142-G-0863 | high | open | Raghavan's 1/6 is unrefereed and not verified line by line | UP-G-001 | Check line by line (Theorem 1.5 in F_q^n first), then a human specialist (00 pass P10); re-check the venue periodically. | SP-14 |
| E142-G-0864 | medium | open | X-evolve 2.2203 has no independent check | AC-G-002, CO-G-080 | Verify the published witness sets for line-freeness. \\|\\| CO-G-080: Replay the late-November certificates (SP-12). | SP-12 |
| E142-G-0865 | medium | open | Naslund 2.2208 manuscript unlocated | AC-G-003, LO-G-084 | Search author pages and arXiv for the manuscript; until found, do not cite 2.2208 as a record. \\|\\| LO-G-084: Search Naslund's homepage and arXiv. |  |
| E142-G-0866 | medium | open | Best caps for n = 7, 8, 9 not cross-checked | AC-G-005 | Tabulate best known caps by n with sources and verify witnesses. |  |
| E142-G-0867 | medium | open | FunSearch '2.2202 via human (Ellenberg) refinement' attribution unverified | AC-G-007 | Check the Nature paper's supplementary text. |  |
| E142-G-0868 | medium | open | Exponential bounds for Z_m^n with general m not covered; Blasiak et al. unread | AC-G-009 | Read arXiv:1605.06702 for Z_m^n bounds. |  |
| E142-G-0869 | medium | open | Meshulam's exact constant and the Bateman-Katz epsilon not extracted | AC-G-010 | Extract from the original papers. |  |
| E142-G-0870 | medium | open | Post-2023 work on r_4(F_5^n) not checked | AC-G-011 | Search 2023-2026 papers on r_4(F_p^n) bounds. | SP-36 |
| E142-G-0871 | medium | open | 4-AP-specific constructions in F_5^n not found | AC-G-012 | ILP/SAT search in AG(m,5) for sets with at most 3 points per line beating 4.4616^m (m >= 8 realistic). | SP-36 |
| E142-G-0872 | medium | open | No primary source explains why the integers differ from F_q^n | AC-G-015 | Search surveys (Peluse 2509.22962, Bourbaki expose; CLP) for an explicit account. |  |
| E142-G-0873 | medium | open | No fetched source for the isotropy / Chevalley-Warning claim | AC-G-016 | Cite a standard text on quadratic forms over finite fields. |  |
| E142-G-0874 | medium | open | Function-field Green-Tao (Le) and Roth-in-primes analogues not followed | AC-G-018 | Read Le's function-field Green-Tao and related work. |  |
| E142-G-0875 | medium | open | OpenAI square-difference, intersective and prime-argument papers read only as abstracts | AC-G-025, AC-G-049 | Read the manuscripts and replay the advertised Lean in a sandbox (other clusters own 159). \\|\\| AC-G-049: Other clusters (formal, OpenAI) own the replay. | SP-49; SP-03 |
| E142-G-0876 | medium | open | Adajar et al. (arXiv:2605.16216) and Arala (2024) known only as titles | AC-G-028 | Read both abstracts. |  |
| E142-G-0877 | medium | open | Cilleruelo-Ruzsa-Vinuesa: exact theorem not extracted | AC-G-031 | Read arXiv:0909.5024. |  |
| E142-G-0878 | medium | open | Johnston-Tait-Timmons-type B_h refinements not found | AC-G-032 | Search for post-2016 B_h upper-constant improvements. |  |
| E142-G-0879 | medium | open | Sidon sets in Z/NZ for all N (is the maximum ~ sqrt(N)?) not checked | AC-G-033 | Check the literature on Sidon sets modulo N. |  |
| E142-G-0880 | medium | open | Cameron-Erdos counting results and Ruzsa's invariant-equation theory not fetched | AC-G-034 | Cite Green 2004 / Sapozhenko 2003 and Ruzsa's papers on linear equations. |  |
| E142-G-0881 | medium | open | No proven leading-order oscillation for an interval extremal function | AC-G-036 | Search Motzkin/Cantor-Gordon and avoidance problems for such examples. | SP-56 |
| E142-G-0882 | medium | open | Motzkin and Cantor-Gordon densities not followed | AC-G-039 | Read Cantor-Gordon and later work. |  |
| E142-G-0883 | medium | open | The (p, n) intermediate regime of r_3(F_p^n) is unmapped | AC-G-042 | Attack ln p >> n and ln p = o(n) separately. | SP-37; SP-08 |
| E142-G-0884 | medium | open | Tri-colored / three-set removal in Z/NZ not studied (possible opposite phenomenon) | AC-G-050 | Search arithmetic removal in cyclic groups (Green; Kral-Serra-Vena). |  |
| E142-G-0885 | medium | open | Random and sparse analogues only partly seen | AC-G-051 | Survey sparse/random-host versions. | SP-42 |
| E142-G-0886 | medium | open | No-three-in-line problem (Guy-Kelly constant pi/sqrt 3) not fetched | AC-G-052 | Fetch Guy-Kelly and later work. |  |
| E142-G-0887 | medium | open | Line-free sets in F_p^n and the DHJ connection not read | AC-G-053 | Read both. |  |
| E142-G-0888 | medium | open | Peluse-Prendiville-Shao (multidimensional nonlinear Roth; popular differences) seen only in a snippet | AC-G-054 | Read the paper. |  |
| E142-G-0889 | medium | open | Erdos-problems neighbourhood (#139, #140, #30, sum-free and Sarkozy entries) not mapped here | AC-G-055 | Human fetch of the pages; cross-link cluster on sources. |  |
| E142-G-0890 | medium | open | Items still unverified after the V_analogues pass | AC-G-060 | Check each against the primary text. |  |
| E142-G-0891 | medium | open | Resolution limit and portal consequences (a)-(f) have no source or write-up | AC-G-066 | Write each derivation out and have it refereed; (a) is confirmed (V_connections V28). | SP-53 |
| E142-G-0892 | medium | open | Any 2024-2026 improvement of Fox's tower height for triangle removal? | AC-G-069 | Search 2025-2026 removal-lemma literature. |  |
| E142-G-0893 | medium | open | Ruzsa-Szemeredi 1978 and Fischer et al. 2002 not read | AC-G-070 | Read both. |  |
| E142-G-0894 | medium | open | No property-testing theorem derived from Kelley-Meka found | AC-G-072 | Search property-testing literature 2023-2026 for KM-based results. |  |
| E142-G-0895 | medium | open | Alon 2002 lower-bound form seen only secondhand | AC-G-073 | Read Alon, Random Structures Algorithms 21 (2002). |  |
| E142-G-0896 | medium | open | CFL 1983 equivalence constants not verified from a clean primary copy | AC-G-074 | Read the CFL STOC 1983 paper. |  |
| E142-G-0897 | medium | open | k >= 5-party NOF lower bounds beyond hypergraph-removal strength: none found | AC-G-076 | Search NOF literature. |  |
| E142-G-0898 | medium | open | OpenAI omega manuscripts, Dogan et al. and the Lean repositories not read | AC-G-078 | Full-text search of the OpenAI manuscripts for 'progression'. |  |
| E142-G-0899 | medium | open | No paper quantifies how the base size of explicit algorithms depends on Behrend's constant | AC-G-080 | Search fast-matrix-multiplication papers with explicit base sizes. |  |
| E142-G-0900 | medium | open | Kelley-Meka's and Bloom-Sisask's own vdW corollaries not read | AC-G-081 | Read the corollary sections. |  |
| E142-G-0901 | medium | open | W(4,r) <= exp(r^C) from Green-Tao is 07's derivation with no source | AC-G-084 | Write out or find a source. |  |
| E142-G-0902 | medium | open | No Kelley-Meka transference to the primes found | AC-G-085 | Read Shao arXiv:2611.29676 and 2611.23488; search for KM-based primes results. |  |
| E142-G-0903 | medium | open | Shao's 'Gowers-uniform sets with few APs' read only at abstract level | AC-G-087 | Read the paper for transference limits. |  |
| E142-G-0904 | medium | open | No literature on quantitative multiple-recurrence time tied to r_k | AC-G-088 | Search ergodic literature for quantitative recurrence-time functions. |  |
| E142-G-0905 | medium | open | Fox-Pham popular differences in F_p^n seen only via Wikipedia | AC-G-089 | Read the paper. |  |
| E142-G-0906 | medium | open | Spherical codes / kissing numbers versus Behrend: no source | AC-G-090 | Search for links between Behrend sets and spherical codes. |  |
| E142-G-0907 | medium | open | No general optimality theorem for Behrend-type constructions | AC-G-091, LO-G-012 | Pursue the convexity wall and torus-slice wall as theorems for precise classes. \\|\\| LO-G-012: Turn the slice-measure estimate into a proof (SP-19) and attempt the convexity wall for quadratic potentia… | SP-19; SP-20 |
| E142-G-0908 | medium | open | Lattice-point counting on spheres as a route to sharper Behrend constants not investigated | AC-G-092 | Belongs to the construction cluster (SP-20 sources: Andrews; Barany-Larman). | SP-20 |
| E142-G-0909 | medium | open | No theorem links integer r_3 to coding bounds (Lee metric, spherical codes) | AC-G-093 | Search coding-theory literature. |  |
| E142-G-0910 | medium | open | 3SUM-based hardness portal and 3-AP detection must be revisited | AC-G-094 | Re-assess the fine-grained portal after AV26 is refereed. |  |
| E142-G-0911 | medium | open | Do Kelley-Meka improvements improve combinatorial BMM? | AC-G-095 | Read arXiv:2611.06717. |  |
| E142-G-0912 | medium | open | No literature on the communication twin of the ratio question | AC-G-099 | Search NOF k vs k+1 party separations. |  |
| E142-G-0913 | medium | open | Slice rank of the midpoint tensor C_M over Z_M (prime M) not verified | AC-G-100 | Compute or find the slice rank of C_M over F_p and over C. |  |
| E142-G-0914 | medium | open | Supersaturation c(eps) for 3-APs in Z_N: no source gives two-sided bounds explicitly | AC-G-101 | Derive explicit Varnavides constants. | SP-41 |
| E142-G-0915 | medium | open | Five V_connections rows rest on a single tool summary | AC-G-107 | Re-check against the PDFs before quoting exact symbols (V29 is settled by C3). |  |
| E142-G-0916 | medium | open | Peluse's newer surveys (Bourbaki expose; arXiv:2509.22962) unused | AC-G-111, SC-G-092, SY-G-034 | Read both for 06's map. \\|\\| SC-G-092: Read both surveys. \\|\\| SY-G-034: A human reads the published text |  |
| E142-G-0917 | medium | open | No joint analysis of #142 with #201, #1178 and #1186 | AC-G-114, SC-G-068 | Flag-algebra SDP for #1186; G_3 table for #201. \\|\\| SC-G-068: Compute G_3(N) for small N; SDP for delta_4. | SP-44 |
| E142-G-0918 | medium | open | Protocol portal (NOF protocols as constructions) is an idea only | AC-G-115, LO-G-108 | Build the protocol-construction dictionary; reproduce Behrend from a known protocol. \\|\\| LO-G-108: See 91 SP-40. | SP-40 |
| E142-G-0919 | medium | open | Ratio question in F_p^n: derived claims unchecked | AC-G-118 | Check the Elsholtz-Klahn-Lipnik hypotheses; non-Claude lane to referee (a) and (b). | SP-36 |
| E142-G-0920 | medium | open | Final 2009 poll results unread | BG-G-001 | A human or vision read of the 'roth-poll' image in 'Pushing Behrend Around II'; record counts with date. | SP-52 |
| E142-G-0921 | medium | open | 2026 belief data missing from 08b | BG-G-004 | Merge these into the belief table (done in the BG digest); a human should read Bloom's post (robots.txt). | SP-52; SP-56 |
| E142-G-0922 | medium | open | Why the exposition's exponent changed from 1/11 to 1/12 | BG-G-007 | Compare the v1 and v3 texts for the changed lemma; any question to the authors is user-only outreach. |  |
| E142-G-0923 | medium | open | Peluse and Wolf surveys unread | BG-G-009 | Read the three surveys for statements on model transfer and beliefs. | SP-39 |
| E142-G-0924 | medium | open | Positional-game literature thin | BG-G-012 | Compute Avoider-Enforcer 3-AP thresholds for small N with an exact solver (as done here for Maker-Breaker); read Beck's book chapters on AP games. |  |
| E142-G-0925 | medium | open | GHZ link and RTTV min-max wording | BG-G-013 | Read arXiv:2211.13741 and the RTTV introduction. |  |
| E142-G-0926 | medium | open | Alon 2002 property-testing claim from memory | BG-G-014, BG-G-070 | Open the primary paper. \\|\\| BG-G-070: Open the paper. |  |
| E142-G-0927 | medium | open | Prize facts unknown to 08b | BG-G-015 | A human reads Er97c and Va99 §1.27 from licensed copies. |  |
| E142-G-0928 | medium | open | No explicit-constant upper bounds | BG-G-016, CO-G-083, IU-G-013, ML-G-020, SC-G-112, UP-G-007, XG1-G-030, XG2-G-005, XG2-G-020 | Bookkeep Kelley-Meka, Bloom-Sisask and Raghavan lemma by lemma. \\|\\| CO-G-083: Lemma-by-lemma bookkeeping (SP-29). \\|\\| IU-G-013: Extract explicit constants (a long bookkeeping task; LeanAPAP's 2^148 sug… | SP-29; SP-05 |
| E142-G-0929 | medium | open | Proof complexity of exact values | BG-G-019, BG-G-077, CO-G-022 | Literature search, then measure DRAT/LRAT certificate sizes for r_3(N) <= v. \\|\\| BG-G-077: See the proof-complexity gap. \\|\\| CO-G-022: Measure DRAT/LRAT sizes for N <= 211 and fit a growth law; search… | SP-30 |
| E142-G-0930 | medium | open | H3 (no exponent) cannot be excluded by known inequalities | BG-G-021 | Find an AP-specific near-lossless gluing inequality, or a counter-model consistent with all known facts. | SP-33; SP-34; SP-48; SP-56 |
| E142-G-0931 | medium | open | Is Rankin sharp? (k >= 4 belief question) | BG-G-022 | Collect expert statements on Rankin-sharpness; relate to the ratio question. | SP-50; SP-55; SP-22 |
| E142-G-0932 | medium | open | Popular coverage of EHPS and Raghavan not searched | BG-G-023 | Search science-news outlets for 2024-2026 coverage. |  |
| E142-G-0933 | medium | open | Random-greedy process sizes unverified (08b) | BG-G-025 | Simulate to larger N; locate a Bennett-Bohman-type theorem for bounded-codegree 3-graphs. |  |
| E142-G-0934 | medium | open | Primary Beck 1981 text and Thompson critique unread | BG-G-027 | Read the primary texts. |  |
| E142-G-0935 | medium | open | Best lower bounds for 10^3 <= N <= 10^18 unchecked (08b) | BG-G-028 | Tabulate the best certified construction per decade across all families, with conventions. | SP-15 |
| E142-G-0936 | medium | open | Tao's Mathstodon post seen only via Reddit | BG-G-029 | Read the primary post. |  |
| E142-G-0937 | medium | open | Ergezer's computation (cs.LO) unread here | BG-G-030 | Covered by the computation cluster; see C15. | SP-17 |
| E142-G-0938 | medium | open | Older statements recalled from memory (12) | BG-G-033 | Read KSS 1975 and Semchankau for the exact inequality. |  |
| E142-G-0939 | medium | open | Many classical results cited from memory (12) | BG-G-034 | Open each primary source before any of these carries weight. | SP-42 |
| E142-G-0940 | medium | open | Convexity wall is incomplete | BG-G-037 | Define the class; prove the barrier first for quadratic potentials. | SP-20 |
| E142-G-0941 | medium | open | Sparse and prime hosts | BG-G-040 | Literature check (containers, Schacht), then numerics. | SP-42 |
| E142-G-0942 | medium | open | Unread leads from 12 | BG-G-041, BG-G-103 | Open each abstract and record what it proves. \\|\\| BG-G-103: Open each abstract. | SP-24; SP-55 |
| E142-G-0943 | medium | open | AI activity on r_3 unchecked by 12 | BG-G-042 | Check the full AlphaEvolve problem list and 2026 AI claims (other clusters). | SP-18 |
| E142-G-0944 | medium | open | None of 12's tests were run | BG-G-046 | Run one test per attractor first (12 Q5), starting with I-06/I-50, I-15, I-14 and I-36. | SP-18; SP-54; SP-25 |
| E142-G-0945 | medium | open | Hametner-Solymosi body unread | BG-G-047 | Read arXiv:2609.13972 beyond the abstract. | SP-40 |
| E142-G-0946 | medium | open | Unread side leads in 12 | BG-G-048 | Read as needed; none is load-bearing in this cluster. |  |
| E142-G-0947 | medium | open | Dense-end second-order question | BG-G-051 | Literature search on hitting sets for long APs. | SP-25; SP-26 |
| E142-G-0948 | medium | open | Diagonal-model theorem not checked against the literature | BG-G-052 | Search Ellenberg-Gijswijt follow-ups, slice-rank papers and papers citing EHPS. | SP-08 |
| E142-G-0949 | medium | open | Warren Smith's retracted 2010 Behrend improvement | BG-G-063 | Read the 2010 comments and record the claim and the retraction. |  |
| E142-G-0950 | medium | open | OpenAI family 159 absent from 08b | BG-G-064 | Add a dated, labelled line to the belief and frontier tables (done in the BG digest). | SP-49; SP-50 |
| E142-G-0951 | medium | open | Unverified: JLLOS ECCC remark (C27) | BG-G-066 | Open the ECCC version. |  |
| E142-G-0952 | medium | open | Unverified: finer biased van der Waerden bounds (C40) | BG-G-067 | Re-fetch the PDF. |  |
| E142-G-0953 | medium | open | Unverified: Hefetz-Krivelevich-Szabo Avoider-Enforcer pathologies (C42) | BG-G-068 | Open the paper. |  |
| E142-G-0954 | medium | open | Unverified: RTTV min-max wording (C47) | BG-G-069 | Read the full RTTV proof section. |  |
| E142-G-0955 | medium | open | Unverified: Kleinberg-Raghavan, Hong-Page, Thompson (C51) | BG-G-071 | Open the three papers. |  |
| E142-G-0956 | medium | open | Unverified: Beck 1994 (C52) | BG-G-072 | Open the paper. |  |
| E142-G-0957 | medium | open | Unverified: citation-count snapshot (C53) | BG-G-073 | Cite counts with source and date only. |  |
| E142-G-0958 | medium | open | Unverified: GEWU AI digest (C54) | BG-G-074 | Open the page; quote-check. |  |
| E142-G-0959 | medium | open | Unverified: Lovett MIT seminar abstract (C56) | BG-G-075 | Open the abstract. |  |
| E142-G-0960 | medium | open | No formal game theory or complexity arguments in 12 | BG-G-096 | A formal model of the prize, swarm and benchmark incentives. |  |
| E142-G-0961 | medium | open | Unverified: JLLOS ingredients (U02) | BG-G-097 | Read the method section. |  |
| E142-G-0962 | medium | open | Unverified: Fox-Hunter interval lemma (U03) | BG-G-098 | Read the paper. | SP-25 |
| E142-G-0963 | medium | open | Unverified: AlphaEvolve problem list (U04) | BG-G-099 | Check the full list. |  |
| E142-G-0964 | medium | open | Unverified: Kelley-Meka min-entropy slides (U05) | BG-G-100 | Open the slides. |  |
| E142-G-0965 | medium | open | Unverified: Stanley-sequence bounds and Lindhurst (U07) | BG-G-102 | Open arXiv 1408.1940, 1408.4710, 1502.06013. |  |
| E142-G-0966 | medium | open | Unverified: Komlos-Sulyok-Szemeredi and Semchankau (U11) | BG-G-106, SC-G-041 | Read both. \\|\\| SC-G-041: Read Semchankau (arXiv:2010.04490) and KSS. | SP-44 |
| E142-G-0967 | medium | open | Unverified: Keleti, Laba-Pramanik, Fraser-Shmerkin-Yavicoli (U12) | BG-G-107 | Open the papers before using I-26. |  |
| E142-G-0968 | medium | open | Abduction thin and single-sourced | BG-G-120, SY-G-009 | An independent lane writes an inference-to-best-explanation section from the corrected partition. \\|\\| SY-G-009: A non-Claude lane builds the credence partition with a stated prior and an evidence-inde… | SP-52 |
| E142-G-0969 | medium | open | No value-of-information analysis | BG-G-126, SY-G-031 | Rank the 91 sub-problems by expected information about theta_3 and the ratio question. \\|\\| SY-G-031: A non-Claude lane builds a VOI model with a stated prior | SP-52 |
| E142-G-0970 | medium | open | Nobody searched inside the valley | BG-G-127 | An evolutionary or program search over non-convex, carry-exploiting families with certified 3-AP-freeness (weak evidence only, I-17). | SP-54 |
| E142-G-0971 | medium | open | Ideas in 12 with no sub-problem entry | BG-G-130 | Keep them as open leads; add SP entries for any with a falsifiable checkpoint. |  |
| E142-G-0972 | medium | open | Doubling literature for progression-free sets unread | BG-G-132 | Read the primary papers; restate I-42 against known lower bounds in terms of \\|A\\|. | SP-24; SP-51 |
| E142-G-0973 | medium | open | Kiral's note postdates 08b's hypothesis H5 | BG-G-133 | Check Kiral's argument (non-Claude lane) and Raghavan's Thm 4.9 hypothesis. | SP-14 |
| E142-G-0974 | medium | open | Corners constant 1.288 without a source here | BG-G-135 | Locate the source of 1.288 (possibly a later corner construction) and add a claims row. | SP-40 |
| E142-G-0975 | medium | open | A construction passing a method wall (Krachun 2026) | BG-G-136, LO-G-086 | Read the paper; add to the walls discussion. \\|\\| LO-G-086: Read the full paper. | SP-19; SP-54 |
| E142-G-0976 | medium | open | Relaxed-reducibility blocks lie outside the walls | BG-G-137 | Search relaxed blocks numerically; extend the wall argument or show it fails. | SP-18; SP-19 |
| E142-G-0977 | medium | open | Maker-Breaker k = 4, 5 and Avoider-Enforcer thresholds | BG-G-138 | Exact solver with symmetry reduction for k = 4; Avoider-Enforcer 3-AP thresholds for small N and biases. |  |
| E142-G-0978 | medium | open | Unchecked 12 claims on L^2 bounds and increment monoculture | BG-G-145 | Check the primary papers. |  |
| E142-G-0979 | medium | open | C1 left part of each b-file range unrecomputed | CO-G-003 | Recompute with a smarter algorithm (two-ended search, DP interval bounds, meet-in-the-middle over near-extremal halves); run k = 6 directly with rk_exact.c. | SP-09 |
| E142-G-0980 | medium | open | Maximum-set counts beyond N = 140, including the 174-193 plateau, are unknown | CO-G-005 | Count with #SAT/BDDs to N = 160, then the 174-193 plateau. | SP-24 |
| E142-G-0981 | medium | open | Cariboni's companion files were not fetched | CO-G-006 | Fetch both companion files (public text) and re-validate every set; compare with C1 count mode. | SP-24 |
| E142-G-0982 | medium | open | Ergezer's Zenodo artifacts (~108 GB) were never downloaded or replayed | CO-G-009 | With user approval: fetch the 42 MB core and verification summary first, then replay the 18 DRAT/LRAT proofs in a sandbox with drat-trim and cake_lpr. | SP-17 |
| E142-G-0983 | medium | open | Ergezer used contiguous windows only; AP-indexed windows, multi-window partitions and witness ensembles untried | CO-G-010 | Run CDCL with totalizer-encoded AP-indexed windows on T1c; record the outcome even if negative. | SP-16; SP-17 |
| E142-G-0984 | medium | open | A003004 a(116) = 68 awaits OEIS approval | CO-G-011, UP-G-089 | Re-check the OEIS draft status before the report is released; certify r_5(115) = 67. \\|\\| UP-G-089: Re-check OEIS; certified recomputation. | SP-09 |
| E142-G-0985 | medium | open | Unpublished search programs behind the A065825 records | CO-G-013 | Ask the community (human outreach) for code or logs; otherwise recompute with certificates. | SP-09 |
| E142-G-0986 | medium | open | Szekeres-type questions open at n = 6 | CO-G-016 | Heuristic search for a 65-element 3-AP-free subset of [1,365] (and a 257-element 5-AP-free subset of [1,469]); a hit is a cheap decisive certificate. | SP-10 |
| E142-G-0987 | medium | open | Doubling-minimum pattern at 2*T_n rests on three data points | CO-G-018, SC-G-065 | Search [1,244] for a 48-element 3-AP-free set; certify 'none' only with a SAT proof. \\|\\| SC-G-065: Search [244] for a 48-element 3-AP-free set. | SP-11 |
| E142-G-0988 | medium | open | No OEIS entries for k >= 4 variants; counts of maximum 4-AP- and 5-AP-free sets unchecked | CO-G-019 | Search OEIS by values; only then call the counts new; consider an OEIS submission by a human. | SP-24 |
| E142-G-0989 | medium | open | No public certified registry for exact r_k(N) values | CO-G-021 | Consider (human decision) a certificate-backed registry submission once SP-09 produces certificates. | SP-09 |
| E142-G-0990 | medium | open | Knuth TAOCP 4 Fascicle 6 Problem 31 and SAT benchmarks from 3-AP-free problems not examined | CO-G-023 | Human access to the book; search SAT-competition benchmark lists. | SP-30 |
| E142-G-0991 | medium | open | Unread primary sources on early exact computations | CO-G-024 | Fetch the open-access ones (EJC, Math. Comp. via DOI, OEIS scans) and record the computed ranges. | SP-27 |
| E142-G-0992 | medium | open | Ahmed-Dybizbanski-Snevily (2013) not checked | CO-G-025 | Read the paper; tabulate r_k(N) for N <= 4k, k <= 20 as ground truth. | SP-27 |
| E142-G-0993 | medium | open | Constructions not implemented in C1 | CO-G-034 | Implement Elkin and EHPS faithfully and re-measure the crossover with all families under one count convention. | SP-15; SP-18; SP-22 |
| E142-G-0994 | medium | open | C1 literature constants were taken from memory | CO-G-036 | Re-read each source and pin versions (cross-cutting C1, C2, C13 cover some). | SP-29 |
| E142-G-0995 | medium | open | '(ln N)^(1/6) hypothetical' row and the Kiral claim were not checked in C1 | CO-G-040 | Leave to the k=3-upper cluster (SP-14). | SP-14 |
| E142-G-0996 | medium | open | Entropy side not computed | CO-G-041 | Compute log2 I_3(N)/r_3(N) from the A051013 b-file (to N = 80) and A003002. | SP-43 |
| E142-G-0997 | medium | open | PoC <= Delta is unproven and tested on only 9 informative rows | CO-G-052 | Extend the half-extension experiment to 2m ~ 60-80 with a C solver, with unequal splits and s*(m); seek a proof by an exchange argument. | SP-13 |
| E142-G-0998 | medium | open | Half-extension scope is tiny and uses equal splits only | CO-G-053 | Use rk_exact.c as the engine for larger m and unequal splits. | SP-13; SP-24 |
| E142-G-0999 | medium | open | Doubling defect beyond the computed range is uncontrolled | CO-G-054 | Leave to the asymptotic-existence cluster (SP-33, SP-34, SP-48). | SP-33; SP-34 |
| E142-G-1000 | medium | open | Minimal automaton of the window language not computed | CO-G-056 | Compute minimal-DFA state counts for D <= 13 and compare with I_k((k-1)D). | SP-13 |
| E142-G-1001 | medium | open | Raff-Zeilberger literature items partly unchecked | CO-G-057 | Render the thesis page (human or PDF tool); run the Maple package if available. |  |
| E142-G-1002 | medium | open | Orbit classification for 14 of 24 cases is single-implementation | CO-G-068 | Run the independent DP-potential SCC method on the remaining 14 cases. | SP-13 |
| E142-G-1003 | medium | open | No follow-up literature on bounded-difference AP-free densities checked beyond one search | CO-G-069 | Search zbMATH/MathSciNet and citation graphs of arXiv:0907.2831. | SP-13 |
| E142-G-1004 | medium | open | No OEIS entry found for I_5(n) | CO-G-070 | Search OEIS by the first 12 values; consider a human submission. | SP-43 |
| E142-G-1005 | medium | open | Parts of the Codex corpus were not audited in depth | CO-G-073 | Covered partly by the X_* readers; a figure check of half-extension.png remains. |  |
| E142-G-1006 | medium | open | AI-search coverage incomplete | CO-G-079 | Targeted full-text scans of arXiv:2506.13131 and its repository, arXiv:2411.00566 and arXiv:2605.22763's OEIS list. |  |
| E142-G-1007 | medium | open | Inaccessible Hugging Face certificate dataset | CO-G-081 | A human with access may inspect it; treat as no evidence either way. |  |
| E142-G-1008 | medium | open | No rigorous framework links finite exact data to second-order asymptotics | CO-G-082 | Quantify discrimination thresholds from explicit constructions and explicit upper bounds once constants are explicit. | SP-15; SP-16 |
| E142-G-1009 | medium | open | Cyclic analogue coverage thin | CO-G-085 | Extend A341584 beyond 80 with the 05 cyclic search; compute cyclic r_4 for small n. | SP-32 |
| E142-G-1010 | medium | open | Cap-set computational sources not read | CO-G-086 | Read the open-access ones when the cap-set portal is revisited. | SP-12 |
| E142-G-1011 | medium | open | Exact beta_3 at cutoff 27 open | DL-G-004, XCA-G-086 | Certify the exact value or a narrower interval; replay the two-gap potential independently. \\|\\| XCA-G-086: Certify the exact value; replay the two-gap potential. | SP-13 |
| E142-G-1012 | medium | open | QuantitativeDensityTheorem has no comparator challenge; logarithmic is outside the replayed closure | FA-G-004, FV-G-009 | Write a Mathlib-only Comparator challenge for QuantitativeDensityTheorem and run it (SP-03 step 5). \\|\\| FV-G-009: Write the two challenges of 25 §6 step 3 and run them in a sandbox | SP-03 |
| E142-G-1013 | medium | open | No version-aligned bridge extremalNumber = maxCard (k >= 2) to variants.lower | FA-G-006, FV-G-002, KR-G-135, XOO-G-006 | SP-02: import only the statement of QuantitativeDensityBound into FC's toolchain as a hypothesis, prove the agreement lemma for k >= 2 and the asymptotic lemma; ask the user whether the Astra scratch… | SP-02 |
| E142-G-1014 | medium | open | No Lean proof of #3(k) implies variants.lower by dyadic gluing | FA-G-007 | SP-01 with a different model family reviewing the informal proof first. | SP-01 |
| E142-G-1015 | medium | open | No non-vacuous formal variants of #142 | FA-G-009, FV-G-006, ML-G-010 | SP-04 kit with witness pairs for non-vacuity; outreach only by the user. \\|\\| FV-G-006: The user decides whether to propose FV142Variants statements upstream \\|\\| ML-G-010: Draft Lean statements with wit… | SP-04; SP-07 |
| E142-G-1016 | medium | open | The [Er80] ratio question is not formalized anywhere | FA-G-012, KR-G-036, XOO-G-010 | SP-04 (c); track #8740. \\|\\| KR-G-036: Draft a non-vacuous Lean statement (user decides on any PR). \\|\\| XOO-G-010: Await #8740; Opus142Variants.RatioQuestion is a candidate. | SP-04; SP-05 |
| E142-G-1017 | medium | open | No formal upper bound for any k in 142.lean; Kelley–Meka not formal | FA-G-013 | SP-45 status audit then completion; SP-29 explicit constants. | SP-45; SP-29 |
| E142-G-1018 | medium | open | No formal Rankin/O'Bryant lower bound for k >= 4 | FA-G-014, KR-G-094 | SP-31: formalize Rankin's iteration generically. \\|\\| KR-G-094: Formalise O'Bryant's construction. | SP-31 |
| E142-G-1019 | medium | open | apap finite-field theorem's axiom status unknown | FA-G-015 | #print axioms ff in the apap environment (sandbox, user approval). | SP-45 |
| E142-G-1020 | medium | open | plby Szemerédi and #140 proofs unbuilt by us | FA-G-016 | Replay plby's Comparator challenge in a sandbox. |  |
| E142-G-1021 | medium | open | No explicit constants and no uniformity in k | FA-G-024 | Extract explicit ε_3 and ε_4 (SP-49); explicit KM/BS/Raghavan constants (SP-29). | SP-49; SP-29 |
| E142-G-1022 | medium | open | Provenance of family 159 incomplete | FA-G-028 | None available without OpenAI disclosure. |  |
| E142-G-1023 | medium | open | No family-specific expert comments found | FA-G-029 | R6 brief: Zulip archive, Mathstodon (human access where login is needed). |  |
| E142-G-1024 | medium | open | Companion papers unopened | FA-G-032 | Read family 160's Theorem 7.2. |  |
| E142-G-1025 | medium | open | erdosproblems.com FAQ and pre-freeze forum AI rules unread | FA-G-060, KR-G-072 | Human fetch. \\|\\| KR-G-072: Human fetch (robots.txt). |  |
| E142-G-1026 | medium | open | Why Zach Hunter is thanked on /142 | FA-G-063 | Human reading of the page history or a question to the site (user). |  |
| E142-G-1027 | medium | open | AI trackers for #142 unread | FA-G-064 | Human or browser read. |  |
| E142-G-1028 | medium | open | Lean Zulip 'Formal Conjecture AI Audits' thread unread | FA-G-065 | Human read of the Zulip archive. |  |
| E142-G-1029 | medium | open | Palomar registry entries for #3, #139, #140 unchecked | FA-G-067 | Human browser check of palomar-registry.org. |  |
| E142-G-1030 | medium | open | Who or what AItoBit and wilsonwu-ai are | FA-G-068 | None needed unless their work is relied on. |  |
| E142-G-1031 | medium | open | Is #142 among the 68 FrontierMath Erdős problems? | FA-G-069 | Read arXiv:2609.25050's problem list. |  |
| E142-G-1032 | medium | open | AlphaEvolve's 67 problems not checked for AP-free sets | FA-G-070 | Scan arXiv:2511.02864's problem list. |  |
| E142-G-1033 | medium | open | Autoformalization mistranslation paper and Alexeev's Xena post unread | FA-G-071 | Read both for lesson 4 (separate statement and proof authors). |  |
| E142-G-1034 | medium | open | No error-rate study of AI-generated formal statements; no per-lane error rate | FA-G-072 | Use the ledger tallies per lane as a first estimate. |  |
| E142-G-1035 | medium | open | Remark D.8 not verified against the LaTeX | FA-G-094 | Grep build/ for Remark D.8. |  |
| E142-G-1036 | medium | open | Which OpenAI family Costa 2609.06303 uses | FA-G-095, UP-G-090 | Read Costa's paper. \\|\\| UP-G-090: Read the paper. |  |
| E142-G-1037 | medium | open | No citation tracking for family 159 | FA-G-096 | Periodic full-text search. |  |
| E142-G-1038 | medium | open | Basis of /3's 'now known for all k >= 3' unconfirmed | FA-G-099 | Human fetch of /140 and /history/3. |  |
| E142-G-1039 | medium | open | README's planned AlphaProof misformalization checks not visible | FA-G-101 | None needed; cite as plan, not practice. |  |
| E142-G-1040 | medium | open | Other lanes' formal artifacts unaudited by this team | FA-G-105 | Replay in a sandbox with user approval (R6). |  |
| E142-G-1041 | medium | open | Known-result theorems in FV142Variants are sorry | FV-G-008 | Prove the Behrend halves after FV-G-023; the Kelley–Meka halves need LeanAPAP | SP-07 |
| E142-G-1042 | medium | open | OpenAI's logarithmic lemma is outside the Comparator closure | FV-G-016 | Include it in a QDT challenge (FV-G-009) | SP-03 |
| E142-G-1043 | medium | open | Raghavan v3 Theorem 1.4 enters only as a hypothesis | FV-G-018 | Track refereeing; keep the window conditional |  |
| E142-G-1044 | medium | open | ε-form windows versus Filter.liminf and limsup | FV-G-020 | Prove the equivalence under IsBoundedUnder hypotheses | SP-04 |
| E142-G-1045 | medium | open | No Hardy-field negation and no joint (k, N) variant | FV-G-021 | Fix an explicit class first (trap T-24) before drafting | SP-04; SP-56 |
| E142-G-1046 | medium | open | No bridge rothNumberNat N = maxCard 3 N | FV-G-023 | Prove it from addRothNumber_Ico and ThreeAPFree ⇔ IsAPOfLengthFree _ 3 on ℕ | SP-07 |
| E142-G-1047 | medium | open | [Er81] polylog statement and the upper-bound TODO are absent from 142.lean | FV-G-024 | Draft as a formal-conjectures variant if the user wants | SP-04 |
| E142-G-1048 | medium | open | formal-conjectures' toolchain predates lake check and lake comparator | FV-G-025 | Track FC's toolchain bumps | SP-03 |
| E142-G-1049 | medium | open | The converse half of the dyadic criterion is not formalized in FC's vocabulary | FV-G-028 | Formalize by dyadic translation | SP-01 |
| E142-G-1050 | medium | open | Strjker v2 Lean not replayed; no CI | IL-G-003 | Independent replay of ee2f77f4 (Lean 4.33.1, Mathlib 0df444a) and a statement audit against statements.expected. | SP-18 |
| E142-G-1051 | medium | open | 555tery block's best constant unproved | IL-G-008 | Refine the inner-rectangle certificate in a fork, or write the EHPS-style deduction for bounded-potential blocks. | SP-18 |
| E142-G-1052 | medium | open | Citation lists incomplete | IL-G-010 | Retry later, or use OpenAlex or Crossref citation data. |  |
| E142-G-1053 | medium | open | No specialist confirmation of novelty | IL-G-012 | A user-written enquiry to specialists (five-sentence protocol). |  |
| E142-G-1054 | medium | open | 2-D capacity window not updated | IL-G-014 | State the window conditionally in the report. | SP-18 |
| E142-G-1055 | medium | open | CI logs not read | IL-G-018 | Read the erdos142-audit artifact (axiom and paranoid logs) with authorised access. |  |
| E142-G-1056 | medium | open | Was the mod-8 shell gain known to Elsholtz-Pach? | IL-G-020 | Ask specialists; check EP's journal version. | SP-15 |
| E142-G-1057 | medium | open | D_2(7), D_2(8), D_2(9) not exact | IL-G-022 | Symmetry-reduced SAT/CP to close D_2(7..9). | SP-19 |
| E142-G-1058 | medium | open | RESULTS_INDEX row C-96 not located | IL-G-026 | Search main and other branches for RESULTS_INDEX.md. |  |
| E142-G-1059 | medium | open | Scripts not in the project | IL-G-029 | Copy the scripts into the project computation folder if the user wants re-runs. |  |
| E142-G-1060 | medium | open | Pollard–Codex: first stage, Campos–Samotij Theorem A and appendix (6) unchecked | IU-G-007, XOO-G-090 | Read MOR §5 and Campos–Samotij arXiv:2408.06617 Theorem A side by side with Pollard–Codex §1 and the appendix. \\|\\| XOO-G-090: Read Campos-Samotij arXiv:2408.06617 Thm A and MOR Thm 5.4. | SP-33; SP-43 |
| E142-G-1061 | medium | open | Pollard–Codex has no independent review | IU-G-008 | Wait for a review or Diderot certificates; recheck the record. | SP-33 |
| E142-G-1062 | medium | open | liminf of the additive gap r_{k+1} − r_k is open | IU-G-017 | A 'no-burst' lemma, or a model sequence obeying all known inequalities with a bounded gap infinitely often. | SP-35 |
| E142-G-1063 | medium | open | The diagonal model's two-sided statement is unpublished, and its constants are far apart | IU-G-019 | A one-page write-up (SP-08); study the joint (p, n) regime (SP-37). | SP-08 |
| E142-G-1064 | medium | open | Schoen–Sisask read only as arXiv v1 | IU-G-022 | Read the published version (paywall-free on Cambridge Core). | SP-14 |
| E142-G-1065 | medium | open | Kıral's Remark 4.7 cites 'the published PDF supplied with this repository' | IU-G-023 | Ask the compiler which repository is meant (the user writes any outreach). |  |
| E142-G-1066 | medium | open | Barrier statements not reconciled | IU-G-026 | Read Green–Sawhney arXiv:2411.17448v2 §9 next to ENT's Improvements paragraph. |  |
| E142-G-1067 | medium | open | The Hardy-field principle cited from a search hit | IU-G-027 | Read Rosenlicht 1987, or BGT's discussion of Hardy fields. | SP-48 |
| E142-G-1068 | medium | open | Explicitness of Green-Tao's c (k = 4) and LSS's c_k not checked | KR-G-002 | Read the bodies; record c and c_k or 'not explicit'. | SP-29 |
| E142-G-1069 | medium | open | Journal status of Łaba-Lacey (math/0108155) not established | KR-G-005 | Search MathSciNet/zbMATH or the authors' pages. |  |
| E142-G-1070 | medium | open | No quantitative statement extracted from the LSS inverse theorem | KR-G-007 | Read 2402.17994 main theorem statements. |  |
| E142-G-1071 | medium | open | Whether Manners' bounds were ever fed into an r_k bound | KR-G-008 | Citation search on arXiv 1811.00718. |  |
| E142-G-1072 | medium | open | Quantitative U^4 inverse theorems in finite fields not checked | KR-G-009 | Cross-cluster (analogues). | SP-39 |
| E142-G-1073 | medium | open | No accepted conjecture for alpha_k | KR-G-010, XG1-G-013, XG2-G-023 | Literature and expert-opinion search (surveys, talks). \\|\\| XG1-G-013: label speculation; it is T-constant, not #142 \\|\\| XG2-G-023: Model next: state O-C1. | SP-52; SP-49 |
| E142-G-1074 | medium | open | Exact values for k >= 4 beyond our recomputation rest on OEIS alone | KR-G-019 | Certified recomputation with proof logs. | SP-09 |
| E142-G-1075 | medium | open | Rankin 1961 original not read | KR-G-023 | Read doi:10.1017/S0080454100017726. | SP-31 |
| E142-G-1076 | medium | open | MathSciNet and Google Scholar cited-by lists not searched | KR-G-025 | A human with subscriptions; logged novelty search. | SP-05 |
| E142-G-1077 | medium | open | Higher-degree Behrend analogues for 4-APs: literature never searched | KR-G-026 | Literature search before any compute. | SP-22 |
| E142-G-1078 | medium | open | No search for 4-AP-specific building blocks | KR-G-027 | AI-assisted search with exact verification. | SP-22; SP-36 |
| E142-G-1079 | medium | open | Hunter's (1 - eta) c_k remark and announced paper | KR-G-028, LO-G-008 | Locate the paper or prove the k = 5 case. \\|\\| LO-G-008: Re-check Hunter's arXiv listing and homepage periodically; attempt the k = 5 case (91 SP-21). | SP-21 |
| E142-G-1080 | medium | open | arXiv 2507.05231 (listed as a Hunter source in 90 R4) unchecked | KR-G-029 | Read the abstract. | SP-21 |
| E142-G-1081 | medium | open | liminf r_{k+1}/r_k > 1 unknown for any specified k | KR-G-031 | Attack via uniform doubling (SP-34) or a construction. | SP-34; SP-55 |
| E142-G-1082 | medium | open | F_p^n analogue of the ratio question unexplored | KR-G-035 | Search AG(m,5) for m >= 5; write up 91 SP-36(a). | SP-36 |
| E142-G-1083 | medium | open | Novelty of the telescoping corollary unverified | KR-G-037, ML-G-021 | Logged novelty search including MathSciNet and experts. \\|\\| ML-G-021: Logged novelty search in zbMATH/MathSciNet and papers citing O'Bryant for 'r_k(n)/r_{k+1}(n)' (SP-05 checkpoint 2). | SP-05 |
| E142-G-1084 | medium | open | Bloom-Sisask's announced 5/41 untraced | KR-G-038 | Ask or search for a write-up. | SP-29 |
| E142-G-1085 | medium | open | PRN Proposition 5.1 with Kelley-Meka or Raghavan inputs not checked | KR-G-040 | Read the PDF by eye. |  |
| E142-G-1086 | medium | open | Balogh-Liu-Sharifzadeh Theorem 1.7 not read | KR-G-041 | Read the paper. |  |
| E142-G-1087 | medium | open | Abbott-Liu-Riddell 1974 full text not read | KR-G-043 | Read J. Austral. Math. Soc. 18 (1974) 188-193. | SP-44 |
| E142-G-1088 | medium | open | #1178 portal: upper bound ex_3(n, F_k) <= C n r_{k-3}(n) never searched | KR-G-044 | Literature search on Brown-Erdős-Sós upper bounds. | SP-44 |
| E142-G-1089 | medium | open | #1186 forum thread not read | KR-G-045 | Human fetch (robots.txt). | SP-44 |
| E142-G-1090 | medium | open | Uniformity in k and joint (k, N) regimes | KR-G-047, ML-G-018, XOO-G-027 | Make constants uniform in k; study the threshold k_{1/2}(N). \\|\\| ML-G-018: Map the regime k >> log N (SP-25). \\|\\| XOO-G-027: Partly explored: Fox-Hunter 2026 Cor. 2.1 (V_extra-ratio omissions); 91 SP-2… | SP-25 |
| E142-G-1091 | medium | open | Er97c pp. 50-52 not read in a licensed copy | KR-G-050, FA-G-090, ML-G-040, SC-G-077 | A human reads the 1997 Springer chapter (1st ed. pp. 47-67; 2nd ed. pp. 51-70). \\|\\| FA-G-090: Licensed copy read by a human. \\|\\| ML-G-040: See the sources cluster; record Erdos's exact wording when a l… |  |
| E142-G-1092 | medium | open | Va99 compilers unnamed | KR-G-051 | Conference records. |  |
| E142-G-1093 | medium | open | Erdős-Graham 1980 monograph (ErGr80) not read | KR-G-053 | Library copy. |  |
| E142-G-1094 | medium | open | Er75b pages 299-305 and 309-310 unread | KR-G-054 | Read the text layer and page images. |  |
| E142-G-1095 | medium | open | Date of the 1974 Bordeaux meeting (Er75b) not established | KR-G-056 | Astérisque 24-25 front matter. |  |
| E142-G-1096 | medium | open | Zach Hunter's contribution to #142 undocumented | KR-G-058 | None (may be private). |  |
| E142-G-1097 | medium | open | Creation date and pre-2025-10-20 text of the #142 page unknown | KR-G-059 | Web archive snapshots. |  |
| E142-G-1098 | medium | open | Original Combinatorica print of Er81 not seen | KR-G-060 | Journal PDF. |  |
| E142-G-1099 | medium | open | Er97c second-edition pages and full text around p. 50 not checked | KR-G-061 | Licensed copy. |  |
| E142-G-1100 | medium | open | Behrend 1938, Salem-Spencer 1952, Moser 1953 known only second-hand | KR-G-062 | Read the originals. |  |
| E142-G-1101 | medium | open | Smallest k at which Szekeres's exact conjecture fails unknown | KR-G-063, LO-G-111, SC-G-006 | Search plus SAT certificate. \\|\\| LO-G-111: Cross-link to the exact-values cluster. \\|\\| SC-G-006: Seeded local search and SAT for a 65-element set in [365]; certify Wroblewski's records. | SP-10; SP-11 |
| E142-G-1102 | medium | open | Who first established r_3(41) = 16 correctly | KR-G-064 | Read Sharma 2012 and Wagstaff 1972. |  |
| E142-G-1103 | medium | open | Whether Sharma 2012 knew Erdős had acknowledged the r(20) error in 1957 | KR-G-065 | Read Sharma 2012. |  |
| E142-G-1104 | medium | open | Whether Szekeres published his conjecture himself | KR-G-066 | Search Szekeres's papers. |  |
| E142-G-1105 | medium | open | Erdős's own guess for the true order of magnitude after 1946 | KR-G-067 | Read the remaining Erdős surveys. |  |
| E142-G-1106 | medium | open | Combinatorics Foundation rules on conflicting offers and AI proofs | KR-G-068, SC-G-079 | Ask the foundation (user's decision). \\|\\| SC-G-079: User decision whether to ask the site; the user writes any outreach. |  |
| E142-G-1107 | medium | open | Other sources might give another amount for #142 | KR-G-069 | Read the remaining Erdős surveys. |  |
| E142-G-1108 | medium | open | Leads in 01 not followed | KR-G-073 | Library work. |  |
| E142-G-1109 | medium | open | Whether Mathlib contains the divergence of the prime reciprocals | KR-G-074 | Search Mathlib. |  |
| E142-G-1110 | medium | open | Citation graphs of KM, BS, Raghavan, EHPS and LSS not enumerated | KR-G-092 | Rerun with an API key. | SP-05 |
| E142-G-1111 | medium | open | D1-D4 not formalised | KR-G-093 | Lean statements with the KM/Raghavan bound as hypotheses. | SP-05; SP-06 |
| E142-G-1112 | medium | open | Other Erdős sources for #3 and #139 not read | KR-G-130 | Library work. |  |
| E142-G-1113 | medium | open | Rest of Er61 (pp. 13-34) and Er81 (pp. 5-22) not read | KR-G-131 | Read the scans. |  |
| E142-G-1114 | medium | open | Erdős correspondence about the Er97c $1000 figure | KR-G-132 | None. |  |
| E142-G-1115 | medium | open | Full #139 and #3 forum threads not read | KR-G-133 | Human fetch. |  |
| E142-G-1116 | medium | open | zbMATH full-text review search for 'r_{k+1}' not explored | KR-G-134 | Explore the zbMATH API syntax. |  |
| E142-G-1117 | medium | open | OpenAI paper's further claimed consequences unverified | KR-G-136 | Part of SP-49. | SP-49 |
| E142-G-1118 | medium | open | Salem-Spencer and Behrend PNAS originals not read | LO-G-001 | Read PNAS 28 (1942) 561-563 and 32 (1946) 331-332 (public archives) and quote-check both bounds. |  |
| E142-G-1119 | medium | open | Provenance of Behrend's refined (log N)^(-1/4) factor | LO-G-002 | Same reading as the previous row; record the exact displayed formula. |  |
| E142-G-1120 | medium | open | O'Bryant EJC full text not compared with arXiv v3 | LO-G-005 | Compare EJC 18 (2011) P59 with arXiv v3 Corollary 1. | SP-31 |
| E142-G-1121 | medium | open | Optimal building block unknown | LO-G-006 | Replay 555tery's 2-D block and Strjker's 4-D certificate independently; implement the cell-based continuum LP from 24's leads. | SP-18; SP-19 |
| E142-G-1122 | medium | open | No optimised lower-order factor for EHPS | LO-G-009 | Make the o(1) explicit (Behrend-Elkin first, then EHPS). | SP-23 |
| E142-G-1123 | medium | open | No explicit or nested version of EHPS | LO-G-011 | Glue optimised blocks at doubly exponential scales (91 SP-23). | SP-23; SP-46 |
| E142-G-1124 | medium | open | No structural theorem for near-extremal sets | LO-G-013 | See 91 SP-51. | SP-51 |
| E142-G-1125 | medium | open | No attributed 'exponent 1/2' conjecture, poll or value of c | LO-G-015 | Search surveys and problem lists (Green's 100 problems) for a stated conjecture. | SP-52 |
| E142-G-1126 | medium | open | EHPS-type set never built at a concrete N | LO-G-017 | Exact CRT implementation with an LP-minimal potential ('EHPS at 10^300'). | SP-15; SP-23 |
| E142-G-1127 | medium | open | Other greedy seeds and random greedy not examined | LO-G-018 | Low priority (greedy can be polynomially smaller than the maximum). |  |
| E142-G-1128 | medium | open | Z_N for prime N, [N] versus Z_N exact constants, 2-torsion conventions | LO-G-020, ML-G-017, SC-G-019, XOO-G-028 | See 91 SP-32. \\|\\| ML-G-017: Tabulate r_3(Z/MZ) for M <= 80 and compare with r_3([ceil(M/2)]) by factorization type. \\|\\| SC-G-019: OEIS search by terms; tabulate r_3(Z/MZ) to M = 80 by factorization. \\|\\|… | SP-32 |
| E142-G-1129 | medium | open | [N]^d literature not searched | LO-G-021 | Literature search for r_3([N]^d) and multidimensional Behrend. |  |
| E142-G-1130 | medium | open | EHPS combined with Green's corner ideas | LO-G-022 | Compare EHPS blocks with Green 2021 and Hunter 2025 corner constructions. |  |
| E142-G-1131 | medium | open | Kalai's 2008 post on Elkin not fetched | LO-G-047 | Low priority. |  |
| E142-G-1132 | medium | open | Rankin 1961 and Laba-Lacey 2001 not read | LO-G-048 | Cross-link to the k >= 4 cluster. | SP-31 |
| E142-G-1133 | medium | open | Barrier-search papers not read | LO-G-049 | Read 2609.26619 first. | SP-20 |
| E142-G-1134 | medium | open | Andrews and Barany-Larman theorems not checked | LO-G-050 | Look up the theorems and their n-dependence. | SP-20 |
| E142-G-1135 | medium | open | Elsholtz-Pach 2020 and Elsholtz-Klahn-Lipnik 2023 read only via EHPS/Hunter | LO-G-051 | Read both papers. | SP-36 |
| E142-G-1136 | medium | open | Ellenberg's 2016 blog discussion of the 1/2 barrier not fetched | LO-G-052 | Low priority. |  |
| E142-G-1137 | medium | open | Green's 100 open problems: problem number for the Behrend constant | LO-G-053 | Record the problem number and wording. |  |
| E142-G-1138 | medium | open | Cap-set constructions (FunSearch, AlphaEvolve, Naslund) outside scope | LO-G-054 | Cross-link to the analogues cluster. | SP-12 |
| E142-G-1139 | medium | open | Corner papers not fetched in full | LO-G-055 | Read for exact constants. |  |
| E142-G-1140 | medium | open | Novelty of 24's walls and by-products unverified | LO-G-059 | Literature search (Elsholtz group, Elsholtz-Pach) and expert query (user-written). | SP-19 |
| E142-G-1141 | medium | open | EHPS finite-N estimate is heuristic | LO-G-060 | Exact implementation (previous rows). | SP-15 |
| E142-G-1142 | medium | open | GGK erratum and literature flagging Thm 4.18 | LO-G-062 | Partly fixed: arXiv still shows only v1 (re-checked 2026-11-30); search citing papers for the error. |  |
| E142-G-1143 | medium | open | theta-rigidity for blocks without interior | LO-G-063 | Extend to measurable T or find a counterexample. | SP-19 |
| E142-G-1144 | medium | open | AI-search coverage for EHPS blocks | LO-G-065 | Check the full AlphaEvolve problem list. | SP-18 |
| E142-G-1145 | medium | open | Wall class excludes other selections | LO-G-067 | Extend the class or exhibit an escape. | SP-20; SP-54 |
| E142-G-1146 | medium | open | Earlier first wins not explored | LO-G-070 | Each could lower 51,219 and the permanent-win bounds. | SP-15 |
| E142-G-1147 | medium | open | 4-AP construction computations incomplete | LO-G-073 | Compute exact product counts; implement Rankin k = 4. | SP-22; SP-31 |
| E142-G-1148 | medium | open | Rigorous continuum block search not run | LO-G-074 | Implement at modest resolution. | SP-18 |
| E142-G-1149 | medium | open | F_7, Z_8, Z_9 bounds not cross-checked with experts | LO-G-075 | User-written query to the authors; literature search. |  |
| E142-G-1150 | medium | open | Torus-metric relaxation unexplored | LO-G-076 | Add to the block LPs. | SP-18 |
| E142-G-1151 | medium | open | Hunter's corner-route barrier missing from 03 | LO-G-078 | Add to the barrier discussion. |  |
| E142-G-1152 | medium | open | Cap-set certificates not replayed | LO-G-083, UP-G-094 | Replay from the papers' text with exact arithmetic. \\|\\| UP-G-094: Replay the certificates (SP-12). | SP-12 |
| E142-G-1153 | medium | open | 555tery's block not analysed against 24's walls | LO-G-099 | Map the block into 24's framework. | SP-18; SP-19 |
| E142-G-1154 | medium | open | No asymptotic 4-AP construction beats the inherited r_3 bound | LO-G-105 | See 91 SP-22. | SP-22 |
| E142-G-1155 | medium | open | Density-increment costs on Behrend-type sets never measured | LO-G-106 | See 91 SP-28. | SP-28 |
| E142-G-1156 | medium | open | No formalisation of lower-bound constructions | LO-G-107 | See 91 SP-31. | SP-31 |
| E142-G-1157 | medium | open | Diagonal model and (p, n) regime | LO-G-109 | See 91 SP-08 and SP-37. | SP-08; SP-37 |
| E142-G-1158 | medium | open | Infinite 3-AP-free sets | LO-G-110 | See 91 SP-46. | SP-46 |
| E142-G-1159 | medium | open | Gad-Allah's multi-sphere claims not compared | LO-G-121 | Low priority (C unchanged). |  |
| E142-G-1160 | medium | open | No bridge lemmas between the three r_k definitions | ML-G-012 | Prove extremalNumber k N = maxCard k N for k >= 2 and rothNumberNat N = maxCard 3 N in one toolchain. | SP-02 |
| E142-G-1161 | medium | open | Literature on 'what counts as an asymptotic formula' for extremal functions not found | ML-G-022 | Search transseries/o-minimality and philosophy-of-mathematics literature for 'explicit asymptotic' notions. | SP-04; SP-56 |
| E142-G-1162 | medium | open | No literature on the computational complexity of the sequence r_k(N) | ML-G-023 | Search complexity literature for sparse/tally formulations of extremal combinatorics sequences. | SP-30 |
| E142-G-1163 | medium | open | Reverse mathematics of Szemeredi undocumented after 1999 | ML-G-024 | Search reverse-mathematics literature (Simpson, Hirst, Avigad-Towsner, Towsner) for placements. |  |
| E142-G-1164 | medium | open | Arithmetical complexity/independence of extremal asymptotics: no literature | ML-G-025 | Low priority literature search. |  |
| E142-G-1165 | medium | open | Avigad-Towsner ID1 claim unverified | ML-G-026 | Read Avigad-Towsner (Fund. Math. 2010) and the talk. |  |
| E142-G-1166 | medium | open | PA-provability of finite Szemeredi unverified | ML-G-027 | As for the reverse-mathematics gap. |  |
| E142-G-1167 | medium | open | jleng01 comment metadata unverified; comment count conflicted across snapshots | ML-G-029 | Human browser read of the thread. | SP-56 |
| E142-G-1168 | medium | open | Bloom's 17 Jul 2026 forum post not found in any reachable index | ML-G-031 | Human browser read of the TFBloom posts page. |  |
| E142-G-1169 | medium | open | BGT numbering, Landau 1911 and Galambos-Seneta example unverified | ML-G-032 | Read BGT sections 1.9-1.10 and Galambos-Seneta in a library copy. |  |
| E142-G-1170 | medium | open | Sum-free constants conflict unresolved | ML-G-033 | Read Sapozhenko and Omel'yanov directly. |  |
| E142-G-1171 | medium | open | Borwein-Crandall and Chow read only partly | ML-G-036 | Read Chow 1999 in full. |  |
| E142-G-1172 | medium | open | Leads in 08a not followed (complexity and logic sources) | ML-G-037 | Read when SP-04/SP-56 needs a fixed class or the negative-answer logic. | SP-04; SP-56 |
| E142-G-1173 | medium | open | LeanAPAP completion status and any formal Kelley-Meka unverified | ML-G-039 | Check LeanAPAP's current README and blueprint. | SP-45 |
| E142-G-1174 | medium | open | Computational frontier for k >= 4 and best exact algorithms not checked here | ML-G-041 | See the exact-values cluster. | SP-09 |
| E142-G-1175 | medium | open | Meeks-Treglown FPT details known only from a search summary | ML-G-042 | Read arXiv:1704.03758. |  |
| E142-G-1176 | medium | open | Sister-problem details not read (BHMNW, Kim corners, FMS smoothness, KNS, Arratia, Erdos-Simonovits after 2013, Ma-Yang pages, Green Problem 14) | ML-G-043 | Low priority reads. |  |
| E142-G-1177 | medium | open | Origin of BLS's 1/(k-1) Rankin exponent unverified | ML-G-044 | Read Laba-Lacey 2001. |  |
| E142-G-1178 | medium | open | Source of 'lim r(N)/N exists via subadditivity' (Erdos-Turan 1936) not verified | ML-G-045, LO-G-004, SC-G-083 | Read Erdos-Turan 1936. \\|\\| LO-G-004: Read Erdos-Turan, J. London Math. Soc. 11 (1936) 261-264. \\|\\| SC-G-083: Read the renyi.hu PDF. |  |
| E142-G-1179 | medium | open | Drasin-Shea (Polya peaks) not read; Green's list seen partly | ML-G-046 | Read Drasin-Shea and the full Green PDF. |  |
| E142-G-1180 | medium | open | Expert remarks not collected (Gowers 2008 musings, Kalai 2009 poll, Hunter, further posts by Bloom or jleng01) | ML-G-047 | Human read of the forum and blog sources. |  |
| E142-G-1181 | medium | open | Halburd-Korhonen exceptional-set removal not pursued | ML-G-048 | Revisit once an AP-specific inequality is proposed. | SP-48 |
| E142-G-1182 | medium | open | Record-position sequence A065825 not used to probe irregularity | ML-G-049 | Low priority. |  |
| E142-G-1183 | medium | open | Cap-set ratio regularity and vdW existence-of-limit not researched | ML-G-051 | Literature search. | SP-12 |
| E142-G-1184 | medium | open | kappa(eps) in D4 not optimised | ML-G-054 | Optimise the D4 argument. | SP-33 |
| E142-G-1185 | medium | open | Other models' findings on this cluster not merged | ML-G-063 | Cross-check the remaining GLM rows in the final merge; they are leads, not sources. |  |
| E142-G-1186 | medium | open | No value-of-information or contemplation pass on what would settle #142 | ML-G-064 | Final report should rank the precision ladder rungs by tractability and impact. | SP-57 |
| E142-G-1187 | medium | open | Matuszewska-index claim not checked by a ledger | ML-G-065 | Independent check by another family. | SP-34 |
| E142-G-1188 | medium | open | 'All N versus infinitely many n' dilemma not analysed | ML-G-066 | Decide which level (subsequence, density one, all N) the report treats as progress. | SP-43; SP-48 |
| E142-G-1189 | medium | open | 22: erdosproblemaday report of OpenAI family 159 not mentioned | ML-G-106 | See the OpenAI cluster (note 14). | SP-49 |
| E142-G-1190 | medium | open | General-k subadditivity and digit product are not in Mathlib | ML-G-107 | Formalize for FC's maxCard (all k). | SP-01; SP-04 |
| E142-G-1191 | medium | open | No second-author checker of the D = 19 certificate | PL-G-001 | Another model or a human writes an own checker for erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz (format in that folder's README). | SP-13 |
| E142-G-1192 | medium | open | Right end of the plateau unsettled here | PL-G-002 | Replay Astra's tight-core or marker potential with an own checker. | SP-13 |
| E142-G-1193 | medium | open | 875/2774 slack argument still unchecked | PL-G-013 | Low priority: re-implement only for method validation. | SP-13 |
| E142-G-1194 | medium | open | Novelty of beta_3(D) for D >= 18 unverified | PL-G-016 | Search arXiv, MathSciNet/zbMATH and OEIS for the sequence 2/3, 2/3, 1/2, 4/9, ...; ask the user before any outreach. | SP-13 |
| E142-G-1195 | medium | open | No replication on another machine or OS | PL-G-018 | Replicate from the plateau_d19 README on a different OS or compiler. | SP-13 |
| E142-G-1196 | medium | open | No asymptotic uniqueness or symmetry results | SC-G-005 | Extend A262347 beyond 140 with certified counts and symmetry columns. | SP-24 |
| E142-G-1197 | medium | open | Best proven counting-form exponent after Bloom-Sisask and Raghavan not verified | SC-G-010 | Read the counting statements in arXiv:2309.02353 and arXiv:2603.27045v3. | SP-29; SP-41 |
| E142-G-1198 | medium | open | Supersaturation just above r_k(n) unknown | SC-G-011 | Replay GR40's m(N,t) values with an independent solver, then look for structure. | SP-41 |
| E142-G-1199 | medium | open | Transfer of Kelley-Meka/Raghavan bounds to random sets needs an m-subset counting theorem | SC-G-013 | Prove an m-subset version of MOR Thm 1.4 or find it in the literature. | SP-42; SP-43 |
| E142-G-1200 | medium | open | Counting AP-free sets in Z_N and caps in F_3^n | SC-G-014 | Targeted literature search (container literature for F_3^n). |  |
| E142-G-1201 | medium | open | Explicit or k-independent constant in 2^(O(r_k(n))) | SC-G-015 | Track the container constants in MOR §5. | SP-43 |
| E142-G-1202 | medium | open | The counting curve for m-subsets between n^(1-1/(k-1)) and r_k(n) | SC-G-016 | Literature search; exact small-n counts by m. |  |
| E142-G-1203 | medium | open | Smallest maximal 3-AP-free subset of [n]: Theta(sqrt n) for all n unconfirmed | SC-G-020, XG1-G-012, XG2-G-064 | Replay Neon's Base4Saturation.lean in a sandbox (user approval), and search for a published interval result. \\|\\| XG1-G-012: check Neon's Lean module; fix the completion count (XG1 E13) \\|\\| XG2-G-064: M… | SP-24 |
| E142-G-1204 | medium | open | No explicit upper bound for f(3) | SC-G-022 | Derive an explicit bound from a quantitative r_3 bound with explicit constants. | SP-29 |
| E142-G-1205 | medium | open | Quantitative Roth in the primes after Kelley-Meka not found | SC-G-025 | Re-search with dated queries (arXiv, zbMATH). |  |
| E142-G-1206 | medium | open | Popular differences at density ~ r_3(N)/N not studied | SC-G-026 | Literature search; small computations on extremal sets. |  |
| E142-G-1207 | medium | open | Structure of EHPS-type constructions versus Behrend not examined in note 09 | SC-G-029 | Merge note 24's construction findings into the report; read EHPS §4 proofs. | SP-18; SP-19; SP-23 |
| E142-G-1208 | medium | open | No provable recursion strong enough to determine the exponent | SC-G-036 | None suggested; soft properties are known to be insufficient (Codex countermodel). | SP-48 |
| E142-G-1209 | medium | open | Shifted-square differences (arXiv:2309.08359) seen only as a title | SC-G-038 | Read the abstract and main theorem. |  |
| E142-G-1210 | medium | open | Bhangale-Khot-Minzer restricted 3-APs not read | SC-G-039 | Read BKM's main theorem. |  |
| E142-G-1211 | medium | open | Fox-Pohoata paper not read | SC-G-042 | Read arXiv:1908.09905. | SP-44 |
| E142-G-1212 | medium | open | Friedgut-Han-Person-Schacht sharp threshold not verified | SC-G-043 | Read the FHPS paper. | SP-42 |
| E142-G-1213 | medium | open | Corners and [N]^2 quantitative bounds left to scope 06 | SC-G-046 | Cross-link to the analogues cluster. |  |
| E142-G-1214 | medium | open | #160 lower bound probably improvable via Raghavan | SC-G-062 | Check Hunter's reduction for monotonicity in the r_3 bound. |  |
| E142-G-1215 | medium | open | Zheng: finite-field threshold claim unverified | SC-G-063 | Read Zheng's paper body. |  |
| E142-G-1216 | medium | open | Maximum-set counts for k = 4 (N <= 45) and k = 5 (N <= 40) lack an external check | SC-G-064 | Independent re-implementation; OEIS search for matching sequences. | SP-24 |
| E142-G-1217 | medium | open | When and why the 1/11 became 1/12 | SC-G-070 | Read KM v2-v5 abstracts/PDFs; ask the authors only through the user (outreach is user-only). |  |
| E142-G-1218 | medium | open | Venue status of Bloom-Sisask 2020, Bloom-Sisask 1/9, LSS (k >= 6) and EHPS unknown | SC-G-071 | Venue sweep (Crossref, zbMATH, Duke forthcoming list). |  |
| E142-G-1219 | medium | open | Expert reaction to family 159 beyond Bloom unknown | SC-G-076 | Survey primary expert statements (blogs, Zulip) with dates. |  |
| E142-G-1220 | medium | open | Source of 'probably unattackable at present' not named | SC-G-078 | Locate in Er80/Er81 scans. |  |
| E142-G-1221 | medium | open | Heath-Brown 1987 and Szemeredi 1990: exponents and priority | SC-G-081 | Read both papers. |  |
| E142-G-1222 | medium | open | Rankin's year (1961 or 1962) unresolved | SC-G-082 | Check the journal record (DOI 10.1017/S0080454100017726). |  |
| E142-G-1223 | medium | open | No search for post-2011 Rankin/O'Bryant improvements for k >= 4 | SC-G-084 | Literature search; try a 4-AP construction beating the inherited constant. | SP-21; SP-22 |
| E142-G-1224 | medium | open | Quanta's 171/586 not reproduced | SC-G-087 | Search Behrend parameter tables (d, m) for N = 10^5, 10^6. | SP-15 |
| E142-G-1225 | medium | open | Secondary coverage not read (Quanta 2020/2024-25, MathOverflow, Kalai) | SC-G-091 | Read with dates; record nulls. |  |
| E142-G-1226 | medium | open | No source on asymptotic formulas in Z_N versus [N] | SC-G-093 | Literature search; SP-32 computations. | SP-32 |
| E142-G-1227 | medium | open | formal-conjectures maxCard at N = 0 and degenerate k unchecked | SC-G-094 | Read AP/Basic.lean and test degenerate cases in Lean. | SP-04 |
| E142-G-1228 | medium | open | Other models' files not audited in 13 | SC-G-095 | Covered partly by X_* inventories; remaining lanes in 90 R6. |  |
| E142-G-1229 | medium | open | 'Er81, p.4' does not fit the journal pagination 25-42 | SC-G-098 | Check a scan of Er81. |  |
| E142-G-1230 | medium | open | erdosproblemaday side claims unverified | SC-G-115 | Check the exact-formula claim against Ahmed-Dybizbanski-Snevily (91 SP-27). | SP-27 |
| E142-G-1231 | medium | open | Rationality and computability of the limiting quantities | SY-G-027 | A literature search on the irrationality of 2^(log3 2); no route known for theta_3 | SP-52 |
| E142-G-1232 | medium | open | The proposed formula class has no formal statement | SY-G-036 | Draft it on the model of note 25's ParamClass, if the user adopts it | SP-04 |
| E142-G-1233 | medium | open | No lower bound on the per-step rank of a constant-factor increment | UP-G-005 | Measure increments on Behrend/EHPS sets (SP-28) and look for a theoretical lower bound. | SP-28; SP-38 |
| E142-G-1234 | medium | open | No effective or explicit version of Raghavan's argument | UP-G-008, XOO-G-088 | As above. \\|\\| XOO-G-088: 91 SP-29. | SP-29 |
| E142-G-1235 | medium | open | LeanAPAP's integer theorem is an unproved stub | UP-G-010 | Track LeanAPAP; blueprint the exposition's proof. | SP-45 |
| E142-G-1236 | medium | open | Status of Bloom–Sisask 2020 Conjectures 13.2 and 13.3 after 2020 | UP-G-013 | Citation search for the two conjectures. |  |
| E142-G-1237 | medium | open | Whether exponent 1/2 is reachable in F_q^n by analytic methods | UP-G-015 | Attack via SP-39. | SP-39 |
| E142-G-1238 | medium | open | Version change logs for Kelley–Meka v2–v6 and the BS exposition v2–v3 | UP-G-018 | Diff the arXiv sources. |  |
| E142-G-1239 | medium | open | Raghavan's versions not diffed beyond Theorem 1.4 | UP-G-019 | Line diff of v1, v2 and v3. | SP-14 |
| E142-G-1240 | medium | open | Szemerédi 1990's admissible exponent is ambiguous (OCR) | UP-G-021 | Read a clean copy. |  |
| E142-G-1241 | medium | open | Roth's 1952 Comptes Rendus note not checked | UP-G-022 | Locate and read the note. |  |
| E142-G-1242 | medium | open | Uniform quasi-polynomial r_3 bounds for all odd-order abelian groups | UP-G-024 | Check the exposition's Theorem 5; read Sabatini. |  |
| E142-G-1243 | medium | open | Peluse survey: published text unread; arXiv final pages unread | UP-G-026 | Read the AMS text (doi:10.1090/bull/1883). |  |
| E142-G-1244 | medium | open | Schoen, "On convex equations" (arXiv:2310.09584), not read | UP-G-028 | Read the lemma. | SP-14 |
| E142-G-1245 | medium | open | Lewko 2605.19310 and Conlon–Fox–Pham 2605.13628 not read | UP-G-029 | Read both PDFs. |  |
| E142-G-1246 | medium | open | Okawa's "Roth's theorem via PFR" not read | UP-G-030 | Read it. |  |
| E142-G-1247 | medium | open | Schoen–Sisask 2016 precursor missing from the ladder | UP-G-031 | Read the paper and confirm the statement. |  |
| E142-G-1248 | medium | open | The #3 forum "posting suspended" claim is unverified | UP-G-052 | A human fetch. |  |
| E142-G-1249 | medium | open | Green's 2026 JLMS survey is missing | UP-G-067 | Read it and record its k = 3 statement. |  |
| E142-G-1250 | medium | open | AP-adjacent 2026 arXiv papers absent from 21 | UP-G-068 | Triage them for the variant and opposite angles (other clusters). |  |
| E142-G-1251 | medium | open | Citation graph incomplete | UP-G-074 | OpenAlex with a key, Semantic Scholar later. |  |
| E142-G-1252 | medium | open | MathSciNet and zbMATH not queried | UP-G-078 | Query zbMATH Open. |  |
| E142-G-1253 | medium | open | Author homepages and submission status unchecked | UP-G-080 | Check the homepages. |  |
| E142-G-1254 | medium | open | Proofs not read | UP-G-082 | Read them. | SP-49 |
| E142-G-1255 | medium | open | Provenance of the 555tery and Strjker constructions; the shared 73 | UP-G-091 | Compare the constructions. | SP-18 |
| E142-G-1256 | medium | open | EHPS citers not checked for base-2 versus natural-log misquotes | UP-G-092 | Full-text check. |  |
| E142-G-1257 | medium | open | Whether teorth will star or unstar Lu | UP-G-093 | Re-check later. | SP-12 |
| E142-G-1258 | medium | open | Items opened only by title | UP-G-101 | Read them. |  |
| E142-G-1259 | medium | open | Venue status of Bloom–Sisask 2020 | UP-G-103 | Crossref and zbMATH query. |  |
| E142-G-1260 | medium | open | beta_k(D) at large D and exceptional cutoffs unknown | XCA-G-001 | Exact values beyond D = 26 and control of exceptional cutoffs (91 SP-13, SP-33). | SP-13; SP-33 |
| E142-G-1261 | medium | open | Scale comparison: priority and independent review open | XCA-G-002 | Credit the lineage; obtain a human review of the beta_k(D) transfer statements. | SP-33 |
| E142-G-1262 | medium | open | Recursion keeping inclusion-maximal sets gives no compression | XCA-G-004 | Test a boundary description that records crossing progressions against C2 Theorem D's lower bound on states. | SP-24 |
| E142-G-1263 | medium | open | OpenAI manuscript bound outside the formal statement | XCA-G-011 | Independent replay (SP-03) and human verification of Theorem 1.1 (SP-49). | SP-03; SP-49 |
| E142-G-1264 | medium | open | Window theorem permits exceptional octaves | XCA-G-016 | Natural-density control is equivalent to full regular variation (C18). | SP-33 |
| E142-G-1265 | medium | open | Equidistribution is one-point only | XCA-G-018 | Stability or inverse theorems for near-extremal sets. | SP-51 |
| E142-G-1266 | medium | open | Shorter state descriptions | XCA-G-022 | Compute the minimal automaton (see the automaton blindspot). | SP-13 |
| E142-G-1267 | medium | open | Upper certificates need interaction constraints | XCA-G-025 | Lasserre or flag-algebra hierarchies. | SP-16 |
| E142-G-1268 | medium | open | Random differences near vanishing density | XCA-G-026 |  | SP-42 |
| E142-G-1269 | medium | open | Pattern statistic H_{k,l} unmeasured | XCA-G-028 | Measure it on exact extremal sets (91 l.1319). | SP-24 |
| E142-G-1270 | medium | open | 142.lean cited without its known defects | XCA-G-045 | Attach the C12 caveats wherever 142.lean is cited. | SP-04 |
| E142-G-1271 | medium | open | Earliest prints of the ratio remark omitted | XCA-G-070 | Cite Er75b, Er76g, Er80 in order. | SP-05 |
| E142-G-1272 | medium | open | Astra's computer-assisted results not replayed by us | XCA-G-089 | Replay each on copies; record hashes. | SP-13 |
| E142-G-1273 | medium | open | Quantifier gap: log-density-one results vs all large N | XG1-G-001 | keep; C18: natural density 0 of bad doubling scales for every eps is equivalent to full regular variation | SP-33; SP-48 |
| E142-G-1274 | medium | open | Conjecture D2 / slow variation of beta open ('cleanest route') | XG1-G-003, XG2-G-037 | keep open; D2 is not needed to reach O-C1, and O-C1 is not #142 (XG1 E2 row) \\|\\| XG2-G-037: Model next: prove/test. | SP-48; SP-33 |
| E142-G-1275 | medium | open | Exceptional cutoffs: ratio -> 1 only off a log-density-zero set; pointwise control open | XG1-G-004, XG2-G-040 | check the SCALE_COMPARISON proof (V_cross-model-audit V64 not checked) \\|\\| XG2-G-040: Model next: program. | SP-33 |
| E142-G-1276 | medium | open | LP routes: naive LP is linear; hierarchies unexplored; hitting-set route needs o(r) additive error | XG1-G-015 | see our SP-16 (window-LP dead end) | SP-16 |
| E142-G-1277 | medium | open | No formula class; 'explicit' undefined | XG1-G-025, XG2-G-008 | define a growth-meaningful class (e.g. real exp-log terms) with tests that Behrend-type candidates are in and r_k is out \\|\\| XG2-G-008: Owner decision on a grammar; maintainer response to #8740. | SP-04; SP-07; SP-56 |
| E142-G-1278 | medium | open | Defect window: the exponent limit may not exist | XG1-G-028, XG2-G-033, XNE-G-029 | state the dependency \\|\\| XG2-G-033: Model next: formalize. \\|\\| XNE-G-029: none (open problem) | SP-52; SP-14; SP-48; SP-05 |
| E142-G-1279 | medium | open | Ratio question r_k/r_(k+1) -> 0 open | XG1-G-032, XG2-G-027, XMC-G-003 | see C17 thresholds \\|\\| XG2-G-027: Model next: program. \\|\\| XMC-G-003: Keep every threshold row with its source status (23 D1; V_extra-ratio item 1). | SP-05; SP-55; SP-50 |
| E142-G-1280 | medium | open | Order of magnitude of r_k open for every k | XG1-G-033, XG2-G-028 | keep \\|\\| XG2-G-028: Model next: tier. | SP-52; SP-57 |
| E142-G-1281 | medium | open | No uniform-in-k bound; k = 4 and k >= 5 gaps | XG1-G-034, XG2-G-021, XG2-G-024 | keep \\|\\| XG2-G-021: Model next: shapes. \\|\\| XG2-G-024: Model next: check. | SP-50; SP-49 |
| E142-G-1282 | medium | open | No exact data for N > 211; exact values stop at 211/142/115/147; hard pocket at 212 | XG1-G-039 | close r_3(212) | SP-17 |
| E142-G-1283 | medium | open | No certificates for A003003-A003005 | XG1-G-040, XG2-G-072 | certified recomputation \\|\\| XG2-G-072: Model next: build. | SP-09 |
| E142-G-1284 | medium | open | FORMALIZATION lacks the dated 142.lean statement history | XG1-G-089 | add a dated history table | SP-04 |
| E142-G-1285 | medium | open | FORMALIZATION misses that variants.lower follows from erdos_3 (marked solved) and the OpenAI density bound | XG1-G-090 | record the inconsistency; SP-01/SP-02 | SP-01; SP-02 |
| E142-G-1286 | medium | open | FORMALIZATION misses the r_1 convention clash | XG1-G-091 | record | SP-04 |
| E142-G-1287 | medium | open | Large-D behaviour of beta_k(D) | XG2-G-001 | Model: extend beyond the plateau. XG2: the plateau mechanism (first progression step of the incumbent word) predicts where each plateau ends; prove or refute it as a rule. | SP-13 |
| E142-G-1288 | medium | open | All-N sharp entropy ratio log2 I_k(N)/r_k(N) | XG2-G-003 | Prove or refute the sharp ratio; check Pollard-Codex independently. | SP-43 |
| E142-G-1289 | medium | open | Transfer of the k=3 exponent 1/6 to k>=4 | XG2-G-006 | Human verification of OpenAI Thm 1.1; explicit eps_k. | SP-49 |
| E142-G-1290 | medium | open | No-limit theorem for the defect exponent | XG2-G-007 | Our note 22 owns the asymptotic-existence question. | SP-52; SP-56 |
| E142-G-1291 | medium | open | Certified exclusion of a 44-set at N=212 | XG2-G-009 | Close r_3(212); replay Ergezer's campaign (C15). | SP-17 |
| E142-G-1292 | medium | open | No candidate asymptotic formula published. | XG2-G-012 | Model next: state DEC and log-power. | SP-57 |
| E142-G-1293 | medium | open | variants.isTheta lacks 3 <= k. | XG2-G-014 | Model next: patch. | SP-04 |
| E142-G-1294 | medium | open | Fixed k vs uniform k not distinguished. | XG2-G-015 | Model next: tier. | SP-04 |
| E142-G-1295 | medium | open | All N vs subsequence not distinguished. | XG2-G-016 | Model next: define. | SP-52 |
| E142-G-1296 | medium | open | Asymptotic formula vs order of magnitude conflated. | XG2-G-017 | Model next: tier. | SP-04 |
| E142-G-1297 | medium | open | Green-Tao c not explicit. | XG2-G-025 | Model next: check. | SP-49 |
| E142-G-1298 | medium | open | No asymptotic for constant c_k. | XG2-G-031 | Model next: program. | SP-49 |
| E142-G-1299 | medium | open | Sandwich 1 <= delta(L_D)/beta(D) <= 1+D/L_D < k/(k-1). | XG2-G-038 | Model next: use. | SP-13 |
| E142-G-1300 | medium | open | delta(L_D)/beta(D)->1 outside log-density-zero set. | XG2-G-039 | Model next: control exceptions. | SP-13 |
| E142-G-1301 | medium | open | Polynomial method fails over Z; carry obstruction. | XG2-G-045 | Model next: digital method. | SP-39 |
| E142-G-1302 | medium | open | Density-increment loss not optimized; RG beta function unknown. | XG2-G-048 | Model next: compute. | SP-28 |
| E142-G-1303 | medium | open | Naive LP linear; strong hierarchy unexplored. | XG2-G-050 | Model next: Lasserre. | SP-16 |
| E142-G-1304 | medium | open | No SoS degree analysis. | XG2-G-053 | Model next: SoS. | SP-16 |
| E142-G-1305 | medium | open | No certified exact-value pipeline. | XG2-G-059 | Model next: DRAT. | SP-09 |
| E142-G-1306 | medium | open | No finite-size scaling of data. | XG2-G-060 | Model next: fit. | SP-09 |
| E142-G-1307 | medium | open | Greedy/Stanley densities unknown. | XG2-G-062 | Model next: compute. | SP-10 |
| E142-G-1308 | medium | open | r_4/r_5/r_6 shallower. | XG2-G-070 | Model next: extend. | SP-09 |
| E142-G-1309 | medium | open | Forest fire density unknown. | XG2-G-071 | Model next: compute. | SP-09 |
| E142-G-1310 | medium | open | No Lean proof of S(44). | XG2-G-080 | Model next: encode. | SP-09 |
| E142-G-1311 | medium | open | r3/r4 0.569 at 142; r4/r5 0.746; r5/r6 0.870. | XG2-G-083 | Model next: asymptotic?. | SP-05 |
| E142-G-1312 | medium | open | Cutoff 27 has 2/7 <= beta_3([27]) <= 517/1746, strictly below the 8/27 plateau. | XG2-G-096 | Model next: exact value undetermined. | SP-13 |
| E142-G-1313 | medium | open | Raghavan Theorem 1.5 gives the F_q^n analogue with exponent 1/5; the atlas only tracks the | XG2-G-098 | Model next: add BOUND_ZOO row. | SP-39 |
| E142-G-1314 | medium | open | #139 is marked proved (Lean) 2026-08-23 and #140 proved (Lean) 2026-08-24 on teorth/erdosp | XG2-G-101 | Model next: record which artifact, axioms used. | SP-04 |
| E142-G-1315 | medium | open | Consequence of R26: the D-flow inherits the window: theta_D := liminf/limsup of log log(1/ | XG2-G-102 | Model next: delete the T2 scenario or mark refuted. | SP-13 |
| E142-G-1316 | medium | open | Certificates: the atlas's exact r_k values (OEIS-sourced and Opus B&B to N=152) had no ind | XG2-G-104 | Model next: extend runs on bigger hardware. | SP-09 |
| E142-G-1317 | medium | open | Higher-k lower-bound shape: Rankin/O'Bryant give r_k >= N exp(-c_k (log N)^{1/s}), s=ceil( | XG2-G-113 | Model next: add caveat. | SP-55 |
| E142-G-1318 | medium | open | Two cyclic run counts force beta_3([27]) <= 25/86; the remaining certified interval has wi | XG2-G-116 | Model next: exact value open. | SP-13 |
| E142-G-1319 | medium | open | Neon next: D=27 state reduction | XG2-G-127 |  | SP-13 |
| E142-G-1320 | medium | open | Neon next: beta_4(11) and beta_5(7) | XG2-G-128 |  | SP-13 |
| E142-G-1321 | medium | open | Neon next: SoS_3 / SoS_4 degree barrier | XG2-G-132 |  | SP-16 |
| E142-G-1322 | medium | open | Opus lane next: identify the j in FO09 | XG2-G-135 |  | SP-05 |
| E142-G-1323 | medium | open | Opus lane next: trusted build of openai/math | XG2-G-136, XOO-G-072 | Plus a toolchain port (v4.33.1 vs v4.34.1). | SP-03; SP-02 |
| E142-G-1324 | medium | open | Opus lane next: AP-specific superadditivity | XG2-G-137, XOO-G-051 | Sharpened as G65. | SP-48; SP-34 |
| E142-G-1325 | medium | open | Slow variation and pointwise control of exceptional cutoffs | XG2-G-138 |  | SP-33; SP-48 |
| E142-G-1326 | medium | open | O-C1 staircase constants and further constant improvements | XG2-G-141 |  | SP-18; SP-21; SP-31 |
| E142-G-1327 | medium | open | beta_3(27) interval superseded in C16 | XG2-G-196 | Record as moving target. | SP-13 |
| E142-G-1328 | medium | open | G4: no explicit f_k with r_k ~ f_k | XMC-G-004 | None from this corpus. | SP-57 |
| E142-G-1329 | medium | open | Sufficient condition rho(n/(log n)^(20k))/rho(n)->1 not established (relayed) | XMC-G-038 | None. | SP-48; SP-33 |
| E142-G-1330 | medium | open | Referenced artefacts absent from the corpus | XMC-G-073 | Obtain and pin them. | SP-09 |
| E142-G-1331 | medium | open | Does the doubling deficit tend to infinity? | XMC-G-076 | Test with the OEIS b-files to n=211 and look for a structural argument. | SP-34; SP-48 |
| E142-G-1332 | medium | open | F28 Zero Lean 4 formalization of the full k=3 Behrend / EHPS lower bound or Raghavan 1/6 upper bound | XNE-G-028 | SP-45; bridge maxCard 3 = rothNumberNat (08a) | SP-45; SP-31 |
| E142-G-1333 | medium | open | F31 No known Sherali-Adams / Sum-of-Squares degree lower bound for certifying r_3(N) = o(N) | XNE-G-031 | none (open problem) | SP-30; SP-16 |
| E142-G-1334 | low | fixed | Neon falsifiers C16/C17: a higher-density periodic witness would refute beta_3(19..26) = 8/27, beta_4(7..10) = 6/11, beta_5(6) = 11/17 | XNE-G-042 | SP-13 (a) replay; note 27 | SP-13 |
| E142-G-1335 | medium | open | Whether r_k admits an F3 (polylog-time relative) approximation | XNE-G-043 | none | SP-04 |
| E142-G-1336 | medium | open | Proposed open formal statement erdos_142_nonvacuous_F1 (Hardy LE-term answer, k >= 3), not compiled | XNE-G-044 | compile in a Mathlib project; upstream filing is the user's decision | SP-04 |
| E142-G-1337 | medium | open | Proposed open formal statement erdos_142_isTheta_nonvacuous_F1, not compiled | XNE-G-045 | as above | SP-04 |
| E142-G-1338 | medium | open | Proposed open formal statement erdos_142_defect_exponent_exists_three (beta in [1/6, 1/2]) | XNE-G-046 | state the window with both sources | SP-52 |
| E142-G-1339 | medium | open | Not recomputed by us: P1C one-flip table, x+2z=3y values, P1D LP values, P2C Fourier/Gowers values, 2-swap components, SG opening moves, cyclic N = 27..34, s_3 for N = 37..65 | XNE-G-093 | recompute in a later pass | SP-24 |
| E142-G-1340 | medium | open | [G22] Is any 4-AP construction strictly better than 3-AP ones? | XOO-G-022 | Our 23 Q3 and 24 Q5 found none at feasible N; keep open. | SP-22 |
| E142-G-1341 | medium | open | [G34] #201 interaction | XOO-G-034 | 91 SP-44; 23 Q6. | SP-44 |
| E142-G-1342 | medium | open | [G38] Novelty search for O1-O5 not done | XOO-G-038 | Partly done (D009); our 22 Q4 and 23 Q1 traced lineage (BLS 2016) and folklore risk. | SP-05; SP-48 |
| E142-G-1343 | medium | open | [G41] No lower-bound analogue of Raghavan's iteration | XOO-G-041 | Related G66; our 24 Q4 (limit theorems for constructions). | SP-38; SP-54 |
| E142-G-1344 | medium | open | [F10] TODO(firsching) small-k upper bounds | XOO-G-048 | Upstream decision (142.lean L68). | SP-04 |
| E142-G-1345 | medium | open | [G48] Pointwise H1 = exceptional set of O1' | XOO-G-049 | 22 D5 makes this precise. | SP-48; SP-33 |
| E142-G-1346 | medium | open | [G56] O1' not cross-checked against SCALE_COMPARISON constants | XOO-G-057 | C2 §6.3 re-checked SCALE_COMPARISON line by line; constant agreement with O1' not done. | SP-13 |
| E142-G-1347 | medium | open | [G61] No kernel-checked quasipolynomial r_3 bound | XOO-G-062, XOO-G-098 | 91 SP-45. \\|\\| XOO-G-098: Confirmed (XOO-P6). | SP-45 |
| E142-G-1348 | medium | open | [G62] Reverse portal to Cameron-Erdős counting (model class: derived-gap) | XOO-G-063 | Model used the non-standard class 'derived-gap'; mapped to gap. Conditional on Pollard-Codex. | SP-43 |
| E142-G-1349 | medium | open | [G65] H1 reduces to fixed-ratio superadditivity | XOO-G-066 | Equivalent reformulation of RV; no candidate inequality known (22). | SP-48; SP-34 |
| E142-G-1350 | medium | open | [G67] Iterate Kıral's spectral split | XOO-G-068 | 91 SP-47. | SP-47 |
| E142-G-1351 | medium | open | [G72] Pointwise window does not shrink at fixed lambda | XOO-G-073 | Consistent with 22 Q1. | SP-48 |
| E142-G-1352 | medium | open | [R2-P04] Bridge to #142 (reverse portal) | XOO-G-092 | Conditional on Pollard-Codex. | SP-43 |
| E142-G-1353 | medium | open | [R2-B02] Sharp count still sequence-only | XOO-G-097 | 91 SP-43. | SP-43 |
| E142-G-1354 | medium | open | [OWED-1] Zero-Mathlib port and six-kernel replay owed | XOO-G-101 | Owed before release; 90 C-28 notes it was published the same night. | SP-03 |
| E142-G-1355 | medium | open | [CNV-4] LeanAPAP blueprint PDF not searched | XOO-G-102 | Search the blueprint. | SP-45 |
| E142-G-1356 | medium | open | [CNV-3] LeanAPAP not built; no #print axioms | XOO-G-104 | See R2-L03. | SP-45 |
| E142-G-1357 | medium | open | [OQ10b] Will #8740 be accepted upstream? | XOO-G-105 | Watch #8740 (open, 0 comments on 2026-11-30). | SP-04 |
| E142-G-1358 | medium | open | [XOO finding] Bridge needs a toolchain port to link to OpenAI's proof | XOO-G-141 | Port one side, then link. | SP-02; SP-03 |
| E142-G-1359 | medium | open | [XOO finding] Our citer list omits MOR's weaker Raghavan form | XOO-G-143 | Add MOR to C3's citer list. | SP-14 |
| E142-G-1360 | medium | open | Bolton Bailey's AI-review tracker (#8013) and its claude-opus-5-5 audit of 142.lean were never read | 90_completeness_critique.md §7 item 7; §2 'creepy' | Read the tracker entry for 142.lean and record what the audit claims; count it as a correlated (same-family) check, not an independent one. |  |
| E142-G-1361 | medium | unknown | Push beta_4(11) and beta_5(7) (Neon seat report, outside the Neon corpus) | XNE-G-047 | read the seat report; SP-13 (b) | SP-13 |
| E142-G-1362 | medium | unknown | State reduction for the D = 27 automaton (Neon seat report) | XNE-G-048 | SP-13 (b) | SP-13 |
| E142-G-1363 | medium | unknown | Classify all period-27 optima at D = 19 (Neon seat report) | XNE-G-049 | SP-13 | SP-13 |
| E142-G-1364 | low | open | Changes after the snapshots are not systematically inventoried | DL-G-003 | Re-run the cross-model readers on the post-snapshot delta before any merge back into the shared repository. |  |
| E142-G-1365 | low | open | Positional games: single implementation and open extensions | SY-G-005 | Cross-family re-implementation from the written rules (Neon or an OpenCode lane); compute the monotone version; attempt a proof |  |
| E142-G-1366 | low | open | Novelty of the Avoider-Enforcer data rests on one search | SY-G-006 | A human or another lane searches zbMATH and MathSciNet for Avoider-Enforcer with arithmetic progression or van der Waerden |  |
| E142-G-1367 | low | open | No look-elsewhere accounting for coincidences | SY-G-018 | Apply MSP-4: record the number of patterns tried and a coincidence probability |  |
| E142-G-1368 | low | open | The unverified mass is not listed for the report | SY-G-024 | The report writer filters by verify_status and lists them in an appendix |  |
| E142-G-1369 | low | open | The game models are unvalidated | SY-G-030 | Measure from public records (time from posting to the first error report; share of claims replayed) |  |
| E142-G-1370 | low | open | No consolidated provenance graph | SY-G-032 | Build the graph from the merged register's producer and checker columns |  |
| E142-G-1371 | low | open | External proofs uncertified; no outside review verdict | XCA-G-007 | Run the 00 §(d) passes, P10 by a specialist. |  |
| E142-G-1372 | low | open | Popular sums: where they land | XCA-G-015 |  |  |
| E142-G-1373 | low | open | Bounded-size step families and decreasing densities | XCA-G-023 | Astra's A1-A2 address the adversarial version. |  |
| E142-G-1374 | low | open | Priority of witness and classifications unverified | XCA-G-029 | Novelty search per 00 §(a) (assume known, then search). |  |
| E142-G-1375 | low | open | Packet not reproducible end to end | XCA-G-049 | Add a build script and a manifest check; open and verify SHA256SUMS.txt. |  |
| E142-G-1376 | low | open | Astra charter deliverables missing | XCA-G-078 |  |  |
| E142-G-1377 | low | open | 555tery provenance unverified | XCA-G-082 | Read the Cairn record and both workflow runs. |  |
| E142-G-1378 | low | open | Model identity metadata missing for an abliterated open-weight model | XG1-G-114 | record at run time (user's call) |  |
| E142-G-1379 | low | open | No discrete Brunn-Minkowski for midpoint. | XG2-G-052 | Model next: theorem. |  |
| E142-G-1380 | low | open | No quantitative entropy decrement. | XG2-G-054 | Model next: program. |  |
| E142-G-1381 | low | open | Quadratic vs cubic level sets untested. | XG2-G-056 | Model next: search. |  |
| E142-G-1382 | low | open | No benchmark. | XG2-G-068, XG2-G-079 | Model next: build. \\|\\| XG2-G-079: Model next: build. |  |
| E142-G-1383 | low | open | No visualization of extremal sets. | XG2-G-073 | Model next: figures. |  |
| E142-G-1384 | low | open | No phase diagram. | XG2-G-074 | Model next: plot. |  |
| E142-G-1385 | low | open | No hardness map. | XG2-G-075 | Model next: measure. |  |
| E142-G-1386 | low | open | No RG iteration. | XG2-G-077 | Model next: compute. |  |
| E142-G-1387 | low | open | No data collapse. | XG2-G-078 | Model next: fit. |  |
| E142-G-1388 | low | open | No living survey. | XG2-G-087 | Model next: build. |  |
| E142-G-1389 | low | open | No replication protocol. | XG2-G-088, XG2-G-190 | Model next: add. |  |
| E142-G-1390 | low | open | No calibration. | XG2-G-089 | Model next: run. |  |
| E142-G-1391 | low | open | No Shapley credit. | XG2-G-090 | Model next: implement. |  |
| E142-G-1392 | low | open | Missing source: Sabatini, arXiv 2611.14464 (finite groups / 3-AP-free analogues) which quo | XG2-G-097 | Model next: add to SOURCES as tier P, label reported. |  |
| E142-G-1393 | low | open | vdW duality is a true theorem-level mirror, not a metaphor: the 3-AP density window log G/ | XG2-G-099 | Model next: add a DUAL row to ZONES/PORTALS with type=theorem. |  |
| E142-G-1394 | low | open | Corners (2D analogue) quantitative frontier missing: Jaber-Liu-Lovett-Ostuni-Sawhney arXiv | XG2-G-100 | Model next: add PORTALS/BOUND_ZOO row. Gap for the atlas only; our dossier has JLLOS (C11). |  |
| E142-G-1395 | low | open | Maker-Breaker k-AP game on [N] (Maker wins by claiming a k-AP): thresholds k=3: Maker-firs | XG2-G-106 | Model next: validate 17; push k=5. |  |
| E142-G-1396 | low | open | Continuous analogue is degenerate in measure (positive Lebesgue measure forces 3-APs, Lebe | XG2-G-110 | Model next: promote to PORTALS with type=theorem. |  |
| E142-G-1397 | low | open | Provenance gap: BOUND_ZOO B017 cites arXiv 2606.04016 (Ergezer) but SOURCES.md has no entr | XG2-G-114 | Model next: add SOURCES row (tier P, 2026-08-24). |  |
| E142-G-1398 | low | open | Neon next: saturation constant gap [sqrt(2/3), 1] | XG2-G-131, XG2-G-139, XNE-G-030 | Replay neon4-dossier Base4Saturation.lean. \\|\\| XNE-G-030: extend exact s_3 beyond 65; prove or refute monotonicity |  |
| E142-G-1399 | low | open | Neon next: ingest Astra and Grok reports | XG2-G-134 |  |  |
| E142-G-1400 | low | open | Sparse-difference program | XG2-G-140 |  |  |
| E142-G-1401 | low | open | CROSS_MODEL R6 merge actions | XG2-G-143 |  |  |
| E142-G-1402 | low | open | Mandated seat reports missing | XG2-G-169 |  |  |
| E142-G-1403 | low | open | Derived sharper w(3,k) upper bound not recorded | XG2-G-195 | Add to 07 §5 as derived. |  |
| E142-G-1404 | low | open | R(3,k) and Kakeya absent from our notes | XG2-G-197 |  |  |
| E142-G-1405 | low | open | Kravitz Cor. 5.3 and Yi-Gill-Bu unread | XG2-G-198 | Read Kravitz Cor. 5.3 and check the Yi-Gill-Bu reduction. |  |
| E142-G-1406 | low | open | Follow-up 5: specialist review of Theorems 1 and 2 | XMC-G-035 | Replace step (ii) and credit Raff 2009. |  |
| E142-G-1407 | low | open | Novelty and kernel check of the general-N bound s_3(N) <= 2 sqrt(N) unverified; our 09 lists the general-n upper bound as open | XNE-G-075 | rebuild in a non-Gemini lane; novelty search; then update 09 |  |
| E142-G-1408 | low | open | Reproducibility: no Cargo.toml or build recipe; README quickstart omits wave 2 and Rust; scripts depend on other lanes' folders | XNE-G-079 | README-only replication (00 §(d)) |  |
| E142-G-1409 | low | open | XNE check scripts live in the session scratchpad, not pinned in the project; 00 §(b) run-log requirements not met | XNE-G-092 | copy into erdos142-opus-computation with hashes if the coordinator wants them pinned |  |
| E142-G-1410 | low | open | Novelty search for s_3 limited to arXiv, OEIS and web search; no zbMATH/MathSciNet access | XNE-G-095 | specialist literature search |  |
| E142-G-1411 | low | open | [G33] Eventual monotonicity of r_k(N)/N along a sequence | XOO-G-033 | Note: rho(2^j N) is exactly non-increasing along every doubling chain (22 (P2)), so 'explicit sequence' must mean something finer. |  |
| E142-G-1412 | low | unknown | Follow-up 1: wire RESULTS.json into the frozen manifest and re-mint the timestamps | XMC-G-031 | User checks the second repository. |  |
| E142-G-1413 | low | unknown | Follow-up 2: claim-ledger row C11 with the paper's Table 1 | XMC-G-032 | User checks the second repository. |  |
| E142-G-1414 | low | unknown | Follow-up 3: add the probe to the FAIR metadata generator | XMC-G-033 | User checks the second repository. |  |
| E142-G-1415 | low | accepted | Shkredov's corner bound not fetched | AC-G-022 | None needed unless the history section requires it. |  |
| E142-G-1416 | low | accepted | Four-regime deficiency classification has no refereed source | AC-G-040 | Keep tagged as synthesis. |  |
| E142-G-1417 | low | accepted | Karp and the periodic search covered only small cases | CO-G-049 | None needed for the 24 values (three independent routes exist). |  |
| E142-G-1418 | low | accepted | Crossover compared only with base-3 | LO-G-071 | Scope note only. |  |
| E142-G-1419 | low | accepted | No sealed preregistration | PL-G-011 | Seal a prereg before any D >= 27 run. |  |
| E142-G-1420 | low | accepted | Finite statements only; large-D rate open | XCA-G-030 | Scope statement; keep. | SP-57 |
| E142-G-1421 | low | accepted | For arbitrary s forbidden steps the worst density is within a factor 4-2/s of r_k(s)/s. | XG2-G-093 | Model next: relative ratio unknown. |  |
| E142-G-1422 | low | fixed | Lower-order improvements of Ellenberg-Gijswijt | AC-G-006 | Fixed 2026-11-29 by V_analogues (omissions): Jiang arXiv:2103.06481 gives a sqrt(n) factor; base unchanged. |  |
| E142-G-1423 | low | fixed | No lower bound for r_3(Z_4^n) beyond trivial or product constructions | AC-G-008 | Fixed 2026-11-29 by cross-ledger evidence: V_k3-lower omission 6 reports Elsholtz-Pach Thm 3.11 (cited in EHPS §1): r_3(Z_m^n) >= ((m+2)/2)^(n-o(n)) for even m, i.e. 3^(n-o(n)) for Z_4^n. Recorded in… |  |
| E142-G-1424 | low | fixed | Explicit EHPS constant c in r_3(F_p^n) >= (cp)^n not extracted | AC-G-017 | Fixed 2026-11-29 by V_connections V04 (and 07 §8): Elsholtz-Proske-Sauermann give any c < sqrt(7/24) = 0.5401. |  |
| E142-G-1425 | low | fixed | JLLOS refereeing status and explicit exponents | AC-G-020 | Fixed 2026-11-29/30: FOCS 2025 (V_extra-frontier-scan S15); 1/600 abelian and [N]^2, 1/178 F_2^n, 1/1200 non-abelian (V_analogues V38, V39; re-checked 2026-11-30 in arXiv HTML v2). |  |
| E142-G-1426 | low | fixed | Best lower bounds for shifted-prime-difference-free sets unverified | AC-G-023 | Fixed 2026-11-29 by V_analogues V63: largest known N^(C/log log N) (Ruzsa 1984, per Green's list). |  |
| E142-G-1427 | low | fixed | Polynomial progressions of length >= 4 with distinct degrees | AC-G-026 | Fixed 2026-11-29 by V_analogues V47: Shao-Wang give N/(log N)^c for all distinct-degree progressions. |  |
| E142-G-1428 | low | fixed | arXiv:2608.19525 (KMTT) seen by title only | AC-G-027 | Fixed 2026-11-30: note 21 read arXiv HTML 2608.19525v1 (polylogarithmic bounds with shifted-prime differences; cites Raghavan's abstract form). |  |
| E142-G-1429 | low | fixed | Diananda-Yap formula recalled, not fetched | AC-G-038 | Fixed 2026-11-29 by V_analogues V72 (Hassler-Treglown, INTEGERS 26 (2026) #A97, Thm 1). |  |
| E142-G-1430 | low | fixed | Rankin/O'Bryant exponent not re-verified in scope | AC-G-041 | Fixed 2026-11-29 by V_analogues V30 (O'Bryant EJC 18 P59); C9. |  |
| E142-G-1431 | low | fixed | Raghavan's F_q^n Theorem 1.5 (exponent 1/5) missing from 06 | AC-G-057 | Fix recorded 2026-11-30 in AC_claims AC-C-024 (confirmed by V_k3-upper V02, V03). | SP-39 |
| E142-G-1432 | low | fixed | Has the EHPS improvement been propagated in print to RS graphs, removal bounds, W(3,r), NIH? | AC-G-067 | Fixed 2026-11-30: Hunter arXiv:2507.05231 §1 discusses it (per V_k3-lower V19): EHPS would have helped triangle removal had the corners progress not existed; records come from corners. |  |
| E142-G-1433 | low | fixed | Kong-Shangguan-Wang seen only via MathWorld | AC-G-071 | Fixed 2026-11-29 by V_connections V33 (arXiv:2611.05261 v1/v2). | SP-44 |
| E142-G-1434 | low | fixed | Kelley-Lyu (arXiv:2505.01587) not read | AC-G-075 | Fixed 2026-11-29 by V_connections V18 (Omega(log^(1/2) N); FOCS 2025). |  |
| E142-G-1435 | low | fixed | Context of the JLLOS ECCC '(log\\|G\\|)^(1/11)' exponent | AC-G-077 | Fixed 2026-11-29 by V_connections V17: Thm 1.6 for G = SL2(F_p) (quasirandom). |  |
| E142-G-1436 | low | fixed | omega record-chain inconsistency | AC-G-079 | Fixed 2026-11-29 by V_connections V14 (chronological once dated). |  |
| E142-G-1437 | low | fixed | erdosproblems.com/721 not fetched directly | AC-G-082 | Fixed 2026-11-29 by V_connections V30 (page read; lacks Cao and Raghavan-based bounds). |  |
| E142-G-1438 | low | fixed | Teravainen-Wang vs Grimmelt-Teravainen k = 4 discrepancy | AC-G-086 | Fixed 2026-11-29 by V_connections V31 (TW Thm 1.1 has (log log N)^(-c_4) for k = 4). |  |
| E142-G-1439 | low | fixed | 07 weird angle 9 omits the Claude-credited 3SUM/APSP refutation and OpenAI's exact-omega claim | AC-G-106 | Fix recorded 2026-11-30 in AC_claims AC-C-217 and AC-C-176 and the digest's weird angles. |  |
| E142-G-1440 | low | fixed | Ledger-added portals not integrated into 07 | AC-G-108 | Fix recorded 2026-11-30 in AC_claims and the digest portal table. | SP-44 |
| E142-G-1441 | low | fixed | Gowers' 2009 heuristics not located (08b) | BG-G-002 | Cite part I of Kalai's post together with part II. |  |
| E142-G-1442 | low | fixed | arXiv:1408.2568 unidentified (08b) | BG-G-008 | None. |  |
| E142-G-1443 | low | fixed | Small-N fits used n <= 77 only | BG-G-017 | None. |  |
| E142-G-1444 | low | fixed | Corner constants not looked up (08b) | BG-G-024 | None. |  |
| E142-G-1445 | low | fixed | k >= 4 bound forms unverified in 12 | BG-G-031 | None in this cluster. |  |
| E142-G-1446 | low | fixed | Transfer premise of the torus-slice wall | BG-G-036 | Have a non-Claude lane check note 24's transfer and theta >= 2 arguments. | SP-19 |
| E142-G-1447 | low | fixed | Lean semantics of IsAPOfLengthFree uninspected (12) | BG-G-043 | None. | SP-04 |
| E142-G-1448 | low | fixed | 12 did not read Raghavan or EHPS bodies | BG-G-049 | None. |  |
| E142-G-1449 | low | fixed | Green's '100 open problems' unopened in 12 | BG-G-050 | None. |  |
| E142-G-1450 | low | fixed | Citing papers quote Raghavan's weaker abstract form | BG-G-065 | Quote the form you use and say which. |  |
| E142-G-1451 | low | fixed | Unverified in V_beliefs-games: r_4 lower bound equals r_3's (C62) | BG-G-076 | None (watch for Hunter's paper). | SP-21; SP-22 |
| E142-G-1452 | low | fixed | Unverified: Green open-problems EHPS rendering (U06) | BG-G-101 | None. |  |
| E142-G-1453 | low | fixed | Unverified in V_blockbusting: Green-Tao r_4 bound (U09) | BG-G-104 | None in this cluster. |  |
| E142-G-1454 | low | fixed | Unverified in V_blockbusting: corners 1/178 vs 1/1200 (U10) | BG-G-105 | None. |  |
| E142-G-1455 | low | fixed | Game theory informal for the swarm, prize and benchmarks | BG-G-121, SY-G-010 | Formalise one incentive model (e.g. race-to-post versus verify) with testable predictions. \\|\\| SY-G-010: Validate with measured rates (SY-G-030) |  |
| E142-G-1456 | low | fixed | Dilemma analysis almost absent | BG-G-122, SY-G-011 | Analyse the dilemmas below with the user. |  |
| E142-G-1457 | low | fixed | Thin descriptors: irrational, psycho, creepy | BG-G-123, SY-G-013 | Address in the final report's limitations section. |  |
| E142-G-1458 | low | fixed | No dated register of null searches (before workflow 2) | BG-G-125 | Merge all clusters' null registers. |  |
| E142-G-1459 | low | fixed | Exact delta_3(19) unresolved in this folder | CO-G-051, PL-G-017, XCA-G-003, XG1-G-005, XG2-G-002 | Read note 27 when it appears; otherwise run an independent Howard/value iteration on the 14,273,328-vertex cutoff-19 graph in C. \\|\\| PL-G-017: Cite note 27 where these rows are reconciled. \\|\\| XCA-G-00… | SP-13 |
| E142-G-1460 | low | fixed | 05's KM 1/9 verification gap | CO-G-084 | Fixed 2026-11-30 by cross-cutting C2 (1/9 is arXiv-only; the best refereed exponent is 1/12). |  |
| E142-G-1461 | low | fixed | 05 omissions found by V_computation-lit | CO-G-089 | Fixed 2026-11-30 (merged into CO claims). |  |
| E142-G-1462 | low | fixed | This cluster's null searches were not registered | CO-G-097 | Fixed 2026-11-30 for the computation cluster by CO_nulls.csv. |  |
| E142-G-1463 | low | fixed | Mathlib d13f23b date and Lean v4.34.1 release notes unread | FA-G-031 | Closed 2026-11-29 by V_openai L1: d13f23b is the v4.34.1 toolchain bump of 2026-09-24 13:34 PT, ten minutes after the release. |  |
| E142-G-1464 | low | fixed | tadamcz audit page for #142 unread by note 10 | FA-G-066 | Closed 2026-11-29 by V_formal-ai V05. |  |
| E142-G-1465 | low | fixed | OpenAI reasoning trace and blog unread by note 10 | FA-G-092 | Closed 2026-11-29 by note 14 and V_openai P10, P11, P13, M4. |  |
| E142-G-1466 | low | fixed | OpenAI PDF text unread by note 10 | FA-G-093 | Closed 2026-11-29 by note 14 and V_openai. |  |
| E142-G-1467 | low | fixed | The one #142 forum comment unread by note 14 | FA-G-097 | Closed 2026-11-29 by note 10 / V13. |  |
| E142-G-1468 | low | fixed | No fidelity table for FC 142.lean against the website text | FA-G-103 | Build the table from the FA rows; user signs off. | SP-04 |
| E142-G-1469 | low | fixed | Gowers 2001 constant read only through secondary renderings | KR-G-003 | None. |  |
| E142-G-1470 | low | fixed | Venue of LSS 2402.17995 and 2402.17994 unknown | KR-G-004 | Re-check periodically; refereed record for k >= 6 stays Gowers 2001. |  |
| E142-G-1471 | low | fixed | Venue of Bloom-Sisask 2309.02353 and Raghavan 2603.27045 | KR-G-039 | Re-check before the final report. |  |
| E142-G-1472 | low | fixed | Journal status of PRN and FP | KR-G-042 | None. |  |
| E142-G-1473 | low | fixed | Fox-Pohoata answers Er73's f_4(n) = o(n^2) and Er75b IV(iv) | KR-G-048 | None. |  |
| E142-G-1474 | low | fixed | Why telescoping must start at r_3 was never stated | KR-G-049 | None. |  |
| E142-G-1475 | low | fixed | formal-conjectures PR #6898 not read | KR-G-075 | None. |  |
| E142-G-1476 | low | fixed | Green's 100 open problems not fetched by 04 | KR-G-076 | None. |  |
| E142-G-1477 | low | fixed | Rankin's year left unresolved in note 04 | KR-G-101 | None. |  |
| E142-G-1478 | low | fixed | Er80's venue unverified in notes 01 and 23 | KR-G-110 | None. |  |
| E142-G-1479 | low | fixed | EHPS venue unverified | LO-G-007 | fixed 2026-11-30 in this reconciliation (note not edited): Sauermann's page says 'Duke Mathematical Journal, to appear'; arXiv v1 only, no journal-ref, no Crossref record (re-checked 2026-11-30). Sti… | SP-18 |
| E142-G-1480 | low | fixed | GGK tables not extracted; 10^9 crossover not reproduced | LO-G-016 | fixed 2026-11-30 in this reconciliation (note not edited): 24 Q3 and V_extra-construction V14-V19 reproduced GGK's Tables 5-8 (2026-11-30). | SP-15 |
| E142-G-1481 | low | fixed | Corner constants and triangle-removal normalisation | LO-G-023 | fixed 2026-11-30 in this reconciliation (note not edited): V_k3-lower V18 and V25 (2026-11-29). |  |
| E142-G-1482 | low | fixed | GGK residue at 10^9-10^11 | LO-G-061 | fixed 2026-11-30 in this reconciliation (note not edited): V_extra-construction V16 reproduced them with a wider d search. |  |
| E142-G-1483 | low | fixed | Even-m pre-2024 bound and barrier | LO-G-080 | fixed 2026-11-30 in this reconciliation (note not edited): recorded in LO_claims. |  |
| E142-G-1484 | low | fixed | Ergezer paper not opened in 03 | LO-G-120 | fixed 2026-11-30 in this reconciliation (note not edited): covered by 21 D4 and C14/C15. |  |
| E142-G-1485 | low | fixed | Upgrade from logarithmic to natural density (90 A3) is the whole RV problem | ML-G-058 | Fixed 2026-11-30 by note 22 D5 (equivalence) and D4 (bound), as recorded in ML_claims.csv; independent check still open. | SP-33 |
| E142-G-1486 | low | fixed | No dated register of null searches existed | ML-G-060 | Fixed 2026-11-30 for cluster ML in reconciled/ML_nulls.csv; other clusters have their own files. |  |
| E142-G-1487 | low | fixed | 22: Raghavan and the theta_3 window absent | ML-G-098 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. | SP-52 |
| E142-G-1488 | low | fixed | 22: Erdos's own 'order of magnitude' reformulation and MOR Remark 1.10 omitted | ML-G-104 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-1489 | low | fixed | 22: FNV prime-gap sandwich, MOR EUROCOMB 2025, Green Problem 9 comment and FS on Conj 4.10 omitted | ML-G-105 | Fixed 2026-11-30 in reconciled/ML_claims.csv (canonical corrected statement); the note text is left unchanged as evidence. |  |
| E142-G-1490 | low | fixed | BLS Thm 1.6 and Croot-Sisask exponent read from garbled extraction | SC-G-030 | Fixed 2026-11-29 by ledger V05 (exact forms confirmed). |  |
| E142-G-1491 | low | fixed | Rankin exponent form inferred, not read | SC-G-031 | Fixed 2026-11-29 by ledger V03 (MOR eq. (2); O'Bryant abstract); cross-cutting C9. |  |
| E142-G-1492 | low | fixed | KLR 1996 bibliographic data unverified in note 09 | SC-G-044 | Fixed 2026-11-29 by ledger V25 (Acta Arith. 75(2) (1996) 133-163). |  |
| E142-G-1493 | low | fixed | Larsson's conjecture stated incompletely | SC-G-059 | Fixed 2026-11-29 by ledger V16. |  |
| E142-G-1494 | low | fixed | Green-Sawhney barrier and Bloom-Sisask method limits missing from 09's '1/2 boundary' heuristics | SC-G-060 | Merged into SC claims on 2026-11-30. | SP-38 |
| E142-G-1495 | low | fixed | Kelley-Meka v1 exponent unknown (d^11 or d^12) | SC-G-069 | Fixed 2026-11-30 by reconciler primary-source check: KM v1 Theorem 1.2 states 2^(-O(d^11)) N^2 (alphaXiv PDF reader). |  |
| E142-G-1496 | low | fixed | Second $10000 problem unidentified in note 13 | SC-G-080 | Fixed 2026-11-29 by ledger V14; recorded in SC claims. |  |
| E142-G-1497 | low | fixed | Sanders 'On certain other sets of integers' venue unverified in 13 | SC-G-089 | Fixed 2026-11-29 by ledger V25 (Crossref). |  |
| E142-G-1498 | low | fixed | teorth database stance on #142 after October 2026 | SC-G-096 | Fixed 2026-11-29 by ledger V31: STATISTICS.md holds the counts; #142 'open' (last update 2025-08-31); #3 'open (Lean)'. |  |
| E142-G-1499 | low | fixed | Contemplation absent (90 H1) | SY-G-008 | Keep current as the frontier moves | SP-57 |
| E142-G-1500 | low | fixed | No measured error rate per lane (90 H5) | SY-G-012 | Re-measure after a non-Claude re-grade |  |
| E142-G-1501 | low | fixed | Heath-Brown's exponent c | UP-G-020 | Fixed 2026-11-29 by V_k3-upper V16; carried into UP_claims 2026-11-30 PT. |  |
| E142-G-1502 | low | fixed | Heath-Brown pre-history missing from 02 | UP-G-032 | Fixed 2026-11-30 PT in UP_claims. |  |
| E142-G-1503 | low | fixed | The r_3 → w(3,k) transfer was untracked | UP-G-033 | Fixed 2026-11-30 PT in UP_claims. | SP-53 |
| E142-G-1504 | low | fixed | Uptake of Raghavan unrecorded in 02 | UP-G-034 | Fixed 2026-11-30 by 21 Q3 and UP_claims. |  |
| E142-G-1505 | low | fixed | Shao 2611.29676 unrecorded in 02 | UP-G-035 | Fixed 2026-11-30 PT in UP_claims. |  |
| E142-G-1506 | low | fixed | Bloom–Sisask 2020 §13 shift of expectations missing from 02 | UP-G-036 | Fixed 2026-11-30 PT (UP_claims row and UP_conflicts). | SP-38 |
| E142-G-1507 | low | fixed | 21's trichotomy lacks a machine-verified class | UP-G-066 | Fixed 2026-11-30 PT in UP_claims. | SP-03 |
| E142-G-1508 | low | fixed | Venue updates for Kelley–Meka citers were missing | UP-G-069 | Fixed 2026-11-30 PT in UP_claims. |  |
| E142-G-1509 | low | fixed | Brief R1 items completed by note 21 | UP-G-097 | Fixed 2026-11-30 by note 21; residual limits are listed in the rows above. |  |
| E142-G-1510 | low | fixed | Whether anything after Raghavan improves 1/6 on arXiv | UP-G-102 | Fixed 2026-11-30 by note 21 (residual coverage limits above). | SP-47 |
| E142-G-1511 | low | fixed | Venue status of Bloom–Sisask 1/9 | UP-G-104 | Fixed 2026-11-30 PT. |  |
| E142-G-1512 | low | fixed | Countermodel weaker than available | XCA-G-073 | Fixed 2026-11-30 by note 22 (stronger counter-model). | SP-33 |
| E142-G-1513 | low | fixed | LINK_STATUS: Kiral Zenodo DOI 'unchecked' | XG1-G-046 | mark checked |  |
| E142-G-1514 | low | fixed | No conversion table. | XG2-G-030 | Model next: add. | SP-18 |
| E142-G-1515 | low | fixed | Finite-range table stopped at D=13; now beta_3(14)=beta_3(15)=beta_3(16)=6/19 with full ce | XG2-G-042 | Model next: extend to D=17..20. | SP-13 |
| E142-G-1516 | low | fixed | No construction search beyond EHPS. | XG2-G-057 | Model next: optimize. Closed 2026-11-30 by XG2: construction searches beyond EHPS exist (555tery, Strjker, our note 24). | SP-18 |
| E142-G-1517 | low | fixed | No constant optimization. | XG2-G-058 | Model next: search. Closed 2026-11-30 by XG2: 555tery's coefficient 2.219010 (Lean, unrefereed). | SP-18 |
| E142-G-1518 | low | fixed | No LP dual computation. | XG2-G-076 | Model next: solve. Closed 2026-11-30 by XG2: Neon's probe_opposite_duals computes LP duals (unchecked). | SP-16 |
| E142-G-1519 | low | fixed | Saturation dual (maximal-but-not-maximum AP-free sets) and the 'minimum size of a maximal | XG2-G-112 | Model next: add saturation table. Closed 2026-11-30 by XG2: AS20 census in repo (recomputed, XG2-K10). |  |
| E142-G-1520 | low | fixed | Neon next: I_3 for N=53..60 | XG2-G-129 | Closed 2026-11-30 by XG2: values exist in OEIS A051013 (CC BY-SA 4.0). | SP-43 |
| E142-G-1521 | low | fixed | Neon next: state identity for k>=4 | XG2-G-130 | Closed for the computed cases 2026-11-30 (C2); a proof for all D is a two-line window argument. | SP-13 |
| E142-G-1522 | low | fixed | Neon next: classify all period-27 optima | XG2-G-133 | Closed by the Astra seat (computer-assisted); our check covers admissibility, not completeness. | SP-13 |
| E142-G-1523 | low | fixed | Section 3.7 limit: the Roth-escape tail p>60 is not closed | XMC-G-040 | Specialist check of the derivation; MCode may adopt it. | SP-13 |
| E142-G-1524 | low | fixed | Note 27 (the workflow-2 check of 8/27 named in the task) was not present when this file was written | XNE-G-096 | merge note 27's verdict into the beta rows when it lands | SP-13 |
| E142-G-1525 | low | fixed | [G35] No Lean KM/Raghavan in Mathlib | XOO-G-035 | Checked in round 2 (G61, R2-L01) and today (XOO-P6: LeanAPAP int is sorry); keep row. | SP-45 |
| E142-G-1526 | low | fixed | [CNV-5] BS 2309.02353v1 date not checked | XOO-G-103 | Closed 2026-11-30 from our V_k3-upper V06: single version, 5 Sep 2023. |  |
| E142-G-1527 | low | refuted | 'Nobody has compiled the OAI Lean library or run Comparator' | KR-G-016 | Keep the residual hole (KR-G-011). |  |
| E142-G-1528 | low | refuted | 'Gowers c_k not explicit' (model's gap) | XG1-G-036, XG2-G-026 | close B15 \\|\\| XG2-G-026: Model next: check. Closed 2026-11-30 by XG2: c_k=2^{-2^{k+9}} is explicit (XG2-PS10). | SP-49 |
| E142-G-1529 | low | refuted | 'S(K) not tabulated' (model's gap) | XG1-G-037, XG2-G-066 | cite A065825 \\|\\| XG2-G-066: Model next: compute. Closed 2026-11-30 by XG2: S(K) is OEIS A065825. | SP-09 |
| E142-G-1530 | low | refuted | Raff-Zeilberger historical table ended at D=13 (k=3), D=6 (k=4), D=5 (k=5). | XG2-G-034 | Model next: retain historical coverage. Closed 2026-11-30 by XG2: Raff-Zeilberger tabulated k=3 to D=17 and k=4 to D=8 (V_cross-model-audit V56). | SP-13 |
| E142-G-1531 | low | refuted | No count of extremal sets. | XG2-G-082 | Model next: enumerate. Closed 2026-11-30 by XG2: OEIS A262347 and our C1 count extremal sets. | SP-24 |
| E142-G-1532 | low | refuted | G1: no decay rate for alpha_{k,D} | XMC-G-001 | Restate as: the decay rate of alpha_{k,D} is the order of magnitude of r_k(N)/N (open). | SP-13; SP-52 |
| E142-G-1533 | low | refuted | G2: no converse to the local upper bound | XMC-G-002 | Cite C2 Theorem A and Corollary B. | SP-13 |
| E142-G-1534 | low | refuted | Follow-up 4: extend the bounded-period sweep beyond p<=40 | XMC-G-034 | None. | SP-13 |
| E142-G-1535 | low | refuted | Open question: is the doubling deficit unbounded? | XMC-G-036 | See XMC-G-076. | SP-34; SP-48 |

### 5.9 hole (82 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-1536 | high | open | Raghavan and OpenAI claims used as frontier without verification | AC-G-014 | Line-by-line verification (91 SP-14) and human reading of OpenAI 159 (SP-49) by other clusters. | SP-14; SP-49 |
| E142-G-1537 | high | open | No certificates for any exact value above N = 186 | CO-G-001, UP-G-099 | Certified recomputation (incremental SAT with symmetry breaking, DRAT -> LRAT -> cake_lpr), first N <= 190, then 187..211; a second lane re-checks with a different solver. \\|\\| UP-G-099: Certified reco… | SP-09; SP-17 |
| E142-G-1538 | high | open | Ergezer campaign: uncertified verdicts, sample-of-a-sample coverage, single-witness split | CO-G-008, SC-G-032 | Re-close the 25 MIP-only chunks with DRAT; test witness invariance with a second 43-witness; extend the broad pass. \\|\\| SC-G-032: Certified replay of the campaign; close T1c. | SP-17; SP-09 |
| E142-G-1539 | high | open | No team kernel replay of OpenAI family 159 | FA-G-001, KR-G-011, ML-G-013, SC-G-074, UP-G-012 | Strict replay in a Linux sandbox with user approval: build from source at 3344da5 without precompiled artifacts and without lake update; comparator with nanoda or external kernels; #print axioms for… | SP-03 |
| E142-G-1540 | high | open | No human specialist consulted | FA-G-089, KR-G-090, UP-G-072 | User decision to contact specialists (user writes all outreach). \\|\\| KR-G-090: User's decision. \\|\\| UP-G-072: Specialist review of the ladder and of Raghavan (outreach is the user's to write). | SP-49; SP-14 |
| E142-G-1541 | high | open | No independent kernel replay of 555tery | IL-G-001, LO-G-097, XCA-G-083 | Sandboxed replay at b5741cbf under Lean v4.36.0 and v4.33.1 by a human or a non-Claude model, pasting #print axioms; needs the user's approval (toolchain download). \\|\\| LO-G-097: Independent replay at… | SP-18 |
| E142-G-1542 | high | open | Strjker block condition not proved by this workflow | IL-G-002, LO-G-098 | Re-implement the full cell-triple check from the certificate format (exact LP or Farkas certificates). \\|\\| LO-G-098: Re-implement the block check from the certificate format. | SP-18 |
| E142-G-1543 | high | open | QuantitativeDensityTheorem (L2) is not a Comparator target | KR-G-013, SC-G-075 | Write a Mathlib-only Comparator challenge for QDT; bridge to FC maxCard. \\|\\| SC-G-075: Write a Mathlib-only comparator challenge for it. | SP-03; SP-02 |
| E142-G-1544 | high | open | The formula class ('explicit') is undefined | ML-G-008, XOO-G-001 | Write an argued recommendation of a class with a membership test (known shapes inside, r itself outside), for the user to decide. \\|\\| XOO-G-001: Define an admissible class (08a Q3) and test that known… | SP-04; SP-56; SP-57 |
| E142-G-1545 | high | open | The headline Lean statement is trivially closable (benchmark-gaming hazard) | ML-G-009, SC-G-113, XG1-G-018, XG2-G-010, XNE-G-032 | Screen every claimed 'formal proof of #142' against this; prefer answer-free variants (SP-04). \\|\\| SC-G-113: Propose non-vacuous variants (theta exists, liminf/limsup, negated variants) via the user.… | SP-04; SP-07 |
| E142-G-1546 | high | open | OpenAI Theorem 1.1 unread by any human | SC-G-073 | Human verification and an explicit eps_k. | SP-49 |
| E142-G-1547 | high | open | No human and no non-Claude check of any dossier-derived theorem | SY-G-007 | 91 s5 cross-family pairings; a specialist pass (P10) arranged by the user | SP-01; SP-05; SP-06; SP-33 |
| E142-G-1548 | high | open | Certificates and artifacts not replayed | UP-G-081 | Sandboxed replays with the user's approval. | SP-12; SP-17 |
| E142-G-1549 | medium | open | Lu and LaVerdi cap-set certificates not replayed | AC-G-001 | Re-implement the admissibility and spectral checks from Lu's paper text (not his code) in a non-Claude lane; compare products exactly. | SP-12 |
| E142-G-1550 | medium | open | None of the 2026 square-difference lower-bound claims replayed | AC-G-024 | Replay the claimed constructions with exact arithmetic. |  |
| E142-G-1551 | medium | open | Sidon 2026 certificates unrefereed; Hou-Zhao Lemma 2.1 unreviewed | AC-G-035 | Independent review of Hou-Zhao Lemma 2.1. |  |
| E142-G-1552 | medium | open | Ledgers have no ledger | BG-G-117 | Spot-check every ledger correction that carries weight against its primary source. |  |
| E142-G-1553 | medium | open | C1's UNSAT steps carry no certificate | CO-G-002 | Emit DRAT-style or search-tree certificates, or rerun N <= 152 with a SAT/CP-SAT encoding using the same window cardinalities. | SP-09 |
| E142-G-1554 | medium | open | Counting mode shares the decision mode's pruning code; orbit counts have no external reference | CO-G-004 | Independent counter (BDD or #SAT) for N <= 140; submit orbit counts to OEIS only after independent replication. | SP-24 |
| E142-G-1555 | medium | open | Wroblewski BEST.TXT records without database witnesses | CO-G-014 | Reconstruct witnesses from the 'Theorem n' constructions on Wroblewski's site and check them. | SP-10; SP-11 |
| E142-G-1556 | medium | open | Code agreement is evidence, not proof; nothing in the bounded-difference work is formalised | CO-G-047 | Formalise the certificate checker or emit LRAT-style certificates for the potentials. | SP-13 |
| E142-G-1557 | medium | open | The 875/2774 slack argument rests on one implementation | CO-G-050, XCA-G-053 | Re-implement the slack argument independently, or superseded by an exact certificate (Neon/note 27). \\|\\| XCA-G-053: Re-implement, or supersede by an independently replayed certificate (Neon / note 27). | SP-13 |
| E142-G-1558 | medium | open | No independent oracle by a different model family | CO-G-098 | Ask another model family (or a human) to replay one C1 and one C2 result from the README alone. | SP-09; SP-13 |
| E142-G-1559 | medium | open | Single kernel; nanoda disabled; no documented second-kernel or lean4checker run | FA-G-002, FV-G-017, KR-G-012 | Run nanoda or another external kernel, and lean4checker, over the target closure (SP-03 checkpoint 2). \\|\\| FV-G-017: Enable nanoda through external_kernels in the replay \\|\\| KR-G-012: Replay with nanod… | SP-03 |
| E142-G-1560 | medium | open | No run in comparator's strictest setting | FA-G-003 | Fresh workspace, no prebuilt oleans, comparator per its adversarial instructions. | SP-03 |
| E142-G-1561 | medium | open | Block-gluing lemma (A3) not formalized | FV-G-001 | Formalize the union construction, the 3-AP case split and the reciprocal comparison (estimated 150–250 lines) | SP-01 |
| E142-G-1562 | medium | open | No paranoid replay of any Lean by this team | FV-G-003 | Set up a WSL or Docker sandbox with bwrap, a v4.35+ toolchain and a Mathlib cache (needs the user's approval) | SP-03 |
| E142-G-1563 | medium | open | Spot checks are random, not targeted | IL-G-021 | Targeted sampling near cell faces and the gap band; exact case analysis. |  |
| E142-G-1564 | medium | open | No toy-group falsification run of Kıral's Prop 5.1 | IU-G-028 | Implement the F_3^n analogue of Step 4 and check the inequalities numerically on random sets. | SP-14 |
| E142-G-1565 | medium | open | Proposition D / Lemma G, the D3 density refinement and the D6 dichotomy are unreviewed | KR-G-033 | Review by a different model family or a human; Lean formalisation. | SP-06 |
| E142-G-1566 | medium | open | Cubic-level-set computation and 'reason within the shape' are own heuristics | KR-G-034 | Formulate and prove a convexity wall for a precise class. | SP-20 |
| E142-G-1567 | medium | open | Moser 1953 rests on OCR | LO-G-003 | Obtain a clean scan of Canad. J. Math. 5 (1953) 245-252 and re-derive the count and constant. | SP-46 |
| E142-G-1568 | medium | open | Monotonicity of the Ellenberg-Gijswijt constants J_p | LO-G-024 | Prove J_p is decreasing, or cite a source. | SP-19 |
| E142-G-1569 | medium | open | Range-capped and unclosed block maxima | LO-G-056 | Symmetry-reduced SAT/CP over the affine group; D_3(5) >= 36 would beat the F_5 record. | SP-18 |
| E142-G-1570 | medium | open | Unaudited code behind [PROVEN-comp] | LO-G-057 | Second implementations for the remaining items. | SP-15; SP-18 |
| E142-G-1571 | medium | open | Crossover certification ignores translates and caps m | LO-G-058 | Re-run every threshold with arbitrary translates and a wider m-range. | SP-15 |
| E142-G-1572 | medium | open | Relaxed reducibility outside the walls | LO-G-068 | Re-run the Z_5^2 search under relaxed reducibility. | SP-18; SP-19 |
| E142-G-1573 | medium | open | EHPS finite-N crossover not recomputed | LO-G-093 | Exact implementation. | SP-15 |
| E142-G-1574 | medium | open | Ephemeral code, no run log or manifest | LO-G-095 | Archive the scripts with hashes in the project's computation folder. |  |
| E142-G-1575 | medium | open | Wroblewski's lower bounds have no witnesses | LO-G-118 | Locate or recompute witnesses. | SP-09 |
| E142-G-1576 | medium | open | Derived results D1-D7, P1-P5 are unrefereed and not formalized | ML-G-052 | Have a different model family check D3, D4 and P1; formalize D1-D5 (short proofs). | SP-33; SP-04 |
| E142-G-1577 | medium | open | Unverified trust base | PL-G-005 | Optional: a verified checker (for example a Lean or CakeML-style checker) for the edge inequalities. | SP-13 |
| E142-G-1578 | medium | open | Unique non-Szekeres maximisers (N = 74, 84, 104, 114) not examined | SC-G-007 | Parse the A262347 listing file or recompute with C1's code; tabulate invariants. | SP-24 |
| E142-G-1579 | medium | open | Ledger left several note-09 items unchecked | SC-G-047 | Assign to a second ledger pass. |  |
| E142-G-1580 | medium | open | Exact-value provenance needs one careful sentence | SC-G-061 | Report writer: state the provenance tension as recorded in SC conflicts. | SP-09 |
| E142-G-1581 | medium | open | Look-elsewhere effect not checked for 'strange coincidences' | SC-G-066 | Apply a look-elsewhere count before reporting coincidences. |  |
| E142-G-1582 | medium | open | No live LLM probing | SC-G-090 | Optional: dated probes with recorded transcripts (no personal data). |  |
| E142-G-1583 | medium | open | LeanAPAP finite-field theorem: transitive soundness unchecked | UP-G-009 | Build a pinned commit in a sandbox, run #print axioms ff and lake check --paranoid (with the user's approval). | SP-45 |
| E142-G-1584 | medium | open | Elementary properties do not force an asymptotic | XCA-G-020, XG2-G-063 | Use AP-specific input at relative precision 1+o(1). \\|\\| XG2-G-063: Model next: no-go. | SP-33; SP-48 |
| E142-G-1585 | medium | open | Partition-function fits lack proved error | XCA-G-024 |  |  |
| E142-G-1586 | medium | open | Certificates store recipes, not potentials | XCA-G-052 | Store h (or its hash) and an independent checker. | SP-13 |
| E142-G-1587 | medium | open | Entropy bridge ratio has no visible trend at small N | XG1-G-011 | use A051013 to n=80 before extrapolating | SP-43 |
| E142-G-1588 | medium | open | E18: vacuous verifications presented as passes | XG1-G-066, XG2-G-159 | add negative tests that can fail (00 §(a) BS-B05/B06) \\|\\| XG2-G-159: Replace with consistency tests that can fail. |  |
| E142-G-1589 | medium | open | LSS constants enormous; no effective finite-N. | XG2-G-049 | Model next: explicit. | SP-49 |
| E142-G-1590 | medium | open | Certificates not archived. | XG2-G-067 | Model next: DRAT/LRAT. | SP-09 |
| E142-G-1591 | medium | open | No regression test for table consistency: repo lab/tests has no subadditivity, increment-i | XG2-G-107 | Model next: add g1 checks to CI. |  |
| E142-G-1592 | medium | open | The k>=65 separation (r_3 = o(r_k), i.e. r_3/r_k -> 0, via Rankin r_k >= N exp(-c (log N)^ | XG2-G-109 | Model next: state dependency in FINDINGS/FO09. | SP-05 |
| E142-G-1593 | medium | open | H2: plateau lengths unknown | XMC-G-007 | Certify beta_3(19..26). | SP-13 |
| E142-G-1594 | medium | open | H3: certificate size | XMC-G-008 | Store each potential or its SHA-256 with the certificate. | SP-30 |
| E142-G-1595 | medium | open | The verifier does not cover the headline values | XMC-G-060 | Add stages and store the potentials or their hashes. | SP-09 |
| E142-G-1596 | medium | open | The falsification list misses an upper certificate below a published value | XMC-G-061 | Add the condition. |  |
| E142-G-1597 | medium | open | Certification status of published bounded-difference values | XMC-G-077 | Certify the remaining R-Z entries (C2 suggestion 1). | SP-13 |
| E142-G-1598 | medium | open | F33 Zero control over infinite sparse sequences of exceptional scales (log-density-1 theorems) | XNE-G-033 | SP-33 | SP-33 |
| E142-G-1599 | medium | open | Maker-Breaker 'negative test' re-reads the probe's own JSON | XNE-G-069 | none |  |
| E142-G-1600 | medium | open | No archived build, leanchecker, comparator or nanoda logs; claimed exit codes cannot be audited | XNE-G-080 | rebuild and archive logs |  |
| E142-G-1601 | medium | open | [XOO finding] Lean files copy definitions instead of importing them | XOO-G-137 | Import from a pinned upstream when ported. | SP-02 |
| E142-G-1602 | medium | open | [XOO finding] Negative control too weak | XOO-G-138 | Add a control that a wrong 'answer' fails. | SP-04 |
| E142-G-1603 | medium | open | [XOO finding] Build log lacks command and toolchain | XOO-G-140 | Record the full D§1 pipeline output. | SP-03 |
| E142-G-1604 | medium | unknown | The literature search did not establish historical priority for the exact pair and minimax | XG2-G-095 | Model next: credit proved inputs and existing finite computations. |  |
| E142-G-1605 | low | accepted | The headline formal statement is vacuous (answer := r closes it) | FA-G-010, FV-G-007 | Check every claimed formal proof of #142 against the tautology; score progress only on SP-04-style variants. \\|\\| FV-G-007: Use answer-free and negated variants (FV142Variants) as the non-vacuous layer… | SP-04; SP-07 |
| E142-G-1606 | low | accepted | This note's computations are non-blind, unsealed and ephemeral | SY-G-028 | A cross-family re-run from the written rules removes the dependence |  |
| E142-G-1607 | low | accepted | Countermodel: elementary properties do not force an asymptotic | XG1-G-014 | keep (our note 22 has a similar counter-model) | SP-48; SP-56 |
| E142-G-1608 | low | accepted | Optimal period can exceed any searched bound | XMC-G-005 | Report the search bound with every witness-based claim. | SP-13 |
| E142-G-1609 | low | accepted | H1: the period-177 optimum at D=12 escapes bounded-period methods | XMC-G-006 | None. | SP-13 |
| E142-G-1610 | low | accepted | F34 Non-commuting limits D -> inf and beta -> inf collapse bulk pressure to 0 | XNE-G-034 | none |  |
| E142-G-1611 | low | accepted | F35 2-swap Glauber dynamics is NOT ergodic on E_3(N) | XNE-G-035 | independent recomputation of 2-swap components | SP-24 |
| E142-G-1612 | low | fixed | Code common-mode inside C2's 'independent' scripts | CO-G-048 | Fixed 2026-11-29 by V_cross's independent rebuild (for the items it checked). |  |
| E142-G-1613 | low | fixed | Same-author verification presented as independent | XCA-G-042 | Fixed 2026-11-29 PT: C2's right-to-left solver and V's pair enumeration reproduce all 50 rows independently. |  |
| E142-G-1614 | low | fixed | r definition d>0 vs d!=0 needs audit. | XG2-G-018 | Model next: audit. Closed 2026-11-30 by XG2: audit done (FORMALIZATION §3; GR31). | SP-04 |
| E142-G-1615 | low | fixed | [R2-B01] BLS restriction from Lemma 3.2 | XOO-G-096 | Confirmed by 22 Q2 (with two further causes). | SP-43 |
| E142-G-1616 | low | refuted | '~ needs an eventually nonzero answer' (F03) | XG1-G-019, XG2-G-011 | close S03 \\|\\| XG2-G-011: Model next: add forall^f N, answer k N != 0. Closed 2026-11-30 by XG2: redundant (AS11, GR30). | SP-04 |
| E142-G-1617 | low | refuted | [G02] FC statement vacuous once answer := r | XOO-G-002 | Closed 2026-11-30 as a hole: G68 reclassified it as the documented upstream convention (AGENTS.md L39-41); keep row. | SP-04 |

### 5.10 blindspot (145 rows)

| ID | Sev | Status | Title | Members | Next step | SP |
|---|---|---|---|---|---|---|
| E142-G-1618 | high | open | A negative answer to #142 is rarely considered | SC-G-116, XOO-G-019 | Fix a function class and look for constraints the Codex countermodel violates. \\|\\| XOO-G-019: Pursue the Hardy-field refutation route (22 Q1). | SP-56 |
| E142-G-1619 | medium | open | 06's mechanism derivations not checked against literature | AC-G-046 | Have a non-Claude lane referee the derivations. |  |
| E142-G-1620 | medium | open | Heavy reliance on Tao's crowd-sourced constants pages | AC-G-047 | Cite with snapshot dates and commit hashes (4a: 8c59cdcfbb). |  |
| E142-G-1621 | medium | open | Analogue selection favours problems with numeric constants | AC-G-048 | Add structure-type analogues (stability, inverse theorems). | SP-51 |
| E142-G-1622 | medium | open | Continuous / dimension analogue absent from 06 | AC-G-056 | Verify Keleti's construction from the primary source before citing. |  |
| E142-G-1623 | medium | open | Multiplicative asymptotics are invisible to every portal found | AC-G-096 | State the reading explicitly (cross-link the meaning cluster, 08a). | SP-04 |
| E142-G-1624 | medium | open | Statistical-physics, economics and mechanism-design portals not searched; quantum only partly | AC-G-097 | Targeted searches per domain; read arXiv:2609.40273. |  |
| E142-G-1625 | medium | open | Model-theory portals (stable/NIP arithmetic regularity) not searched | AC-G-098 | Search arithmetic regularity for stable/NIP sets. |  |
| E142-G-1626 | medium | open | Belief record is missing key voices | BG-G-003 | Targeted reads of paper introductions, talk slides and blogs; log each search in BG_nulls.csv. | SP-52 |
| E142-G-1627 | medium | open | No barrier against super-Behrend constructions in general | BG-G-010 | Define a precise construction class and prove a shape barrier for it (convexity wall). | SP-19; SP-20; SP-38 |
| E142-G-1628 | medium | open | No base rate for 'long-standing constructions are sharp' | BG-G-018 | Compile a reference class (cap sets, Sidon sets, Turan numbers, corners, sum-free sets) with outcomes. | SP-52 |
| E142-G-1629 | medium | open | No published quantitative elicitation of expert credences | BG-G-026 | A structured elicitation would need human experts; record as a gap only (outreach is the user's). | SP-52 |
| E142-G-1630 | medium | open | 12 was not cross-checked against other models | BG-G-045 | Map each 12 idea to the other teams' registers by dedup key. |  |
| E142-G-1631 | medium | open | No probabilistic or heuristic model predicts beta_3 | BG-G-118, LO-G-064, XOO-G-042 | Build a heuristic model that predicts beta_3 and can be tested on model groups. \\|\\| LO-G-064: Targeted literature search; build a model in the diagonal setting. \\|\\| XOO-G-042: Our 24 Q4 and 08b address… | SP-52; SP-08 |
| E142-G-1632 | medium | open | Grok seat lab may hold DRUP certificates for part of the exact-value range | CO-G-012 | Read grok-dossier/lab read-only and list any certificate files for exact values; replay only with approval. | SP-09 |
| E142-G-1633 | medium | open | Repeated count prefix 1, 4, 14, 41, 99 after T_4 and T_5 is unexplained | CO-G-017 | Derive the near-T_k optima explicitly from A262347's companion sets; test the prediction at T_6 only if counts become computable. | SP-24 |
| E142-G-1634 | medium | open | Auditor's own blind spots | CO-G-075 | Add product-family lower bounds to Table C. |  |
| E142-G-1635 | medium | open | Density-maximizing words can switch orbits | DL-G-005, XCA-G-069 | Restate the D-flow claims in our dossier with this quantifier convention, and check whether any of our statements assume a unique maximizing orbit. \\|\\| XCA-G-069: Reword E49/G05; use invariant measure… | SP-13 |
| E142-G-1636 | medium | open | How much of §§3–10 exists in Lean | FA-G-025 | Dependency map of the Lean against the paper's sections. | SP-49 |
| E142-G-1637 | medium | open | Novelty of triangular polynomial cells unassessed | FA-G-027 | Specialist comparison; human-only verdict. | SP-49 |
| E142-G-1638 | medium | open | Search for 2025–2026 bounds for k >= 4 not exhaustive | FA-G-033 | R1 frontier sweep with database searches. |  |
| E142-G-1639 | medium | open | Forum 'robot' counter semantics and pre-freeze moderated AI claims | FA-G-062 | Ask the site via the user, or read the FAQ. |  |
| E142-G-1640 | medium | open | No curated human ledger of AI events after 2026-06-30 | FA-G-073 | Prefer primary repos and arXiv for July–November 2026 events. |  |
| E142-G-1641 | medium | open | Non-English AI-for-math activity on r_k(N) unsearched | FA-G-074 | Assign to the OpenCode Go lane (91 §5). |  |
| E142-G-1642 | medium | open | Selection bias toward positive AI reports | FA-G-075 | Record null attempts in the null register. |  |
| E142-G-1643 | medium | open | teorth refresh behaviour for #142 | FA-G-076 | Read teorth CONTRIBUTING on variants. |  |
| E142-G-1644 | medium | open | Prize payability for an AI-produced result | FA-G-077 | Question for the payer, through the user only. |  |
| E142-G-1645 | medium | open | Was any AI credited with 'solving' the false formal statements? | FA-G-104 | Search FC issues, forums and trackers for such claims. |  |
| E142-G-1646 | medium | open | Junk-value review of the variant statements by one model | FV-G-019 | Independent review by a different model family or a human | SP-04 |
| E142-G-1647 | medium | open | Lipnik's 2023 thesis not read | IL-G-009 | Locate the TU Graz repository copy and read Chapter 5. | SP-19 |
| E142-G-1648 | medium | open | Strjker's Theorem W not analysed against W2 | IL-G-017 | Check Theorem W's proof and its relation to the 2/5 wall. | SP-19 |
| E142-G-1649 | medium | open | Other imported claims not re-read today | IL-G-030 | Re-read the primary sources. |  |
| E142-G-1650 | medium | open | The random-difference analogue r_k^(D)(n) was never posed as an asymptotic problem | IU-G-020 | Record it as a portal; a possible adjacent toy problem. |  |
| E142-G-1651 | medium | open | Er75b p.307 joint Erdős–Szemerédi conjecture not re-read | IU-G-025 | The sources lane re-reads Er75b pp. 299–310. | SP-05 |
| E142-G-1652 | medium | open | Non-English, older and offline literature not searched | KR-G-024, UP-G-077 | Specialist or library search. \\|\\| UP-G-077: Targeted searches (brief R6). |  |
| E142-G-1653 | medium | open | No numerical exploration of r_{k+1} - r_k beyond OEIS | KR-G-046 | Exact computations beyond the b-files. | SP-06; SP-35 |
| E142-G-1654 | medium | open | Szemerédi's own writings 1974-1990 not checked | KR-G-055 | Read the papers. |  |
| E142-G-1655 | medium | open | Problems touching r_k outside the AP tag not enumerated | KR-G-070 | Enumerate the teorth DB by keyword. | SP-44 |
| E142-G-1656 | medium | open | The site shows no statuses since 6 Oct 2026 | KR-G-080 | Cite teorth statuses with dates. |  |
| E142-G-1657 | medium | open | Soifer (2024, ch. 38) priority discussion unread | KR-G-129 | Read the chapter. |  |
| E142-G-1658 | medium | open | Citing papers read at abstract level only | LO-G-010 | Full-text skim of the 24 Semantic Scholar / 28 OpenAlex citing works for new constructions. |  |
| E142-G-1659 | medium | open | Combinatorial degenerations and tensor methods for 3-APs in Z | LO-G-014 | Survey CFTZ and Hametner-Solymosi for a 3-AP adaptation. | SP-54 |
| E142-G-1660 | medium | open | Unchecked by both the note and its ledger | LO-G-082 | See linked rows. | SP-12; SP-14 |
| E142-G-1661 | medium | open | Lower-bound searches missed non-arXiv venues | LO-G-096 | Include GitHub and Zenodo in every frontier sweep. |  |
| E142-G-1662 | medium | open | Computability of theta_k and c_k is open in principle | ML-G-019 | Determine whether any natural Pi^0_3 property forces computability of the limit; low priority. | SP-52 |
| E142-G-1663 | medium | open | No MathSciNet, zbMATH or journal full-text access | ML-G-034, IL-G-011, IU-G-014 | Run the logged searches in zbMATH Open and MathSciNet (human access). \\|\\| IL-G-011: Run the same queries there (a human with access). \\|\\| IU-G-014: A human with a subscription runs MathSciNet and Schol… | SP-05; SP-48 |
| E142-G-1664 | medium | open | No systematic scan for 2026 papers on regular variation or the existence of an asymptotic | ML-G-035 | Cross-check note 21's scan for RV/existence claims; extend the arXiv listing scan. | SP-14 |
| E142-G-1665 | medium | open | No tangent-profile (blow-up limit) theory for r_k searched | ML-G-050 | Search regular-variation literature for profile/tangent methods. | SP-48 |
| E142-G-1666 | medium | open | Equivalence ladder not re-derived with MOR's lossy product inequality | ML-G-055 | Re-derive D1/D5 under r(m)r(n) <= C r(mn). | SP-33 |
| E142-G-1667 | medium | open | Classification of all D = 19 optima not checked | PL-G-012 | Enumerate the tight subgraph's cycles of mean 8/27 with an own program. | SP-13 |
| E142-G-1668 | medium | open | Published literature on bounded-step 3-AP-free densities not searched beyond note 09 | SC-G-018 | Locate and read the Raff thesis / Raff-Zeilberger material; record the search with dates. | SP-13 |
| E142-G-1669 | medium | open | All structural data are pre-asymptotic | SC-G-034, XOO-G-023 | Adopt a minimum-sample and look-elsewhere policy before stating patterns. \\|\\| XOO-G-023: Never fit asymptotics to OEIS data (05 Q5). | SP-09 |
| E142-G-1670 | medium | open | Negative findings are search-dependent and unlogged | SC-G-035 | Keep SC_nulls.csv as the dated register and re-run key searches with logs. |  |
| E142-G-1671 | medium | open | Almost-APs (tolerant progressions) not researched | SC-G-037 | Decide whether the variant is in scope; if so, search. |  |
| E142-G-1672 | medium | open | Rudin's question on squares in APs not followed | SC-G-045 | Optional; tangential to r_k. |  |
| E142-G-1673 | medium | open | Off-site AI claims about #142 not searched | SC-G-097 | Dated search of Zenodo, GitHub, AI sites for #142 claims. |  |
| E142-G-1674 | medium | open | Low-yield commentary not read | SC-G-099 | Optional. |  |
| E142-G-1675 | medium | open | Identity of the third-party comparator runs | SY-G-035 | Read the run reports' provenance; a team replay (SP-03) | SP-03 |
| E142-G-1676 | medium | open | Behrend sets as Bohr-set-like containers in the increment endgame | UP-G-006 | Compute container parameters of Behrend/EHPS sets and compare with increment costs. | SP-28 |
| E142-G-1677 | medium | open | F_q[t] analogues of the quasi-polynomial bounds | UP-G-016 | Literature search; consider F_q[t] as an intermediate model. |  |
| E142-G-1678 | medium | open | Bourgain 1999/2008 and Sanders 2011/2012 read only through abstracts and tables | UP-G-023 | Read the full texts. |  |
| E142-G-1679 | medium | open | Secondary commentary on Kelley–Meka's limits not read | UP-G-027 | Read for the authors' own view of limits. | SP-38 |
| E142-G-1680 | medium | open | The arXiv sweep is keyword-limited | UP-G-075 | Category listing scans for Jun–Nov 2026. |  |
| E142-G-1681 | medium | open | The 23–24 Nov listing covers math.CO and math.NT only | UP-G-076 | List those categories. |  |
| E142-G-1682 | medium | open | Uniqueness covers periodic optimizers only | XCA-G-005 | State uniqueness claims with invariant-measure quantifiers. | SP-13 |
| E142-G-1683 | medium | open | PoC <= Delta and unequal splits untested | XCA-G-054 | Prove or refute PoC <= Delta; extend to unequal splits. | SP-13; SP-24 |
| E142-G-1684 | medium | open | Minimal automaton of the window language not computed | XCA-G-055 | Compute the Myhill-Nerode minimal automaton for small D. | SP-13 |
| E142-G-1685 | medium | open | No k >= 4 lower-bound construction beating the inherited k = 3 one | XG1-G-035 | keep | SP-22 |
| E142-G-1686 | medium | open | 'Common belief 1/2' is folklore with no published derivation | XG1-G-043, XG2-G-013 | keep (our 03/08b agree) \\|\\| XG2-G-013: Model next: formalise/test. | SP-53 |
| E142-G-1687 | medium | open | Lower-bound constant 2.667 not optimal; no systematic optimization. | XG2-G-022 | Model next: search. | SP-18 |
| E142-G-1688 | medium | open | beta_3(12)=56/177; 177-cycle unique; period 19 reoptimization; 2/3363 drop. | XG2-G-035 | Model next: analyze. | SP-13 |
| E142-G-1689 | medium | open | 54/202 lattice; 13 minimal sufficient; 19 maximal insufficient; same density, different co | XG2-G-036 | Model next: dedupe case. | SP-13 |
| E142-G-1690 | medium | open | Density 4/9 plateau D=4..8; 56/177 at 12; 6/19 at 13; period jumps. | XG2-G-041 | Model next: explain. | SP-13 |
| E142-G-1691 | medium | open | Corollary: the D-flow decay rate is locked to the N-flow (\\|log(1/beta(D)) - G_3(L_D)\\| <= l | XG2-G-044 | Model next: state precisely. | SP-13 |
| E142-G-1692 | medium | open | No finite-field -> integer transfer theorem. | XG2-G-046 | Model next: compression. | SP-32 |
| E142-G-1693 | medium | open | Convex geometry underexplored; midpoint-free. | XG2-G-047 | Model next: Brunn-Minkowski. | SP-20 |
| E142-G-1694 | medium | open | No span asymptotic. | XG2-G-061 | Model next: S(K). | SP-09 |
| E142-G-1695 | medium | open | 20-term plateau N=174..193/40. | XG2-G-065 | Model next: analyze. | SP-09 |
| E142-G-1696 | medium | open | Exact lane not asymptotic. | XG2-G-069 | Model next: tiers. | SP-09 |
| E142-G-1697 | medium | open | Non-unique extremal sets. | XG2-G-081 | Model next: enumerate. | SP-24 |
| E142-G-1698 | medium | open | Supersaturation 'locking' lens (opposite of extremal): m(N,t) = min number of 3-APs in a s | XG2-G-105 | Model next: extend; compare with Croot-type supersaturation. | SP-41 |
| E142-G-1699 | medium | open | Tao's crowdsourced optimization-constants page has entries for cap sets etc. but no 'Behre | XG2-G-108 | Model next: owner decides. | SP-18 |
| E142-G-1700 | medium | open | Complexity lens: the tally language {(1^N,1^m): r_3(N) >= m} is in NP and sparse, so by Ma | XG2-G-111 | Model next: promote to FINDINGS as gap. | SP-30 |
| E142-G-1701 | medium | open | Neon's Lean and Rust were not rebuilt or run by us; kernel and certificate claims rest on Neon's printed outputs | XNE-G-089 | non-Gemini replay (SP-13 (a); Lean rebuild) | SP-13 |
| E142-G-1702 | medium | open | lab/neon_plateau_replay (another model's C++ replay of beta_3(19..26)) not run or audited; lead only | XNE-G-094 | audit as part of SP-13 (a) | SP-13 |
| E142-G-1703 | medium | open | [G11] Site lists #142 as formalised | XOO-G-011 | The fact is true (formalized=yes, formal_status=unformalized); the vacuity framing was refuted by G68 but never retracted; reword. | SP-04 |
| E142-G-1704 | medium | open | [G24] Horizon N ~ e^1000 | XOO-G-024 | None. | SP-15 |
| E142-G-1705 | medium | open | [G46] Fake formal proofs trivial | XOO-G-046 | Tempered by G68 (repo policy rejects tautological answers). | SP-04 |
| E142-G-1706 | medium | open | [G49] Natural-density upgrades impossible elementarily | XOO-G-050 | N02's model violates the product inequality (XOO-R); 22 D6 gives a valid model; conclusion stands. | SP-33 |
| E142-G-1707 | medium | open | [G66] 'Behrend is sharp' lacks an accounting argument | XOO-G-067 | The §3 rank/radius splits contradict the papers (V_k3-upper V03/V06/V08). | SP-38; SP-52 |
| E142-G-1708 | medium | open | [G73] Arithmetical complexity of rungs | XOO-G-074 | Our 08a Q5 (earlier) already records the classification; accompanying text has errors (R026, R028, R029). | SP-57 |
| E142-G-1709 | medium | open | [R2-L03] ff axiom status unknown | XOO-G-100 | Import chain confirmed (FiniteField -> Convolution.Order -> DummyPositivity, XOO-P6); build pending. | SP-45 |
| E142-G-1710 | medium | open | [XOO finding] Correlated verification across one model family | XOO-G-135 | Independent human or other-family checks for O1', O6, P1, D-series. | SP-05; SP-48 |
| E142-G-1711 | medium | unknown | Cross-version export compatibility is unknown | FV-G-012 | Test --from-export on a small v4.34.1 project in a sandbox | SP-03 |
| E142-G-1712 | medium | unknown | OpenAI's library is reported not to build on Windows | FV-G-027 | Check inside the sandbox | SP-03 |
| E142-G-1713 | low | open | Grok seat not inventoried | DL-G-001 | Run a cross-model reader pass over grok-dossier/ and seats/grok*.md, then map GR01-GR71 and CP01-CP17 to our claims and gaps. |  |
| E142-G-1714 | low | open | In-family leniency of the mappers untested | SY-G-016 | A non-Claude lane re-grades a random sample of XOO and XG2 rows, blind to the original verdicts |  |
| E142-G-1715 | low | open | Uninventoried lanes and the wave of AI manuscripts | SY-G-025 | Inventory the Grok seat; track non-arXiv AI claims on Erdos problems |  |
| E142-G-1716 | low | open | No comparison of beta data with asymptotic fits | XCA-G-056 | Do not fit exponents to D <= 26 data. |  |
| E142-G-1717 | low | open | Read-scope limits of the first inventory | XCA-G-068 | Covered partly by note 27; the rest remains. |  |
| E142-G-1718 | low | open | Lonely Runner portal absent from our dossier | XCA-G-084 | Add the portal to 07 and a sub-problem to 91. |  |
| E142-G-1719 | low | open | Coding/Delsarte unexplored; AP association scheme. | XG2-G-051 | Model next: scheme. |  |
| E142-G-1720 | low | open | No higher-order obstruction search. | XG2-G-055 | Model next: search. |  |
| E142-G-1721 | low | open | Hostile seats not peer review. | XG2-G-084 | Model next: calibrate. |  |
| E142-G-1722 | low | open | Method monoculture. | XG2-G-085 | Model next: portfolio. |  |
| E142-G-1723 | low | open | AI error rate unknown. | XG2-G-086 | Model next: measure. |  |
| E142-G-1724 | low | open | Team's own blindspots. | XG2-G-091 | Model next: matrix. |  |
| E142-G-1725 | low | open | Five-step global minimax remains between 1/3 and 16/37. | XG2-G-094 | Model next: unbounded step lists. |  |
| E142-G-1726 | low | open | Anything x W | XG2-G-117 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1727 | low | open | All x W | XG2-G-118 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1728 | low | open | Nothing x W | XG2-G-119 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1729 | low | open | Opposite x W, Distorted x W, Weird x W (partial), Insane x W (partial) | XG2-G-120 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1730 | low | open | 'Unusual' row almost empty | XG2-G-121 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1731 | low | open | 'Unreasonable' row thin | XG2-G-122 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1732 | low | open | 'Bizarre' row thin | XG2-G-123 | Model: fill or prove empty. XG2: our 06/09/21 cover finite groups (Sabatini 2611.14464), function fields and F_q^n partly. |  |
| E142-G-1733 | low | open | Model identity and version unrecorded | XMC-G-074 | Record base model, version and runtime at run time. |  |
| E142-G-1734 | low | open | seats/neon.md and seats/neon-report.md (out-of-corpus Neon material) not read | XNE-G-090 | read in a later pass |  |
| E142-G-1735 | low | open | GLM lab/out data used in Neon's wave-2 cross-checks (entropy.json, beta3_D14..16.json) not audited | XNE-G-091 | audit via the GLM mapper |  |
| E142-G-1736 | low | open | [G29] Ergodic methods cannot reach L4-L6 | XOO-G-029 | None. |  |
| E142-G-1737 | low | accepted | Credences correlated with their own sources | BG-G-020 | Present credences as one model's speculation; seek a non-Claude elicitation. | SP-52 |
| E142-G-1738 | low | accepted | No finite-N experiment can test Behrend-sharpness | BG-G-039 | Use model groups and certified constructions; never fit exponents to small N. |  |
| E142-G-1739 | low | accepted | Divergent ideas favour reframing over hard estimates | BG-G-044 | Rank ideas by their testable lemmas (91 does this). |  |
| E142-G-1740 | low | accepted | Notation collisions hide relevant items from keyword sweeps | UP-G-100 | Add category and phrase filters to future sweeps. |  |
| E142-G-1741 | low | accepted | D-flow locked to the N-flow | XG1-G-009 | keep; it implies D1 is equivalent to O-C1 | SP-13 |
| E142-G-1742 | low | accepted | 54/202 lattice: equal density from different constraint families (a dedupe test) | XG1-G-044 | merge on witness + validity range, not on the number |  |
| E142-G-1743 | low | accepted | Checked the classic fake-formalization trap in OpenAI Model.lean (Real.rpow of negative ba | XG2-G-103 | Model next: none; record as checked. | SP-49 |
| E142-G-1744 | low | accepted | Density-maximizing infinite words can switch between maximizing orbits with zero-density p | XG2-G-115 | Model next: retain invariant measures and interval quantifiers. | SP-13 |
| E142-G-1745 | low | accepted | BL3: the 4/(D+1) coincidence | XMC-G-011 | None. |  |
| E142-G-1746 | low | accepted | BL4: eye-counting binary words | XMC-G-012 | Generate Table 1 from data. |  |
| E142-G-1747 | low | accepted | F38 Exact opposite spatial localization of max vs min maximal sets (N = 36) | XNE-G-038 | none | SP-24 |
| E142-G-1748 | low | accepted | F41 Center-play inversion ('mirror poisoning') in impartial 3-AP-free play | XNE-G-041 | none |  |
| E142-G-1749 | low | accepted | [R2-K04] Kıral would not move the window | XOO-G-083 | Agrees with 21 Q1. |  |
| E142-G-1750 | low | accepted | [R2-P05] Pollard-Codex says nothing about r_k's size | XOO-G-093 | Agrees with 22 weird angle 12. |  |
| E142-G-1751 | low | fixed | OpenAI reasoning trace for family 159 not read | KR-G-015 | Mine the trace for the key step and exponent. | SP-49 |
| E142-G-1752 | low | fixed | No comparison to cap set exponent. | XG2-G-032 | Model next: table. |  |
| E142-G-1753 | low | fixed | State-space identity \\|states(beta_3(D))\\| = I_3(2D) verified for D=1..16 by two independent | XG2-G-043 | Model next: state as a theorem in Lean. | SP-13 |
| E142-G-1754 | low | fixed | Cross-model register created: sibling dossiers dedupe-statused (Opus exact to N=152 + A262 | XG2-G-092 | Model next: merge audits P14. |  |
| E142-G-1755 | low | refuted | No formal definition of non-trivial. | XG2-G-019 | Model next: define. Closed 2026-11-30 by XG2: IsAPOfLengthFree defines non-trivial. | SP-04 |
| E142-G-1756 | low | refuted | No k>=4 lower bound beating r_3. | XG2-G-029 | Model next: search. Closed 2026-11-30 by XG2: false for k>=5 (Rankin/O'Bryant exponent <=1/3). | SP-49 |
| E142-G-1757 | low | refuted | BL1: self-certification through a shared graph builder | XMC-G-009 | Apply the critique to MCode's C1. | SP-09 |
| E142-G-1758 | low | refuted | BL2: bounded-period frontier 'correct by luck' | XMC-G-010 | None. | SP-13 |
| E142-G-1759 | low | refuted | F36 The 13-order-of-magnitude 'Behrend Horizon' (N = 211 vs N = 5.56e15) | XNE-G-036 | none | SP-15 |
| E142-G-1760 | low | refuted | F37 Law of Small Numbers: the 'Szekeres Triple Resurrection' and '8-Pair Nimber Illusion' | XNE-G-037 | none | SP-10 |
| E142-G-1761 | low | refuted | F39 Behrend/EHPS discrete dimension jumps cannot cause persistent O(1) oscillation | XNE-G-039 | none | SP-15 |
| E142-G-1762 | low | refuted | F40 Limit constants of computable combinatorial functions can be non-computable reals (Delta0_3) | XNE-G-040 | none |  |

## 6. Merge log

### 6.1 Merged groups

| Registry row | Members (first = representative) | Why merged |
|---|---|---|
| E142-G-0005 | XG1-G-017, XG1-G-020, XNE-G-002 | missing 3 <= k guard in erdos_142 and variants.isTheta (bug) |
| E142-G-0006 | XG1-G-067, XG2-G-160 | GLM: run log reports 'done' for crashed runs |
| E142-G-0026 | CO-G-078, XG1-G-051, XG2-G-155 | GLM state-growth forecast x1.44 per D is wrong |
| E142-G-0033 | XCA-G-065, XG1-G-092 | FINDINGS D01 misstates the Raff-Zeilberger table extent |
| E142-G-0036 | XG1-G-050, XG2-G-154 | GLM E2: 'D1 and D2 give O-C1, the cleanest route' |
| E142-G-0037 | XG1-G-052, XG2-G-151 | GLM: Salem-Spencer limit set misdescribed |
| E142-G-0039 | XG1-G-054, XG2-G-146 | GLM: R(3,k) constant asserted |
| E142-G-0041 | XG1-G-057, XG2-G-144 | GLM: label inflation |
| E142-G-0042 | XG1-G-060, XG2-G-152 | GLM: Pi^0_2 misclassification |
| E142-G-0044 | XG1-G-062, XG2-G-156 | GLM: stale best construction constant 2.667 |
| E142-G-0045 | XG1-G-074, XG2-G-147 | GLM: Kakeya in R^3 listed as open |
| E142-G-0049 | XG1-G-078, XG2-G-145 | GLM: OEIS licence misstated |
| E142-G-0050 | XG1-G-079, XG2-G-149 | GLM: 'S(K) not tabulated' (error) |
| E142-G-0051 | XG1-G-080, XG2-G-148 | GLM: 'Gowers c_k not explicit' (error) |
| E142-G-0052 | XG1-G-081, XG2-G-182 | GLM: 'containers not tried' |
| E142-G-0053 | XG1-G-082, XG2-G-178 | GLM Plan-mode report errors |
| E142-G-0172 | IU-G-010, KR-G-096, ML-G-109 | note 23's refereed-only threshold j <= 2048 (fixed in CSVs) |
| E142-G-0173 | IU-G-011, KR-G-103 | note 23's 'Bloom-Sisask exposition 1/11, ENT' (fixed in CSVs) |
| E142-G-0287 | ML-G-030, FA-G-061, SC-G-108 | 90 E3, U-12: identity behind the account jleng01 asserted |
| E142-G-0296 | BG-G-114, ML-G-059 | 90 F7: deduplication never executed across lanes (project-wide) |
| E142-G-0304 | CO-G-076, XCA-G-044 | reduced fractions drop quasi-period information |
| E142-G-0307 | FA-G-011, ML-G-016, XOO-G-004 | erdos_142 lacks 3 <= k; degenerate k (issue) |
| E142-G-0308 | FA-G-019, ML-G-015 | Mathlib rothNumberNat docstring stale |
| E142-G-0311 | FA-G-083, FV-G-015, XG1-G-088, XG2-G-172 | fork-only pin b33be91 of formal-conjectures |
| E142-G-0338 | LO-G-103, XG1-G-056 | GLM cites Hunter 2024 for the k-AP staircase |
| E142-G-0363 | XCA-G-057, CO-G-072 | attribution of the Codex files is inferred |
| E142-G-0371 | XG1-G-093, XG2-G-186 | GLM does not cite OEIS A051013 |
| E142-G-0382 | XG2-G-194, XOO-G-144 | Kiral record date written in UTC, not PT |
| E142-G-0391 | XOO-G-061, XOO-G-099 | LeanAPAP README 1/9 vs Lean 1/12 |
| E142-G-0415 | XG1-G-065, XG2-G-161 | GLM inflated coverage counts (80 lenses are 20 entries) |
| E142-G-0423 | XG1-G-113, XG2-G-164 | GLM dedupe engine merges nothing |
| E142-G-0465 | AC-G-110, FA-G-084 | name clash 'GPT 6 Astra' vs 'Astra 6.2' (accepted) |
| E142-G-0509 | BG-G-128, CO-G-096, SC-G-052, SY-G-014 | 90 C5: no minimum-sample policy (closed as a proposal by note 97) |
| E142-G-0581 | KR-G-030, XCA-G-036 | the ratio question is open for every fixed k (problem) |
| E142-G-0582 | ML-G-001, CO-G-055, SC-G-003, XCA-G-019, XOO-G-017 | 90 A1, U-10: regular variation of r_k (equivalently slow variation of r_k(N)/N) is open |
| E142-G-0583 | ML-G-002, SC-G-086, XCA-G-009, XCA-G-031, XOO-G-013, XOO-G-014 | existence (and value) of the exponent theta_3 |
| E142-G-0595 | FV-G-010, ML-G-028 | erdosproblems.com closed to AI fetchers (problem) |
| E142-G-0602 | ML-G-005, SC-G-001 | MOR Q7.1: sharp counting for k = 3, 4 |
| E142-G-0617 | XCA-G-014, XCA-G-037 | Codex entropy route (G14 and register row 7) |
| E142-G-0618 | XCA-G-017, XCA-G-033 | Codex: pointwise comparison at every D |
| E142-G-0655 | BG-G-006, SC-G-072 | Raghavan's preprint unrefereed (concern) |
| E142-G-0659 | BG-G-112, KR-G-071 | 90 E3, G4: identifiable forum users named or characterised |
| E142-G-0661 | DL-G-002, XCA-G-060, XG1-G-101, XG2-G-168 | our notes are published in the shared repository by other agents |
| E142-G-0665 | FA-G-082, XOO-G-133 | issue #8740 filed by a model lane from the user's account |
| E142-G-0674 | UP-G-002, XOO-G-080 | Kiral's AI-generated proof unverified (concern) |
| E142-G-0707 | FA-G-058, SY-G-015 | 90 F5: independent checks never counted |
| E142-G-0714 | IL-G-007, LO-G-100 | correlated AI verification of imported lower-bound claims |
| E142-G-0805 | AC-G-116, SY-G-023 | dilemma: replaying untrusted code and downloads |
| E142-G-0806 | BG-G-141, SY-G-020 | dilemma: headline policy, refereed or latest |
| E142-G-0807 | FA-G-078, SY-G-019 | dilemma: the admissible formula class |
| E142-G-0809 | IL-G-023, LO-G-104 | dilemma: which lower constant is 'the record' |
| E142-G-0811 | ML-G-067, SC-G-110 | dilemma: which k = 3 upper exponent to report |
| E142-G-0819 | IL-G-016, LO-G-077 | dilemma: whether to notify the GGK authors |
| E142-G-0837 | FA-G-008, ML-G-011, SC-G-114 | 90 D3: formal-conjectures internally inconsistent |
| E142-G-0848 | XNE-G-025, XOO-G-005 | OpenAI vs formal-conjectures extremal functions at k <= 1 (accepted) |
| E142-G-0856 | BG-G-119, LO-G-072, SC-G-067, UP-G-004 | 90 A6: no method-limit theorem for 3-APs |
| E142-G-0857 | BG-G-139, KR-G-006, UP-G-079 | EHPS 'Duke, to appear' unconfirmed |
| E142-G-0859 | FA-G-023, KR-G-001, KR-G-014, ML-G-038, UP-G-011, XOO-G-016 | 90 D5, U-01: OpenAI Theorem 1.1 unread by humans; eps_k unknown |
| E142-G-0861 | IU-G-001, XOO-G-081 | Kiral's black-box dependencies on Raghavan are unaudited |
| E142-G-0862 | SC-G-118, XCA-G-010, XG1-G-031, XG2-G-004 | Kiral's claim not verified (gap) |
| E142-G-0864 | AC-G-002, CO-G-080 | X-evolve 2.2203 unverified and unrefereed |
| E142-G-0865 | AC-G-003, LO-G-084 | Naslund's 2.2208 manuscript unlocated |
| E142-G-0875 | AC-G-025, AC-G-049 | OpenAI families 182/159/379: proofs and Lean files not inspected (same cluster, same subject) |
| E142-G-0907 | AC-G-091, LO-G-012 | barrier or optimality theory for Behrend-type constructions |
| E142-G-0916 | AC-G-111, SC-G-092, SY-G-034 | 90 B3: Peluse's newer surveys (arXiv and published versions) unused |
| E142-G-0917 | AC-G-114, SC-G-068 | 90 A11: no joint analysis of #142 with #201, #1178, #1186 |
| E142-G-0918 | AC-G-115, LO-G-108 | NOF protocols as constructions: idea only |
| E142-G-0926 | BG-G-014, BG-G-070 | Alon 2002 property-testing claim unverified |
| E142-G-0928 | BG-G-016, CO-G-083, IU-G-013, ML-G-020, SC-G-112, UP-G-007, XG1-G-030, XG2-G-005, XG2-G-020 | SP-29: no explicit constants in the modern upper bounds |
| E142-G-0929 | BG-G-019, BG-G-077, CO-G-022 | 90 A10: proof complexity of exact values |
| E142-G-0942 | BG-G-041, BG-G-103 | title-only leads of note 12 |
| E142-G-0966 | BG-G-106, SC-G-041 | Komlos-Sulyok-Szemeredi and Semchankau not read |
| E142-G-0968 | BG-G-120, SY-G-009 | 90 H2: abduction thin and structurally flawed |
| E142-G-0969 | BG-G-126, SY-G-031 | value-of-information analysis (only qualitative so far) |
| E142-G-0975 | BG-G-136, LO-G-086 | Krachun 2026 read at abstract level only |
| E142-G-0984 | CO-G-011, UP-G-089 | A003004 a(116) = 68 awaits OEIS approval; a(115) uncertified |
| E142-G-0987 | CO-G-018, SC-G-065 | SP-11 doubling-minimum pattern at 2*T_n |
| E142-G-1011 | DL-G-004, XCA-G-086 | exact beta_3(27) open |
| E142-G-1012 | FA-G-004, FV-G-009 | no Comparator challenge for QuantitativeDensityTheorem or logarithmic |
| E142-G-1013 | FA-G-006, FV-G-002, KR-G-135, XOO-G-006 | 90 D2, U-11: bridge extremalNumber = maxCard to variants.lower |
| E142-G-1015 | FA-G-009, FV-G-006, ML-G-010 | 90 D4: no non-vacuous #142 variant upstream (FV drafts are local) |
| E142-G-1016 | FA-G-012, KR-G-036, XOO-G-010 | the ratio question is formalized nowhere |
| E142-G-1018 | FA-G-014, KR-G-094 | SP-31: Rankin/O'Bryant lower bounds not in Lean |
| E142-G-1025 | FA-G-060, KR-G-072 | 90 E4: FAQ and pre-freeze forum AI rules unread |
| E142-G-1036 | FA-G-095, UP-G-090 | Costa 2609.06303: which OpenAI construction |
| E142-G-1060 | IU-G-007, XOO-G-090 | Pollard-Codex inputs (MOR first stage, Campos-Samotij Theorem A) unchecked |
| E142-G-1073 | KR-G-010, XG1-G-013, XG2-G-023 | Rankin staircase alpha_k = 1/ceil(log2 k) is not a published conjecture |
| E142-G-1079 | KR-G-028, LO-G-008 | 90 U-14: Hunter's (1 - eta) c_k remark unproven |
| E142-G-1083 | KR-G-037, ML-G-021 | novelty of the telescoping corollary (weak ratio theorem) |
| E142-G-1090 | KR-G-047, ML-G-018, XOO-G-027 | 90 A7: uniformity in k and joint (k, N) regimes |
| E142-G-1091 | KR-G-050, FA-G-090, ML-G-040, SC-G-077 | 90 E1, U-13: Erdos's primary wording (Er80, Er81, Er97c, Va99) unread |
| E142-G-1101 | KR-G-063, LO-G-111, SC-G-006 | 90 A15: first failure of Szekeres's equality |
| E142-G-1106 | KR-G-068, SC-G-079 | Combinatorics Foundation prize policy unknown |
| E142-G-1128 | LO-G-020, ML-G-017, SC-G-019, XOO-G-028 | 90 A9: [N] versus Z_N exact constants and conventions |
| E142-G-1152 | LO-G-083, UP-G-094 | 90 A13: Lu and LaVerdi cap-set bounds unrefereed and unreplayed |
| E142-G-1178 | ML-G-045, LO-G-004, SC-G-083 | Erdos-Turan 1936 not read |
| E142-G-1203 | SC-G-020, XG1-G-012, XG2-G-064 | order of the saturation number s_3(N) |
| E142-G-1234 | UP-G-008, XOO-G-088 | no explicit version of Raghavan's argument |
| E142-G-1274 | XG1-G-003, XG2-G-037 | GLM D05: slow variation of beta (the 'cleanest route') |
| E142-G-1275 | XG1-G-004, XG2-G-040 | GLM D08: pointwise control of exceptional cutoffs |
| E142-G-1277 | XG1-G-025, XG2-G-008 | formula class undefined (gap) |
| E142-G-1278 | XG1-G-028, XG2-G-033, XNE-G-029 | G_3 window; the exponent limit may not exist (gap) |
| E142-G-1279 | XG1-G-032, XG2-G-027, XMC-G-003 | ratio question r_k/r_(k+1) -> 0 open (GLM B17) |
| E142-G-1280 | XG1-G-033, XG2-G-028 | GLM B18: order of magnitude open |
| E142-G-1281 | XG1-G-034, XG2-G-021, XG2-G-024 | GLM B05, B11: no uniform-in-k bound |
| E142-G-1283 | XG1-G-040, XG2-G-072 | GLM C12: no certificates for A003003-A003005 |
| E142-G-1323 | XG2-G-136, XOO-G-072 | trusted build of openai/math needed for the variants.lower bridge |
| E142-G-1324 | XG2-G-137, XOO-G-051 | AP-specific superadditivity is missing |
| E142-G-1347 | XOO-G-062, XOO-G-098 | no kernel-checked quasipolynomial r_3 bound |
| E142-G-1382 | XG2-G-068, XG2-G-079 | GLM C06, C20: 'no benchmark' |
| E142-G-1389 | XG2-G-088, XG2-G-190 | GLM: no replication protocol |
| E142-G-1398 | XG2-G-131, XG2-G-139, XNE-G-030 | saturation number: constant in [sqrt(2/3), 1] and monotonicity |
| E142-G-1455 | BG-G-121, SY-G-010 | 90 H3: game theory for the swarm, prize and benchmarks (closed by note 97) |
| E142-G-1456 | BG-G-122, SY-G-011 | 90 H4: dilemma analysis (closed by note 97) |
| E142-G-1457 | BG-G-123, SY-G-013 | 90 H6: thin descriptors (closed by note 97) |
| E142-G-1459 | CO-G-051, PL-G-017, XCA-G-003, XG1-G-005, XG2-G-002 | exact beta_3(19); closed by note 27 (numerical) |
| E142-G-1528 | XG1-G-036, XG2-G-026 | GLM B15 gap 'Gowers c_k not explicit' (refuted) |
| E142-G-1529 | XG1-G-037, XG2-G-066 | GLM C03 gap 'S(K) not tabulated' (refuted) |
| E142-G-1537 | CO-G-001, UP-G-099 | no certificates above N = 186; single-source values feed solvers |
| E142-G-1538 | CO-G-008, SC-G-032 | Ergezer campaign uncertified; r_3(212) unresolved |
| E142-G-1539 | FA-G-001, KR-G-011, ML-G-013, SC-G-074, UP-G-012 | 90 D1, U-02: no team replay of the OpenAI family-159 Lean |
| E142-G-1540 | FA-G-089, KR-G-090, UP-G-072 | 90 B7: no human specialist consulted |
| E142-G-1541 | IL-G-001, LO-G-097, XCA-G-083 | no independent kernel replay of 555tery |
| E142-G-1542 | IL-G-002, LO-G-098 | Strjker block condition and verifier not checked in full |
| E142-G-1543 | KR-G-013, SC-G-075 | QuantitativeDensityTheorem is not a Comparator target |
| E142-G-1544 | ML-G-008, XOO-G-001 | formula class ('explicit', 'asymptotic formula') undefined (hole) |
| E142-G-1545 | ML-G-009, SC-G-113, XG1-G-018, XG2-G-010, XNE-G-032 | headline formal statement closable by answer := r (open) |
| E142-G-1557 | CO-G-050, XCA-G-053 | 875/2774 slack argument rests on one implementation |
| E142-G-1559 | FA-G-002, FV-G-017, KR-G-012 | OpenAI's Comparator configuration trusts one kernel (nanoda disabled) |
| E142-G-1584 | XCA-G-020, XG2-G-063 | elementary properties do not force an asymptotic (open) |
| E142-G-1588 | XG1-G-066, XG2-G-159 | GLM: vacuous verifications and tuned tests |
| E142-G-1605 | FA-G-010, FV-G-007 | headline formal statement vacuous (accepted as FC policy) |
| E142-G-1616 | XG1-G-019, XG2-G-011 | GLM S03: '~ needs an eventually nonzero answer' (refuted) |
| E142-G-1618 | SC-G-116, XOO-G-019 | a negative answer to #142 is rarely considered |
| E142-G-1631 | BG-G-118, LO-G-064, XOO-G-042 | 90 A5 (opus G42): no model predicts beta_3 |
| E142-G-1635 | DL-G-005, XCA-G-069 | maximizers can switch orbits; uniqueness caveat understated |
| E142-G-1652 | KR-G-024, UP-G-077 | 90 B5: non-English, non-arXiv and older literature unsearched |
| E142-G-1663 | ML-G-034, IL-G-011, IU-G-014 | MathSciNet, zbMATH full text and Google Scholar not accessible |
| E142-G-1669 | SC-G-034, XOO-G-023 | small-N data are pre-asymptotic |
| E142-G-1686 | XG1-G-043, XG2-G-013 | GLM S10: 'common belief 1/2' is folklore |

### 6.2 Status updates from later evidence

| Phase-1 row | Registry row | Old | New | Evidence |
|---|---|---|---|---|
| CO-G-051 | E142-G-1459 | open | fixed | Note 27 (27_neon_plateau_certificate.md, on disk since 2026-11-30 04:40 PT) recomputed beta_3(D) = 8/27 for 19 <= D <= 26: numerical, exact, exhaustive over the D = 19 window graph; not certificate-checked, because one model wrote both generator and checker (residual hole PL-G-001). |
| XG2-G-002 | E142-G-1459 | open | fixed | Note 27 (27_neon_plateau_certificate.md, on disk since 2026-11-30 04:40 PT) recomputed beta_3(D) = 8/27 for 19 <= D <= 26: numerical, exact, exhaustive over the D = 19 window graph; not certificate-checked, because one model wrote both generator and checker (residual hole PL-G-001). |
| CO-G-093 | E142-G-0518 | open | fixed | Note 27 has been on disk since 2026-11-30 04:40 PT (27_neon_plateau_certificate.md). |
| XNE-G-096 | E142-G-1524 | open | fixed | Note 27 has been on disk since 2026-11-30 04:40 PT (27_neon_plateau_certificate.md). |
| XG2-G-192 | E142-G-0798 | open | fixed | Note 27 adds this dossier's own exact recomputation of 8/27; same-author generator and checker, so numerical, not certificate-checked (residual hole PL-G-001). |
| XNE-G-082 | E142-G-0572 | open | fixed | beta_3(20..26) = 8/27 is now recomputed in note 27 (numerical, exact; not certificate-checked). |
| FA-G-103 | E142-G-1468 | open | fixed | Note 25 §2 (2026-11-30) holds a 35-row statement-fidelity table covering the site texts and every 142.lean and 3.lean declaration; user sign-off is pending on every row (FA-G-030 stays open). |
| BG-G-121 | E142-G-1455 | open | fixed | Note 97 (f.1) (97_synthesis_reasoning_modes.md, 2026-11-30) models the swarm, prize and benchmark incentives as games G1-G6; their parameters are unmeasured (SY-G-030 open). |
| BG-G-122 | E142-G-1456 | open | fixed | Note 97 (i) (2026-11-30) analyses ten user dilemmas and six mathematical ones; the decisions stay with the user (SY-G-019 to SY-G-023). |
| BG-G-123 | E142-G-1457 | open | fixed | Note 97 (h) (2026-11-30) strengthens the irrational, psycho, creepy and strange descriptors. |
| BG-G-129 | E142-G-0510 | open | fixed | Note 97 (j.2) and (j.4) (2026-11-30) measure correction and error rates per cluster and lane, with a mapper-bias caveat (SY-G-016). |
| BG-G-128 | E142-G-0509 | open | fixed | Note 97 (c.3) (2026-11-30) proposes a minimum-sample policy, MSP-1 to MSP-8; adoption by the other seats is open. |
| CO-G-096 | E142-G-0509 | open | fixed | Note 97 (c.3) (2026-11-30) proposes a minimum-sample policy, MSP-1 to MSP-8; adoption by the other seats is open. |
| SC-G-052 | E142-G-0509 | open | fixed | Note 97 (c.3) (2026-11-30) proposes a minimum-sample policy, MSP-1 to MSP-8; adoption by the other seats is open. |

### 6.3 Notes added to rows (no status change)

| Phase-1 row | Registry row | Note |
|---|---|---|
| XMC-G-007 | E142-G-1593 | k = 3 part: note 27 (2026-11-30) recomputes 8/27 exactly for 19 <= D <= 26 (numerical); the right end at D = 27 still rests on Astra's unreplayed bounds. |
| XNE-G-042 | E142-G-1334 | beta_3(19) upper certificate: replayed by note 27 with its own generator and checker (numerical); beta_5(6) is still not replayed here. |
| XCA-G-047 | E142-G-0361 | Our side now has note 27 (8/27 for 19 <= D <= 26, numerical); the Codex corpus files themselves are unchanged. |
| XCA-G-068 | E142-G-1717 | The 8/27 part is covered by note 27 (2026-11-30); the zip's SHA256SUMS.txt and the PDF remain unread. |
| CO-G-050 | E142-G-1557 | Note 27 makes the 875/2774 bound irrelevant for the value of beta_3(19), but the slack argument itself stays unchecked (PL-G-013). |
| SC-G-118 | E142-G-0862 | Note 26b (2026-11-30) confirmed Kiral's three errata to Raghavan v3 on a re-read of the primary text and re-derived Kiral's repaired steps on one Claude-family reading; Raghavan's sifting Lemmas 4.5-4.8 remain unchecked black boxes (IU-G-001). |
| UP-G-002 | E142-G-0674 | Note 26b (2026-11-30) confirmed Kiral's three errata to Raghavan v3 on a re-read of the primary text and re-derived Kiral's repaired steps on one Claude-family reading; Raghavan's sifting Lemmas 4.5-4.8 remain unchecked black boxes (IU-G-001). |
| BG-G-133 | E142-G-0973 | Note 26b (2026-11-30) confirmed Kiral's three errata to Raghavan v3 on a re-read of the primary text and re-derived Kiral's repaired steps on one Claude-family reading; Raghavan's sifting Lemmas 4.5-4.8 remain unchecked black boxes (IU-G-001). |
| CO-G-040 | E142-G-0995 | Note 26b (2026-11-30) confirmed Kiral's three errata to Raghavan v3 on a re-read of the primary text and re-derived Kiral's repaired steps on one Claude-family reading; Raghavan's sifting Lemmas 4.5-4.8 remain unchecked black boxes (IU-G-001). |
| FA-G-006 | E142-G-1013 | Note 25 (2026-11-30) built bridge (b), FV142BridgeB.lean: OpenAI's QDT taken as a hypothesis implies FC variants.lower for every k > 1; it elaborates under Lean v4.33.1 with Mathlib 0df444a and has no sorry. It is not upstream, and no single kernel object joins it to OpenAI's own proof (FV-G-002, merged here). Older wording 'only a scratch file exists' is superseded. |
| FA-G-009 | E142-G-1015 | Note 25 (2026-11-30) drafted 26 non-vacuous propositions in FV142Variants.lean (statements only; 7 known-result proofs are sorry); nothing is upstream (FV-G-006, merged here). Older wording 'nobody has written' is superseded. |
| FA-G-007 | E142-G-1014 | Note 25 (2026-11-30) wrote bridge (a), FV142BridgeA.lean; its only sorry is the block-gluing lemma (FV-G-001). |
| BG-G-125 | E142-G-1458 | The project-wide dated register is 96_null_search_register.md (2026-11-30). |
| CO-G-097 | E142-G-1462 | The project-wide dated register is 96_null_search_register.md (2026-11-30). |
| ML-G-060 | E142-G-1486 | The project-wide dated register is 96_null_search_register.md (2026-11-30). |
| SC-G-035 | E142-G-1670 | The project-wide dated register is 96_null_search_register.md (2026-11-30). |
| BG-G-114 | E142-G-0296 | Workflow 2 (2026-11-30) merges the gap rows across clusters in this registry (94); claims and conflicts are merged by other workflow-2 mergers, not checked here. |
| FA-G-030 | E142-G-0860 | The table now exists (note 25 §2); the sign-off column is pending on every row. |
| ML-G-064 | E142-G-1186 | Note 97 (a) (2026-11-30) now gives the contemplation pass (SY-G-008, fixed); value of information remains qualitative (SY-G-031). |
| FA-G-072 | E142-G-1034 | Per-lane error rates are now measured in note 97 (j.2), (j.4) (SY-G-012); no systematic error-rate study of AI-generated formal statements was found (FA-N-007). |
| SY-G-033 | E142-G-0350 | M2 applied the note-27 status updates to CO-G-051, XG2-G-002, CO-G-093, XNE-G-096, XG2-G-192 and XNE-G-082 (94 §6.2). |

### 6.4 Same-subject rows kept apart ('See also')

| Row A | Registry | Row B | Registry | Why kept apart |
|---|---|---|---|---|
| AC-G-042 | E142-G-0883 | LO-G-109 | E142-G-1157 | same (p, n) regime; LO also asks for the diagonal-model write-up |
| AC-G-057 | E142-G-1431 | XG2-G-098 | E142-G-1313 | Raghavan Thm 1.5 missing from note 06 (fixed) and from the GLM atlas |
| BG-G-032 | E142-G-0500 | XG2-G-174 | E142-G-0427 | Raghavan Thm 1.5 (status differs) |
| AC-G-077 | E142-G-1435 | BG-G-066 | E142-G-0951 | JLLOS ECCC remark (status differs) |
| BG-G-053 | E142-G-0501 | LO-G-117 | E142-G-0339 | 'Behrend shape' equivocation (status differs) |
| BG-G-096 | E142-G-0960 | BG-G-121 | E142-G-1455 | game theory: note 12 versus dossier-wide |
| BG-G-120 | E142-G-0968 | ML-G-064 | E142-G-1186 | abduction versus contemplation |
| XCA-G-057 | E142-G-0363 | XOO-G-136 | E142-G-0450 | attribution in the shared repository |
| XCA-G-057 | E142-G-0363 | DL-G-006 | E142-G-0306 | attribution in the shared repository |
| FA-G-030 | E142-G-0860 | FA-G-103 | E142-G-1468 | fidelity table (fixed) versus sign-off (open) |
| FA-G-057 | E142-G-0797 | ML-G-113 | E142-G-0730 | AI audits of formal statements (status differs) |
| IU-G-003 | E142-G-0022 | XOO-G-086 | E142-G-0100 | Raghavan Lemma 4.4: proof gap (IU) versus typo (XOO); substance differs |
| IU-G-006 | E142-G-0472 | XOO-G-087 | E142-G-0394 | O(L(sigma)) slip (status differs) |
| IU-G-005 | E142-G-0118 | XOO-G-085 | E142-G-0013 | Raghavan Thm 4.9 false as printed (class and status differ) |
| XOO-G-059 | E142-G-0001 | XOO-G-085 | E142-G-0013 | G58 umbrella and one of its parts |
| KR-G-081 | E142-G-0328 | XG1-G-024 | E142-G-0482 | teorth field naming (status differs) |
| KR-G-118 | E142-G-0333 | XOO-G-084 | E142-G-0493 | Raghavan abstract weaker than Thm 1.4 (status differs) |
| XG1-G-009 | E142-G-1741 | XG2-G-044 | E142-G-1691 | D-flow locked to the N-flow (status differs) |
| XG1-G-015 | E142-G-1276 | XG2-G-050 | E142-G-1303 | LP hierarchy: 'unexplored' (XG1) versus 'stale' (XG2) |
| XG1-G-035 | E142-G-1685 | XG2-G-029 | E142-G-1756 | k >= 4 constructions: open (XG1) versus refuted (XG2) |
| XG1-G-044 | E142-G-1742 | XG2-G-036 | E142-G-1689 | 54/202 lattice (status differs) |
| XG1-G-053 | E142-G-0038 | XG2-G-150 | E142-G-0057 | random-heuristic density at N = 211: 0.069 (XG1) versus 0.053 (XG2) disagree |
| XCA-G-064 | E142-G-0409 | XG2-G-158 | E142-G-0487 | 6/19 values re-announced as new (status differs) |
| XNE-G-017 | E142-G-0794 | XNE-G-087 | E142-G-0757 | Pollard-Codex: AI review laundering |
| XCA-G-059 | E142-G-0678 | XMC-G-064 | E142-G-0683 | personal identifiers in public files (different corpora) |
| XCA-G-059 | E142-G-0678 | XOO-G-130 | E142-G-0688 | personal identifiers in public files (different corpora) |
| XG2-G-128 | E142-G-1320 | XNE-G-047 | E142-G-1361 | beta_4(11), beta_5(7) (status differs) |
| XG2-G-127 | E142-G-1319 | XNE-G-048 | E142-G-1362 | D = 27 state reduction (status differs) |
| XG2-G-133 | E142-G-1522 | XNE-G-049 | E142-G-1363 | period-27 optima (status differs) |
| UP-G-095 | E142-G-0560 | XG2-G-194 | E142-G-0382 | UTC dates in the notes (status differs) |
| FA-G-010 | E142-G-1605 | XOO-G-002 | E142-G-1617 | vacuity: accepted versus refuted framing |
| FA-G-010 | E142-G-1605 | ML-G-009 | E142-G-1545 | vacuity: accepted versus open |
| XG1-G-014 | E142-G-1607 | XCA-G-020 | E142-G-1584 | elementary properties do not force an asymptotic (status differs) |
| AC-G-112 | E142-G-0580 | BG-G-119 | E142-G-0856 | method-limit theorem (class differs) |
| ML-G-007 | E142-G-0584 | XOO-G-012 | E142-G-0585 | order of magnitude (umbrella and item) |
| ML-G-007 | E142-G-0584 | XG1-G-033 | E142-G-1280 | order of magnitude (class differs) |
| IU-G-017 | E142-G-1062 | KR-G-032 | E142-G-0598 | liminf of the additive gap (class differs) |
| FV-G-001 | E142-G-1561 | FA-G-007 | E142-G-1014 | bridge (a) and its block-gluing lemma |
| KR-G-013 | E142-G-1543 | FA-G-004 | E142-G-1012 | Comparator coverage of QuantitativeDensityTheorem (class differs) |
| FA-G-004 | E142-G-1012 | FV-G-016 | E142-G-1042 | the logarithmic lemma |
| XG1-G-036 | E142-G-1528 | KR-G-003 | E142-G-1469 | Gowers' c_k |
| XG1-G-036 | E142-G-1528 | XG1-G-080 | E142-G-0051 | Gowers' c_k: refuted gap versus open error |
| XG1-G-037 | E142-G-1529 | XG1-G-079 | E142-G-0050 | S(K): refuted gap versus open error |
| FV-G-026 | E142-G-0713 | XG1-G-087 | E142-G-0056 | grammar-patched statement: possibly unsatisfiable (FV) versus vacuous (XG1); open disagreement |
| PL-G-013 | E142-G-1193 | CO-G-050 | E142-G-1557 | 875/2774 slack argument (class differs) |
| IU-G-008 | E142-G-1061 | XOO-G-089 | E142-G-0770 | Pollard-Codex unreviewed (class differs) |
| IL-G-012 | E142-G-1053 | FA-G-089 | E142-G-1540 | no specialist (class differs) |
| SC-G-073 | E142-G-1546 | FA-G-023 | E142-G-0859 | OpenAI Theorem 1.1 unread (class differs) |
| KR-G-062 | E142-G-1100 | KR-G-073 | E142-G-1108 | sources known second-hand: item and umbrella |
| KR-G-053 | E142-G-1093 | KR-G-073 | E142-G-1108 | ErGr80: item and umbrella |
| BG-G-013 | E142-G-0925 | BG-G-069 | E142-G-0954 | RTTV wording: umbrella and item |
| CO-G-019 | E142-G-0988 | SC-G-064 | E142-G-1216 | maximum-set counts: bundle and item |
| BG-G-115 | E142-G-0508 | LO-G-112 | E142-G-0538 | lim J(p): umbrella and item |
| UP-G-101 | E142-G-1258 | BG-G-041 | E142-G-0942 | items opened only by title |
| UP-G-101 | E142-G-1258 | SC-G-042 | E142-G-1211 | items opened only by title |
| BG-G-009 | E142-G-0923 | AC-G-111 | E142-G-0916 | Peluse and Wolf surveys |
| CO-G-016 | E142-G-0986 | KR-G-063 | E142-G-1101 | Szekeres-type questions: bundle and item |
| XCA-G-005 | E142-G-1682 | DL-G-005 | E142-G-1635 | uniqueness caveat |
| XG2-G-115 | E142-G-1744 | DL-G-005 | E142-G-1635 | orbit switching (status differs) |
| FA-G-087 | E142-G-0470 | ML-G-061 | E142-G-0341 | tool failures (per artifact; status differs) |
| BG-G-108 | E142-G-0639 | AC-G-063 | E142-G-0590 | tool failures (per artifact) |
| LO-G-007 | E142-G-1479 | BG-G-139 | E142-G-0857 | EHPS venue: fixed (LO) versus open |
| ML-G-012 | E142-G-1160 | FA-G-006 | E142-G-1013 | three r_k definitions versus the extremalNumber bridge |
| XG2-G-138 | E142-G-1325 | XG1-G-003 | E142-G-1274 | slow variation and exceptional cutoffs |
| XG2-G-138 | E142-G-1325 | XG1-G-004 | E142-G-1275 | slow variation and exceptional cutoffs |
| XG1-G-039 | E142-G-1282 | XG2-G-009 | E142-G-1291 | exact data beyond 211 versus the N = 212 exclusion |
| XG1-G-039 | E142-G-1282 | CO-G-007 | E142-G-0858 | exact data beyond 211 |
| KR-G-023 | E142-G-1075 | LO-G-048 | E142-G-1132 | Rankin 1961 unread |
| FA-G-074 | E142-G-1641 | UP-G-077 | E142-G-1652 | non-English searches (scope differs) |
| XCA-G-046 | E142-G-0288 | ML-G-030 | E142-G-0287 | jleng01 identity (other model's file versus ours) |
| BG-G-094 | E142-G-0656 | KR-G-071 | E142-G-0659 | identity inferred from a handle |
| SC-G-107 | E142-G-0673 | BG-G-112 | E142-G-0659 | identifiable forum users |
| XG2-G-060 | E142-G-1306 | XG2-G-078 | E142-G-1387 | finite-size scaling versus data collapse |
| IU-G-001 | E142-G-0861 | SC-G-118 | E142-G-0862 | Kiral: black boxes versus the claim as a whole |
| XOO-G-060 | E142-G-0765 | IU-G-001 | E142-G-0861 | Kiral depends on Raghavan black boxes |
| UP-G-070 | E142-G-0675 | IL-G-001 | E142-G-1541 | 555tery: no independent kernel replay (concern versus hole) |
| XG1-G-028 | E142-G-1278 | ML-G-002 | E142-G-0583 | existence of the exponent limit (gap rows versus problem rows) |
| XOO-G-020 | E142-G-0633 | KR-G-030 | E142-G-0581 | r_3/r_4 -> 0 blocked by the shape barrier; the ratio question in general |
| XOO-G-008 | E142-G-0759 | FA-G-002 | E142-G-1559 | OpenAI Lean single-kernel replay (concern versus hole) |
| SY-G-012 | E142-G-1500 | BG-G-129 | E142-G-0510 | per-lane error rates (class differs) |
| SY-G-008 | E142-G-1499 | ML-G-064 | E142-G-1186 | contemplation closed by note 97; value of information still qualitative |
| SY-G-018 | E142-G-1367 | SC-G-066 | E142-G-1581 | look-elsewhere accounting (class differs) |
| SY-G-022 | E142-G-0813 | FV-G-022 | E142-G-0818 | outreach decisions: umbrella and item |
| SY-G-027 | E142-G-1231 | ML-G-019 | E142-G-1662 | rationality and computability of the limiting quantities (class differs) |
| SY-G-036 | E142-G-1232 | ML-G-008 | E142-G-1544 | the formula class: no formal statement versus undefined |
| SY-G-007 | E142-G-1547 | FA-G-089 | E142-G-1540 | no human or non-Claude check: derived theorems versus everything |
| SY-G-025 | E142-G-1715 | DL-G-001 | E142-G-1713 | uninventoried lanes |
| SY-G-021 | E142-G-0812 | FA-G-081 | E142-G-0664 | public repository and third-party material |

## 7. Holes in this registry

- **Statuses are the phase-1 agents' statuses.** This merger re-checked only what its own updates needed (the presence and verdicts of notes 25, 26a, 26b, 27 and 97). A row marked fixed usually means fixed in a cluster CSV; the note it criticises is often unchanged.
- **Correlated verification.** The notes, the ledgers, critique 90, catalogue 91, every phase-1 reconciler and this merger are claude-opus-5-5 sessions. Their agreement is about one vote, not independent confirmation (00 §(d)). No human has checked any row.
- **Near-duplicate review is judgment.** Candidates came from text similarity and shared references; duplicates with little shared wording and no shared reference may remain. A merge can blur a nuance, so every member's detail, origin and next step is kept verbatim in the merged row.
- **Per-artifact rows stay separate on purpose** (tool failures, crawler use, stale caches, labels, paths, correlated verification per cluster). Read them as families through the 90 coverage tables in §3.
- **Severity is a rule-based judgment**, with one-line reasons; it is not a risk assessment and was not calibrated against outcomes. Rows imported from GLM are capped at medium because they are unverified.
- **Coverage of critique 90 is counted by citation.** A row that cites a 90 item may cover only part of it; a row that covers an item without citing it is counted only where the tables in §3 name it.
- **GLM register snapshot.** FINDINGS.tsv was read at 2026-11-30 05:51:16 PT; later rows are not mapped. The 25 imported rows are GLM's text, not verified here.
- **Moving folder.** Other workflow-2 agents may write into `reconciled/` after this run; the input hashes in §1 pin what was merged. Rerunning the script rebuilds the registry from the current files; hand decisions refer to local IDs and fail loudly if a referenced row disappears.
- **Late input.** The SY files (note 97) appeared at 05:47 PT while this merge was running; their 36 gap rows were checked for duplicates by title and subject only, not through the similarity scan.
- **Not done here:** no primary source was re-read for any row's substance beyond notes 25-27 and 97; the phase-1 rows' origin references (ledger row IDs, note sections) were not re-resolved.

## 8. Finalize pass (2026-11-30 PT)

Section 8 was added by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT. The QA pass (99_qa_audit.md §4) left these registry edits for the next pass, and the synthesis rows SY-G-001, SY-G-003 and SY-G-033 prescribed closures that the merge had not made. The edits were made by `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_registers.py`, which also regenerated §2, §3.10, §4 and §5 above from the CSV (its log is `finalize_registers_log.json` in the same folder). Nothing was deleted: each changed row keeps its text and carries a dated note beginning '[Finalize pass 2026-11-30 PT'; reclassified rows keep the origin's class in the cluster files. Severity was recomputed with M2's own `severity_for()` for every row whose class or status changed. merge_gaps.py was not re-run, because it would rebuild the registry from the phase-1 files and drop the QA redaction notes and these edits; after any re-run of it, re-run finalize_registers.py.

| Registry row | Field | Old | New | Reason |
|---|---|---|---|---|
| E142-G-0001 | class | bug | error | printed errors in a preprint are errors, not code defects (QA-A-21, QA-B-25) |
| E142-G-0005 | class | bug | error | a missing 3 <= k hypothesis in a formal statement is an error in the statement, not a code defect (QA-A-21, QA-B-25) |
| E142-G-0013 | class | bug | error | a theorem printed false in a preprint is an error, not a code defect (QA-A-21, QA-B-25) |
| E142-G-0012 | class | bug | issue | a misnamed formal variant is a naming issue, not a code defect (QA-A-21, QA-B-25) |
| E142-G-0012 | severity_reason | Open error in another model's files; it matters wherever the report cites them. | Open; linked to a 91 sub-problem. | severity rule for the new class |
| E142-G-0015 | class | bug | issue | a definitional degeneracy of Z/NZ (two conventions that disagree for even N) is an issue, not a code defect (QA-A-21, QA-B-25) |
| E142-G-0862 | status | open | fixed | status open -> fixed (QA-A-16). The gap as titled is closed by note 26b §1.4-§1.6: Kiral's three errata to Raghavan v3 were confirmed on the primary text, his Example 3.1 was checked, and his repaired Lemma 4.4 inequalities and new steps (Lemma 3.2, Prop 5.1 Step 4, §6 bookkeeping) were re-derived… |
| E142-G-0862 | severity | high | low | severity rule for the new status |
| E142-G-0674 | detail (note) |  |  | status reviewed (QA-A-16) and kept open. Partly superseded by note 26b §1.4-§1.6: Example 3.1 was checked (26b E2), the repaired Lemma 4.4 and its Hölder step were re-derived (26b E3), and Kiral's new steps were checked on one same-family reading with no error found, so the sentences above saying t… |
| E142-G-0024 | status | open | fixed | status open -> fixed. Note 23 now carries a dated inline correction next to each statement of j <= 2048, and the original sentences are kept: the refereed-only answer is j <= 4096 (k >= 4097), because 1/11 appears only in the arXiv v1 and v2 abstracts of the Bloom-Sisask exposition and the publishe… |
| E142-G-0024 | severity | high | low | severity rule for the new status |
| E142-G-0023 | status | open | fixed | status open -> fixed. Every register statement of 52,406 as the first win of the centred even-m sphere now carries the window qualifier: 52,406 holds for bottom or symmetric windows, and with an arbitrary translate the first win is 51,219 (E142-X-103). The report uses 51,219 with that caveat. Cross… |
| E142-G-0023 | severity | high | low | severity rule for the new status |
| E142-G-0349 | status | open | fixed | status open -> fixed. FV-C-036 (ledger E142-C-0647) is marked refuted, FV-G-026 (E142-G-0713) refuted and FV-X-012 resolved (E142-X-216 was already resolved), each with the date and SY-C-001 (E142-C-0644); note 25's text carries dated inline corrections; every row is kept. |
| E142-G-0349 | severity | medium | low | severity rule for the new status |
| E142-G-0713 | status | open | refuted | status open -> refuted (SY-G-001): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with 0^0 = 1 and x/0 = 0), so it expresses r_k itself and erdos_142_patched holds by relOne_refl: the patched statement is vacuous, not too weak or unsatisfiable (SY-C-001… |
| E142-G-0713 | severity | medium | low | severity rule for the new status |
| E142-G-0032 | status | open | fixed | status open -> fixed. AC-C-021 in reconciled/AC_claims.csv and its ledger row E142-C-0141 now carry glm_label verified instead of proof-checked, with a dated note (refereed and confirmed maps to verified, as in UP-C-024, LO-C-098 and IU-C-036). |
| E142-G-0032 | severity | medium | low | severity rule for the new status |
| E142-G-0350 | status | open | fixed | status open -> fixed. The stale cluster rows now carry dated statuses: conflicts CO-X-035, SC-X-022, XG1-X-009, XG2-X-020, XCA-X-010 and XNE-X-001 are resolved (as E142-X-001); CO-X-037 and XG1-X-011 are equivocations (as E142-X-539); gaps CO-G-051, XG2-G-002, CO-G-093, XNE-G-096, XG2-G-192 and XNE… |
| E142-G-0350 | severity | medium | low | severity rule for the new status |
| E142-G-1334 | status | open | fixed | status open -> fixed (SY-G-033, SY-X-010). The values now have this dossier's own exact checks: beta_3(19..26) = 8/27 (note 27; E142-C-0458), beta_5(6) = 11/17 (XMC check A; E142-X-045; ledger row E142-C-1718), beta_4(7) and beta_4(8) = 6/11 (XMC check K4; reconciled/XM_mcode.md §2), with beta_4(9.… |
| E142-G-1334 | severity | medium | low | severity rule for the new status |
| E142-G-0361 | status | open | accepted | status open -> accepted (SY-G-033, SY-X-004). Our records are settled by note 27 (E142-C-0458; E142-X-001). The Codex corpus files keep the interval [8/27, 875/2774], which contains the value and is therefore stale but not wrong; they are another model's files and are not edited here. |
| E142-G-0361 | severity | medium | low | severity rule for the new status |
| E142-G-1759 | detail (note) |  |  | 52,406 window qualifier added (E142-G-0023) |
| E142-G-1763 | new row |  | concern, accepted, medium | Absolute local paths in out-of-scope files that the report links (QA-B-12) |
| E142-G-1764 | new row |  | concern, fixed, low | Inferred real identity of a forum account in older files (redacted 2026-11-30) |

Rows now: 1764 (1762 from the M2 merge, 2 added here).

## 9. Finalize fixes (2026-11-30 PT)

Section 9 was added by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT. The workflow's final verification found that the finalize privacy pass had scrubbed the files that eight older privacy rows name without closing those rows (FV-02), and that the raw logs kept by that pass match the repository's `*.log` ignore rule and were never committed (FV-01). `research_notes/Erdős 142 Opus research dossier/reconciled/tools/finalize_verifier_fixes.py` therefore closed six of the rows as fixed and kept two open, each with a dated note; added the FV-01 fact to E142-G-1763; added 'See also' links in both directions between the older rows and E142-G-1763 or E142-G-1764; closed the six single-member origin rows in their cluster files with the same date; recomputed severity with M2's own `severity_for()`; and regenerated §2, §3.10, §4 and §5 above (its log is `finalize_verifier_fixes_log.json` in the same folder). Nothing was deleted. merge_gaps.py and finalize_registers.py were not re-run; after a re-run of either, re-run finalize_verifier_fixes.py.

| Registry or cluster row | Field | Old | New | Reason or note |
|---|---|---|---|---|
| E142-G-0658 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main branch holds the scrubbed text and earlier versions remain in the repository hist… |
| E142-G-0658 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/BG_gaps.csv BG-G-111 | status | open | fixed | origin of E142-G-0658 (FV-02) |
| E142-G-0658 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0667 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main branch holds the scrubbed text and earlier versions remain in the repository hist… |
| E142-G-0667 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/KR_gaps.csv KR-G-086 | status | open | fixed | origin of E142-G-0667 (FV-02) |
| E142-G-0667 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0669 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main branch holds the scrubbed text and earlier versions remain in the repository hist… |
| E142-G-0669 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/LO_gaps.csv LO-G-094 | status | open | fixed | origin of E142-G-0669 (FV-02) |
| E142-G-0669 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0672 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the path strings in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1763); the main branch holds the scrubbed text and earlier versions remain in the repository hist… |
| E142-G-0672 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/SC_gaps.csv SC-G-106 | status | open | fixed | origin of E142-G-0672 (FV-02) |
| E142-G-0672 | detail (See also) |  |  | both ways with E142-G-1763 |
| E142-G-0289 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main branch holds the scrubbed text and earlier versions remain in the repository his… |
| E142-G-0289 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/XOO_gaps.csv XOO-G-127 | status | open | fixed | origin of E142-G-0289 (FV-02) |
| E142-G-0289 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-0656 | status | open | fixed | FV-02: Finalize pass 2026-11-30 PT: status open -> fixed (FV-02). The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main branch holds the scrubbed text and earlier versions remain in the repository his… |
| E142-G-0656 | severity | high | low | severity rule for the new status (severity_for) |
| reconciled/BG_gaps.csv BG-G-094 | status | open | fixed | origin of E142-G-0656 (FV-02) |
| E142-G-0656 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-0287 | detail (note) |  |  | Finalize pass 2026-11-30 PT: status reviewed (FV-02) and kept open. The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main branch holds the scrubbed text and earlier versions remain in the repository h… |
| E142-G-0287 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-0659 | detail (note) |  |  | Finalize pass 2026-11-30 PT: status reviewed (FV-02) and kept open. The finalize privacy pass replaced the inferred name in the files this row names (reconciled/tools/privacy_scrub_w1_log.json; see E142-G-1764); the main branch holds the scrubbed text and earlier versions remain in the repository h… |
| E142-G-0659 | detail (See also) |  |  | both ways with E142-G-1764 |
| E142-G-1763 | detail (note) |  |  | Finalize pass 2026-11-30 PT (FV-01): the three raw logs named above match the repository's *.log ignore rule (.gitignore line 22), are untracked and appear in no commit (read-only git check, 2026-11-30 PT), so their project-root paths have not been published; the main branch holds the scrubbed pros… |

Rows now: 1764 (1762 from the M2 merge, 2 added in the finalize pass); 76 high severity, 1235 open or unknown.

## Addendum 2026-12-01 (Lane E audit, appended)

Three gaps added. The CSV twin holds the full rows.

| global_id | class | title | status | severity |
|---|---|---|---|---|
| E142-G-1765 | gap | Elsholtz-Roth constant not replayed | open | high |
| E142-G-1766 | gap | Yang counting theorem is outlined only | open | medium |
| E142-G-1767 | blindspot | Elsholtz-Roth do not compare with 555tery | open | low |
