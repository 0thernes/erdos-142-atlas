# December 1 interrupted audit and design review

**Raw three-term counts · error · proof-checked, 20 December.**
The archived interpolation question uses the raw maximum. For arbitrarily
large positive integers the doubling ratio is at least 7/5, which excludes
a limit of one. The [Lean adapter](RawCount.lean) identifies indexed
packings with sets in [1,n] and proves the negation of the archived
statement. Dividing by n changes the question. Slow variation of the density
and Erdős #142 remain open.
[Revised paper](RawCount.pdf) · [TeX](RawCount.tex) · [Finite proof](CountDoubling.lean)
· [Statement checks](AtlasStatements.lean) · [Replay and hashes](RawCount.txt)

**Full pair lift · gap · proof-checked, 17 December.** For three-term
progressions the real full round-two optimum divided by the interval
length converges to 6/13. Its infimum over positive lengths is the same.
The weighted recursion gives a finite error estimate directly for
`GrokU.UFull`. Earlier integer-coordinate proofs already give the
constant. The restricted model `GrokU.U` still has a 4/7 lower bound.
The unrestricted fixed-length asymptotic remains open.
[Paper](FullLimit.pdf) · [TeX](FullLimit.tex) · [Lean](FullLimit.lean)
· [Replay and dependencies](FullLimit.txt) · [Polynomial check](check_full.py)

[December 17 review of all 66 groups](REVIEW.md) · [Selected replay results](receipts.md)

The review links all 127 proposals and records separate dispositions
for finite calculations, formal results and historical reports.
Its new checks supersede the earlier open annotations below where indicated.

**T-07 · proof-checked, 17 December.** For each four-term cutoff from
11 through 16 the best cyclic density over all periods greater than
the cutoff is exactly 8/17 when every nonzero step is forbidden,
including those with repeated residues. Period 17 attains the bound.
The period-56 and period-140 words beat it at cutoffs 11 and 12–13
respectively. The shared word at 12 and 13 first fails at step 14.
This answers the all-period question recorded below. The unrestricted
asymptotic problem remains open.
[Paper](Escape.pdf) · [TeX](Escape.tex) · [Standalone Lean](Escape.lean)
· [Kernel report and reproduction](Escape.txt) · [Independent traversal](crosscheck_escape.py)

[December 17 corrections and design decision](Disposition.md) · [Doubling obstruction](Doubling.pdf) · [Lean proof](CountDoubling.lean)

AI-assisted working record, December 1, 2026 (Pacific), prepared by Codex. Erdős #142 remains open. The saved readers covered the changes from `d987d4d` to `ee93511`. This reconciliation compares their output with public atlas revision `2a9b253`.

The eleven delta readers and eleven design scouts delivered their notes. The delta plan survived, including all 127 proposals. The two restarted workflows ended at the weekly usage limit before delivering their verification and design decisions. The public repository subsequently acquired independent work on several of the same questions. The tables below identify those deliverables at their own sources.

## Authorship and run outcomes

The owner identified the two chat surfaces as Claude Code and Claude Duet. The local records identify which models produced specific artifacts. The cloud Lean replay and the December literature delta identify their authors as a Claude Code cloud session. The records examined here do not associate an individual artifact with Duet. [Cloud Lean record](../../../lab/cloud_replay_20261201/README.md) · [Literature delta](../DELTA_20261201.md)

| Event | Evidence and disposition |
|---|---|
| First edition | The corrected continuation script credits Opus 5.5 with the first-edition workflows and Fable 5.2 with part of the orchestrating chat and unsuccessful attempts. Some older X2 headers and the triage plan attribute authorship to Fable. The original research, reconciliation and finalization journals have 41, 26 and 4 recorded results respectively. The corresponding agent transcripts record Opus 5.5. The public dossier index also names Opus. [Dossier index](<../../../research_notes/Erdős 142 Opus research dossier/README.md>) |
| Delta intake | The original journal `wf_603ae47b-51d` contains eleven reader results. Their transcripts identify Sonnet 5.5. The twelfth start was Opus triage. The saved plan combines 127 items into 66 groups. |
| Scouting | The original journal `wf_6fff2450-277` contains eleven scout results. The scout transcripts identify Sonnet 5.5. Three subsequent starts were Opus design roles. |
| Delta continuation | `wf_10ca6151-596` recorded two triage attempts, both stopped by the usage limit. Its result reports an error and a null triage value. The verifier, register-merge, report and QA phases did not run in this continuation. Final workflow record SHA-256 `092166650e6961b0cfd2f87ea5e7515679cd852d93a3d81ba93bd79ba6750060`. |
| Design continuation | `wf_7abc22ca-df6` recorded three design starts and a judge start. Its result contains an empty design list and null architecture, critique and revision. The three proposed orientations were trust-first, Mathlib-first and claims-first. Final workflow record SHA-256 `9f8e87c08c77cd9768c533abfb39a546d51e663df9ba9ed71473de794ce69265`. |

Both continuation records have a top-level status of `completed`. The result objects and journals above establish what each delivered. The owner retains the original transcripts and drafts locally. The published evidence here consists of metadata and independently checked observations.

## File and row coverage

[Recovered input inventory](inputs.tsv) gives exact byte lengths and SHA-256 for 90 files. [CSV row concordance](rows.tsv) contains one entry per data record, including rows with no matching public ID. [Proposal mapping](advances.tsv) preserves the relation between each reader item and its triage groups. [Repository file coverage](paths.tsv) compares 1,865 distinct tracked paths across the three trees.

| Reader | Prefix | Map | Gaps | Conflicts | Improvements | Search logs | Claim rows |
|---|---|---:|---:|---:|---:|---:|---:|
| Astra | D2AS | 123 | 32 | 9 | 35 | 11 | — |
| Grok dossier | D2GD | 77 | 36 | 13 | 44 | 13 | — |
| Grok seat, Tsotchke, Google | D2GS | 521 | 174 | 26 | 30 | 11 | — |
| Other labs | D2LO | 84 | 40 | 9 | 38 | 12 | — |
| MCode and Opus | D2MO | 82 | 38 | 13 | 30 | 12 | — |
| Neon | D2NE | 139 | 38 | 13 | 38 | 10 | — |
| Five-paper suite | D2PS | 473 | 79 | 16 | 35 | 10 | 26 |
| White paper | D2PW | 105 | 53 | 12 | 36 | 9 | 0 |
| Bounds register and atlas | D2RB | 134 | 26 | 8 | 33 | 9 | — |
| Release and compliance | D2RC | 158 | 54 | 22 | 51 | 12 | — |
| Findings register | D2RF | 424 | 335 | 54 | 42 | 14 | — |
| **Total** | | **2,320** | **905** | **195** | **412** | **123** | **26** |

The 57 reader CSVs have 3,981 records. The five scout CSVs add 2,099, bringing the total to 6,080. D2PW supplied a header-only claims CSV. A dash denotes an absent claims CSV.

Of the 2,320 map records, 860 explicitly reference at least one recognized register or backlog ID. Exactly 226 share a literal deduplication key with an entry in the pinned claim ledger or merge log. For example, D2PS-M-003 shares its key with E142-C-0059. Across the saved map and claims files, 153 records fall into 55 repeated key groups. Agreement on a key proposes a comparison of object, assumptions and scope. The pinned lineage fields of the public claims, gaps, conflicts and merge tables contain no explicit D2 row ID. Consequently these counts establish links and duplicate candidates, without establishing that a downstream merger accepted the reader's verdict.

The original Git interval has 1,195 added, 95 modified and 68 removed paths. At least one recovered note, plan or indexed CSV evidence field literally names 753 of those 1,358 paths. The same rule identifies 917 of the 1,797 files at the audit revision. Directory summaries, abbreviated paths and glob patterns can cover additional files. An exact path mention establishes a reference only. **The number of files that received a complete mathematical, linguistic or code review remains unknown.** The separate public inventory records the type of mechanical check performed on its own snapshot. [Public inventory](../../../AUDIT_INVENTORY.csv) · [Field audit](../FIELD_AUDIT.md)

## The 13 planned checks

The saved plan assigned 26 groups to these checks, sometimes for only one aspect of a claim. It deferred 40. The restart supplied no verifier results. This table records later evidence for a related object and the remaining issue in the plan. The source inspections and fresh runs identified below were performed during this reconciliation.

| Check | Evidence at the audit revision and outstanding work |
|---|---|
| 01. Three-term cutoff ladder | The distinct cutoff-27 proof and the cutoff-39 certificate are public. The interval at 52 remains bounded. The two period-65 witnesses in T-06 represent the same construction up to multiplication by a unit, as checked below. A full two-route replay across the requested ladder remains outside this pass. [Cutoff 27](../../../lab/astra_cyclic27/README.md) · [Cutoff 39](../../../lab/astra_prefix_crosscheck/cutoff39.md) · [Cutoff 52](../../../lab/astra_prefix_crosscheck/cutoff52-lower.md) |
| 02. A3 bridge and no-power-law proof | The Grok files provide a separate A3 proof and assembly, and a no-power-law theorem. The original FV draft and the Grok proof have different declaration names. A3 explicitly requests its axiom printout. These are source and historical receipt checks. [A3](../../../grok-dossier/lean-ci/proofs/GrokFV142A3.lean) · [Variants](../../../grok-dossier/lean-ci/proofs/GrokFV142Variants.lean) · [Windows receipts](../../../erdos142-opus-computation/lean_ci_windows/receipts_2026-12-01.txt) |
| 03. Four-term cutoffs 9–26 | The exact cutoff-22 bound and the 23–26 plateau have separate upper and lower evidence. The period-54 optimum at cutoff 27 concerns a specified period. The unrestricted density there remains open. Full historical replay across 9–26 remains outstanding for this check. [22](../../../lab/cutoff22-future/README.md) · [23–26](../../../lab/cutoff23-26/README.md) · [27 at period 54](../../../lab/cutoff27-period54/README.md) |
| 04. Five-term cutoffs 7–26 | The public ladder and P1 list exact values and intervals. The planned independent five-term replay has no result in the continuation. [Ladder and evidence](../../../papers/suite/FRONTIER-ADDENDUM.md) |
| 05. Three-term upper-bound history | B006 and B006R preserve both the fifth and sixth powers of the iterated logarithm in the Sanders attribution. D2PS-X-001 says source-dependent and D2RB-X-001 says resolved. The historical rows keep both source positions. Resolving the published proof and later correction requires direct textual comparison. The later Elsholtz–Roth update concerns a lower bound. [Bound register](../../../BOUND_ZOO.csv) · [Literature delta](../DELTA_20261201.md) |
| 06. Mathlib Roth bridge | The source states the window between two Mathlib Roth-number values at consecutive lengths. The indexing shift matters when using the bridge. An exact equality between the chosen conventions requires its own proof. [Bridge and theorems](../../../grok-dossier/lean-ci/proofs/GrokFV142Variants.lean) |
| 07. Other derived Lean theorems | The source declares the sandwich and asymptotic statements. At the pin, the two proof files `GrokSandwichLower.lean` and `GrokThm55.lean` contain no standalone `#print axioms` command. A zero count of printed `sorryAx` strings for such a file alone cannot give a declaration-specific axiom audit. Check the requested declarations in their pinned environment. [Sandwich](../../../grok-dossier/lean-ci/proofs/GrokSandwichLower.lean) · [Asymptotic statement](../../../grok-dossier/lean-ci/proofs/GrokThm55.lean) · [Runner](../../../grok-dossier/lean-ci/run_all.sh) |
| 08. Tag, reachability and links | The current pack reports its source commit, and the public verifier has a strict source-drift mode. A successful current receipt cannot establish that every old external link resolved at the historical cutoff. [Publication index](../../../white-paper/INDEX.md) · [Verifier](../../../scripts/verify_academic_pack.py) |
| 09. Bounded-difference priority | The cyclic control for periods 13 and 19 passed locally. The period-19 witness and monotonicity explain the cutoff-18 value. P1 records the cyclic convention. The wider historical priority search remains open. [Enumerator](../../../papers/suite/tools/check_cyclic_scope.py) · [P1 statements](../../../papers/suite/p1/src/05_thm.md) |
| 10. Independent plateau replay | The archived independent C++ reader gives 14,273,328 vertices, 19,925,242 edges and the density 8/27 at cutoffs 19–26. The proposed additional rerun by this continuation did not occur. [Archived transcript](../../../lab/neon_plateau_replay/transcript.txt) · [Inputs and credit](../../../lab/neon_plateau_replay/README.md) |
| 11. Sherali–Adams certificates | The exact first-round checker passed here for 15 primal vectors and 15 matching nonnegative dual sums. Higher-round certificates are separate objects and need separate replays. [Exact checker](../../../lab/astra_sa_blocks/check.py) · [Proof](../../../lab/astra_sa_blocks/README.md) |
| 12. Log-concavity priority | The Lean module checks inequalities on the supplied coefficients for six lengths. Its scope leaves coefficient enumeration and historical priority separate. [Lean module](../../../grok-dossier/lean-ci/proofs/GrokLogConcave.lean) · [Coefficient data](../../../papers/suite/data/lc_table.json) |
| 13. Saturation and attribution | The two saturation regression tests passed, and the errata checker verified 726 saturated sets in 40,950 cases. The saved group-versus-interval attribution dispute in T-05 remains open here. These finite checks cannot settle a claimed all-length consequence or its priority. [Saturation census](../../../seats/astra-saturation4.md) · [Tests](../../../lab/tests/test_saturation4_bitsets.py) · [Errata controls](../../../papers/suite/tools/check_dec01_errata.py) |

**T-06, issue, verified.** Both recorded supports contain 14 residues modulo 65. Multiplication by 11 maps the first support onto the second and is invertible modulo 65. Exhaustively testing every start at steps 1 through 65 gave first forbidden step 65 for both. This accounts for the shared lower bound and the duplication. The proof of the upper endpoint uses different evidence. [First support](../../../lab/astra_prefix_crosscheck/cutoff52-lower.md) · [Second support](../SCIENTIFIC_REVIEW.md)

```python
a = {0, 1, 7, 8, 17, 18, 21, 22, 31, 32, 38, 39, 51, 53}
b = {0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63}
assert {11*x % 65 for x in a} == b
for support in (a, b):
    assert [d for d in range(1, 66) if any(
        (x+d) % 65 in support and (x+2*d) % 65 in support for x in support
    )] == [65]
```

**T-03, issue, verified.** E142-C-0789 in the existing dossier already records a fixed index with an upper-density bound of at least 1/4094. A reader’s description of the density conclusion as new to the dossier therefore duplicates an earlier row. Stronger rates and different hypotheses need their own comparisons. [Claim ledger](<../../../research_notes/Erdős 142 Opus research dossier/93_claims_ledger.csv>) · [Quantified deduction](../../../lab/fixed_index_density/README.md)

The plan's remaining defect notes also retain their scope. T-02 corrects the attribution of a cutoff-19 potential to the Opus computation that generated it. T-07 leaves open the comparison of four-term cutoffs 11–13 with cyclic capacities at *all* periods. T-08 flags a shared mathematical dependency in finite ladder replays; the later block lemmas give explicit formal statements for particular reductions. T-09 is superseded as a claim about the existence of Windows replay receipts. T-10 is an identifier spelling difference (`D2MO_A3` in the saved intake), preserved in the proposal mapping. T-11 marks the original cutoff of the readers' work. [Opus potential](../../../erdos142-opus-computation/plateau_d19/README.md) · [Neon claims](../../../neon4-dossier/CLAIMS.md) · [Block lemmas](../../../lean/BlockTransfer.lean) · [Dated receipts](../../../erdos142-opus-computation/lean_ci_windows/receipts_2026-12-01.txt)

## Design and repository backlog

| Scout notes | Saved deliverable | Disposition |
|---|---|---|
| 30 and 31, core and Mathlib Lean | Statement-level audits and excerpts from the two toolchains | Keep core and Mathlib receipts attached to their actual files and toolchain versions. The cloud core replay and Windows Mathlib replay have different scopes. [Core replay](../../../lab/cloud_replay_20261201/README.md) · [Mathlib replay](../../../erdos142-opus-computation/lean_ci_windows/README.md) |
| 32, Lean backlog | 159 proposed items, 1,461 source-to-backlog rows, two sketch files and a tamper sketch | All 1,461 rows resolve the explicit source and backlog ID tokens within the indexed registers and backlog. This verifies the links. Each proposed theorem still requires statement review and a receipt. [Actual Lean project](../../../lean/README.md) |
| 34, paper pipeline | Inventory of paper sources, generated editions and proposed changes | Current five-paper and academic editions include the corrected cyclic scope. The targeted citation regression exercises rendering inside proofs. [Suite](../../../papers/suite/README.md) · [Regression](../../../lab/tests/test_paper_build.py) |
| 35 and 36, protocol and repository critique | Offline checklist, hazards, proposed priorities | Compare each dated item with its owning script and the current command entry point. Historical baselines describe their recorded trees. [Commands](../../../justfile) · [Inventory replay](../INVENTORY_REPLAY.md) |
| 37, notation | Style audit and proposed lint specification | The public lint and numeric checkers implement a narrower, independently inspectable subset. The unpublished specification has no adoption receipt. [Typography](../../../papers/suite/tools/lint_text.py) · [Numbers](../../../papers/suite/tools/check_numbers.py) |
| 38, code | 389 inventory records and 42 defect proposals | All 389 inventory paths occur in the indexed trees. Each defect still requires its own symptom and regression. [Public repository audit](../../../AUDIT_REVIEW.md) |
| 39 and 41, architecture and ergonomics | Architectural diagrams, system boundaries and proposed improvements | Public design diagrams provide a concrete reference. The proposed consolidated Lean architecture never received the planned judge or critique. [System design](../../SYSTEM_DESIGN.md) |
| 42, SAT | 48 proposed certificate or search tasks | The archive checker and period-35 replay are concrete deliveries. A replay on one period cannot discharge a backlog of search tasks. [Cyclic receipt](../../../grok-dossier/certs/cyclic_k4_d22/period35-replay.json) · [Finite SAT replay](../../../grok-dossier/lab/verified_sat/README.md) |

The public repository checklist at the audit pin has 90 distinct IDs. Its TSV gives 70 passes and 20 inapplicable items, matching the JSON status counts. The five-paper release checklist is separately dated. Its original 43-item assessment included outside reproduction and maintainer sign-off as outstanding work. [Checklist TSV](../../../repo-checklist/CHECKLIST.tsv) · [JSON assessment](../../BUILD_STANDARD_AUDIT.json) · [Publication checklist scope](../../../repo-checklist/README.md)

The three architecture alternatives, a judged design, and its critique remain open. The 40 deferred advance groups, the 195 saved conflict rows and the 123 search-log rows retain their original identities. The map records contain 574 reader verdicts of `unverifiable` and 46 of `disagree`. Neither is a finding of mathematical error by this audit.

## Subsequent verification on main

The Linux Mathlib replay at `1627f2b` checked the integrated A3 bridge and the original Grok proof, each with zero admission warnings or reported `sorryAx` dependencies. Its checker accepted all 23 expected module outcomes. The capped Windows attempt recorded the same number of source inputs and stopped at memory admission, before starting Lean. [Linux receipt](https://github.com/0thernes/erdos-142-atlas/actions/runs/46768671000/job/143076102641) · [Windows measurements](../../../erdos142-opus-computation/lean_ci_windows/admission_2026-12-01.txt)

The completed finite SAT work now has a case-by-case record for all 312 upper thresholds and a separate replay of all 26 cyclic formulas. The length-365 deletion cross-check reproduced every local count. An unrestricted 65-site SAT search ended without a decision. [Finite replay](../../../grok-dossier/lab/verified_sat/replay-2026-12-01/README.md) · [Cyclic replay](../../../grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md) · [Length-365 search](../../../lab/szekeres365-neighborhood/README.md)

## Reproduce the concordance

Run this from the repository root with the surviving notes folder as the first argument and an empty output directory as the second. The script reads the three pinned Git trees and never executes code in the drafts. It reads the planner’s literal proposal mapping using the Python AST.

```text
python docs/research/interrupted-audit/reconcile.py "PATH-TO-RECOVERED-NOTES" "OUTPUT-DIRECTORY"
```

A dash in a metadata cell means no value was recorded. For each CSV record the digest covers a UTF-8 JSON object of its parsed fields, with keys sorted and compact separators. Source-file hashes cover raw bytes. A record number starts at 1 after the header and supports quoted multiline CSV records. Known IDs come from explicit linkage fields. Unmatched tokens can be local shorthand, and a missing literal path can be an abbreviation. Shared keys use exact text. Source rows, conflicting verdicts and empty input tables remain independently addressable.
