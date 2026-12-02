AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, repository critic), 2026-12-01 11:20 PT.

# 36 · Fresh-eyes critique of the whole repository

**Question.** The owner says "REPO sucks right now". Why, concretely, and what would fix it?

**Status of the subject.** Erdős Problem #142 (prove an asymptotic formula for r_k(N), the largest size of a subset of {1,…,N} with no non-trivial k-term arithmetic progression) is open. Nothing in the repository, and nothing in this note, settles it or improves a bound on r_k(N).

**Worked from.** Commit `c2aa10bf7735549c4288f9a298005f264be1a764` (HEAD when I started, 2026-12-01 10:47 PT). HEAD moved three times while I worked (`3fe3cd0`, `134cdbc`, `fb4c61d`), which is itself a finding (R36-26). All counts below were taken from an exported snapshot of `c2aa10b` unless a line says otherwise. Nothing outside this notes folder and the scratchpad was changed.

## 0. The answer in one page

The repository does not suck because its mathematics is wrong. A separate delta pass (`X2_registers-bounds-atlas.md` §3–4, own code `erdos142-opus-computation/delta_d2rb/`, K01–K34, 34 of 34 pass at cut-off `ee93511a59`) reproduced every exact cutoff value the front door advertises for the bounded-difference variant, from β₃(D) through D=51 to β₅(D)=16/25 for 7 ≤ D ≤ 24. The label vocabulary is disciplined, text encoding is clean (no CRLF, no mojibake outside one false positive), 0 of 206 relative links in the eight front documents I checked are broken, and the corrections culture is real.

It sucks as an *object to read, trust and maintain*, for five reasons that compound:

1. **No front door that answers the specialist's first question.** The README's status table is mostly about a variant (bounded differences β_k(D), relaxations, finite SAT bounds). The statement that none of this moves a bound on r_k(N) sits at README line 91 onward. Kelley–Meka and Bloom–Sisask are never named; the one upper bound shown is a 2026 arXiv preprint that the README labels "proof (literature)" while its own registers say `reported` (R36-01–R36-03).
2. **Too many parallel copies of everything.** 1,649 tracked files, 75 at the top level; at least 20 register-like files in 8 schemas and about 40 ID prefixes; at least 11 paper-like documents under 8 titles; 14 manifest files; 84 duplicate-content groups; three Lake projects plus 56 loose Lean files on two toolchains (R36-19–R36-23).
3. **Derived artefacts are committed and rewritten on every change.** 40% of all 314 commits touch `RELEASE_MANIFEST.sha256`, the same share `MANIFEST.sha256`; the eleven-format pack is rewritten 47–59 times. Under direct-to-main with several agents, the committed manifest is repaired after each batch and stale in between: 15 of 1,640 digests were stale at `c2aa10b`, 26 of 1,650 at `134cdbc` and 1 of 1,673 at `fb4c61d` (checked against git blobs, not a checkout). One of 105 regression tests fails on a clean export of `c2aa10b` for that reason (R36-22).
4. **The register policy makes wrong numbers permanent in the default view.** Corrections are append-only rows, with no supersession column. `BOUND_ZOO.csv` still prints a verified Sanders exponent of 5 (line 7) beside the correct 6 (line 109); `CLAIMS.md` line 39 prints it too (R36-10).
5. **Two front doors, 25 cutoffs apart, and AI-seat jargon on both.** The GitHub Pages page says the D-flow is exact "through D = 26"; the README says through D = 51 (R36-09).

**What fixes it.** Not a rewrite. A thin layer on top: a one-page start document, a generated "effective view" of the registers, a generated Lean index, a single numbers sheet that README, site and papers are checked against, and a serialised integration lane for derived artefacts. All of those are additive (§4, items 1–9). Moves and deletions (items 10–16) wait for the owner.

## 1. First impressions, three visitors

### 1a. The number theorist with ten minutes

Knows Roth, Behrend, Kelley–Meka, Bloom–Sisask, the Elsholtz–Hunter–Proske–Sauermann improvement of Behrend, and what #142 asks.

| minute | what they do | what they find | verdict |
|---|---|---|---|
| 0–1 | Read the README first screen | Seven badges, then a correct statement of the problem (README line 5) and a status table (lines 13–20) | Good opening line |
| 1–3 | Scan the table for the frontier on r₃ | Row 1 gives Raghavan 2026 and a Behrend-type lower bound, labelled "proof (literature)". The words Kelley, Meka, Bloom, Sisask, Roth, Salem appear **0 times** in the README | They look for the state of the art and do not find it. The only upper bound shown is a preprint |
| 3–5 | Rows 2–6 | β₃(D), β₄(D), β₅(D), a sandwich theorem for β₃, "312 SAT proofs" | They ask "what is β_k(D)?" The definition is not on the page. Without it the rows read as noise |
| 5–8 | Look for "so what" | Line 26 says "Erdős #142 remains open"; the sentence that the finite values bear on r_k(N) only through a heuristic "D-flow" is at lines 91–97 and in AGENTS.md, which also warns the D-flow fit "cannot discriminate" | They conclude the repository contributes nothing to the asymptotics, and that the README did not say so |
| 8–10 | Follow a link | "Claim register" opens `CLAIMS.md`, a generated 240 KB file with 712 very long lines. "Paper series" opens five PDFs under four different titles | They give up on the registers and read P1's abstract, which is honest and good |

**Where trust breaks.**
- README line 15: "proof (literature)" for an arXiv-only preprint. P1's abstract says "Raghavan's unrefereed 2026 preprint"; FINDINGS GR12 says to keep Theorem 1.4 at `reported` until a human reads it; our own note 02 marks it `[UNVERIFIED as to refereeing]`. The label key at README line 11 defines "proof" as "published or Lean-checked": neither holds.
- README lines 162–172 ("Key numbers (2026-11-29)") still say β₃ was computed to D=18 and equals 8/27 for D=19..26, four lines after the table says exact through 51.
- Terms used before any definition: "COMB-042", "Eshkol", "cake_lpr", "period-28/52", "Roth escape", "state-space identity", "P1 Theorem 5.3", "seat", "lane".
- A public README whose first lines name the author agent as "OpenCode Go — GLM 5.3 Abliterated Max" and lists six model families as "co-workers".

### 1b. The Lean user

Wants to know what is actually kernel-checked, under which toolchain and axioms.

| step | what they find |
|---|---|
| README line 7 | One link, "Lean statements and assumptions" → `FORMALIZATION.md` (good) |
| README lines 19–22 | Lean claims in a table: `GrokStmt.thm5_3` (Mathlib), finite facts, `just ci-local` |
| First `lakefile` | `lean/` is `erdos142-patched`, Lean 4.35.0, zero Mathlib, 12 files |
| Second | `neon4-dossier/lean/` is another Lake project, also 4.35.0, 10 modules in `Neon4Erdos142/` |
| Third | `grok-dossier/lean-ci/` is a third, **Lean 4.33.1**, Mathlib `0df444a…`, formal-conjectures `72c0a46…` |
| The rest | 56 further `.lean` files under `lab/`, `opus-dossier/`, `erdos142-opus-computation/lean_drafts/` belong to no project; some are pulled in by `srcDir = "../lab/…"` entries in `lean/lakefile.toml`, most are compiled by ad-hoc `lean` commands in `ci.yml` lines 220–262 |
| Index | None. `grok-dossier/lean-coverage/COVERAGE.md` covers 40 statements of paper P1 only. `LEAN_WILLS.md` is a list of the registers' `next` cells, not a Lean index |

By my comment-stripped scan, 73 `.lean` files hold 628 `theorem`/`lemma` declarations (673 counting a checked-in scratch copy), 14 files import Mathlib or FormalConjectures, there is no custom `axiom` and no `native_decide`, and there are **10 real `sorry` occurrences in 4 files**: `erdos142-opus-computation/lean_drafts/FV142Variants.lean` (7), `…/FV142BridgeA.lean` (1), `lean/Erdos142Patched.lean` line 160 (1, the declared "answer hole"), and the vendored challenge `opus-dossier/sources/lean__ComparatorChallenges__ErdosReciprocal.lean` (1). The first two are our own drafts; the 17-file Mathlib replay confirms `sorryAx` in 2 and 1 theorems of them (`lean_ci_replay/work/results.txt`). `ATLAS.md` §10.4's fence audit scans 33 of the 73 files (D2RB-G-015).

The Lean user can tell that the finite β₃ witnesses are kernel-checked (`lean/FiniteFrontier.lean`: "it does not prove the upper inequality") and that the upper-bound certificates are **not** (they rest on C++ and Python replays). The README's wording, "witnesses Lean-checked", is accurate but easy to over-read.

### 1c. The owner

Wants one trustworthy front door and a repository that is pleasant to run.

- **Doors found:** `README.md`, `INDEX.md` (lists every file at `v0.1.0`; `VERSION` says 0.5.0), `docs/index.md`, `white-paper/INDEX.md`, `papers/suite/README.md`, `AUDIT_DOC_MAP.md` (55 KB), `site/README.md`, `repo-checklist/README.md`, `AGENTS.md` / `CLAUDE.md` / `GEMINI.md`, and the Pages site. Seven indexes of overlapping scope, two of them wrong in a way a reader notices.
- **Entry to run things:** `just` (not installed by default on Windows), bash scripts, PowerShell. The one command that matters, `just ci-local`, needs `just`, Python 3.12 and elan.
- **Feel of the thing:** 314 commits, all under a single author identity, 14 of them between 10:08 and 10:18 PT on 2026-12-01, with git status showing four unmerged (`UU`) paths when I started. It reads as six writers editing one page.

## 2. Structural problems, with evidence

Classes are exactly one of: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.

### 2.1 Size and shape (measured on the `c2aa10b` snapshot)

| measure | value |
|---|---|
| tracked files / bytes | 1,649 / 59.5 MB (`.git` object store 259 MB; pack 122 MB) |
| top-level files | 75: 40 `.md`/`.txt`, 7 dotfiles, 6 `.py`, 3 agent-entry files (`AGENTS.md`, `CLAUDE.md`, `GEMINI.md`), manifests, a PDF, a ZIP, a PNG, JSON, a 377 KB raw chat dump (`Google AI Search Ideas.txt`) |
| files by top folder | `lab` 299; `erdos142-opus-computation` 263; `grok-dossier` 231; `research_notes` 186; `papers` 158; `neon4-dossier` 109; root 75; `scripts` 50; `mcode-lab` 47; `seats` 46; `docs` 38; `opus-dossier` 35; `tsotchke` 32; `white-paper` 19; `lean` 17 |
| `lab/` | 35 sub-folders; `lab/out/` 43 generated files; 21 tests |
| Python | 325 files; `scripts/` holds 50, of which about 20 are single-use migrations (`register_*.py` ×9, `fix_release_030.py`, `update_release_030.py`, `update_wp_builder*.py`, `update_cutoff_51_docs.py`, `apply_errata_2026-12-01.py`, `apply_google_ai_corrections.py`, `repair_register_sources.py`, `close_d27.py`, `record_d27_and_drift.py`, `redact_akia_literal.py`) |
| bytes by type | `.pdf` 25 files 10.5 MB; `.md` 432 files 10.2 MB (84,285 lines); `.csv` 143 files 8.6 MB; `.json` 225 files 4.8 MB; `.xz` 5 files 4.2 MB; `.png` 22 files 3.8 MB; `.zip` 3 files 3.5 MB; `.gz` 6 files 3.2 MB |
| Markdown over 100 KB | 20 files; ours: `93_CLAIMS.md` 718 KB, `94_gaps_registry.md` 401 KB, `95_conflicts_register.md` 323 KB, the report 290 KB; the repository's `CLAIMS.md` 240 KB, `white-paper/ERDOS_142_ATLAS.md` 336 KB |
| tests | 21 files, 105 tests, 61 s; 1 fails on a clean export (R36-22) |
| workflows | 6 files; `ci.yml` alone is 278 lines with six jobs, the `lab` job being 138 lines of replay steps |

### 2.2 Findings

| id | class | what is wrong | evidence | fix |
|---|---|---|---|---|
| R36-01 | problem | The README does not say in its first screen what the repository contributes to #142. Four of six table rows (lines 16–21) concern a variant (bounded differences, relaxations, finite SAT bounds); the sentence that none of it improves a bound on r_k(N) is spread across README line 26, line 91 and AGENTS | `README.md` lines 13–26, 91–97; `X2_registers-bounds-atlas.md` §3 ("None of it changes a bound on r_k(N) itself") | A boxed "What this is and is not" at the top: three sentences, one table "known / new here / not claimed" |
| R36-02 | concern | The README omits the field's reference results. Kelley, Meka, Bloom, Sisask, Roth, Salem: 0 mentions; Behrend 2 | `grep -c` over `README.md` | A six-row "state of the art for r_k(N)" table with venue and refereed/preprint flag, before any atlas result |
| R36-03 | conflict | Raghavan 2026 is "proof (literature)" in README line 15, `reported` in `CLAIMS.md` B001, "keep at reported until a human digest" in FINDINGS GR12, and "unrefereed preprint" in P1 and in the Pages site lead. The README's own key (line 11) defines "proof" as published or Lean-checked. The README also uses a four-word label set where AGENTS and the registers use nine | `README.md` 11, 15; `CLAIMS.md` B001; `FINDINGS.tsv` GR12; `papers/suite/E142-P1-Main-White-Paper.md` abstract | Use the nine labels everywhere; write `reported (arXiv v3, unrefereed)` |
| R36-04 | issue | README structure: "Usage" (line 61) opens with a research paragraph on semidefinite relaxations; instructions appear three times (lines 22, 65–82, 101–114); "Key numbers (2026-11-29)" (lines 162–172) contradicts the table; sections 46–59 are dense results prose inside a navigation page | `README.md` | Split into front page (≤120 lines) and `docs/RESULTS_DIGEST.md` |
| R36-05 | issue | AI-seat jargon before definitions (counts in README: astra 21, grok 17, seats 13, GLM 7, Fable 2); the agent line "OpenCode Go — GLM 5.3 Abliterated Max" and a co-worker roster sit in the public front matter | `README.md` 26–32 | Move to `seats/README.md`; keep one line: "AI-assisted; provenance per file" |
| R36-06 | concern | Workstation specifics in public files: drive letters Z: and I: (`README.md` line 42), a Windows user-profile path (`AGENTS.md` line 108; `justfile` line 3); 19 more files carry absolute drive paths (`lab` 11, `mcode-lab` 10, `grok-dossier` 9, `scripts` 8, …) | grep over the snapshot; D2RB-G-018 | Replace with `$PY` / `py -3.12`; add a lint to `lint_text.py` |
| R36-07 | error | `INDEX.md` lines 9–22 give every file status `v0.1.0`; `VERSION` is 0.5.0. INDEX has 3 relative links | `INDEX.md`; `VERSION` | Generate it (R36 plan item 2) or delete it after an owner decision |
| R36-08 | issue | Seven overlapping index documents (README, INDEX, `docs/index.md`, `white-paper/INDEX.md`, `papers/suite/README.md`, `AUDIT_DOC_MAP.md`, `site/README.md`) and none is the generated truth | list above | One generated `docs/REPO_MAP.md`; the others link to it |
| R36-09 | concern | Two front doors disagree. The Pages site (`site/index.html`, built from our 30 November report) says the D-flow is exact "through D = 26" (§3.7); it contains no "3/13" and no "14/65". The README says exact through D=51 | `site/index.html`; `README.md` line 16 | Rebuild the report's D-flow section from the delta (`X2_registers-bounds-atlas.md` §3 A03) or banner the page "snapshot of 2026-11-30" |
| R36-10 | error | `BOUND_ZOO.csv` line 7 (B006, label `verified`) prints Sanders' exponent as 5; the correction row B006R at line 109 prints 6. `CLAIMS.md` line 39 prints 5. B003 (Bloom–Sisask 1/9) is labelled `verified` though it is an arXiv preprint. Rows B035, B037–B040, B032 carry the same pattern | `BOUND_ZOO.csv`; `FINDINGS.tsv` GR04; D2RB-G-013/014; D2GD-I-033 | Supersession column (`superseded_by`, `refereed`) in a sidecar, a generated effective view, and a one-line row fix by the owner of the register |
| R36-11 | concern | 380 of 553 findings (69%) are `open`; all 126 bound rows are listed "still open" in `LEAN_WILLS.md`. The register reads as a to-do list, and a reader cannot tell blockers from curiosities | `FINDINGS.tsv`; `LEAN_WILLS.md` lines 10, 141 | Add `severity` and `blocks` columns; default views show only high-severity open rows |
| R36-12 | problem | `LEAN_WILLS.md` satisfies the owner's request in form only. The "lean will" column is the register's `next` cell copied across (X18 "measure", X11 "date", then "search", "check", "compute", "program", "build", "define", each repeated 4–6 times; B021 "period 177"); the generator rejects empty cells, not empty content. Line 3 prints `~scripts/lean_wills.py~` with tildes in place of backticks | `LEAN_WILLS.md` lines 3, 141–699; `scripts/lean_wills.py` | A will is a Lean statement name, a target file, and a first lemma. Make the generator require `file::decl` or an explicit "not formalizable now: reason" |
| R36-13 | problem | Lean has no index and no single build. Three Lake projects (4.35.0, 4.35.0, 4.33.1+Mathlib) plus 56 loose files; two toolchains cannot share one workspace | §1b | Generated `docs/LEAN_INDEX.md` (per file: project, toolchain, Mathlib, declarations, `sorry`, axioms, receipt) |
| R36-14 | issue | Real `sorry` in tracked Lean (10 occurrences in 4 files, §1b), a checked-in scratch copy of the three draft files (`lean_drafts/scratch_elab/`, 14 `sorry`-like lines), and a fence audit that covers 33 of 73 files | `scripts/lean_sorry_fence_audit.py`; D2RB-G-015 | Fence all `sorry` in one `LEAN_FENCE.tsv`; make the gate fail on any `sorry` outside it |
| R36-15 | issue | Lean coverage overstates in places: "proved 8" counts other lanes' Lean; T5.5 "proved" covers only log β/log D → 0; `Stmt_Prop5_8` is unconditional though documented as conditional | `grok-dossier/lean-coverage/COVERAGE.md`; D2GD-I-012/013 | Per-row `axioms:` and `hypotheses:` columns generated from `#print axioms` |
| R36-16 | gap | SAT: 0 CNF/DRAT/LRAT files are tracked. README line 20 ("312 SAT proofs … checked by the formally verified `cake_lpr`") rests on a log of hashes (`grok-dossier/lab/verified_sat/results.jsonl`): "proof files are deleted"; largest LRAT 323–596 MB; about 2,900 s of drat-trim and 340 s of cake_lpr. The CNF encoder is not verified (the folder's own "Trusted base"). The README row mentions neither caveat | `grok-dossier/lab/verified_sat/README.md`; D2GD-I-014/015 | Commit the encoder and a small proof set (N ≤ 20) with a 1-minute smoke test; state the trusted base in the README row; label `reported (log)` for the 312 |
| R36-17 | problem | At least 20 register-like files in 8 schemas: `FINDINGS.tsv` (553 rows, ~40 ID prefixes: GR 177, X 37, M 30, B 30, MC 29, C 28, GA 24, S 22, AS 21, …), `BOUND_ZOO.csv` (126), `CLAIMS.md` (generated view), `AUDIT_FINDINGS.tsv` (13), `seats/CONFLICTS.tsv`, six `seats/grok-*.tsv`, `grok-dossier/{FINDINGS,CONFLICTS}_PROPOSED.tsv` and `OPEN_ISSUES_REGISTER.md` (171 KB), `google-ai-search/FINDINGS.tsv`, `neon4-dossier/CLAIMS.md` and `AUDIT_LEDGER_R7.md`, our `92–95` (1,719 / 1,764 / 569 rows, plus a 2,006-row merge log; ~3.5 MB of CSV and ~1.5 MB of Markdown twins), `LEAN_WILLS.md`, `docs/ERRATA.md`, `papers/suite/generated/t_*.md`. Known ID collisions (GR202: C01–C08; GR21) | listing in §2.1 | One schema (`id, kind, statement, status, label, supersedes, source_ids`) as the exchange format; each lane keeps its file and a generated adapter |
| R36-18 | problem | At least 11 paper-like documents under 8 titles: P1–P5 and the frontier addendum (`papers/suite/`), the Atlas pack in 11 formats (`white-paper/`), the local-density paper in 11 formats (`papers/local-density/`), the Neon paper, the Astra audit paper, four Grok white-paper editions, the MCode white paper, our 284 KB report, `ATLAS.md`, `MEGA_REPORT.md`, `ERDOS_142.md`. The finding count is 552 in P2, P3, P5 and `AUDIT_REVIEW.md`, and 553 in `white-paper/`, `LEAN_WILLS.md` and the register; four papers carry stale cutoff-22 and cutoff-27 brackets | `papers/suite/E142-P{2,3,5}*.md`; `white-paper/INDEX.md`; `X2_papers-white.md` §7 | `papers/README.md` "which paper for which reader", one canonical paper (P1), others labelled seat reports; a generated numbers sheet checked by CI |
| R36-19 | issue | Root clutter: 75 files; raw AI output (`Google AI Search Ideas.txt` 377 KB, `REPORT FROM ABLITERATED GLM 5.3.txt` 54 KB, `MEGA_REPORT.md`), a first-commit research packet ZIP that re-bundles files tracked elsewhere, root scripts `half_extension.py`, `period19.py`, `plot_halves.py`, `verify_halves.py`, `build_report.py` and their outputs | `git ls-files` | Move to `archive/` with a stub README (owner) |
| R36-20 | issue | Duplicate data: 84 duplicate-content groups (130 extra files, 2.8 MB): `plateau_d19/out/run1` and `run2` store a 1.56 MB `.gz` twice; `erdos142-opus-computation/verify_rerun/` mirrors `results/`; `cross_model_audit/copies/half_extension_run/` holds 8 copies of one JSON; `erdos142-codex-computation` files 6 copies; OEIS b-files in 5 folders (A003002 in 5 copies with 2 digests that differ only in 15 trailing blank lines; no attribution header) | measured by git blob hash | Canonical `data/oeis/` with `PROVENANCE.tsv`; delete copies (owner) |
| R36-21 | concern | Licensing: OEIS b-files are CC BY-SA 4.0 and are stored under an aggregate Apache-2.0 notice in five folders; `REUSE.toml` overrides one path only | D2RB-G-017; D2GD-I-034 | Per-path REUSE entries; attribution header in each file |
| R36-22 | problem | Derived artefacts are committed on every change and manifest hashes race the content. 126 of 314 commits touch `RELEASE_MANIFEST.sha256`, 125 touch `MANIFEST.sha256`, 62 touch `white-paper/MANIFEST.sha256`; the 11-format pack is rewritten 47–59 times (xlsx 59, yaml/xml/json 58, pdf/html/txt 47). 14 manifest files exist; two near-identical full-tree manifests (1,640 and 1,646 rows). At `c2aa10b`, 15 of 1,640 digests do not match the committed blobs (e.g. `FINDINGS.tsv`, `CLAIMS.md`, `scripts/gen_tables.py`, `site/index.html`); at `134cdbc`, 26 of 1,650, including all ten `white-paper/ERDOS_142_ATLAS.*` files that carry a digest; at `fb4c61d`, 1 of 1,673 (`site/index.html`). The staleness is intermittent: it is repaired after each batch and reopened by the next. `lab/tests/test_standard_verification.py::test_committed_manifest_matches_content` fails on a clean export (1 of 105) | exported snapshot; `git show HEAD:MANIFEST.sha256` check | Build manifests and the pack on tag only; between tags publish a hash of the register state instead (item 8) |
| R36-23 | hole | `scripts/gen_tables.py` (1,091 lines, 60 commits) holds ~450 register rows as Python `add(…)` literals and generates `FINDINGS.tsv`. `CLAIMS.md` says "Edit the registers, not this file"; the register header says "generated by gen_tables.py". Every seat edits one file, so two writers cannot work at once | `scripts/gen_tables.py` | Seat-owned append-only fragments under `registers/src/<seat>.tsv`, merged by `gen_tables.py`; no seat edits the generator |
| R36-24 | concern | The shared checkout is unsafe. At the start of my pass git status listed four unmerged paths (`RELEASE_MANIFEST.sha256`, the report, `site/build_site.py`, `site/index.html`); HEAD advanced `c2aa10b → 3fe3cd0 → 134cdbc → fb4c61d` in about 25 minutes | `git status` at 10:47 and 11:09 PT | A single integration lane (item 9) |
| R36-25 | concern | `.git/` is 3.27 GB; 47 linked worktrees live **inside** `.git/` (`atlas-release-037` 655 MB, `edition-speedlane` 477 MB, `checklist-review-b4fa3e9` 163 MB, …) next to a 259 MB object store; `refs/codex/turn-diffs/…` and `refs/grok/incoming` refs | `git worktree list`; directory sizes | Prune worktrees (owner, local) and keep them outside the repository directory |
| R36-26 | concern | Attribution cannot be read from git. 322 commits carry one author identity; 4 have `Co-Authored-By` trailers; committer offsets mix UTC (51 commits) and Pacific (271), so the log shows 18:11 and 10:11 for adjacent commits | `git log` | A `Seat:` trailer in a commit template; normalise timestamps |
| R36-27 | conflict | Policy contradiction. AGENTS.md line 24: "no required checks". `grok-lean-core.yml` line 8 and `grok-papers-check.yml` line 8 name their jobs "(required …)", and README line 22 says "the required Grok workflows". In `ci.yml`, four of six jobs are `continue-on-error: true` (lines 55, 193, 211, 267), so the badge cannot turn red for the 138-line `lab` job or the Lean job | workflow files; `AGENTS.md` 24 | Decide per job: gating or informational; name accordingly |
| R36-28 | concern | CI supply chain. Workflow-level permissions grant `pages: write`, `id-token: write`, `attestations: write` (`ci.yml` lines 14–18) and jobs `lab`, `cross-platform`, `lean-neon4` inherit them; all actions are pinned by tag, none by SHA; elan is installed by piping `elan-init.sh` from `master` | `.github/workflows/*.yml` | Per-job least privilege; pin by SHA; pin the installer |
| R36-29 | dilemma | "Direct to main, no PRs, no required checks" (AGENTS rule 5) against the owner's "excellent GitHub repo, world class standards". The rule is the root of R36-22–R36-24, yet is a deliberate owner decision | `AGENTS.md` line 24 | Keep direct-to-main but serialise derived-artefact writes through one lane; ask the owner whether a protected `release` branch is acceptable |
| R36-30 | concern | Naming. The dossier's paths carry "Opus" (`research_notes/Erdős 142 Opus research dossier/`, `reports/Erdős 142 Opus research dossier.md`, `opus-dossier/`), and 152 links on the Pages site embed `Opus%20research%20dossier`, against the owner's rule not to brand it as Opus. 189 tracked paths contain spaces and 187 contain non-ASCII characters (git prints them in octal escapes unless `core.quotepath=false`). Folder names mix `erdos142-*-computation`, `*-dossier`, `*-lab`, `seats/`, `tsotchke/` | `git ls-files`; `site/index.html` | A neutral slug (`dossier/`) with redirects (owner; a move) |
| R36-31 | concern | Personal data in a public repository. The owner's full name, handle and ORCID appear in author blocks of at least 8 tracked files and in the front matter of P1; our lane redacted an inferred identity of a forum participant in 32 lines, but those lines remain in git history (`99_qa_audit.md`) | `99_qa_audit.md`; D2GD-I-022/023 | Owner decision on identifiers; history rewrite only with the owner's explicit approval |
| R36-32 | issue | Verification is correlated and partly unrerun. The "independent" β₃ replays (Astra, Neon, Grok, ours) all use the same strict-positive-prefix lemma, proved in prose only; the D=52 upper certificate, the k=4 D=22/23 certificates, SA/Lasserre certificates, every Lean declaration, SAT proofs and COMB-042 were not rerun by us | `X2_papers-white.md` §9; `X2_grok-dossier.md` §8 | Formalise the strict-prefix lemma in Lean; add one genuinely different method (item 12) |
| R36-33 | gap | One-command reproduction is not one command. `just` is an extra dependency; the README mixes `just`, `py -3.12`, PowerShell and bash; no `verify_all` script exists; the pinned Lean 4.35.0 and the Mathlib 4.33.1 environments are separate | `README.md` 22, 65–114 | `python scripts/verify_all.py --fast` (≤2 minutes) and `--full` |
| R36-34 | issue | The generated front pages are hard to read. `CLAIMS.md` is one 240 KB file with 712 long table lines; the Pages lead paragraph is 355 words in one `<p>`; the site is a single 425 KB HTML page | `CLAIMS.md`; `site/index.html` line 370 | Paginate by class; add a summary page with counts |
| R36-35 | issue | Scope creep. `tsotchke/` (32 files of third-party README copies and a "fit matrix"), `lab/astra_moonlab/`, `grok-dossier/tsotchke-lab/` (Eshkol, Moonlab quantum-walk tables) and `neon4-dossier/rust/` sit beside the core problem and appear in the README within the first screen of prose (line 38) | `tsotchke/REPO_MAP.md`; `README.md` 38 | An `adjacent/` section in the map, not in the front page |
| R36-36 | blindspot | No human specialist has read the work; no external reviewer is named; the repository says so honestly in P1 and our report, but there is no place that records an outside review or an invitation | `X2_registers-bounds-atlas.md`; P1 | `REVIEW.md` ledger: who, what was read, what they said (owner) |

## 3. Content problems

### 3.1 The front door against what is verified

| README claim (line) | what the registers and the delta pass say | verdict |
|---|---|---|
| β₃(D) exact through D=51; β₃(52) ∈ [14/65, 11/48] (16) | `X2_registers-bounds-atlas.md` K01–K07U: own enumeration reproduces every value, the 3n+85 bound, the period-52 word, the 14/65 pair of sets mod 65 and 11/48 at D=52 | Reproduced independently (own code); upper certificates not Lean-checked |
| β₄(D): exact through D=26, 16/39 at 22, 11/27 at 23–26 (17) | K21–K23: certificate reader verified 811,806,470 visits and the period-78 word; four 23–26 certificates verified | Reproduced; method shared with the other replays (R36-32) |
| β₅(D)=16/25 for 7 ≤ D ≤ 24; β₅(25) ∈ [5/9, 5/8] (18) | K08a, K08b | Reproduced |
| r₃(211)=43, r₄(142)=58, r₅(115)=67, r₆(147)=95 (README 164) | b-files in `opus-dossier/data/` give 43, 58, 67, 95 at those indices | Consistent with OEIS A003002–A003005 (r₃(212) ∈ {43,44} open) |
| Lean (Mathlib) `GrokStmt.thm5_3` (19) | `grok-dossier/lean-ci/proofs/GrokSandwichLower.lean` line 135, compiled `rc=0`, no `sorry` in my receipts (`lean_ci_replay/work/results.txt`, Lean 4.33.1, Mathlib `0df444a…`) | Holds; pinned to a toolchain nobody else in the repository uses |
| 312 SAT proofs checked by a verified checker (20) | Log of hashes only; proofs deleted; encoder unverified; not rerun by anyone in this campaign | `reported (log)`, not `verified` |
| Raghavan 2026 upper bound "proof (literature)" (15) | Unrefereed arXiv v3; conflicts with README's own label key | Overclaim in wording (R36-03) |
| First SA relaxation optimum 4N/7 for N ≥ 11 (93) | K29 matches for N=11..20; the all-N step needs the rational dual | Partly reproduced |

None of the exact values touches r_k(N) itself. The cutoff β_k(D) is the density of a word avoiding progressions of steps at most D; it links to r_k only through the sandwich theorem and a heuristic "D-flow". The repository's own AGENTS.md says the D≤13 fit "cannot discriminate" the candidate exponents.

### 3.2 Stale or inconsistent numbers found

| number | places that disagree |
|---|---|
| findings count | 552 in `papers/suite/E142-P2*.md` (line 101), `…P3*.md` (39), `…P5*.md` (17), `AUDIT_REVIEW.md` (5); 553 in `white-paper/INDEX.md`, `LEAN_WILLS.md`, `FINDINGS.tsv` |
| D-flow reach | README line 16 "through 51"; README line 166 "to D=18, 8/27 for 19..26"; `site/index.html` §3.7 "through D = 26"; `ATLAS.md` line 202 "doubling ratios exact through D=25" (a different statistic, easily confused) |
| version | `VERSION` 0.5.0; every row of `INDEX.md` `v0.1.0`; `CLAIMS.md` dated 2026-11-30 with version 0.5.0 |
| Sanders exponent | 5 in `BOUND_ZOO.csv` B006 and `CLAIMS.md` line 39; 6 in B006R and the primary sources (Bloom arXiv 1405.5800 calls the printed 5 a calculation error) |
| Raghavan date | "Raghavan's May 2026 theorem" in `ATLAS.md` line 7 and README line 97; v3 is 15 May 2026, but v1 is 27 March 2026 and already has exponent 1/6 (FINDINGS GR11) |
| "refereed" | Bloom–Sisask 1/9 is `verified` in B003 while the published refereed exposition gives 1/12 (`X2_grok-dossier.md` §6 item 2) |
| β₄(22) bracket | stale `[11/27, 23/55]` and `[11/27, 7/16]` remain in `GrokFinite.lean` docstring, edition 2.1 Table 2 and the local-density paper; the value is 16/39 |

### 3.3 Statements about #142 that are really about variants

The README title, badge and first paragraph promise #142; the table delivers (i) a bounded-difference density, (ii) hierarchy relaxations that give an upper bound for the relaxation, not for r_k(N), (iii) group analogues ((ℤ/4ℤ)³, Heisenberg modulus 4 and 5), (iv) the "opposite regime" N ≤ 2k, and (v) a formal-statement audit. Each is honestly labelled in P1. The front page should group them under "variants and relaxations" and say, once, that no row bounds r_k(N) for large N.

### 3.4 Good things to keep (so the plan does not break them)

- The label vocabulary (nine labels, ten classes) is applied consistently: 0 labels and 0 classes outside the sets in 553 findings.
- The text-lint and numbers-check tooling (`papers/suite/tools/lint_text.py`, `check_numbers.py`) already guards glyphs: Erdős appears 3,303 times against one false-positive "Erdös" inside the linter's own message.
- The tamper test (`TamperMustFail.lean`) is rejected as designed in both replays.
- Corrections are never silently deleted; GR04, GR11 and D2RB-G-013 show the loop working. The weakness is display, not honesty.

## 4. Ranked improvement plan

"Additive" means new files only, or at most a one-line link added to a file that is rarely edited. "Hot" means the file changed in more than 30 of 314 commits (README 42, `ci.yml` 43, `CLAIMS.md` 53, `FINDINGS.tsv` 81, `gen_tables.py` 60, manifests 125–126).

| # | proposal | benefit | risk with six agents writing | files touched | additive? |
|---|---|---|---|---|---|
| 1 | `START_HERE.md`: one page. Problem; "what this repository does and does not do"; state of the art for r_k(N) with refereed flags (Roth → Kelley–Meka → Bloom–Sisask → Raghavan preprint; Behrend → EHPS → 555tery replay); a table of what is new here with nine-word labels; three links (registers, papers, Lean). One line added to README's top. | Fixes R36-01–03 for the specialist in 10 minutes | Low: new file; README line added at the top is a one-line merge | `START_HERE.md` (new); `README.md` +1 line | Yes |
| 2 | `scripts/repo_map.py` → `docs/REPO_MAP.md`: every top-level folder and register with role (`canonical`, `seat`, `generated`, `evidence`, `archive`), size, owner, and a "read this first" column; CI check that no top-level path is unclassified | Replaces seven indexes; fixes R36-07, R36-08, R36-19 without moving anything | Low | `scripts/repo_map.py`, `docs/REPO_MAP.md` (new) | Yes |
| 3 | Effective-view generator: sidecar `data/bound_status.tsv` (`id, superseded_by, refereed, venue, current`) and `scripts/effective_registers.py` → `docs/generated/EFFECTIVE_BOUNDS.{md,csv}` and `EFFECTIVE_FINDINGS.md` (open, high-severity first; superseded rows hidden but linked) | Fixes R36-10, R36-11 in every default view without editing the hot registers | Low: reads registers, writes elsewhere | 2 new scripts, 1 sidecar, generated files | Yes |
| 4 | Lean index: `scripts/lean_index.py` → `docs/LEAN_INDEX.md` and `docs/LEAN_FENCE.tsv`: per file project, toolchain, Mathlib, declarations, real `sorry` (comment-stripped), axioms, receipts; copy the 17-line replay result into `docs/receipts/lean_mathlib_YYYY-MM-DD.txt`; CI check (informational) | Fixes R36-13–15 for the Lean user | Low | 2 new scripts, 2 new docs | Yes |
| 5 | Numbers sheet: `data/FACTS.json` generated from the registers (counts, ladder reach per k, bounds), and `scripts/check_front_door.py` that fails if README, `site/index.html`, `INDEX.md` or the papers quote a different number | Prevents R36-04, R36-09, R36-18 from recurring; extends the existing `check_numbers.py` to the front pages | Low if informational; medium if gating | 1 new script; `FACTS.json` | Yes |
| 6 | SAT starter kit: commit the CNF encoder, a 12-instance proof set (N ≤ 20, all k ≤ 6) with LRAT and hashes, `just sat-smoke` (< 1 min), and a `TRUSTED_BASE.md`; reword the README row (one cell) | Fixes R36-16; turns "missing SATs" into something a reader can run | Low; one README cell edit | `lab/sat/` (new), README row | Yes (+1 cell) |
| 7 | Canonical OEIS data: `data/oeis/` with attribution header, `PROVENANCE.tsv` (A-number, retrieval date, licence, sha256) and per-path REUSE entries; leave the five old copies | Fixes R36-21; removes licence ambiguity | Low | `data/oeis/*`, `REUSE.toml` (rarely edited) | Yes (copies deleted later, item 14) |
| 8 | Stop rewriting derived artefacts per commit: a new workflow `release-pack.yml` that builds the pack and manifests on tag or manual dispatch; between tags `docs/STATE_HASH.txt` carries one digest of the register state | Removes the largest conflict source (R36-22) | Medium: changes who owns `MANIFEST.sha256`; coordinate with the GLM lane; keep the old script working | new workflow; `scripts/state_hash.py` | Yes to add; stopping the old per-commit rewrite needs the owner |
| 9 | Integration lane: seats write only to `registers/src/<seat>.tsv` and their own folder; one scheduled job (or one agent) runs `gen_tables.py`, manifests and the pack under a lock file. Start with a design note and a lock script; migrate `gen_tables.py` rows later | Fixes R36-23, R36-24; makes six writers safe | Medium during migration; zero if only the lock and fragments are added first | `registers/` (new), `scripts/integrate.py` (new) | Yes at first; moving the existing rows is a move |
| 10 | CI core workflow: new `ci-core.yml` with five small jobs (tests, manifest soft-check, novelty gate, lean-core, front-door facts) that can fail; leave `ci.yml` as the informational mega-job; pin actions by SHA, least-privilege `permissions`, pinned elan | Fixes R36-27, R36-28; a meaningful badge | Low: a new file; `ci.yml` is hot and untouched | `.github/workflows/ci-core.yml` | Yes |
| 11 | `papers/README.md` decision table: "which paper for which reader", status, build revision, finding count read from `FACTS.json`; mark P1 canonical; mark the others "seat report" | Fixes R36-18 | Low; touches no paper | `papers/README.md` (new) | Yes; relabelling the papers themselves belongs to their lanes |
| 12 | Independent method for the β ladder: a second, structurally different checker (for example transfer-matrix with a different state encoding, or SAT with the cutoff encoded directly) for D ≤ 27; and a Lean proof of the strict-prefix lemma | Fixes R36-32; the single biggest trust gain for a specialist | Medium effort, no conflict risk | `lab/beta_independent/` (new), `lean/StrictPrefix.lean` (new) | Yes |
| 13 | Small content fixes by the owning lane, in one freeze window: README stale "Key numbers", drive letters and the user-profile path, `INDEX.md` versions, `LEAN_WILLS.md` tildes, B006 row, "proof (literature)" → `reported` | Direct fixes for R36-03, R36-04, R36-06, R36-07, R36-10, R36-12 | Medium: these are hot files; schedule when no other lane is editing | `README.md`, `AGENTS.md`, `justfile`, `INDEX.md`, `BOUND_ZOO.csv`, `scripts/lean_wills.py` | No: edits to existing files |
| 14 | Delete confirmed duplicates (`verify_rerun/` copies, `copies/half_extension_run/`, `lean_drafts/scratch_elab/`, extra b-file folders, the `plateau_d19` twin) | −2.8 MB, fewer false conflicts (R36-20) | Low after item 7, but it is a deletion | listed paths | No: owner |
| 15 | Move root clutter to `archive/` and registers to `registers/`; neutral dossier slug replacing "Opus" in paths and Pages URLs | Fixes R36-19, R36-30 | High: breaks hundreds of links and Pages URLs; needs a redirect plan | many | No: owner |
| 16 | Policy and local hygiene: prune the 47 worktrees inside `.git/`; commit template with a `Seat:` trailer; owner decision on direct-to-main, outside review (`REVIEW.md`), identifiers in author blocks | Fixes R36-25, R36-26, R36-29, R36-31, R36-36 | None technical; each is a decision | local config, `CONTRIBUTING.md` | Policy: owner |

**Order of work for the improvement waves.** Items 1–5 first (all additive, all high value, one day), then 6, 7, 10, 11; then 13 in a freeze window; items 8 and 9 as a joint design with the GLM lane; 12 as the long research task; 14–16 only on the owner's word.

## 5. The ten things that would most raise a specialist's trust

1. **A start page that says plainly what is new and what is not.** "No bound on r_k(N) is improved here" in the first sentence, and a three-column table: known (cited), computed here, claimed by others and unverified.
2. **The field's baseline first.** Roth, Heath-Brown/Szemerédi, Bloom, Sanders, Bloom–Sisask 2020, Kelley–Meka 2023, Bloom–Sisask 2023, and the 2026 preprint, each with venue and refereed flag; Behrend, Elsholtz–Hunter–Proske–Sauermann and the 555tery replay on the lower side.
3. **Preprints labelled as preprints everywhere.** `reported (arXiv v3, unrefereed)` for Raghavan; B003 and B006 corrected in the default view.
4. **One generated numbers sheet** that README, the Pages site, the index and the papers are checked against, so 552/553 and "through 26"/"through 51" cannot coexist.
5. **A Lean index with axioms per theorem**, a pinned reproducible build, zero `sorry` outside a published fence, and a tamper test in CI. The Lean user should find the answer to "what is proved, under what" in one table.
6. **Certificates a stranger can replay in minutes.** A fast path (D ≤ 27, seconds) with the slow ones documented with times, hashes and a clear statement of which certificates are Lean-checked (the lower witnesses) and which are not (the upper bounds).
7. **SAT with a trusted base stated.** The encoder committed and cross-checked by a second encoding, a small LRAT set that ships with the repository, and the 312-proof run labelled as a log.
8. **A genuinely independent second method** for the β ladder, and the strict-prefix lemma formalised, so agreement between replays tests the mathematics and not only the code (R36-32).
9. **Corrections you can see.** A supersession column, an errata page on the start page, and a generated "current" view in which a wrong row cannot sit next to its correction without a flag.
10. **Less noise, with provenance.** A front page under 120 lines; seat jargon, third-party ecosystem material and raw AI transcripts moved out of the first screen; per-file front matter with author model and date; a commit trailer naming the seat; and a place for outside review, recorded as a ledger and never as a claim.

## 6. What I did and did not do

**Did.** Read `README.md`, `AGENTS.md`, `INDEX.md`, `docs/index.md`, `papers/suite/README.md`, `white-paper/INDEX.md`, `site/README.md`, `lean/README.md`, `LEAN_WILLS.md`, `COVERAGE.md`, `verified_sat/README.md` and the first screens of P1 and `ATLAS.md`; checked 206 relative links in eight front documents (0 broken); exported `c2aa10b` and ran the 105-test regression suite (60.6 s; one failure, the manifest test, R36-22), a comment-stripped Lean scan, a character-hygiene scan, and a duplicate-blob scan (git blob hashes); counted commits per file with `git log --name-only`; compared the committed manifests with blob contents at `c2aa10b` and `134cdbc`; read the four `X2_*.md` delta notes and the `D2*_imp.csv` fix lists that existed at 11:10 PT; reused the 17-file Mathlib receipts in `lean_ci_replay/work/` (Lean 4.33.1, Mathlib `0df444a…`, formal-conjectures `72c0a46…`; 14 clean files, 2 with `sorryAx`, 1 deliberate failure).

**Did not.** Start any Mathlib-importing process (I only read the existing receipts). Rerun the D=52, k=4 D=22/23, SA/Lasserre, SAT or COMB-042 certificates. Judge the mathematics beyond the cross-checks in `X2_registers-bounds-atlas.md`. Edit any file outside this notes folder.

**Caveats.** The X2 notes were untracked and still being written; their counts may change. Percentages of commits are over 314 commits at 10:47 PT. The byte and file counts come from the `c2aa10b` snapshot; the 45.6 MB figure from a naive working-tree walk undercounts because octal-quoted paths fail `Test-Path`, which is itself an example of R36-30.

**File-level fix lists** for the same repository exist in `reconciled/D2GD_imp.csv` (44), `D2MO_imp.csv` (30), `D2NE_imp.csv` (38), `D2PW_imp.csv` (36), `D2RB_imp.csv` and `D2RF_imp.csv`; this note is the cross-cutting layer above them and does not repeat them.
