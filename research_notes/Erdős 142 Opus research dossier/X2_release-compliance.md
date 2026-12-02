AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, release-compliance reader), 2026-12-01 PT.

# X2. Release, packaging, licensing and compliance: the delta from BASE to CUT

Public name of the dossier: "Erdős #142 Research Dossier". Nothing here solves Erdős #142 or moves its asymptotic formula. Every mathematical item below concerns a variant (bounded differences, cyclic groups, relaxations, saturation, finite N, formal bridges) and is named as such.

## 1. Scope, cut-off and provenance of this note

- **Reader prefix and files.** D2RC. Written to `research_notes/Erdős 142 Opus research dossier/reconciled/`: `D2RC_map.csv` (158 rows), `D2RC_gaps.csv` (54), `D2RC_conflicts.csv` (22), `D2RC_nulls.csv` (12), `D2RC_imp.csv` (51), and the scripts and logs in `reconciled/tools/D2RC_checks/`.
- **Delta.** BASE `d987d4dc2e` (last commit before our first-edition snapshots) to CUT `ee93511a59` (committer time 2026-12-01 10:19 PT). The range holds 296 commits; this note covers the release, packaging, licensing and documentation scope listed in the task, and the GitHub-side state read with `gh`.
- **Clock.** Read from the system clock at 2026-12-01 11:11 PT (PST, UTC-08:00). All dates below are Pacific Time unless marked.
- **Models.** The first edition was written by claude-fable-5-2 sessions. The Fable usage limit was reached on 2026-12-01, so this delta update runs under claude-opus-5-5 (triage, verification, merging, report, QA) with claude-sonnet-5-5 readers. This note and its CSV files were written by claude-sonnet-5-5. An earlier, interrupted run of this reader left scratch work only (no file at the output paths); I reused its check script after rerunning it at the new CUT and rebuilt everything else.
- **What I did not do.** No state-changing git command. `gh` and `git` were used read-only. I executed none of the other teams' code; every check below is my own code reading blobs through `git cat-file`/`git show`. Nothing was installed or downloaded other than single text files and the public page of our own site.
- **After the cut (not analysed).** Commit `e748e7a` (2026-12-01 10:35 PT) adds a `grok-certs` workflow and Lean items and rewrites both root manifests; `ci` was in progress on it; the live Pages page carries Last-Modified 18:48 GMT (10:48 PT), after the cut. See D2RC-G rows with cluster `release`.

## 2. Delta inventory in scope

88 paths changed in scope: 71 added, 17 modified, 0 deleted; 1,324,932 bytes at the cut; 13,419 lines added and 429 removed (binary files not counted in lines). Generated from `git diff --name-status` and `--numstat`.

| Group | Added | Modified | Bytes at cut | Lines |
|---|---:|---:|---:|---|
| Build, CI and tooling | 12 | 4 | 55,419 | +978 / -10 |
| Licence, citation and project metadata | 7 | 3 | 36,865 | +760 / -26 |
| Source audit | 5 | 0 | 336,021 | +2,323 / -0 |
| Front-door and policy text | 3 | 6 | 70,985 | +414 / -47 |
| Checksum manifests | 1 | 2 | 368,740 | +2,651 / -292 |
| docs/ guides, compliance reports, errata, ADRs, reviews | 22 | 2 | 169,651 | +1,861 / -54 |
| docs/research (appendices, replays, receipts) | 13 | 0 | 104,026 | +681 / -0 |
| repo-checklist (Build Standard audit) | 8 | 0 | 183,225 | +3,751 / -0 |

What the groups are: the front door (README, CHANGELOG, policy text) was rewritten around the Grok seat's paper series and the Astra lane's cutoff ladder; the licence set (LICENSE, NOTICE, REUSE.toml, THIRD_PARTY_NOTICES, CITATION, `.zenodo.json`) is new at v0.4.0 (relicensing to Apache-2.0); `docs/` is a Build-Standard document set plus the Astra academic-edition appendices; `repo-checklist/` holds the vendored Build Standard v1.2.0 and its audit; `AUDIT_*` is a source inventory (1,642 rows at its own source revision `fd1c3a2`).

**GitHub-side state (read with `gh`, ~11:11 PT).**

| Item | Value |
|---|---|
| About text | present (AI-assisted, not peer-reviewed, "few new results are finite or method-level"); homepage = the Pages URL; 12 topics; licence detected Apache-2.0 |
| Releases and tags | 5 releases (v0.3.5, v0.3.6, v0.3.7, v0.4.0, v0.5.0) and 5 annotated, unsigned tags. v0.3.5 to v0.3.7 were created after the fact on 2026-12-01 (titles say so); v0.4.0 and v0.5.0 carry six assets each (five PDFs and `SHA256SUMS`) |
| Pages | `build_type: workflow`, HTTPS enforced, no custom domain; own `pages` workflow, two successful runs at 10:15 and 10:16 PT; page serves HTTP 200 |
| Security settings | secret-scanning push protection enabled; Dependabot security updates enabled; no branch protection, no rulesets |
| Labels | 10 labels, all GitHub defaults; the ten finding-class labels of `.github/labels.yml` do not exist (only `bug` coincides) |
| Actions, runs up to the cut | `ci`: cancelled 34, success 7, failure 6; the `ci` run on `ee93511` failed (lab tests, three cross-platform jobs, white-paper comparison) |

## 3. Headline for the owner

1. **Mathematics in this scope (variants only).** The front table reports exact bounded-difference densities: β₃(D) through D = 51, β₄ through 26 (16/39 at 22, 11/27 at 23–26), β₅ = 16/25 for 7 ≤ D ≤ 24. I could not replay the all-word upper certificates, but every lower witness I tested is valid and every strict-prefix constant I recomputed (27 and 28) matches. Details in section 4.
2. **Packaging is mostly sound and honestly hedged, but the numbers drift.** Version labels, register counts, the entry count (66 vs 71), the four-term range (21 vs 26) and the checksum manifests disagree across files at the cut; the release assets lag the README by 84 commits.
3. **Licensing has real holes.** 16 of 23 OEIS b-files (CC BY-SA 4.0) sit outside the REUSE override; `LICENSES/` holds no licence texts; two Pollard-derived files are unlabelled; one receipt digest does not match its file.
4. **Our lane is mis-described.** `RESEARCH_PROVENANCE.md` and the Grok page builder's `contributors.json` credit our folders to the "Claude Opus 5.5 via Antigravity" seat; our computation folder, notes and report (450/1642 paths of the audit inventory, 32.9 percent of its bytes) and the Pages site are absent from README, INDEX and docs index.
5. **Compliance scores are presence scores.** Build Standard 100 percent (70 pass, 20 n/a, 12 of the passes declared) next to a paper checklist with yes 17, partial 12, no 9, n/a 4, unknown 1 (v0.5.0 column).

## 4. Advances presented by the team (importance 1–5; 5 would change our bottom line)

| ID | Statement (variant named) | Where | Evidence given | Novelty claimed | Importance | Cheap independent check |
|---|---|---|---|---|---:|---|
| A1 | Bounded-difference density β₃(D) = 8/27 (19–26), 2/7 (27), 8/29 (28), 10/37 (29–36), 10/39 (37–38), 3/13 (39–51); β₃(52) ∈ [14/65, 11/48]. Variant: three-term, steps ≤ D. | README; `docs/research/SCIENTIFIC_REVIEW.md`; `lab/astra_prefix_crosscheck/cutoff39.md` | Finite all-word inequalities (e.g. 13 f(n) ≤ 3n+85) from strict-positive-prefix enumeration, plus periodic witnesses; Lean checks witnesses | Yes, hedged ("worldwide priority remains undetermined") | 4 | Done here: periodic witnesses (p28, p29, p52, p65) valid; own enumeration reproduces constants 30 (D=27, 79,685 words) and 136 (D=28, 285,079 words). Missing: constants 182, 214, 85 for D = 29..51 with a compiled enumerator |
| A2 | β₄(22) = 16/39 exact; β₄(D) = 11/27 for 23 ≤ D ≤ 26; sharp intercepts 236 and 166. Variant: four-term, steps ≤ D. | README; `lab/cutoff22-future`; `lab/cutoff22-lower`; `lab/cutoff23-26` | Period-78 witness plus compressed all-length certificates (3,593,468-byte xz at 22) replayed by C++ and native Lean | Hedged ("priority unverified") | 4 | Done here: 32 ones in 78, density 16/39, no 4-AP at steps 1..22 (1716 pairs), first violation [16, 23] at step 23; weight-11 cyclic set in Z_27 (own search); committed files have the stated byte sizes. Missing: replay of `cutoff26.ap4.xz` (1,480 bytes) |
| A3 | β₅(D) = 16/25 for 7 ≤ D ≤ 24; β₅(25) ∈ [5/9, 5/8]. Variant: five-term. | README; `lab/atlas_review_20261130/k5-cutoff7.md` | Integer-program certificates, period-25 word, Lean statements | Hedged | 3 | Done: period-25 word valid for steps ≤ 24; 19-site set gives intercept 96. Missing: upper certificate at D = 7 |
| A4 | For every N (including 0) the formal-conjectures three-term maximum on [1,N] equals Mathlib's `rothNumberNat N`. Variant: formal bridge, k = 3 only. | `docs/research/HistoricalFindings.lean`; HISTORICAL_REPLAY; CHANGELOG | Lean 4.33.1 kernel proof (per file) | No | 4 | Run `lake env lean` with their pinned harness. Our note 25 had this as a derived mathematical fact (E142-C-0594); the general `extremalNumber` bridge of E142-G-1013 is still absent |
| A5 | All 312 nontrivial UNSAT proofs behind finite r_k(N) upper bounds (k = 3,4,5,6 up to N = 77, 67, 102, 80) accepted by the formally verified `cake_lpr`; 326 witnesses checked. | README; CHANGELOG 0.5.0; release notes | Regenerated proofs match historic SHA-256; drat-trim then cake_lpr | No | 3 | Re-run one small instance. Partly closes our hole E142-G-1316; the encoder stays trusted (their item 14) and the replaying lane differs from the producing lane only |
| A6 | Inclusion-maximal k-AP-free sets, k ≥ 4: N ≤ s² and N ≤ s(s−1)+1 for odd s. Variant: minimum maximal set. | README; `lab/saturation_endpoints/README.md` | Lean proofs; replay through N = 20 (k=4) | Hedged | 2 | Done: all maximal sets for k = 4,5,6 and N ≤ 17 (39 cases) obey both bounds; four-term minimum sizes equal their AS20 table |
| A7 | Triples with forbidden steps {1,3}: maximum ⌈4n/7⌉ for n ≠ 5, 4 at n = 5; pair formulas; transfer theorem. Variant: sparse differences. | README; `lab/sparse_formal` | Lean (statement), Python census | Hedged (AS15 priority unverified) | 2 | Done: dynamic program for n ≤ 60 agrees. Missing: general pair formulas |
| A8 | First-round Sherali–Adams optimum 4N/7 (N ≥ 11); PSD lift limit 1/2; second-round linear limit ≤ 0.47450945 (N = 26). Variant: relaxations, not r_3. | README; ATLAS_ABSTRACT; CHANGELOG 0.4.0 | Rational certificates | Credits Dash 2001 | 2 | Done: 9490189/20000000 = 0.47450945 exactly. Missing: certificate replays |
| A9 | Fixed-index shrinking adjacent-ratio bound on a set of upper density ≥ 1/4094, plus a counterexample to the full-limit inference. Variant: ratio question r_j/r_{j+1}. | CHANGELOG; `lab/fixed_index_density` | Kernel proofs of the deduction | Not stated | 3 | 4097 − 3 = 4094; same pigeonhole idea as the 62nd-root corollary. Read the two estimates and their refereeing status (E26) |

Not an advance: the website, release notes and compliance reports; they package results. The `3/13`, `16/39`, `11/27` ladders are not evidence about the exponent window for r_3(N): the sandwich converts them into statements about r_k only at the rescaled lengths.

## 5. Claim highlights (D2RC_map.csv)

Verdicts over 158 rows: agree 73, partly 35, disagree 14, error-in-model 0, new-to-us 11, unverifiable 25. 52 rows carry a finding class.

- **Agree (examples).** Exact values r_3(211)=43, r_4(142)=58, r_5(115)=67, r_6(147)=95 (our b-files); the 56/177 certificate counts and the 54/202 lattice (our ledger); the OEIS licence CC BY-SA 4.0; N=2k−1 opposite-regime rule and the whole Eshkol endpoint table (own brute force, 35456 subsets); the log-concavity failures at N = 58, 59, 63, 64, 65 and the N=74 gap 1,882; the 62nd-root corollary (telescoping).
- **Partly.** The Raghavan row (label "proof" for a preprint); the ladder rows (witnesses and two constants replayed, the rest not); AUDIT_REVIEW counts (dated snapshot); REPLICATION and verification rungs (honest text, optimistic scores).
- **Disagree (14 rows).** README "(14–18 computed here)"; "66 entries"; LIMITATIONS "21 for four terms"; PREREGISTRATION as pre-registration; HARDENING_LOG known issues; `llms.txt`/INDEX counts; both manifests; the receipt digest; docs/ai.md as complete disclosure; SECURITY.md "no personal data"; the citation eval as an integrity check; "0 errata open at v0.4.0".
- **Unverifiable here (25 rows).** Lean builds, SAT replays, Heisenberg and cyclic-group maxima, relaxation certificates, the 1.89 GB transition certificate (the file is not in the repository).

## 6. Status changes against our registers

| Our row | Subject | Status after the delta | Evidence |
|---|---|---|---|
| E142-G-0049 (XG2-G-145, XG1-G-078) | OEIS licence called CC-BY-NC | **Fixed** in live text | README, NOTICE, SECURITY, AGENTS, INDEX say CC BY-SA 4.0; `git grep` finds the old wording only in historical rows, errata and generated papers |
| E142-G-0033, 0035, 0409, 0487 (XG1, XCA, XG2) | Raff–Zeilberger range misstated; 6/19 "new" | **Partly fixed** | Erratum E01/GR119 withdraws priority and FINDINGS keeps D01 (still says R-Z ended at D=13) and D11; README still says "(14–18 computed here)" |
| E142-G-0371, 0438 (XG1-G-093, XG2-G-186) | A051013 and counts presented as new | **Fixed** | E02/GR120; RESEARCH_PROVENANCE and NOVELTY_GATE cite A051013, A262347, A304884 |
| E142-G-1389 (XG2) | No replication protocol | **Fixed** (internal only) | `REPLICATION.md`; its last line says no outside replication |
| E142-G-0322, 0461 | No licence file; licence choice | **Fixed / decided** | Apache-2.0, official text (SHA-256 cfc7749b…523d30, 11,358 bytes) |
| E142-G-1312, 1318 (XNE) | Cutoff 27 only bracketed (384/1321, 25/86) | **Fixed by exact 2/7** | Strict-prefix constant 30 reproduced (79,685 words) |
| E142-G-1316 (XG2) | No independent UNSAT certificate for exact r_k | **Partly closed** | 312/312 `cake_lpr` per README; not re-run; produced and replayed by AI lanes |
| E142-G-1013 | No bridge to Mathlib/variants.lower | **Partly** | k=3 bridge `maxCard 3 = rothNumberNat` added (A4); `extremalNumber` bridge absent |
| E142-G-1702 (XNE) | Neon plateau replay unaudited by us | **Unchanged (lead)** | CHANGELOG describes more evidence; I did not run it |
| E142-G-0661 (XCA-G-060) | Our notes public; later files untracked | **Overtaken** | All 186 notes files and the report are tracked and deployed on Pages since 10:12 PT (commit 84bc34c) |
| E142-G-0054 (XG1-G-084) | SECURITY.md "no personal data" | **Not fixed** | Line unchanged; `docs/privacy.md` states the opposite |
| E142-G-0678, 0680, 0683, 0687, 0688 | Personal identifiers and paths public | **Not fixed** | Owner name and ORCID in CITATION, NOTICE, REUSE, `.zenodo.json`; paths in justfile (user profile) and repo-checklist/README (checkout) |
| E142-G-0684 (XMC-G-065) | Third-party Pollard manuscript redistributed | **Documented, not resolved** | NOTICE item 4 and REUSE LicenseRef; no permission shown; two derived files unlabelled |
| E142-G-0691 | arXiv PDFs committed before a purge | **Fixed in tree** | No third-party PDF other than Pollard's is tracked; history deletion not visible (null N-003) |
| E142-G-0415, 0424 | Drifting counts across files | **Not fixed, new drift** | llms.txt 154/42/60; 66 vs 71; 21 vs 26; 11 stale manifest lines |
| E142-G-0440, 1733 (XNE, XMC) | Model identity unrecorded | **Not fixed** | docs/ai.md: "pin = seat charter", no model IDs, Grok absent |
| E142-G-0752 | Correlated verification | **Not fixed; acknowledged** | REPLICATION.md "internally cross-checked"; B44/B45 still "pass" |
| E142-G-0446 (XOO) | Stale manifest | **Same defect at root level** | 1629 of 1640 lines match; 1629 of 1642 for the release manifest |

## 7. Errors and overclaims: the ten checked most carefully

Each was checked against a primary file or by a small exact computation of my own (logs in `reconciled/tools/D2RC_checks/`).

1. **Stale entry count and four-term range** (`README`: 66; `ATLAS_ABSTRACT`: 71; `LIMITATIONS`: "21 for four terms"). Recomputed from the printed Raff–Zeilberger limits 17, 8, 5: 66 with four-term cutoffs to 21, 71 with 26. *Confirmed; LIMITATIONS and README are stale.*
2. **Checksum manifests stale at the cut.** 1629 of 1640 lines of `MANIFEST.sha256` and 1629 of 1642 of `RELEASE_MANIFEST.sha256` match the blobs at `ee93511`; the rest include `FINDINGS.tsv` and `CLAIMS.md`. The `ci` white-paper comparison fails on the same commit. *Confirmed.*
3. **Receipt digest.** `docs/research/execution.json` binds program SHA-256 `b42d8912…` but the committed `endpoint.esk` hashes to `ddc06c05…` (LF) or `d9cf7bf9…` (CRLF). The four-row table itself replicates by brute force over 35456 subsets. *Confirmed; digest wrong, content right.*
4. **Licensing coverage.** 16 of 23 OEIS b-files lie outside the REUSE override and NOTICE path (12 in our computation folder); `LICENSES/` has one pointer file for four SPDX identifiers; 0 of 66 code files in our computation folder carry an SPDX header (repository-wide 79 of 470). *Confirmed.*
5. **Pre-registration is post-hoc.** `PREREGISTRATION.md` first committed 07:07 PT on 2026-11-30; the Roth-escape result it registers was committed 06:28–06:30 PT; its change control forbids that order. *Confirmed from git dates.*
6. **"Independent replication" and "peer review" pass.** Build Standard B44 and B45 pass on file presence; REPLICATION.md says no outside replication; the cited review is the MCode seat's own. 12 of 70 passes are declarations. *Confirmed.*
7. **Release versus README.** 84 commits and 36 "Unreleased" bullets after tag v0.5.0; release PDFs state β₄(22) ≤ 18/43, README 16/39. *Confirmed.*
8. **Provenance of our lane.** RESEARCH_PROVENANCE and `contributors.json` attribute `erdos142-opus-computation`, `reports/`, `research_notes/` to the Opus/Antigravity seat; the folder README says "Opus computational-experiments agent"; the first edition was written by claude-fable-5-2 sessions. *Confirmed as a file-level conflict (X-011).*
9. **Citation eval.** `evals/citation_integrity.py` states that titles must match; the code tests for a non-empty title; `just evals` uses `--offline`. *Confirmed by reading.*
10. **Build Standard against GitHub.** R1/R4 forbid push protection and Dependabot; `gh api` shows both enabled; the ten class labels are not created. *Confirmed with `gh`.*

Positive checks (nulls): 49 Markdown files, 372 relative links, 1 broken (repo-checklist/BUILD_STANDARD.md -> url); the OEIS licence statements are consistent; LICENSE is the official Apache-2.0 text; `A19` About text and 12 topics exist as declared; no branch protection or PR template (consistent with R1, R4).

## 8. The team's own open issues, errata and limits in the delta

18 rows in `D2RC_gaps.csv` keep their IDs in `origin` (E07–E32 residuals, GR123, GR199, AU01–AU13, FIELD02–05, LANG02, the nine "no" items of the paper checklist, the v0.5.0 release-note open items, eight Lean admissions, priority unverified, no outside replication, cyclic capacities null). Their classes are in the CSV. None was deleted or merged away.

## 9. How our folders and Pages site are licensed, described and published

- **Licence.** `REUSE.toml` places everything not overridden under Apache-2.0 (aggregate), including `research_notes/`, `reports/`, `site/` and `erdos142-opus-computation/`. NOTICE does not mention them. This follows the owner's relicensing; our playbook preferred CC-BY-4.0 for text (dilemma recorded). Our computation folder holds 12 OEIS b-files that need CC BY-SA 4.0, two of them (`delta_d2rb/oeis/`) added by our own lane.
- **Description.** The README, INDEX and docs index do not list our folders or the site. `docs/SYSTEM_DESIGN.md` calls two of them "prior work kept in place". `RESEARCH_PROVENANCE.md` and `contributors.json` describe the "Opus (Claude)" seat and attach our folders to it. The Grok page builder's credit line avoids naming one model ("not the work of any single model"), as the owner asked, but the public file names still say "Opus".
- **Publishing.** The `pages` workflow (own file, 10:15 PT) deploys `site/index.html`, a rendering of our report, plus the `white-paper/` pack under `/white-paper/`. The page is frozen at "30 November 2026 PT" and loads Google Fonts; it has no licence line. GR214 (Grok seat) records that the live page lacks the current frontier and offers a companion generator that is deliberately not deployed. Our second edition should replace the page and add a footer (D2RC-I rows).
- **Naming.** Renaming `reports/` and the notes folder breaks 20+ links; see D2RC-I-036.

## 10. Process and meta notes

- **Sampling (exact).** Read in full: README, CHANGELOG, LIMITATIONS, PREREGISTRATION, REPLICATION, SECURITY, CONTRIBUTING, HARDENING_LOG, INDEX, NOTICE, REUSE.toml, THIRD_PARTY_NOTICES, CITATION.cff, `.zenodo.json`, repo.yaml, justfile, all workflows, docs/ guides, GROK_COMPLIANCE_REPORT, BUILD_STANDARD_COMPLIANCE, ERRATA, DATA_DICTIONARY, repo-checklist README/AUDIT/EXTERNAL_REPLAY/CHECKLIST, AUDIT_REVIEW, AUDIT_DELTA, AUDIT_FINDINGS. Read partly: docs/research/SCIENTIFIC_REVIEW.md (about 75 percent), ECOSYSTEM, RESEARCH_PROVENANCE (full), HISTORICAL_REPLAY (full), EDITION_CHECKS, LANGUAGE_CHECKS, FIELD_AUDIT (full), SYSTEM_DESIGN, NOTATION (headers only). Not row-mapped: AUDIT_INVENTORY.csv (1,642 rows; counts verified), AUDIT_DOC_MAP.md, BUILD_STANDARD.md (vendored text), BUILD_STANDARD_AUDIT.json and CHECKLIST.tsv (90 items; counted), CHANGELOG 0.1.0–0.3.4 history (grouped). Mathematical claims outside docs/README/CHANGELOG (papers/, lab/, grok-dossier/) belong to the other readers.
- **Checks run (own code, ASCII, read-only).** `D2RC_checks.py` (licensing, manifests, receipts, counts, witnesses, strict-prefix enumeration at D = 27, 28, OEIS b-files), `D2RC_extra_checks.py` (period-78 word, xz files, saturation, {1,3} dynamic program, plateau, arithmetic), `D2RC_links.py` (links), `D2RC_build.py` (CSV and this note's numbers). The first version read blobs with one `git show` each and timed out under CPU contention; I switched to one persistent `git cat-file --batch` process (4 s). A `gh run list` call and one heredoc also timed out and were redone.
- **Independence.** My strict-prefix enumeration uses the same idea as the Astra lane (the prefix lemma is a three-line argument), so it checks their arithmetic, not their idea; the saturation, {1,3}, endpoint and period-78 checks are different objects computed from scratch. Agreement between AI lanes is not confirmation; I mark unreplayed certificates as such.
- **Privacy.** I wrote "the repository owner" throughout; no name, handle or ORCID from the repository was copied. Local absolute paths are described, not quoted.
- **Lanes beyond the named ones.** DeepSeek and other open-weight models do not appear as authors of any file in scope; the Grok page builder lists "abliterated models" as aliases of the OpenCode Go GLM seat (null N-011). The Antigravity runtime is named for both the Opus (FO) seat and the Neon lane's tools in different files; I did not resolve which model ran which session.
- **Reproduce.** `py -3.12 -B reconciled/tools/D2RC_checks/D2RC_checks.py out.json` from the repository root (git read-only), then the other scripts in the same folder.
