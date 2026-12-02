AI-assisted working document, not peer-reviewed.

# 41 · Standards and ergonomics review of the repository

Prepared for the user by claude-sonnet-5-5 (repo campaign, standards and ergonomics reviewer), 2026-12-01 PT.

**Scope.** A scouting and design pass. Nothing outside this notes folder and the scratchpad was changed. Worked from commit `3fe3cd055e886d7a0b1a97be3a7a4feca5a2cf15` (local `main`, 2026-12-01 10:47 PT); `origin/main` had moved to `fb4c61d` by the end. All timings come from an exported or cloned copy of `3fe3cd0` in the scratchpad, never the working tree. No `X2_*`, `28_delta_verification.md` or `reconciled/D2*` files were read or edited. Personal identifiers (the owner's name, ORCID, home-directory paths) are deliberately left out; where the repository contains them I write "the repository owner" or "a home-directory path".

**Labels.** `verified` = I ran or queried it today. `reported` = taken from a repository file or a GitHub field. `unverified` = could not be checked, with the reason. Finding classes: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot (exactly one each).

## 0. Verdict in six lines

1. The repository is well above the norm for research software on structure: licence, CoC, contributing, security policy, issue forms, citation file, Pages site, releases, hash-locked Python, pinned Lean toolchains, a claim ledger, a novelty gate. GitHub's own community profile reports **85 %** (`verified`, `gh api .../community/profile`).
2. Its own audit, `docs/BUILD_STANDARD_COMPLIANCE.md` ("100.0 %, pass 70, fail 0"), over-reports. Seven "pass" results rest on keyword matches that do not show the capability (SE-01). The headline number should not be quoted.
3. The front door is red today: the README's first badge (`ci`) renders "failing", and 33 of 47 `ci` runs ended "cancelled" (SE-04, `verified`).
4. "Verify in one command" (`just ci-local`) does not work out of the box on the owner's own Windows machine: `just` is not installed, bare `python` resolves to 3.9.13 and breaks one `check` script, and the regression suite has one failing test at this commit (SE-05, SE-06, SE-07, `verified`).
5. Once the right Python is chosen the machinery is fast and honest: `check` 7 s, tests 70 s, core-Lean 73 s, `lake build` 44 s, pack verification 12 s, Build Standard audit 38 s; `scripts/gen_tables.py` and `lab/analysis.py` reproduce byte-identically (no git drift after either, `verified`).
6. The README mixes a calm status table with a changelog-sized body (202 lines, 21 KB, no diagram, no tour). Section 5 gives replacement text.

## 1. Method and receipts

| Check | How | Receipt |
|---|---|---|
| GitHub state | `gh repo view`, `gh api repos/.../community/profile`, `.../pages`, `.../actions/permissions`, `.../dependabot/alerts`, `gh release view`, `gh run list --limit 200`, GraphQL (`issueTemplates`, `usesCustomOpenGraphImage`) | all read-only; run on 2026-12-01 10:50–11:20 PT |
| Clean-clone behaviour | `git clone --local --no-hardlinks` into `scratchpad/campaign/snap_std41/[Vibe Coded (AI)] x/Erdos 142` (a path with brackets, parentheses and spaces), detached at `3fe3cd0`; plus `git archive` snapshot for `lake build` | clone 3.5 s (local disk, not network) |
| Python | `py -3.12` = 3.12.10; bare `python` = 3.9.13 (first on PATH) | both run |
| Lean | `lake build` in `lean/` (toolchain `leanprover/lean4:v4.35.0`, no packages, offline). Mathlib files: not elaborated by me; I relied on the supplied receipts `scratchpad/lean_ci_replay/work/results.txt` (17 files, Lean v4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, formal-conjectures `72c0a4648ab62d881b1d133312509813a348d6fd`) | `expect.txt`: "Verified 17 Lean compilation receipts" |
| Docs | Context7 (`/leanprover/lean4`, `/websites/leanprover-community_github_io`) for `lake test`/`lake lint` drivers, `--wfail`, blueprint and docgen-action usage | read-only |
| Not done | `pip install --require-hashes` (a download), `just papers` (no `pandoc`/`xelatex` on this machine), a Linux run, `cffconvert` (not installed), a network clone, `just` itself (not installed) | see section 9 |

Timings (`verified`, this machine, Python 3.12.10, `JOBS=3` for Lean):

| Step | Seconds | Result |
|---|---:|---|
| `scripts/gen_tables.py` | 0.9 | clean; no drift in registers |
| `lab/analysis.py` | 76.9 | clean; no drift in `lab/out/` |
| `python -m unittest discover -s lab/tests` | 68–71 | **105 tests, 1 failure** (SE-07) |
| the five `check` scripts | 6.5 total | pass under 3.12; `lean_coverage.py` **fails under 3.9** (SE-05) |
| `grok-dossier/lean-core/run.sh` | 73 | pass; 70 theorems + tamper test |
| `lake build` in `lean/` | 44 | pass; 29 jobs, 1 warning (the documented `sorry`) |
| `scripts/verify_academic_pack.py . --require-zip [--strict-current]` | 12–13 | pass |
| `scripts/make_manifest.py --check` | 3.9 | **fail**: `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256` stale (SE-07) |
| `pwsh scripts/Audit-Repo.ps1 -Path .` | 38 | 98.6 % on a detached HEAD (A23 needs branch `main`; an artifact of my test, not a defect); 100 % on `main` per the committed JSON |

A newcomer who already has Python 3.12, `just`, `git` and Lean 4.35.0 needs about **2.5 minutes** of compute for `ci-local`. Installing `just`, elan and the Lean 4.35.0 toolchain, and `pip install --require-hashes`, is not measured (`unverified`).

## 2. Findings (ranked within class by consequence)

| ID | Class | File / place | What is wrong | Fix |
|---|---|---|---|---|
| SE-01 | hole | `scripts/audit-checks.tsv`; `docs/BUILD_STANDARD_AUDIT.json` | The audit's `code:` and `grep:` checks match words anywhere in the repository, including the audit's own tables and prose. B13 (mutation testing) "passes" because `repo-checklist/audit-checks.tsv` and `repo-checklist/BUILD_STANDARD.md` contain the strings `mutmut`/`mutant`; no mutation tool is invoked anywhere (`verified`, grep over code, workflows, justfile). B10 (property-based tests): no `import hypothesis`. B17 (linters): no `ruff`/`clippy`/`cppcheck` invocation (a stray `.ruff_cache/` exists locally and is git-ignored). B18 (strict type checking) matched `-Wall` on one C++ compile line, not Python typing. B23 (design model checking) and B25 (bounded model checking): no `.tla`/`.als` file, no `kani`/`cbmc`/`apalache` use. A26 (social preview) "passes" because `docs/media/social-preview.png` exists, yet GitHub reports `usesCustomOpenGraphImage: false` (the image was never uploaded in Settings). | Make these checks require a real invocation (a workflow step or justfile recipe) and exclude `repo-checklist/`, `scripts/audit-checks.tsv` and `docs/` from `code:` scans. Meanwhile set the seven items to `partial`/`gap` with a note, and stop quoting 100 %. |
| SE-02 | conflict | `repo.yaml` vs `docs/BUILD_STANDARD_COMPLIANCE.md` | `repo.yaml` declares 69 done, **2 partial** (A05 demo media, B42 "no external reviewer"), 19 n/a. The compliance report says partial 0, A05 n/a, B42 pass ("matched in CLAIMS.md"). The declared and the reported status of B42 contradict. A19, B03 and others are `source: declared`, i.e. self-attested. | Reconcile: either B42 is partial (as `repo.yaml` says, and `REPLICATION.md` agrees: "Open: an external replication") or the note is removed. Count self-attested items separately in the report header. |
| SE-03 | issue | `repo.yaml` header | "Generated by scripts/audit_build_standard.py - do not edit by hand", yet it is the input of the audit it is generated by (a loop: declarations feed the score). | Treat `repo.yaml` as a hand-edited declaration file and state so; keep generated output in the JSON only. |
| SE-04 | problem | `.github/workflows/ci.yml:19-23` | `concurrency: group: ci-${{ github.ref }}` with `cancel-in-progress: false` keeps one running and one pending run; every newer push cancels the pending one. With one push every ~4 minutes and `ci` taking a median 127 s (max 1,383 s), **33 of 47 `ci` runs are "cancelled", 5 failed, 7 succeeded** (`verified`, `gh run list --limit 200`, 2026-12-01 06:21–18:49 UTC). Most commits therefore never get a verdict, and the README badge shows "failing" (`verified`, badge SVG title "ci - failing"). The other four workflows are 93–100 % green (novelty 45/45, papers 42/45, lean-core 42/44). | Group by SHA (`ci-${{ github.sha }}`) so every commit gets a verdict, and add a 2-minute `ci-quick` workflow (item 1 below) for the badge. |
| SE-05 | bug | `grok-dossier/lean-coverage/lean_coverage.py:66` | `Path.write_text(..., newline=...)` needs Python 3.10+. Under the default `python` on this machine (3.9.13) `just check` stops with `TypeError: write_text() got an unexpected keyword argument 'newline'`. The justfile default is `py := "python"`. | Default the justfile to the 3.12 launcher (item 4) and add a version guard (item 6). |
| SE-06 | bug | `grok-dossier/lean-core/gen_finite.py:140` | `write_text("".join(out), encoding="utf-8")` omits `newline="\n"`. On Windows the generated `GrokFinite.lean` is written with CRLF (157 of 157 line ends, `verified`). `run.sh` then does `git diff --exit-code -- GrokFinite.lean`: with `core.autocrlf=true` this is hidden, with `autocrlf=false` or `input` it reports "GrokFinite.lean is stale" falsely (`git -c core.autocrlf=false status` shows the file modified, `verified`). | `write_text(..., encoding="utf-8", newline="\n")`; same audit for every generator that writes a tracked file (the commit "Write reproducible LF lab outputs" fixed the lab only). |
| SE-07 | error | `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`, `lab/tests/test_standard_verification.py:84` | At `3fe3cd0`, in a clean clone, `test_committed_manifest_matches_content` fails (`FINDINGS.tsv` digest `ee99e610…` in the manifest vs `62f6b737…` in the tree) and `make_manifest.py --check` reports both manifests stale. Three of the five `ci` failures are the same class ("Compare committed publication files to the checkout"). The manifest is regenerated per commit by several agents, so it is routinely one commit behind. | Check manifests at release time, not per commit (item 5); keep a per-commit informational drift report. |
| SE-08 | conflict | `README.md:22`, `.github/workflows/grok-lean-core.yml:8` vs `AGENTS.md` rule 5 and BS-R3 | README says "the required Grok workflows"; the workflow is named "(required, no Mathlib)". The owner's rule is that nothing is required and nothing gates; `gh api .../branches/main/protection` returns 404 (no protection, consistent with the rule). The word "required" misleads readers into thinking merges are gated. | Rename to "core-Lean finite checks (report-only, no Mathlib)" and reword the README. |
| SE-09 | issue | `.env.example` vs `justfile` | `.env.example` says "`PYTHON=` Python path override used by the justfile". The justfile never reads `PYTHON` (`py := "python"` only). | `py := env("PYTHON", ...)` (item 4). |
| SE-10 | concern | `.github/workflows/ci.yml:13-16` | Workflow-level `permissions` grants `pages: write`, `id-token: write`, `attestations: write` to every job that does not override it (`lab`, `cross-platform`, `lean-neon4` inherit them). Only `publication` and `release` override. Repository default token is read-only (`default_workflow_permissions: read`, `verified`), so the workflow file is the only widening. | Top-level `permissions: contents: read`; keep the write scopes on the `release` job only. |
| SE-11 | concern | `ci.yml` (`lean-neon4`), `grok-lean-core.yml:21`, `grok-lean-mathlib.yml:25` | `curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \| sh` pulls an unpinned script from `master`; actions are pinned by tag (`@v7`), not SHA; `sha_pinning_required: false`. | Use `leanprover/lean-action` pinned by SHA (the docgen-action README itself pins `lean-action` by commit), or pin the elan script to a tag. |
| SE-12 | error | `SECURITY.md` | "no personal data" and "The lab uses the Python standard library only." Both are inaccurate: `requirements.txt` pins six third-party packages for the pack builder and evals, and the repository contains the owner's name, handle and ORCID in author blocks (`CITATION.cff`, `.zenodo.json`, papers) and a real name in `README.md` and `CHANGELOG.md`. (`gh api .../private-vulnerability-reporting` returns `enabled: true`; the policy's reporting route works.) | Reword: "The lab and tests use the standard library; the pack builder uses pinned packages (`requirements.lock`). Author metadata is public by design." |
| SE-13 | concern | 8 tracked files (`AGENTS.md`, `justfile`, `e2e-results.txt`, `REPORT FROM ABLITERATED GLM 5.3.txt`, `grok-dossier/OPEN_ISSUES_REGISTER.md`, `grok-dossier/open_issues_sweep.tsv`, `lab/astra_donor_replay/README.md`, `neon4-dossier/tsotchke-bridge/verify_neon4_six_kernels.py`) | A home-directory path containing a Windows account name is public. `docs/privacy.md` and BS-A24 ask for no internal paths. | Replace with `<PYTHON>` / `%USERPROFILE%` forms; owner decides about names in `README.md`/`CHANGELOG.md` (dilemma, section 7). |
| SE-14 | issue | `.zenodo.json` `notes` | The `notes` field is internal ("No Zenodo deposit has been made; the owner decides … open issue AX01"). If the GitHub–Zenodo integration is ever enabled, Zenodo copies `.zenodo.json` into the public record. `CITATION.cff` has no DOI, SWHID or `identifiers`, no AI-use statement beyond "AI-assisted" in the abstract. | Move the note to `docs/`; add `identifiers` after a DOI exists. Whether to deposit at all is the owner's call (playbook conflict 3: Zenodo's AI rule). |
| SE-15 | gap | `README.md`, GitHub About | No diagram and no "five-minute tour" on the front page, although `docs/SYSTEM_DESIGN.md` has five Mermaid diagrams. No `og:image` on the Pages site (`verified`) and no uploaded social preview. | Section 5. |
| SE-16 | issue | `README.md` | 202 lines. The first screen has seven badges (two lines of wrapping), a six-row status table of dense LaTeX, then a hierarchy that interleaves status, changelog-like result paragraphs, a section titled "Usage" that opens with a semidefinite-relaxation result, and a second "Quickstart" 40 lines after the first "Verify in one command". "Key numbers (2026-11-29)" lists β₃ through D=18 while the table above says exact through D=51. The paper-series line says v0.5.0 but `docs/index.md:39` says "(v0.4.0)". | Section 5 rewrite; generate numbers from `BOUND_ZOO.csv`, not by hand. |
| SE-17 | issue | GitHub settings | `issueTemplates` is empty in GraphQL and `community/profile` says `issue_template: false`, although `.github/ISSUE_TEMPLATE/{bug,feature,question}.yml` and `config.yml` are on `main` (`verified` via the contents API). Cause not established (`unverified`: `/issues/new/choose` needs a login; a profile-cache delay on a one-day-old repository is possible). Wiki and Projects are enabled but unused; Discussions are off while `SUPPORT.md` says "GitHub Discussions (if enabled)". `CODE_OF_CONDUCT.md` is a custom text, so GitHub lists it as "Other". | Open `/issues/new/choose` while signed in; if empty, validate the forms against GitHub's schema. Disable Wiki and Projects or enable Discussions. |
| SE-18 | issue | `gh release view v0.5.0` | The release title still reads "β₄(22) ≤ 18/43". The body has an honest "Update after tagging" note (≤ 23/55), but the repository now records β₄(22) = 16/39 exactly. Five releases (v0.3.5 to v0.5.0) were all created within one day; v0.3.5–v0.3.7 are "retroactive tags" created 2026-12-01 00:51 UTC. `CHANGELOG.md` "Unreleased" holds the cutoff-22, 23–26, 39–51 results and the Pages work, with no tag since. | Cut v0.6.0 (item 11). Do not rewrite v0.5.0 history; add a "superseded by" line only. |
| SE-19 | issue | `lean/`, `neon4-dossier/lean/`, `grok-dossier/lean-ci/` | Three separate Lake projects and two toolchains (4.35.0 twice, 4.33.1 for Mathlib); no `lean-toolchain` at the root; `lean/README.md` gives PowerShell-only commands (`& "$env:USERPROFILE\.elan\bin\lake.exe" build`), which do not work on Linux. The Mathlib lane's manifest mixes proof files with drafts that contain `sorry` (`FV142BridgeA`: 1 warning, `FV142Variants`: 7, listed in `expect.txt`). No `lake test`/`lake lint` driver, no doc-gen, no blueprint. `lean/lake-manifest.json` has `"packages": []` and `fixedToolchain: false`. | Item 15. |
| SE-20 | issue | repository root | 75 tracked files at the root, 25 directories. Stray artefacts: `half_extension.py`, `period19.py`, `plot_halves.py`, `verify_halves.py`, `build_report.py`, `tsotchke_repos.py`, `half-extension.png`, `half_extension.json`, `e2e-results.txt`, `Erdos-142-research-packet.zip`, `Erdos-142-research.pdf`. Two filenames contain spaces (`Google AI Search Ideas.txt`, `REPORT FROM ABLITERATED GLM 5.3.txt`). Disk usage on GitHub is 167,523 KB for 59.6 MB of tracked files (history). | Move the scripts into `lab/` or `scripts/` with a stub note; the owner's rule 7 (do not overwrite prior work) is respected by a move that leaves a pointer. Spaces in names are legal but break unquoted shell use. |
| SE-21 | blindspot | Linux and macOS | I ran nothing on Linux or macOS. CI's `cross-platform` job runs only `gen_tables.py` and `lab/tests` there, and failed on all three OSes in run 46713360387 (same-commit transient, `unverified` cause). `run.sh` needs `python3`, `seq`, `xargs`, `nproc`: present in Git Bash here via a user-level `python3` shim, absent on stock Windows. | Document "Git Bash or WSL required for `lean-core`" or port `run.sh` to Python. |
| SE-22 | dilemma | `.github/` | GitHub's community checklist scores a pull-request template; the owner's rules forbid pull requests (BS-R2, `CONTRIBUTING.md`). Adding the template would raise the score and contradict the rule. Recommendation: do not add one; accept the 85 %–92 % ceiling, and say so in `docs/BUILD_STANDARD_COMPLIANCE.md`. | Owner's call. |

Resolved or fine, for the record (`verified`): the 1 Dependabot alert (`lxml` XXE, high) is **fixed** (pinned 6.2.1 ≥ 6.1.0); secret scanning and push protection are on; private vulnerability reporting is on; no CodeQL (no analysis found); no branch protection and no rulesets (matches the owner's rule); Pages is a workflow build, HTTPS enforced, homepage returns 200 (420 KB, `lang`, `viewport`, canonical, description present); README relative links 65 of 65 resolve; tags are annotated and unsigned (matches DF-5). Five releases carry five PDFs and a `SHA256SUMS` asset.

## 3. Measured against the standards you named

### 3.1 GitHub community profile (`verified` where marked)

| Item | State | Note |
|---|---|---|
| README | yes | see section 5 |
| Licence | Apache-2.0, detected | `LICENSE`, `NOTICE`, `REUSE.toml`, `THIRD_PARTY_NOTICES.md`; OEIS data stays CC BY-SA 4.0 |
| Code of conduct | yes, key "other" | custom text; Contributor Covenant 2.1 would be recognised by name |
| Contributing | yes | accurate to the no-PR rule; step 4 (manifests per commit) is the source of SE-07 |
| Security policy | yes | SE-12 |
| Issue templates | present on `main`, **not detected** | SE-17 |
| Pull-request template | no | SE-22, deliberate |
| About, topics, homepage | yes | description 306 chars, calm and accurate; 12 topics; homepage = Pages |
| Releases | 5 | SE-18 |
| Pages | yes | accurate first screen; no `og:image` |
| Health percentage | **85 %** | missing: issue template (detected), PR template (deliberate) |
| CODEOWNERS, FUNDING, dependabot.yml, CodeQL | no | CODEOWNERS and FUNDING are optional; Dependabot config is item 8 |

### 3.2 Reproducible-research practice

| Practice | State |
|---|---|
| Pinned environment | `.python-version` = 3.12; `requirements.txt` exact pins; `requirements.lock` with hashes (`reported`; install not run). Lab, tests and generators need only the standard library. No container, no `pyproject.toml`, no `uv.lock`, no `.devcontainer`. |
| One-command build | `just ci-local` exists; fails or is unavailable as measured (SE-05, SE-07, `just` not installed). Pre-requisite versions are not checked anywhere. |
| Deterministic outputs | `verified` for `gen_tables.py` and `lab/analysis.py` (no drift on a clean clone, LF output). Broken for `gen_finite.py` on Windows without autocrlf (SE-06). Manifests drift (SE-07). |
| Data and code availability | `papers/suite/p1/src/08_errata.md` and the grok white-paper sources carry availability text; the repository front matter has none. A short block in `README.md` fixes that (section 5). |
| FAIR | Findable: GitHub and Pages only, no DOI, no SWHID, `CITATION.cff` valid by hand check. Accessible: public, HTTPS. Interoperable: CSV/TSV/JSON/YAML/XML+XSD with `docs/DATA_DICTIONARY.md`. Reusable: licence and provenance clear; the AI roles are described in `AGENTS.md` and `docs/ai.md`. The weak letter is F (persistent identifier). |
| ACM artifact badges | *Available*: not yet (needs an archival DOI, e.g. Zenodo or OSF, which is the owner's decision, playbook conflict 3). *Functional*: partly (documented and exercisable; one failing test and one Python-version break at this commit). *Reproduced / Replicated*: **not earned**; `REPLICATION.md` itself says "an external replication by someone who did not build any of this" is open. Do not claim these badges. |
| Run log / audit trail | `docs/run-log.md` exists (`reported`); not checked for append-only discipline here. |

### 3.3 Citation practice

`CITATION.cff` (`cff-version 1.2.0`, `type: software`, version 0.5.0 = `VERSION`, `date-released`, `license`, `repository-code`, `references` with DOIs): required keys present, ORCID in the correct URL shape, version agrees with `VERSION` and the changelog (`verified` by a PyYAML structural check; **not** run through `cffconvert`, `unverified`). Missing: DOI/`identifiers`, SWHID, `preferred-citation` for the paper series, AI-use wording matching `AGENTS.md` (playbook (c)). A root-level references file does not exist; `papers/suite/common/refs.bib` and `grok-dossier/white-paper-build/src/refs.bib` do. `LINK_STATUS.tsv` has 29 external links recorded as "fetched" (a 200 only means loaded, WP-INDEX §4).

### 3.4 Lean community practice

| Practice | State |
|---|---|
| Pinned toolchain | yes, three `lean-toolchain` files (4.35.0, 4.35.0, 4.33.1); no root file (SE-19) |
| Lake manifest | yes in each project; Mathlib pinned to revision `0df444a3…` in the lane that needs it |
| CI | yes: core lane (about 60 s, required-by-name, report-only), Mathlib lane "optional" (140 s median, 10/10 green), `lean-neon4` kernel audit inside `ci`, a tamper test that must fail (`TamperMustFail.lean`: `verified` by the receipts, rc=1 as required) |
| Axiom and `sorry` hygiene | `scripts/lean_sorry_fence_audit.py`, `grok-dossier/tools/no_sorry_gate.py` (`verified`: "NO_SORRY_OK: 9 Grok Lean files"), `#print axioms` receipts (`VerifyFiniteAxioms.lean`), `lake build --wfail` in the Neon lane |
| Documentation | `lean/README.md`, `LEAN_WILLS.md`, `FORMALIZATION.md`, `grok-dossier/lean-coverage/COVERAGE.md` (a table of which P1 statement is checked where; a poor man's blueprint) |
| Blueprint and dependency graph | **absent**. The community tool is `leanblueprint` (`\usepackage[dep_graph, coverage]{blueprint}`); Context7 confirms the options. `COVERAGE.md` is the seed. |
| `lake test` / `lake lint` | not configured; Lake supports `testDriver`/`lintDriver` package options (Context7) |
| Docs | no doc-gen4 build |

### 3.5 The owner's own standards (`00_user_playbook_standards.md`)

| Rule | State |
|---|---|
| BS-R1/R3: nothing gates, CI informs | consistent in behaviour; SE-08 wording conflicts |
| BS-R2: direct to main | consistent (no protection, no PRs) |
| Unsigned plain tag | consistent (annotated, unsigned) |
| BS-A32 agent entry points | `AGENTS.md` canonical, `CLAUDE.md` = `@AGENTS.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt` present; **`llms-full.txt` absent** (gap) |
| Licence conflict (MIT template vs Apache) | resolved by the owner to Apache-2.0 at v0.4.0 (`reported`) |
| Strip internal paths and secrets | SE-13; `.gitleaks.toml` and secret scanning present |
| One name per model, banner, AI statement | `docs/ai.md` and `AGENTS.md` carry them; `CITATION.cff` does not |
| Determinism: run twice, compare hashes | done for two generators (above); not for the half-extension files named in playbook (b) (not run here) |

## 4. Developer ergonomics: newcomer path

**What I ran** (clean clone at `3fe3cd0`, path `.../[Vibe Coded (AI)] x/Erdos 142`): `check` scripts, tests, `gen_tables`, `lab/analysis`, `lean-core`, `lake build`, pack verification, the Build Standard audit.

**What worked despite the path.** Brackets, parentheses and spaces in the path caused **no** failure in any step (`Audit-Repo.ps1` uses `-LiteralPath` and `WildcardPattern.Escape`; Python and Lean take the path as given). This is a point in the repository's favour, and the `no-drive-letter` rule is therefore not needed for this repo.

**What breaks, in the order a newcomer meets it**

| Order | Breakage | Cause | Fix |
|---|---|---|---|
| 1 | `just: command not found` | `just` not installed here; README names it but gives no install line | README prerequisites table; `winget install Casey.Just` / `brew install just` / `cargo install just`; `bootstrap` scripts as a fallback |
| 2 | `just check` TypeError | bare `python` = 3.9.13 (SE-05) | `py` default per OS; version guard |
| 3 | `just test` red | stale manifest at HEAD (SE-07) | release-time manifest check |
| 4 | `just lean-core` on Windows without Git Bash | `bash`, `python3`, `seq`, `xargs`, `nproc` | document or port |
| 5 | false "GrokFinite.lean is stale" | CRLF (SE-06) | `newline="\n"` |
| 6 | `just papers` | needs `pandoc`, `xelatex`, `bibtex` (absent here) | a devcontainer or a TeX Live note; `just --list` should mark such recipes "(needs TeX)" |
| 7 | `just lean-mathlib` | needs about 6 GB of commit memory per `import Mathlib` and `lake exe cache get` (6.1 GB cache) | say so in the recipe comment; never run two at once |
| 8 | console `UnicodeEncodeError` (cp1252) printing `ő` from Python on Windows | default console encoding | `PYTHONUTF8=1` in `.env.example` and in the justfile (`set export`) |
| 9 | `ci` badge red | SE-04 | item 1 |
| 10 | long paths | longest tracked path 106 characters (fine); `.tmp/` scratch is pruned by `just clean` | none needed |
| 11 | CRLF | `.gitattributes` has `* text=auto eol=lf`; global `core.autocrlf=true` masks drift | keep, plus SE-06 |

**What a devcontainer or a pinned environment file fixes.** Python 3.12, `just`, `g++` (the CI compiles C++ with `g++ -std=c++20`), elan and Lean 4.35.0, `pandoc`/`texlive-xetex`, Git: all become one `Reopen in Container`. It does **not** fix the Mathlib lane (6 GB cache), which stays opt-in. It removes breakages 1, 2, 4, 6 and 8 at once. Windows users without Docker can use the `bootstrap.ps1` of item 4.

## 5. The README as a front door

**Assessment of the current first screen** (`README.md` at `3fe3cd0`). Accurate and unusually honest: it says "The problem remains open", defines its labels (proof, Lean, computer-assisted, open) before the table, and says "Nothing below solves Erdős #142". The status table is the strongest part. Weaknesses: seven badges including three CI workflows (one red); a "Verify in one command" that needs three tools not named; no diagram; no map of "proved / computed / conjecture / open" beyond the table; the body below the fold reads as a result log; no explicit "what to do in five minutes"; no data and code availability line; a build status visible only as badges.

**Proposed first screen** (replace lines 1–32 of `README.md`; keep everything else below a horizontal rule). Numbers are copied from the current README table and must be regenerated from `BOUND_ZOO.csv` by `scripts/make_standard_docs.py`, not typed (playbook (b)):

````markdown
# Erdős #142 Atlas

![status: open problem](https://img.shields.io/badge/Erd%C5%91s%20%23142-open%2C%20not%20solved-7057ff) [![quick checks](https://github.com/0thernes/erdos-142-atlas/actions/workflows/ci-quick.yml/badge.svg)](https://github.com/0thernes/erdos-142-atlas/actions/workflows/ci-quick.yml) [![core Lean](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-lean-core.yml/badge.svg)](https://github.com/0thernes/erdos-142-atlas/actions/workflows/grok-lean-core.yml) [![licence: Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue.svg)](LICENSE) [![latest release](https://img.shields.io/github/v/release/0thernes/erdos-142-atlas)](https://github.com/0thernes/erdos-142-atlas/releases)

**A map of what is known, computed and unknown about Erdős Problem #142, with machine-checked finite results. It does not solve the problem.**
For fixed $k\ge3$ let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ with no non-constant $k$-term arithmetic progression. Erdős asked for an explicit $g_k$ with $r_k(N)/g_k(N)\to1$. That is open.
AI-assisted work, not peer-reviewed. [Read the live dossier](https://0thernes.github.io/erdos-142-atlas/) · [Limitations](LIMITATIONS.md) · [Cite](CITATION.cff)

## What is proved, computed, conjectured, open

| | Statement | Where |
|---|---|---|
| **Proved (literature)** | $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ (Raghavan 2026, preprint); $r_3(N)\ge N\exp(-C\sqrt{\log N})$ (Behrend type) | [BOUND_ZOO.csv](BOUND_ZOO.csv) |
| **Checked in Lean** | the sandwich of $\beta_3(D)$ by $r_3$ (P1 Theorem 5.3), finite witnesses, exact interval maxima | [LEAN_WILLS.md](LEAN_WILLS.md), [coverage](grok-dossier/lean-coverage/COVERAGE.md) |
| **Computed, certificates** | bounded-difference densities: $\beta_3$ exact to $D=51$; $\beta_4$ exact to $D=26$ ($16/39$ at 22, $11/27$ at 23–26); $\beta_5=16/25$ for $7\le D\le24$ | [lab/](lab/), [CLAIMS.md](CLAIMS.md) |
| **Conjecture** | the defect exponent for $k=3$ lies in the open window $[1/6,1/2]$; its limit may not exist | [HYPOTHESES.md](HYPOTHESES.md) |
| **Open** | any asymptotic formula for $r_k(N)$, for any $k\ge3$ | [erdosproblems.com/142](https://www.erdosproblems.com/142) |

```mermaid
flowchart LR
  P["Erdős #142<br/>(open)"] --> L["Literature bounds<br/>BOUND_ZOO.csv"]
  P --> F["Finite computation<br/>lab/, scripts/gen_tables.py"]
  F --> C["Certificates<br/>checked by independent programs"]
  C --> Y["Lean kernel checks<br/>lean/, grok-dossier/"]
  L --> R["Registers<br/>FINDINGS.tsv, CLAIMS.md"]
  C --> R
  Y --> R
  R --> W["Papers and white paper<br/>papers/suite/, white-paper/"]
```

## Five-minute tour

1. Read the table above and [LIMITATIONS.md](LIMITATIONS.md) (2 min).
2. Run the quick checks (about 10 s): `just check`, or without `just`: `py -3.12 -B papers/suite/tools/lint_text.py --repo --quiet` (Linux/macOS: `python3.12 …`).
3. Re-derive the registers and confirm nothing changes (about 80 s): `just tables && git diff --exit-code`.
4. Kernel-check the finite Lean facts (about 75 s, needs [elan](https://github.com/leanprover/elan)): `just lean-core`.
5. Open the [system design diagrams](docs/SYSTEM_DESIGN.md) and the [Navigator paper](papers/suite/E142-P3-Navigator.pdf).

**Prerequisites:** Python 3.12, `git`, [`just`](https://github.com/casey/just) (optional), [elan](https://github.com/leanprover/elan) for Lean 4.35.0, and a C++20 compiler for some replays. `./bootstrap.ps1` or `./bootstrap.sh` checks them and creates `.venv` from the hash lock. Mathlib files are optional and need about 6 GB of memory per `import Mathlib`.

**Data and code availability.** All code, tables and certificates are in this repository under Apache-2.0 (OEIS data keeps CC BY-SA 4.0). Every number has an entry in [CLAIMS.md](CLAIMS.md) with a label and a command. No archival DOI yet; external replication has not yet happened ([REPLICATION.md](REPLICATION.md)).
````

Additive or not: the block above replaces existing lines (not additive); the diagram, tour and availability lines are additive in content.

## 6. Ranked changes (top fifteen)

"Additive" = adds a file or section and changes nothing existing. Items marked **edit** change an existing file.

| Rank | Change | Additive? | Why it ranks here |
|---:|---|---|---|
| 1 | Per-commit CI verdict and a fast badge workflow | **edit** `ci.yml` + additive `ci-quick.yml` | SE-04; the front-door badge is red; 70 % of runs cancelled |
| 2 | README first screen | **edit** `README.md` | SE-15, SE-16; text in section 5 |
| 3 | Bootstrap scripts and prerequisites | additive | breakages 1, 2, 8 |
| 4 | Cross-platform `justfile` defaults | **edit** `justfile`, `.env.example` | SE-05, SE-09 |
| 5 | Move manifest checking to release time | **edit** `CONTRIBUTING.md`, `lab/tests/test_standard_verification.py` | SE-07 |
| 6 | Python version guard and LF writers | **edit** two scripts + additive `scripts/_pyguard.py` | SE-05, SE-06 |
| 7 | Honest audit: real-invocation checks | **edit** `scripts/audit-checks.tsv`, `repo.yaml` | SE-01, SE-02 |
| 8 | `dependabot.yml` (and optional informational CodeQL) | additive | no update automation for pins and actions |
| 9 | Least-privilege permissions and pinned actions | **edit** `ci.yml`, three workflows | SE-10, SE-11 |
| 10 | Devcontainer | additive | breakages 1, 2, 4, 6, 8 |
| 11 | Release v0.6.0 and a release checklist | **edit** `CHANGELOG.md`, `VERSION`, `CITATION.cff` + additive `RELEASING.md` | SE-18 |
| 12 | `CITATION.cff` and `.zenodo.json` clean-up | **edit** | SE-14 |
| 13 | Privacy and accuracy of `SECURITY.md`, paths, root clutter | **edit** | SE-12, SE-13, SE-20 |
| 14 | Settings that need the owner: social preview upload, issue-form check, Wiki/Projects/Discussions | owner-only (not a file) | SE-17, A26 |
| 15 | Lean lane: environments table, `lean-action`, blueprint start | additive (+ **edit** workflows) | SE-19 |

### Item texts

**1. `ci.yml` concurrency and a new `ci-quick.yml`.**
In `.github/workflows/ci.yml` replace lines 19–23 with:

```yaml
concurrency:
  group: ci-${{ github.sha }}
  cancel-in-progress: false
```

New file `.github/workflows/ci-quick.yml` (report-only, matches BS-R3):

```yaml
name: ci-quick
on:
  push: { branches: [main] }
  workflow_dispatch:
permissions: { contents: read }
concurrency: { group: ci-quick-${{ github.sha }}, cancel-in-progress: false }
jobs:
  quick:
    runs-on: ubuntu-24.04
    timeout-minutes: 10
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-python@v7
        with: { python-version: "3.12" }
      - run: python -B scripts/gen_tables.py && git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv
      - run: |
          python -B papers/suite/tools/lint_text.py --repo --quiet
          python -B papers/suite/tools/check_numbers.py
          python -B grok-dossier/tools/no_sorry_gate.py
          python -B scripts/novelty_gate.py
      - run: python -B -m unittest discover -s lab/tests
```

**3. Bootstrap.** `bootstrap.sh`:

```bash
#!/usr/bin/env bash
set -euo pipefail
PY=${PYTHON:-$(command -v python3.12 || true)}
[ -n "$PY" ] || { echo "Python 3.12 not found (see .python-version)"; exit 1; }
"$PY" -m venv .venv && . .venv/bin/activate
python -m pip install --require-hashes -r requirements.lock
command -v just >/dev/null || echo "note: install just (https://github.com/casey/just) or run the commands in the README tour"
command -v elan >/dev/null || echo "note: install elan for the Lean checks"
python -B papers/suite/tools/check_numbers.py && echo "bootstrap OK"
```

`bootstrap.ps1` is the same with `py -3.12 -m venv .venv`, `.venv\Scripts\Activate.ps1`, and `Get-Command just, elan -ErrorAction SilentlyContinue`.

**4. `justfile` head** (just 1.x `env()` default and OS conditional):

```just
set windows-shell := ["pwsh.exe", "-NoLogo", "-NoProfile", "-Command"]
set export
PYTHONUTF8 := "1"
py := env("PYTHON", if os() == "windows" { "py -3.12" } else { "python3.12" })
```

and in `.env.example` keep `# PYTHON=` (now true). Recipes keep `{{py}}`; a path containing spaces needs the quoted form `PYTHON='"C:\Program Files\Python312\python.exe"'`, which the comment should show.

**5. Manifest policy.** In `CONTRIBUTING.md` step 4 replace the per-commit manifest regeneration with: "Regenerate manifests when cutting a release (`just manifest`). `just manifest-check` reports drift and never blocks." In `lab/tests/test_standard_verification.py` mark `test_committed_manifest_matches_content` with `@unittest.skipUnless(os.environ.get("RELEASE_CHECK"), "run at release time")`, and add `RELEASE_CHECK=1` to the `release` job. Dilemma: this loses the per-commit tamper signal for the manifest; the alternative is a bot that regenerates it after each push (owner's call).

**6. Guard and LF.** `scripts/_pyguard.py`:

```python
import sys
if sys.version_info < (3, 12):
    sys.exit(f"Python 3.12+ required (see .python-version); this is {sys.version.split()[0]}")
```

Import it first in `grok-dossier/lean-coverage/lean_coverage.py`, `grok-dossier/lean-core/gen_finite.py` and the other `just check` scripts. `gen_finite.py:140`: `.write_text("".join(out), encoding="utf-8", newline="\n")`.

**7. Audit.** In `scripts/audit-checks.tsv` change B10/B13/B17/B18/B23/B25 from `code:(…)` over the whole tree to `ci:` or `just:` matches, for example `just:(ruff|mypy|pyright)` and `workflow:(mutmut|hypothesis|cppcheck)`; exclude `repo-checklist/`, `docs/`, `scripts/audit-checks.tsv` from `code:`. Add to `docs/BUILD_STANDARD_COMPLIANCE.md` a header line "Self-attested items: N (A19, B03, …); keyword-matched items: M". For A26, check `gh api graphql … usesCustomOpenGraphImage` in the audit or mark it `declared`.

**8. `.github/dependabot.yml`:**

```yaml
version: 2
updates:
  - package-ecosystem: github-actions
    directory: /
    schedule: { interval: weekly }
  - package-ecosystem: pip
    directory: /
    schedule: { interval: weekly }
```

Dependabot opens pull requests; the owner's no-PR rule means these are reviewed and closed or merged by hand. Alternative that avoids PRs: use Dependabot alerts only (already on).

**9. Permissions and pins.** `ci.yml` top: `permissions: { contents: read }`; add `pages: write`/`id-token: write`/`attestations: write` under `release:` only (it already overrides). Replace the `curl … | sh` elan steps by `uses: leanprover/lean-action@<40-char SHA> # vX.Y.Z` with `auto-config: false` and explicit `lake` steps, or fetch `elan-init.sh` at a tagged release.

**10. `.devcontainer/devcontainer.json`:**

```json
{
  "name": "erdos-142-atlas",
  "image": "mcr.microsoft.com/devcontainers/python:3.12-bookworm",
  "features": {
    "ghcr.io/devcontainers/features/git:1": {},
    "ghcr.io/devcontainers-extra/features/just:1": {}
  },
  "postCreateCommand": "sudo apt-get update && sudo apt-get install -y g++ pandoc texlive-xetex texlive-bibtex-extra && curl -sSf https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.35.0 && python -m pip install --require-hashes -r requirements.lock",
  "containerEnv": { "PYTHONUTF8": "1", "PYTHON": "python" },
  "remoteEnv": { "PATH": "${containerEnv:PATH}:/home/vscode/.elan/bin" }
}
```

(Feature id `ghcr.io/devcontainers-extra/features/just:1` and the elan tag are from memory, `unverified`; check both before committing.) Mathlib stays outside the container.

**11. Release.** Move "Unreleased" to `## 0.6.0 - 2026-12-<day>`, set `VERSION`, `CITATION.cff` `version` and `date-released`, tag `v0.6.0` (annotated, unsigned), title the release by the exact current figures ("exact β₄(22)=16/39; Lean lane; Pages dossier"). `RELEASING.md`: (1) `just manifest`, (2) `just ci-local`, (3) `just pack`, (4) tag, (5) release notes list what is superseded, (6) upload PDFs and `SHA256SUMS`, (7) log in `docs/run-log.md`. Add a "superseded by" line to the v0.5.0 body; do not retitle it.

**12. Citation.** `CITATION.cff`: add after the author block

```yaml
message: "If you use this atlas, cite it as below. AI-assisted research record, not peer-reviewed; roles of each model are in AGENTS.md and docs/ai.md."
identifiers:
  - type: swh
    value: "swh:1:rel:<fill after a Software Heritage save>"
```

Remove the `"notes"` key from `.zenodo.json` (move to `docs/operations.md`). Add a CI informational step `pipx run cffconvert --validate`. Depositing to Zenodo remains the owner's decision.

**13. Text fixes.** `SECURITY.md` second paragraph as in SE-12. Replace the home-directory paths in the eight files with `<PYTHON>` or `%USERPROFILE%`, then run `python scripts/audit_inventory.py` to confirm none remain. Root: `git mv half_extension.py period19.py plot_halves.py verify_halves.py build_report.py tsotchke_repos.py lab/root_scripts/` (and update `justfile`, `ci.yml` and `CONTRIBUTING.md` references: `halves` recipe, "Verify half-extension" step). Leave pointers because rule 7 says not to silently rewrite prior work.

**14. Owner-only.** Settings → Social preview → upload `docs/media/social-preview.png`; open `/issues/new/choose` while signed in; Settings → Features: tick Discussions or edit `SUPPORT.md`, untick Wiki and Projects. Add `<meta property="og:image">` to the Pages builder (`grok-dossier/pages/build.py`) once the image has a stable Pages URL.

**15. Lean lane.** Add `docs/LEAN_ENVIRONMENTS.md`:

| Project | Toolchain | Mathlib | Command | CI |
|---|---|---|---|---|
| `lean/` | 4.35.0 | none | `cd lean && lake build` (44 s) | `ci` job `lean-neon4` |
| `neon4-dossier/lean/` | 4.35.0 | none | `cd neon4-dossier/lean && lake build --wfail` | `ci` |
| `grok-dossier/lean-ci/` | 4.33.1 | `0df444a3…` | `just lean-mathlib` (6 GB per import, one at a time) | `grok-lean-mathlib` (optional) |

Make `lean/README.md` shell-neutral (`lake build`, `lake env lean VerifyFiniteAxioms.lean`, with the Windows path form as a note). Start a `blueprint/` from `grok-dossier/lean-coverage/coverage.tsv` using `leanblueprint` (`\usepackage[dep_graph, coverage]{blueprint}`), one node per P1 statement with `\leanok` where `COVERAGE.md` says "proved". Add `lake test` and `lake lint` drivers (`testDriver`, `lintDriver` package options) to `lean/lakefile.toml` that run the axiom listings and the sorry fence.

## 7. Dilemmas for the owner

| ID | Class | Question |
|---|---|---|
| D-1 | dilemma | Names in `README.md` and `CHANGELOG.md`: public attribution of the director (the live Pages dossier already carries a "director credit") against the privacy rule for shareable files (HL-F22, BS-A45). |
| D-2 | dilemma | Zenodo/OSF deposit: an archival DOI would earn the ACM "Available" badge and fix FAIR-F, against Zenodo's AI-research rule (playbook conflict 3). |
| D-3 | dilemma | PR template and the 100 % community score against the no-PR rule (SE-22). |
| D-4 | dilemma | Per-commit manifest integrity against a green test suite (item 5). |
| D-5 | dilemma | A single `ci` workflow of about 60 steps (one verdict, 23 min worst case) against splitting it into the quick and the slow lane (faster verdicts, two badges). |

## 8. Gaps, holes and blindspots not yet owned

- **gap**: `llms-full.txt` (BS-A32) is absent; `llms.txt` is 35 lines.
- **gap**: no `docs/RELEASING.md`, no root references file, no GitHub topic for `lean4`-adjacent blueprint, no `CODEOWNERS` (optional).
- **hole**: no check that `CITATION.cff` validates (`cffconvert`), none that README badges resolve to non-red runs.
- **hole**: the five `just check` scripts run on whichever Python is first on PATH; nothing asserts the version.
- **blindspot**: `just papers` (pandoc + xelatex), the Linux and macOS behaviour of the recipes, and a network clone time were not measured here.
- **blindspot**: whether GitHub eventually detects the issue forms (SE-17).

## 9. What I could not do, and why

- No `pip install` (a download; the rules for this pass forbid downloading). The hashed lock was inspected, not installed; the machine's packages (Markdown 3.11.3, lxml 6.2.1, openpyxl 3.1.5, pypdf 7.1.1) match the pins, PyYAML is 6.0.3 against the pinned 6.0.4, and the pack verification still passed.
- `just` is not installed, so no recipe was run through `just`; each recipe's commands were run directly.
- No Mathlib file was elaborated by me; the 17-file result rests on `scratchpad/lean_ci_replay/work/results.txt` and `expect.txt` (Lean v4.33.1, Mathlib `0df444a3…`, formal-conjectures `72c0a464…`).
- `cffconvert`, `pandoc`, `xelatex`, a Linux host, and a signed-in browser (issue chooser) were not available.
- `erdosproblems.com` was not fetched.
- The two test findings (SE-05, SE-07) are properties of `3fe3cd0` and a particular machine; other agents commit every few minutes, so re-check on the current `main` before acting.

Master copy: `scratchpad/campaign/masters/41_standards_ergonomics.md`.
