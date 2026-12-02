AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, rules-and-tooling mapper and baseline runner), 2026-12-01 11:20 PT.

# 35. Repository protocol, hazards and offline baseline

Scope: the rules a contributor must follow, the hazards of working beside six active agents, a baseline of the repository's own offline checks, and the defects those checks and the rules expose. Nothing outside this notes folder and the scratchpad was changed. No Erdős #142 mathematics is claimed here.

**Commit worked from.** `c2aa10bf7735549c4288f9a298005f264be1a764` (HEAD at my start, 2026-12-01 10:47 PT). The shared checkout moved while I worked: HEAD was `3fe3cd0` within minutes, `134cdbc` and `fb4c61d` later. The history holds 313 commits, 309 of them since 2026-11-30 and 39 since 2026-12-01 00:00 PT, so every statement below is dated to `c2aa10b` and must be re-run before it is relied on. Commit timestamps mix `-08:00` and `Z` (UTC) offsets, so `git log` order is not a reliable clock.

**Snapshots used.** (a) `git archive c2aa10b` into a fresh folder, then a throwaway `git init` and one commit inside that folder so that scripts calling `git ls-files` and `git show :path` work (identity `snap`, branch renamed to `main`). (b) A local `git clone --no-hardlinks` of the repository, checked out detached at `c2aa10b`, for the checks that need real history and a real committer identity. Neither touched the working tree or the repository's state. Toolchain: Python 3.12.10 via `py -3.12`; Lean 4.35.0 through elan; `g++` present but not used; `pwsh` 7. The Windows `python3` on this machine is Python 3.14.3, not the pinned 3.12 (see hazard H9).

---

## 1. The rules, exactly

Sources read: `AGENTS.md`, `CONTRIBUTING.md`, `seats/MERGE_PROTOCOL.md`, `seats/PROVENANCE.md`, `docs/NOVELTY_GATE.md`, `docs/operations.md`, `docs/DATA_DICTIONARY.md`, `justfile`, `repo.yaml`, `.gitattributes`, `.editorconfig`, `.gitignore`, the six workflows, and the generator scripts themselves.

### 1.1 Workflow and commit conventions

| Rule | Source |
|---|---|
| Commit straight to `main`. No pull requests, no feature branches, no required checks, no branch protection, no blocking hooks. CI informs and never gates. | `AGENTS.md` hard rule 5; `CONTRIBUTING.md` Workflow |
| Small, meaningful commits. Never delete a register row. Do not overwrite prior work; cite it. | `CONTRIBUTING.md`; `AGENTS.md` rules 4 and 7 |
| Every new finding is one `add(...)` call in `scripts/gen_tables.py` (or a row in a seat-owned TSV that the generator merges), with evidence and one of nine labels. | `CONTRIBUTING.md` step 1 |
| Class is exactly one of ten: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot. Label is exactly one of nine: verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified. Status is one of open, fixed, accepted, refuted, unknown. | `AGENTS.md`; `docs/DATA_DICTIONARY.md`; enforced by `lab/tests/test_registry_schema.py` |
| A claim with no source id, test id or Lean declaration is a hypothesis. `verified` needs a primary source and a recomputation. | `AGENTS.md` rule 6; `seats/PROVENANCE.md` |
| Python: standard library only for tables, lab, tests and manifests; 4 spaces; `.py` max line 120; UTF-8, LF, final newline, trailing whitespace trimmed except in Markdown. TSV is tab-separated, CSV comma-separated. | `CONTRIBUTING.md` Style; `.editorconfig`; `.gitattributes` (`* text=auto eol=lf`) |
| Licence: contributions are Apache-2.0. OEIS data stays CC BY-SA 4.0. | `CONTRIBUTING.md`; `AGENTS.md` Known traps |
| Commit messages: no repository rule beyond "small and meaningful". The Claude lane appends its co-author trailer (session instruction, not a repository rule). | `CONTRIBUTING.md` |

### 1.2 Pre-commit procedure (as written) and what it really requires

`CONTRIBUTING.md` "Before you commit", steps 1 to 5:

1. Add findings in `scripts/gen_tables.py`; run `python -B lab/analysis.py` if lab data changed.
2. `just tables`, which expands to `gen_tables.py`, then `lab/dedupe.py`, then `make_standard_docs.py --claims-and-data`.
3. If a paper source or register changed: `python -B scripts/build_white_paper.py`.
4. Stage the intended files, then `python -B scripts/make_manifest.py --staged`, `git add -- MANIFEST.sha256 RELEASE_MANIFEST.sha256`, then `make_manifest.py --staged --check`.
5. `python -m unittest discover -s lab/tests -v`; after committing, `make_manifest.py --check`.

Baseline observation: steps 2 and 5 are fixed points at `c2aa10b` except the manifests (step 4), which were stale at that commit (defect P35-01).

### 1.3 What is generated, from what, and what is hand-edited

| Output | Generator and inputs | Rule |
|---|---|---|
| `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` | `scripts/gen_tables.py` (1,091 lines, 226 KB). Inline `add(...)` calls and `BOUNDS`, `ZONE_DEFS`, `PORTALS` lists, plus merged seat tables `google-ai-search/FINDINGS.tsv`, `seats/grok-google-ai-findings.tsv`, `seats/grok-tsotchke-findings.tsv` (lines 743 to 790). | Never hand-edit the outputs. Edit the generator or a merged seat table. A row whose id already exists with different fields raises `ValueError` (line 787). |
| `CLAIMS.md`, `lab/out/dedupe.json`, `lab/out/coverage.csv`, `data/MANIFEST.sha256` | `lab/dedupe.py` (ten passes over registers, `seats/CONFLICTS.tsv`, seat reports) and `scripts/make_standard_docs.py --claims-and-data`. | Generated. |
| `LIMITATIONS.md`, `REPLICATION.md`, `PREREGISTRATION.md`, `THIRD_PARTY_NOTICES.md`, `docs/faq.md`, `docs/ai.md`, `docs/threat-model.md`, `docs/operations.md`, `docs/run-log.md`, `docs/adr/0001-*.md`, `docs/adr/0002-*.md`, `docs/reviews/2026-11-30-redteam-mcode.md` | Text templates held inside `scripts/make_standard_docs.py` (the `DOCS` dictionary, lines 27 to 533) and written by `just standard`. | These look like hand-written documents but are overwritten without warning by `just standard` and `just reproduce`. Edit the template, not the file (hazard H5). At `c2aa10b` the committed files equal the generator output. |
| `LEAN_WILLS.md` | `scripts/lean_wills.py` from the two registers; refuses an empty or placeholder `next`. Checked by `lab/tests/test_lean_wills.py`. | Generated; every register row must carry a real disposition. |
| `lab/out/*` (`results.json`, `beta3.csv`, `summary.md`, ...) | `lab/analysis.py`, about 65 s. `lab/BETA_DECAY.md`, `lab/out/beta_decay.json` from `lab/beta_decay.py`. | Evidence; `.gitignore` re-includes them (`!lab/out/**`). Never hand-edit. |
| `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256` | `scripts/make_manifest.py`: SHA-256 of every tracked blob at `HEAD` (or the staged tree), skipping the two manifest files. `RELEASE_MANIFEST.sha256` adds a two-line header carrying `VERSION`. | Churns on every commit that changes any tracked file (hazard H3). Also `data/MANIFEST.sha256`, `grok-dossier/MANIFEST.sha256`, and per-lab manifests. |
| `docs/BUILD_STANDARD_AUDIT.json`, `docs/BUILD_STANDARD_COMPLIANCE.md`, `repo-checklist/CHECKLIST.tsv`, `repo-checklist/AUDIT.md` | `scripts/audit_build_standard.py`, which runs `scripts/Audit-Repo.ps1` with `scripts/audit-checks.tsv` (107 lines, Build Standard v1.2.0) and `repo.yaml`, then `make_repo_checklist.py publish`. `--check` compares without rewriting. | Generated. |
| `AUDIT_INVENTORY.csv`, `AUDIT_DELTA.md`, `AUDIT_DOC_MAP.md`, `AUDIT_FINDINGS.tsv`, `LINK_STATUS.tsv` | `scripts/audit_inventory.py [--ref REV] [--documents]`, `scripts/audit_delta.py`. `LINK_STATUS.tsv` comes from `build_white_paper.py --refresh-links` (network). | Generated, except that AUDIT_FINDINGS.tsv rows are written by hand. |
| `white-paper/*` (md, html, pdf, txt, csv, json, xml, xsd, yaml, xlsx, zip, INDEX, CHANGELOG, MANIFEST) | `scripts/build_white_paper.py --source-ref HEAD`, then `finalize_white_paper.py`; verified by `scripts/verify_academic_pack.py . --require-zip --strict-current`. Needs the hash-locked `requirements.lock` and a Chromium for the PDF. | Generated and pinned to a Git commit of the research inputs; any register change makes `--strict-current` fail until the pack is rebuilt (P35-05). |
| `papers/suite/*.pdf`, `*.tex`, `generated/`, `papers/suite/data` | `papers/suite/build.py` (pandoc, xelatex, bibtex; not available here). Checked by `papers/suite/tools/verify_appendices.py --pdf`, `verify_glyphs.py`, `lint_text.py`, `check_numbers.py`. | Edit `papers/suite/p*/src/*.md` and `common/*.md`, never the `.tex`. |
| `grok-dossier/OPEN_ISSUES_REGISTER.md`, `docs/ERRATA.md` | `grok-dossier/tools/make_open_issues.py` from `grok-dossier/open_issues_sweep.tsv`, `alex_only.tsv`, `errata_status.tsv`, the registers; `--check` fails if stale. | Generated. |
| `grok-dossier/lean-coverage/COVERAGE.md`, `papers/suite/generated/lean_coverage.md` | `grok-dossier/lean-coverage/lean_coverage.py` from `coverage.tsv`; fails on a dangling Lean identifier. | Generated. |
| `grok-dossier/lean-core/GrokFinite.lean` | `grok-dossier/lean-core/gen_finite.py`; `run.sh` fails if stale. | Generated. |
| `site/index.html` | `site/build_site.py` from `reports/Erdős 142 Opus research dossier.md` ("single source of truth"); `--check` in `pages.yml`. A second builder, `grok-dossier/pages/build.py`, targets `_site/` (P35-09). `_site/` is never committed. | Generated. |
| `repo.yaml` | Header says "Generated by scripts/audit_build_standard.py - do not edit by hand". That script only reads `name:`; the items and notes are edited by hand (P35-08). | Treat as hand-edited. |
| Hand-edited, owned by a seat: `AGENTS.md`, `README.md`, `ATLAS.md`, `seats/*.md`, `seats/CONFLICTS.tsv`, `seats/grok-*.tsv`, `seats/astra-*.md`, seat reports, `grok-dossier/*.tsv` inputs, `FINDINGS`-merged seat TSVs, `CHANGELOG.md`, `VERSION`, `CITATION.cff`, `.zenodo.json`, `lean/*.lean`, `lab/**` scripts. | | `seats/MERGE_LOG.md` is append-only. |

### 1.4 Who owns what

- Four canonical seats plus MCode: Astra 6.2 (formalisation, logic, Lean audit; hostile reviewer of Fable), Fable 5.2 / Opus 5.5 (proof, literature, bound and method zoo; reviewer of Neon), Neon 4 (computation, data, certificates; reviewer of Astra), GLM 5.3 Abliterated Max (synthesis, orchestration, merge; reviewer of all), MCode (independent re-implementation). `AGENTS.md` Seats and merge.
- Each seat writes only its own file under `seats/` (or its own branch of the claim graph) and its own dossier folder. The Grok seat owns `grok-dossier/`, `seats/grok-*`, and four of the six workflows. Id prefixes: A Astra, F Fable, N Neon, G GLM in seat reports; the canonical id space is `FINDINGS.tsv`, and an accepted claim is renumbered (`seats/MERGE_PROTOCOL.md` section 1). In practice the register uses many more prefixes (`GR`, `MC`, `MCB`, `NT`, `NE`, `AC`, `AST`, `ACK`, `REG`, `WAVE7`, `TSFIT`, ...), none of which is documented as a namespace.
- Prior work is evidence: `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, `erdos142-codex-computation/`, `opus-dossier/`, `REPORT FROM ABLITERATED GLM 5.3.txt` (rule 7).
- Precedence: owner's explicit instruction, then `AGENTS.md`, then the build standard, then ecosystem conventions.

### 1.5 Correcting another seat's row

`AGENTS.md` and `docs/NOVELTY_GATE.md` agree: do not edit the other seat's row. Add a row under your own prefix whose `finding` starts `Prior-art correction ... Corrects: ID1, ID2.` (the regex is `Prior-art (wording )?correction.*?Corrects:\s*([A-Z0-9, ]+?)\.`) and carries a citation. `scripts/novelty_gate.py` then treats the named ids as cited (`corrected_ids()`). Examples: GR119 to GR123, GR121 (rewritten at load time in `gen_tables.py` lines 771 to 778, which is itself a direct edit of another seat's row), ASTPIN (`Corrects: GR211`). For conflicts keep both rows and add a line to `seats/CONFLICTS.tsv` (`id, claim_a, claim_b, type, status, resolution`; 54 lines). The strength rule is "the lower label wins until evidence" (`MERGE_PROTOCOL.md` section 3).

### 1.6 What CI runs and what it only reports

| Workflow | Triggers | Gating behaviour at `c2aa10b` |
|---|---|---|
| `ci.yml` job `publication` | push main, tags, PR, release, dispatch | No `continue-on-error`. Runs `test_academic_pack.py`, `test_paper_appendices.py`, `verify_academic_pack.py . --require-zip --strict-current`, `verify_appendices.py --pdf`, `verify_glyphs.py`, `validate_erdos142.py`. Red whenever the pack lags the registers. |
| `ci.yml` jobs `lab`, `cross-platform` (ubuntu, windows, macos), `lean-neon4`, `release` | same | `continue-on-error: true` (lines 55, 193, 211, 267). `lab` regenerates the four registers and fails on `git diff --exit-code`, then about 60 replay scripts, 14 C++ builds, Round-2 certificates, Lean fence audit, `novelty_check.py` (informational), MCode cross-check, `citation_integrity.py` (network), the Build Standard audit, repo-checklist tests. `lean-neon4` runs lake builds, `leanchecker`, axiom diffs and the tamper test with Lean 4.35.0. |
| `grok-lean-core.yml` | push, PR, dispatch | Labelled "required"; no `continue-on-error`. Runs `grok-dossier/lean-core/run.sh` (70 kernel `decide` theorems, tamper test) and the coverage-table check. |
| `grok-papers-check.yml` | push, PR, dispatch | Labelled "required". `lint_text.py --repo`, `check_numbers.py`, `no_sorry_gate.py`, `lean_coverage.py`. |
| `grok-novelty-gate.yml` | push, PR | Regenerates registers, `make_open_issues.py --check`, `novelty_gate.py` (fails on new violations), strict mode with `|| true`, `beta_ladder/verify.py`. |
| `grok-lean-mathlib.yml` | dispatch, push on Lean paths | `continue-on-error: true`; downloads the Mathlib cache; `expect.sh` checks the tamper test fails and the rest compile. |
| `pages.yml` | push main on `site/**`, `white-paper/**`, `reports/**`, dispatch | Deploys; the `site/build_site.py --check` step is `continue-on-error`. |

"Informational" is therefore true only of `ci.yml` jobs other than `publication`, and of the Mathlib job. Three Grok workflows and `publication` fail red on drift (P35-07). There is no branch protection, so nothing blocks a push, which matches rule 5 in effect.

### 1.7 What must be regenerated after an edit

| You changed | Regenerate, in order |
|---|---|
| Any `add(...)`, `BOUNDS`, seat TSV merged into the register | `gen_tables.py`, `lab/dedupe.py`, `make_standard_docs.py --claims-and-data` (that is `just tables`); `scripts/lean_wills.py` (not in `just tables`); `python grok-dossier/tools/make_open_issues.py` if open-issues inputs changed; `build_white_paper.py` if a register or paper source changed; the manifests last. |
| A template in `make_standard_docs.py` | `just standard`, then manifests. |
| `lab/` result scripts | the script, then `lab/analysis.py` if it feeds `lab/out/`. |
| A paper source (`papers/suite/p*/src`) | `papers/suite/build.py`, `verify_appendices.py --pdf`, `verify_glyphs.py`, `lint_text.py`, `check_numbers.py`; for the Grok lean coverage table `lean_coverage.py`. |
| `reports/Erdős 142 Opus research dossier.md` | `site/build_site.py`. |
| Any Lean file | the project's own `lake build` or `lean`, `lean_sorry_fence_audit.py`, `no_sorry_gate.py`, `lean_coverage.py`, and `scripts/verify_frontier_lean.py` if it is one of its nine sources. |
| Anything tracked | `make_manifest.py --staged` then `--staged --check`; after the commit `--check`. |

### 1.8 What the novelty gate checks (`scripts/novelty_gate.py`, 5.6 KB)

- Scans `FINDINGS.tsv` (finding, evidence, next) and `BOUND_ZOO.csv` (object, bound, author_year, shape, source) only.
- A row "claims novelty" when a regex finds phrases such as `first value`, `new exact`, `novel`, `past the published`, `extends OEIS`, `previously unknown`. It then needs a citation anywhere in the same text: `prior_art`, `priority: unverified`, an `A######`, a `NNNN.NNNN(N)` arXiv-like token, or the words Raff, Zeilberger, `RZ 2009`, Csajbók, Dash 2001, Burer.
- A boundary rule additionally fails a novelty claim about `beta_3(D)` with D at most 17, `beta_4` at most 8, `beta_5` at most 5, `beta_6` at most 5, `cap_3(Z_n)` at most 79, `I_3(n)` at most 80 unless Raff-Zeilberger, `0907.2831` or an OEIS id is cited.
- Rows named by a valid "Prior-art correction ... Corrects:" row are skipped. `grok-dossier/novelty_gate_baseline.txt` is empty (the header only), so nothing is grandfathered; `--strict` ignores it anyway.
- Exit 0 pass, 1 for new violations. Baseline result: 0 hits. Weaknesses (P35-10): the boundary patterns only recognise ASCII `beta_3(` forms for beta 3 to 5 (Unicode `β₃(D)` passes silently; I confirmed it with a synthetic row), the citation test is a substring test that never checks that the cited source supports the claim, and the arXiv-like token also matches any `dddd.dddd` decimal.
- The separate `scripts/novelty_check.py` (informational in `ci.yml`) scans five Markdown files against nine prior-art rules: 0 flagged lines.

### 1.9 What the audit driver checks

- `scripts/Audit-Repo.ps1` (PowerShell) and `scripts/audit-repo.sh` read `scripts/audit-checks.tsv` (90 Build Standard v1.2.0 items in tiers core, recommended, advanced; checks are `grep:`, `file:`, `all:`, `builtin:` rules) and the `repo.yaml` declarations (`status: done`, `partial`, `n/a`, plus flags such as `ai`, `formal`, `numeric`). It reports pass, partial, fail, n/a and unknown, with structure, completion and core-completion percentages. Report-only; exit 0 unless misused.
- `scripts/audit_build_standard.py [--check]` runs the PowerShell driver, then writes (or compares) the three published reports. In the committed tree the three reports record 100.0 percent, 70 pass, 20 n/a.
- Some checks inspect Git: A23 requires "on main" and "author identities look real"; A08 requires one version across `VERSION`, `CHANGELOG.md`, `CITATION.cff`; B-items require a golden table, determinism and negative tests.

---

## 2. Hazards for a new contributor beside six active agents

Each hazard states the evidence.

- **H1. Shared main checkout is rewritten under you.** Other agents commit, merge and push `main` every few minutes (39 commits in the first 11 hours of 2026-12-01). On 2026-11-30 a reset removed one of the Claude lane's untracked scripts and restored it double-encoded (Claude-lane memory note on shared-checkout git safety). `AGENTS.md` and `CONTRIBUTING.md` say nothing about it. Safe pattern used by this lane: never `git add -A`, `commit -a`, reset, rebase, stash or pull in the shared checkout; build commits against `origin/main` in a temporary index, push `<commit>:refs/heads/main`, refetch and retry on rejection; keep master copies of new files outside the tree until pushed.
- **H2. The repository carries 48 registered git worktrees, 26 of them inside `.git/`.** `git worktree list` shows `.git/atlas-*`, `.git/glyphlane-*`, `.git/final-*`, `.git/five-paper-*`, 15 under `.tmp/`, and six under `Z:/tmp/` or `Z:/Tools/`. `.git/` is 5.1 GB although the object store is a 122 MiB pack plus 144 MiB loose. A `git worktree prune`, `git gc` mistake or disk clean-up can strand or delete another agent's work, and a clone or backup of the folder copies 5 GB. `just clean` removes `.tmp/`, which contains live worktrees.
- **H3. Manifests churn on every commit and cannot be correct in a race.** `MANIFEST.sha256` and `RELEASE_MANIFEST.sha256` hash every tracked blob of one tree. Any commit by another agent after your `make_manifest.py --staged` invalidates them for the next reader; two concurrent committers both rewrite the same two files, so a rebase conflict is likely. At `c2aa10b` the manifests were stale, see P35-01.
- **H4. `gen_tables.py` is a conflict magnet.** Ten one-shot scripts (`scripts/register_*.py`) insert rows into it by string-replacing a shared anchor (`with (ROOT / "FINDINGS.tsv").open("w"...`), so every concurrent insertion lands on the same line and merges textually collide. The generator itself records the consequence at line 765: "Grok deposited this round separately while other seats had the generator open." A conflicting duplicate id raises `ValueError`. The seat-TSV merge (lines 743 to 790) is the safer pattern: add rows to a seat-owned file.
- **H5. Hand-written documents are generated.** `just standard` and `just reproduce` overwrite 13 Markdown files from templates in `make_standard_docs.py`; edits made directly to `docs/operations.md`, `LIMITATIONS.md`, `REPLICATION.md`, `docs/run-log.md` and others are lost. Conversely `repo.yaml` claims to be generated and is not.
- **H6. CRLF on Windows.** `.gitattributes` forces LF (`* text=auto eol=lf`) but the local `core.autocrlf` is `true`. Generators that call `Path.write_text(...)` without `newline="\n"` write CRLF on Windows: observed in the snapshot for `LEAN_WILLS.md` (`scripts/lean_wills.py:144`) and `grok-dossier/lean-core/GrokFinite.lean` (`gen_finite.py:140`, `shard.py:32,35`); `register_*.py` rewrite all of `gen_tables.py` that way. Across 325 tracked Python files, 191 `write_text` calls in 113 files lack `newline=`. Git hides the difference from `git diff` but `git status` shows `M`, and any tool that hashes working-tree bytes sees CRLF. The `RELEASE_MANIFEST.sha256` hash check fails on a CRLF worktree (GR82, 288 CRLF files measured earlier) and passes on an LF clone. The repository acknowledges the class with commit `e46a4fe` ("Write reproducible LF lab outputs on Windows and Unix").
- **H7. Encoding traps.** 187 tracked paths contain non-ASCII characters (`ő` in `reports/Erdős 142 Opus research dossier.md` and the 186 files of `research_notes/Erdős 142 Opus research dossier/`); 189 contain spaces. `git ls-files` octal-quotes such paths unless `-z` or `core.quotePath=false`, so naive shell loops skip them. Printing a path or an `Erdős` string under the Windows default code page (cp1252) raises `UnicodeEncodeError`; I hit it while scanning and fixed it with `-X utf8` and `PYTHONIOENCODING=utf-8`. The text scan of 1,431 text files found no BOM, no invalid UTF-8, no lone CR and no bidirectional or zero-width characters; the only CRLF and NUL file is `mcode-lab/notes/pollard_codex_excerpt.txt` (an excerpt stored with CRLF and a NUL byte); the only mojibake-pattern hit is the privacy scrubber's own pattern list (`research_notes/.../reconciled/tools/privacy_scrub_w1.py`). Eighty-five text files lack a final newline and 11 non-Markdown files carry trailing whitespace, both against `.editorconfig`.
- **H8. Windows path traps.** The checkout lives under a drive-root folder whose name contains square brackets, parentheses, an ampersand and spaces. PowerShell `Set-Location` and wildcard-aware cmdlets treat `[...]` as a pattern: `Set-Location` fails with "Cannot find path"; use `-LiteralPath` or the Bash tool. `Audit-Repo.ps1` carries its own workaround (`Test-RepoPath`). The user's global rule forbids drive-letter mappings (`subst`, `net use`, junctions) as a workaround. The longest tracked path is 106 characters, so with that roughly 75-character root the deepest file is about 181 characters, and a copy under `.git/atlas-*` or `.tmp/paper-preview-*/suite/` approaches the 260-character limit. `white-paper/README.md` hard-codes drive-letter paths for the canonical checkout and for a read-only mirror, which is not portable.
- **H9. Interpreter drift.** `justfile` sets `py := "python"`; `AGENTS.md` says Python is not on `PATH` and gives a `py -3.12` recipe. `grok-dossier/lean-core/run.sh` and the CI shell steps call `python3`, which resolves to Python 3.14.3 here (`.python-version` pins 3.12). Locally installed PyYAML is 6.0.3 against the pinned 6.0.4. `just` itself is not installed here (not on `PATH`, checked), so every `just` target in the README is run by hand in this environment.
- **H10. Tests mutate the tree and read the index.** `lab/tests/test_standard_verification.py::test_gen_tables_is_deterministic` runs `scripts/gen_tables.py` in the live working tree; `test_committed_manifest_matches_content` hashes `git show :path`, the index copy, against `MANIFEST.sha256`, so staged work by another agent changes your result; several tests spawn copies in `%TEMP%` (printed as `Preview: ...\paper-preview-*`).
- **H11. Date and timezone mixing.** `CHANGELOG.md` mixes US Pacific, Asia/Manila and UTC dates and lists 0.4.0 (2026-12-01 Manila) under 0.5.0 (2026-11-30 PT); commit metadata mixes `-08:00` and `Z`. The campaign rule is Pacific Time.
- **H12. Public-repository privacy.** Author blocks, `CITATION.cff`, `.zenodo.json`, `evals/citation_integrity.py:3`, `lab/tests/test_standard_verification.py:3` and papers carry the owner's name, handle and ORCID. New text must say "the repository owner".
- **H13. Naming conflict with the owner's instruction.** The owner asked that the dossier not be branded "Opus". The published front page title is already neutral (`site/index.html` `<title>`), but the source file is `reports/Erdős 142 Opus research dossier.md`, the page links to `research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier`, and 487 tracked files have "opus" in their path. Renaming breaks the live links and `site/build_site.py`; do it in one scripted wave with redirects, not file by file.
- **H14. Lean memory.** One `import Mathlib` needs 5 to 6 GB; parallel imports crash with `std::bad_alloc`. Use the machine-wide lock script given in the campaign brief. Core-only builds (`lean/`, `neon4-dossier/lean/`, `grok-dossier/lean-core/`) are light.
- **H15. Generated tests count.** `repo.yaml` A09 says "50 output-based regression tests"; the lab suite now has 105 tests. Counts quoted in prose go stale in hours.

---

## 3. Baseline run

Environment: Windows 11, Python 3.12.10 (`py -3.12 -B`, `PYTHONUTF8=1`), snapshot of `c2aa10b`, no network, free commit memory about 12 GB. Logs are in the scratchpad (`campaign/logs/NN_*.log`); this table is the record.

### 3.1 Results

| # | Command (run from the snapshot root) | Result | Time |
|---|---|---|---|
| 01 | `python scripts/gen_tables.py` | pass; BOUND_ZOO 126, ZONES 80, PORTALS 88, FINDINGS 553 rows; no diff (fixed point) | 0 s |
| 02 | `python lab/dedupe.py` | pass; 600 claims, 0 duplicates merged, 1 conflict retained, 1 cycle, 0 schema violations; no diff | 1 s |
| 03 | `python scripts/make_standard_docs.py --claims-and-data` | pass; CLAIMS.md and data/MANIFEST.sha256 unchanged | 1 s |
| 03b | `python scripts/make_standard_docs.py` (all 13 templated documents) | pass; no diff | 2 s |
| 04 | `python lab/analysis.py` | pass; `lab/out/` unchanged | 64 s |
| 05 | `python -m unittest discover -s lab/tests -v` | **105 tests, 104 pass, 1 FAIL**, 0 errors: `test_standard_verification.DeterminismTests.test_committed_manifest_matches_content` (P35-01) | 58 s |
| 06 | `python scripts/novelty_gate.py` and `--strict` | pass; 0 hits, 0 grandfathered, 0 new | 1 s |
| 07 | `python scripts/novelty_check.py` | pass; 5 files, 9 rules, 0 flagged | 1 s |
| 08 | `python papers/suite/tools/lint_text.py --repo` | pass; 0 findings in 85 files | 1 s |
| 09 | `python papers/suite/tools/check_numbers.py` | pass; 34 fraction/decimal pairs, 0 wrong; 8 repository facts, 0 stale | 1 s |
| 10 | `python grok-dossier/tools/no_sorry_gate.py` | pass; 9 Grok Lean files clean | 1 s |
| 11 | `python grok-dossier/lean-coverage/lean_coverage.py` | pass; 40 rows | 2 s |
| 12 | `python scripts/lean_sorry_fence_audit.py` | pass; 73 files; proved tier 62 files, 583 theorems, 0 sorries; fenced draft tier 7 files, 18 sorries; 0 axioms, 0 admits, 0 `native_decide` | 2 s |
| 13 | `python scripts/lean_wills.py` | pass; 679 rows written; file comes out CRLF on Windows (P35-03) | 1 s |
| 14 | `python grok-dossier/tools/make_open_issues.py --check` | pass | 1 s |
| 15 | `python evals/citation_integrity.py --offline` | pass; every registered identifier has a title (offline, not fetched) | 1 s |
| 16 | `python scripts/lint_math_prose.py` | informational; 13 findings in 120 files: 10 `ascii-operator` in `docs/reviews/2026-11-30-redteam-mcode.md` lines 22 to 27 and others, 3 `ascii-Erdos` (two are file names inside `\texttt` in `papers/suite/tex/E142-P1-Main-White-Paper.tex:2564-2565`, one is a real finding at `white-paper/HARDENING_LOG.md:1`) | 2 s |
| 17 | `pwsh scripts/Audit-Repo.ps1 -Path . -Json ...` (snapshot) | 69 pass, 0 partial, 1 fail, 20 n/a; the fail is A23 and is an artefact of my throwaway git identity and branch (on the clone it fails on a detached HEAD); committed report says 100.0 percent | 20 s |
| 18 to 21 | `unittest` in `scripts/`: `test_lean_fence_sources.py` (5 tests), `test_repo_checklist.py` (3 tests, 1 skipped), `test_source_inventory.py` (4), `test_academic_pack.py` (14) | all pass | 2, 19, 5, 11 s |
| 22 | `python scripts/audit_build_standard.py --check` (snapshot and clone) | rc 1: three reports differ; the only difference is A23, caused by the identity and detached-HEAD artefacts (P35-11) | 22 to 41 s |
| 24 | `python scripts/make_manifest.py --check` (clone) | **rc 1**: "Missing or stale ... MANIFEST.sha256, RELEASE_MANIFEST.sha256" (P35-01) | 4 s |
| 25 | `python scripts/verify_academic_pack.py . --require-zip --strict-current` (clone) | **rc 1**: 17 checks pass, `current_research_inputs` fails with "Changed research inputs: FINDINGS.tsv" (the pack is pinned to `7ed9318` with 552 findings; the register has 553) (P35-05) | 16 s |
| 26 | `python papers/suite/tools/verify_appendices.py --pdf` (clone) | pass; 61 of 61 artifact digests match Git blobs | 5 s |
| 27 | `python papers/suite/tools/verify_glyphs.py` (clone) | pass | 5 s |
| 28 | `python papers/local-density/_source/validate_erdos142.py` (clone) | pass; 17 release hashes, 11 formats, 9 PDF pages, 51 source links | 5 s |
| 30 | `lake build` in `lean/` (Lean 4.35.0, no dependencies) | pass; 29 jobs; one warning, `Erdos142Patched.lean:158` "declaration uses sorry" (the open problem statement itself) | 49 s |
| 31 | `lake build --wfail`, `lake env lean VerifyAxioms.lean`, `NegativeTamperTest.lean` in `neon4-dossier/lean/` | pass; build 13 jobs; axioms limited to `propext`, `Quot.sound`; tamper test rejected as required | 16 s |
| 32 | `python scripts/verify_frontier_lean.py` | pass; 9 modules; Lean rejected the false return numerator as required | 190 s |
| 33 | `bash grok-dossier/lean-core/run.sh` (JOBS=3) | pass; 70 theorems in 3 shards; `TamperMustFail.lean` rejected | 65 s |
| 34 | `ci.yml` lab-job Python steps | see 3.2 | |

Mathlib-dependent Lean: not re-elaborated. I relied on the receipts for Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, formal-conjectures `72c0a4648ab62d881b1d133312509813a348d6fd`, tree `ee93511` (`lean_ci_replay/work/results.txt`: 17 of 17 receipts verified; 14 files with 0 errors and 0 `sorry`; `opus-dossier/lean/TamperMustFail.lean` rejects with a type mismatch as required; `erdos142-opus-computation/lean_drafts/FV142BridgeA.lean` has 1 `sorry` warning and 2 `sorryAx` theorems and `FV142Variants.lean` 7 warnings and 1 `sorryAx` theorem, the quarantined drafts). These receipts predate `c2aa10b`, so they certify those source bytes, not necessarily the current ones.

### 3.2 `ci.yml` `lab` job, Python steps replayed offline

Method: the 58 `python` commands of the `lab` job (extracted from `.github/workflows/ci.yml`) were run one by one in the snapshot, each under a 240 s cap, with `py -3.12 -B`. Seven were skipped because they are covered in the table above or need a compiled binary or network (`lab/cutoff22-lower/verify.py --solver ...`, `citation_integrity.py` online, the two `scripts/test_*` runs, `lean_sorry_fence_audit.py`, `novelty_check.py`, `test_repo_checklist.py`, `test_source_inventory.py`). Result: **51 steps run, 50 pass with return code 0, 1 hit my 240 s cap** (no failure message).

- Slowest passes: `lab/cutoff23-26/verify.py --regenerate` 163 s, `lab/cutoff22-future/replay.py --regenerate` 139 s (ends "Regenerated certificate and XZ stream match every published byte"; 811,806,470 checked transitions), `lab/astra_sparse/census.py verify` 20 s, `finite_range.py verify` 31 s, `verify_halves.py` 8 s. Every other step took 3 s or less.
- Timed out at 240 s: `mcode-lab/probe/mcode_verify.py --all`. Its output before the cut shows the expected cross-check lines, including `D=12 bounded=6/19 (p=19) exact=56/177 DIFF (expected only at D=12)`, which is the documented bounded-period probe limit (MC05), not a failure. The CI job has no cap on this step; run it with a longer limit to get a return code.
- `lab/atlas_review_20261130/verify_cutoff28_bits.py`, `verify_cyclic_coverage.py`, `lab/comb042_replay/*`, the Heisenberg, Lasserre, packing and cyclic-27 scripts and both Round-2 Sherali-Adams certificate checks all pass.
- No step modified a tracked file in the snapshot apart from the CRLF effects in P35-03.

### 3.3 Not run

- The 14 `g++` steps of the `lab` job and the `lean-neon4` job's `leanchecker` and replay-binary steps (CPU budget); the Eshkol and Heisenberg C++ checks.
- `papers/suite/build.py` and `build_white_paper.py` (need pandoc, xelatex and a Chromium; none installed, and they rewrite published files).
- `evals/citation_integrity.py` online and `build_white_paper.py --refresh-links` (network).
- `scripts/Audit-Repo.ps1` on the real working tree (the tree was mid-edit by other agents); `audit-repo.sh` (same checks as the PowerShell driver).
- `just` targets as such (`just` absent); each target's commands were run directly.
- Link checks: there is no offline link checker. `LINK_STATUS.tsv` has 28 rows fetched on 2026-11-29 and is refreshed only by the networked builder. `lint_text.py`, `verify_appendices.py` and `validate_erdos142.py` check local structure and source-link counts, not liveness.

---

## 4. Defects

Class uses the register vocabulary. File and line are at `c2aa10b`.

| ID | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| P35-01 | bug | `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`; `lab/tests/test_standard_verification.py:51-86`; `scripts/make_manifest.py` | At `c2aa10b` `MANIFEST.sha256` has 15 stale and 7 missing entries (including `FINDINGS.tsv`, `CLAIMS.md`, `scripts/gen_tables.py`, `site/index.html`, `LEAN_WILLS.md`, `scripts/lean_wills.py`) and `RELEASE_MANIFEST.sha256` has 6 stale and 3 missing. The two manifests, which `make_manifest.py` writes from one tree, disagree with each other on 11 files and one holds 4 entries the other lacks (`grok-dossier/pages/*`). `make_manifest.py --check` exits 1, and the lab test `test_committed_manifest_matches_content` fails on `FINDINGS.tsv`. | Regenerate both from one tree in one step (`make_manifest.py --staged` after final staging). Structural fix: do not store the self-describing manifests in every commit; generate them in the release job (`ci.yml` already writes `SHA256SUMS` for releases), or make the test compare against the manifest of the tree it runs in and skip when the index differs from HEAD. |
| P35-02 | issue | `lab/tests/test_standard_verification.py:61-72` | A test named determinism runs `scripts/gen_tables.py` in the live working tree and so rewrites the registers while other agents edit; its sibling hashes the index (`git show :path`) so staged work by others changes the outcome. | Run the generator in a temporary copy (`git archive` or `shutil.copytree`) and compare, as `test_paper_build.py` already does; use `git cat-file blob HEAD:path` or the explicit tree, not the index. |
| P35-03 | bug | `scripts/lean_wills.py:144`; `grok-dossier/lean-core/gen_finite.py:140`; `grok-dossier/lean-core/shard.py:32,35`; `scripts/register_*.py` (read_text and write_text of `gen_tables.py`, for example `register_wave7.py:4,12`) | `Path.write_text(text, encoding="utf-8")` writes CRLF on Windows, contradicting `.gitattributes` and `.editorconfig`. Observed: `LEAN_WILLS.md` and `GrokFinite.lean` came out as CRLF and show as modified. 191 such calls in 113 Python files. | Add `newline="\n"` (Python 3.10 and later accepts it on `Path.write_text`). Add a small lint (`grep -rn "write_text(" ... | grep -v newline=`) to `just check`, limited to generators. |
| P35-04 | problem | `scripts/register_*.py` (ten files), `scripts/gen_tables.py` anchor `with (ROOT / "FINDINGS.tsv").open("w", ...)` | Rows are inserted into one 226 KB file by string replacement at a shared anchor; concurrent seats collide, and a failed assertion or half-written file corrupts the generator. | Retire the pattern. Give each seat a TSV of register rows (the Grok and Google-AI files already do) and have `gen_tables.py` merge `seats/*-findings.tsv` in sorted order; keep `register_*.py` for history only. |
| P35-05 | problem | `white-paper/` pin `7ed9318` versus register at `c2aa10b`; `verify_academic_pack.py` | `--strict-current` fails whenever the register changes (552 findings in the pack, 553 in `FINDINGS.tsv`), so the `publication` job in `ci.yml`, which has no `continue-on-error`, is red for most of every day. A later commit (`3fe3cd0`) rebuilt the pack, which proves the cycle. | Make the strict-current check report-only, or add a `--source-ref` path that verifies the pack against its own pinned commit (already done by the other checks) and a separate informational "pack is behind the registers" line. Rebuild the pack in a scheduled or release job, not per commit. |
| P35-06 | conflict | `AGENTS.md` rule 5, `CONTRIBUTING.md` Workflow, `docs/DATA_DICTIONARY.md` line 11, `.github/workflows/grok-lean-core.yml`, `grok-papers-check.yml`, `justfile` `check` and `ci-local` comments | Rule: no required checks and CI never gates. Data dictionary: "CI fails if regeneration changes them" (the `lab` job is `continue-on-error: true`). Workflows and the justfile call three Grok workflows "required" and run them on `pull_request`, although the rule is no pull requests. | Choose one statement. If the rule stands, rename the labels to "report" and drop `pull_request` triggers, or amend rule 5 to name the Grok fast checks as "expected green but non-blocking". |
| P35-07 | issue | `.github/workflows/ci.yml:14-18` | Workflow-level `permissions` grants `pages: write`, `id-token: write`, `attestations: write` to every job; only `publication` and `release` narrow it. The `lab`, `cross-platform` and `lean-neon4` jobs, which run repository code, inherit write scopes. | Set `permissions: contents: read` at workflow level and grant the three scopes only in the `release` job. |
| P35-08 | error | `repo.yaml:3` header; `repo.yaml:37` (A09 note) | Header says "Generated by scripts/audit_build_standard.py - do not edit by hand", but that script only reads `name:`; the file is hand-maintained. A09 says "50 output-based regression tests"; the suite has 105. | Fix the header to say hand-edited and checked by the audit; replace the count with "see `lab/tests`" or generate it. |
| P35-09 | conflict | `justfile` target `pages` (`grok-dossier/pages/build.py --out _site`) versus `.github/workflows/pages.yml` (copies `site/index.html` and `white-paper/` into `_site`, builder `site/build_site.py`) | Two different Pages builders with different sources (the dossier report versus the Grok pages tree); `just pages` does not reproduce what is deployed. `site/requirements.txt` (`markdown-it-py==4.3.0`) is unhashed and outside `requirements.lock`. | Pick one builder, make `just pages` call it, hash-lock its dependency. |
| P35-10 | gap | `scripts/novelty_gate.py` `BOUNDARY` (line 38 onward), `CITE` (line 33) | `beta_3` to `beta_5` boundary patterns match ASCII `beta_k(` only; Unicode `β₃(D)` or `\beta_3` variants written differently escape the range check (β₆ is handled). The citation test is a substring match and the arXiv pattern `\b\d{4}\.\d{4,5}\b` accepts any decimal. A row can cite an unrelated id. | Normalise Unicode subscripts and Greek before matching; require the cited id to be on a list the row also names in `evidence`; tighten the arXiv pattern to `arXiv:?\s*\d{4}\.\d{4,5}`. Add tests to `lab/tests/test_novelty_gate.py` for each variant. |
| P35-11 | issue | `scripts/Audit-Repo.ps1` check A23; `scripts/audit_build_standard.py --check` | A23 ("on main; author identities look real") needs a named branch and a real committer; on a detached HEAD (tag builds, `git worktree add --detach`, CI checkouts of a SHA) or a `git archive` snapshot it fails, so `--check` cannot be reproduced there. The 48 detached worktrees all hit this. | Treat a detached HEAD at the tip of `origin/main` as "on main", and exclude A23 from `--check` byte comparison or make it a declared manual item. |
| P35-12 | issue | `seats/PROVENANCE.md:7-8` and prompt-hash block (lines 48 to 51) | States version 0.1.0 and date 2026-11-29 although `VERSION` is 0.5.0; four of the five prompt hashes are unfilled placeholders (`<sha256 of seats/astra.md>` and so on). | Regenerate the header from `VERSION`; fill the hashes with `sha256sum seats/*.md` or delete the block. |
| P35-13 | issue | `docs/DATA_DICTIONARY.md:3,15-16` | "Row counts are at v0.3.7": FINDINGS 489, BOUND_ZOO 115, against 553 and 126. | Generate the row counts in `make_standard_docs.py` or drop them. |
| P35-14 | concern | `CHANGELOG.md` lines 5, 58, 83; `CITATION.cff:12` | Dates in three zones; 0.4.0 (2026-12-01 Manila) is listed below 0.5.0 (2026-11-30 PT); `CITATION.cff` `date-released` is 2026-12-01 against 0.5.0's 2026-11-30. | Write every release date in one zone (PT per campaign rule), keep releases in version order, derive `date-released` from the changelog. |
| P35-15 | concern | `.git/` (48 worktrees, 5.1 GB); `justfile` `clean` | See H2. `just clean` removes `.tmp/`, which holds registered worktrees (15). | Move scratch worktrees outside the repository (`E:/` or `Z:/tmp/`), prune stale ones, and make `clean` skip any `.tmp/*` that appears in `git worktree list`. |
| P35-16 | bug | `white-paper/HARDENING_LOG.md:1` | Title reads "Hardening log - Erdos #142 atlas white paper 0.5.0": ASCII `Erdos` where the paper standard is `Erdős`; produced by `scripts/build_white_paper.py`. | Fix the template string in the builder and rebuild the pack. |
| P35-17 | blindspot | `scripts/novelty_gate.py` scope; `lint_math_prose.py` scope | Neither the gate nor the prose linter covers `research_notes/`, `reports/` or `site/index.html` (the published dossier), where novelty and ASCII-operator issues would first appear; `lint_math_prose.py` is not run by CI (only its unit test). | Add the dossier Markdown and `site/index.html` to the gate scan and to `just check`. |
| P35-18 | hole | `lab/tests`, CI | No automated check that every `seats/*.md` or `docs/*.md` hyperlink resolves locally (`LINK_STATUS.tsv` covers 28 external URLs only), and no check that the `Corrects: ID` targets exist in the register. | Add a stdlib link and id-resolution test over tracked Markdown; run it offline in `just check`. |
| P35-19 | issue | `GR81`, `GR82` and the first sentence of `GR93` in `FINDINGS.tsv` (status `open`) | Overtaken: GR82 says `make_manifest.py:37` hard-codes v0.1.0 (the header now reads `VERSION`); GR81 describes a 12-core-fail audit that now passes; GR93 says the Patched file has two `sorry` (line 160 is the only one now). | Close each with a new row under your own prefix ("Corrects: GR81, GR82, GR93"), per section 1.5. |

---

## 5. Limits of this pass

- Every number is from one run at `c2aa10b` on one Windows machine; the live checkout had already advanced.
- The `audit_build_standard.py --check` difference was attributed to the A23 identity and branch checks by reading the diff of the written files (only those lines differ).
- I did not read all of `gen_tables.py`, `build_white_paper.py` or `lab/dedupe.py`; statements about them are limited to the lines cited.
- Nothing here establishes any mathematical claim about Erdős #142.
