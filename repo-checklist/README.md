# Repository checklist

The Erdős #142 atlas keeps the [Build Standard v1.2.0](BUILD_STANDARD.md), its [90 check definitions](audit-checks.tsv) and the [complete results table](CHECKLIST.tsv) here. The [canonical white-paper pack](../white-paper/INDEX.md) and [five-paper series](../papers/suite/README.md) are in the same checkout. On the project workstation the checkout is `Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142`.

## Reading the audit

The [source inventory](../AUDIT_INVENTORY.csv) gives the revision, per-file hashes and parser coverage through its [audit report](../AUDIT_REVIEW.md). The [field-level dispositions](../docs/research/FIELD_AUDIT.md) explain the retained diagnostics. The [paper checks](../docs/research/EDITION_CHECKS.md) exercise the published editions separately.

[Current counts and per-item evidence](../docs/BUILD_STANDARD_COMPLIANCE.md) come from the [full JSON report](../docs/BUILD_STANDARD_AUDIT.json). The TSV includes inapplicable and unknown rows. Its `source` column distinguishes automated checks, owner declarations and missing declarations. [Audit notes](AUDIT.md) explain what a pass establishes and give the historical corrections.

## Paper release checklist

The five-paper series has a separate **43-item publication checklist** (*Defensible Independent AI Research Playbook* v1.3 §8). The current `v0.19.10` (Edition 7.10) item-by-item scorecard is in [`docs/PLAYBOOK_V13_COMPLIANCE.md`](../docs/PLAYBOOK_V13_COMPLIANCE.md) alongside the executive dual-checklist audit in [`docs/CHECKLIST_AUDIT.md`](../docs/CHECKLIST_AUDIT.md). The historical `v0.4.0` baseline (16 yes, 11 partial, 11 no, one unknown, four inapplicable) is preserved unchanged in [`docs/GROK_COMPLIANCE_REPORT.md`](../docs/GROK_COMPLIANCE_REPORT.md#part-b-gold-standard-release-checklist-for-the-paper-series-p1-is-the-main-white-paper) (`AGENTS.md` Rule 7). Open items remain outside human reproduction, external DOI/SWHID deposit, and maintainer line-by-line mathematical sign-off. The source-comparison receipt records a historical discrepancy over whether pinned Windows and macOS runner names satisfy check A25. [Live Playbook v1.3 scorecard](../docs/PLAYBOOK_V13_COMPLIANCE.md) · [Dual checklist audit](../docs/CHECKLIST_AUDIT.md) · [Historical v0.4.0 baseline](../docs/GROK_COMPLIANCE_REPORT.md#part-b-gold-standard-release-checklist-for-the-paper-series-p1-is-the-main-white-paper) · [Historical A25 comparison](EXTERNAL_REPLAY.md)

## Reproduction

**Pinned-runner correction (1 December 2026).** On clean revision `423c16e78711`, the original SSD rule missed both `windows-2025` and `macos-15`. After the canonical rule and both generated copies were updated, the original checker passed 69 of 69 applicable items, including all 30 applicable core items. The vendored checker passed 70 of 70, including all 31 applicable core items. B02 accounts for the difference in denominators. The original scanner classifies this Python requirements layout as inapplicable. The vendored scanner detects the dependency lock and Python version pin. The two scanners now agree on A25 on the same commit, with the same workflows. Its pattern detects runner names in workflow text. Actual runner execution is evidenced by the Actions jobs. [Before-and-after receipt](A25_REPLAY.json) · [Audited workflows](https://github.com/0thernes/erdos-142-atlas/tree/423c16e787110d98cee650a17563e1382c63df0e/.github/workflows)

Run these commands from the root of a full-history clone on `main`. The identity check uses the branch name and commit history. The scanner includes untracked files visible to Git.

```powershell
python -B scripts/audit_build_standard.py --check
python -B scripts/test_repo_checklist.py
```

The first command requires PowerShell 7 (`pwsh`) and compares a fresh scan with the published files. To refresh the JSON, Markdown, and TSV from a scan, run `python -B scripts/audit_build_standard.py`. To verify the projections from the saved JSON without running the scanner, use `python -B scripts/make_repo_checklist.py --check`. Both commands use the checked-in standard and [project declarations](../repo.yaml).

The regression tests exercise each locally available scanner. The Bash implementation also runs directly as `bash scripts/audit-repo.sh .`.

## Checking a paper or proof revision

For the working academic edition, `python -B scripts/verify_academic_pack.py . --require-zip` compares the published files with the claim tables and chapter sources. The five companion papers declare their own input revision. Use `python -B papers/suite/tools/verify_appendices.py --pdf` to check all 61 printed digests and all five page counts. [Publication checks](../docs/research/EDITION_CHECKS.md)

For a Lean result, start from the named declaration and read its hypotheses. The frontier replay builds the selected modules and audits their axiom reports. The repository-wide source scan separately counts admissions in open problems, historical drafts and snapshots. The formula-assumption audit records exactly which declarations depend on the open conjecture. On GitHub, inspect the conclusion of each job because several test jobs are configured as informational. [Formalization guide](../FORMALIZATION.md) · [Axiom reports](../lab/out/lean_axioms.log) · [CI workflow](../.github/workflows/ci.yml)

### Independent replay on 1 December 2026

On the clean research revision `0a9305a`, the original SSD checker passed 69 items and classified 21 as inapplicable. The vendored checker passed 70 and classified 20 as inapplicable. Both passed A24 and A25. Only B02 differed. Both tools inspected the same files, and the rule table contained no textual differences. [Per-rule evidence from both scanners](CLEAN_REPLAY_0a9305a.json)

The later clean revision `c6e9364` reproduced all 90 dispositions from each scanner, including the single B02 difference. Both runs had zero failures, partial results or unknowns. [December 1 comparison on the merged research checkout](CLEAN_REPLAY_c6e9364.json)


## Published dossier and papers

On December 1 the deployment at `b8008db` served all eight site pages, the academic HTML, six PDFs and the academic ZIP. All 16 cache-busted requests returned HTTP 200. Each response matched the length and SHA-256 of its Git file. [Per-file HTTP receipt](PAGES_b8008db.json) · [GitHub Pages deployment](https://github.com/0thernes/erdos-142-atlas/actions/runs/46769867171)

## Local research sources outside the release

The December 1 working-tree audit at commit `8e07ff8` covered 1,906 Git-visible paths. Of those, 178 were local research files outside the commit. Together they contained 4,347,377 bytes, 30,656 decoded text lines and 89,177 Python tokens. The files comprised 157 research notes, 20 bounded-difference computation sources or outputs under `erdos142-opus-computation`, and one earlier audit under `docs`. Every local file had a different SHA-256 from every tracked working-tree file at that time.

The per-path index records the original filename, byte count, line and token counts, SHA-256 and structural check. The 43 Python files compiled and tokenized. The parser read 62 CSV, 27 JSON and one JSON-lines file. The remaining 45 went through the text checks. That last group includes three Lean drafts. Their mathematical statements require individual proof review. Those local filenames retain the contributors’ original wording.

The local audit can be repeated with `python scripts/audit_inventory.py --documents --out-dir .tmp/local-audit`. Working-tree counts depend on the editor state at the time of capture. [Snapshot of the 178 local paths](../docs/research/LOCAL_WORKTREE_20261201.tsv) · [Committed-source audit](../AUDIT_REVIEW.md)
