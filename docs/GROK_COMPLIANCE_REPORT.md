# Grok compliance report, atlas v0.3.6 (30 Nov 2026, US Pacific)

This report has two parts. Part A is the Build Standard v1.2.0 audit (`scripts/audit-repo.sh`, the same 90 checks as `scripts/Audit-Repo.ps1`), run before (`3649ea1`) and after this release. Part B is the playbook's Gold Standard Release Checklist (items 1–43), applied to the Grok white paper edition 2.0. It ends with what changed and what could not be fixed.

## Part A. Build Standard audit, before and after

| | pass | partial | fail | n/a | core completion |
|---|---|---|---|---|---|
| before (`3649ea1`, MSI PowerShell audit) | 66 | 2 | 1 | 21 | 93.3% |
| before (`3649ea1`, box bash audit on a detached checkout) | 65 | 2 | 2 | 21 | 90.0% |
| after (v0.3.6 tree, box bash audit on `main`) | 66 | 2 | 1 | 21 | 93.3% |

The automatic score does not change. The audit was already near its ceiling, and its remaining items are not the Grok seat's to fix. A23 fails on the box only because the "before" checkout was a detached HEAD; it passes on `main` (marked `pass*`). The remaining failure and the partials are:

* **A24** (secret scan): a false positive. The AWS-key regex matches a run inside a base64 PNG data URI in `neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.html:671` (register MC23). That file belongs to Neon, and the check is deliberately not weakened.
* **B24** (verified implementation language) and **B28** (controls and multiple seeds) are declared partial in `repo.yaml`, which is accurate.

All items:

| id | tier | check | before | after | detail (after) |
|---|---|---|---|---|---|
| A01 | core | README with a one-line purpose | pass | pass | matched in README.md |
| A02 | recommended | Badge ribbon | pass | pass | matched in README.md |
| A03 | core | Quickstart that works from a clean clone | pass | pass | matched in README.md |
| A04 | core | Usage examples | pass | pass | matched in README.md |
| A05 | recommended | Demo media | na | na | not applicable (flag 'visual' is off) |
| A06 | core | LICENSE | pass | pass | found: LICENSE |
| A07 | core | CHANGELOG | pass | pass | matched in CHANGELOG.md |
| A08 | core | Semantic version, tags and a single version source | pass | pass | VERSION 0.3.6 matches CHANGELOG and CITATION |
| A09 | core | Automated tests that pass | pass | pass | test files found |
| A10 | core | Informational CI | pass | pass | workflow runs on push |
| A11 | recommended | Releases | pass | pass | matched in .github/workflows/ci.yml |
| A12 | core | .gitignore | pass | pass | found: .gitignore |
| A13 | recommended | .gitattributes and .editorconfig | pass | pass | found: .gitattributes, .editorconfig |
| A14 | recommended | CONTRIBUTING guide | pass | pass | found: CONTRIBUTING.md |
| A15 | recommended | CODE_OF_CONDUCT | pass | pass | found: CODE_OF_CONDUCT.md |
| A16 | core | SECURITY.md | pass | pass | found: SECURITY.md |
| A17 | recommended | SUPPORT.md | pass | pass | found: SUPPORT.md |
| A18 | recommended | Issue templates | pass | pass | issue forms present, no PR template |
| A19 | core | About description and topics | pass | pass | declared done in repo.yaml |
| A20 | recommended | docs/ folder | pass | pass | found: docs/architecture.md |
| A21 | recommended | Architecture Decision Records | pass | pass | found: docs/adr/0001-the-d-flow-is-the-computational-laboratory.md |
| A22 | advanced | CITATION.cff | pass | pass | found: CITATION.cff |
| A23 | core | Clean history and correct identity | pass* | pass | on main; author identities look real |
| A24 | core | No secrets, build output or huge files committed | fail | fail | possible secret found (run gitleaks for detail) |
| A25 | recommended | Cross-platform CI | pass | pass | matched in .github/workflows/ci.yml |
| A26 | recommended | Social preview image | pass | pass | found: docs/media/social-preview.png |
| A27 | advanced | Pages demo or docs site | pass | pass | matched in .github/workflows/ci.yml |
| A28 | recommended | Package manifest | na | na | declared n/a in repo.yaml |
| A29 | recommended | ROADMAP.md | pass | pass | found: ROADMAP.md |
| A30 | recommended | Labels for the finding classes | pass | pass | matched in .github/labels.yml |
| A31 | core | Task runner with one-word commands | pass | pass | found: justfile |
| A32 | core | Agent entry points: AGENTS.md canonical, plus CLAUDE.md, GEMINI.md, Cursor rules, llms.txt | pass | pass | AGENTS.md canonical; pointers consistent; llms.txt present |
| A33 | core | Environment and configuration documented | pass | pass | found: .env.example |
| A34 | recommended | Observability basics: logs, errors, health | na | na | declared n/a in repo.yaml |
| A35 | recommended | Data, migrations, backups and an offsite repo mirror | pass | pass | matched in docs/operations.md |
| A36 | recommended | One-command deploy and rollback | na | na | declared n/a in repo.yaml |
| A37 | advanced | Performance budgets | na | na | declared n/a in repo.yaml |
| A38 | core | Accessibility and internationalization | na | na | declared n/a in repo.yaml |
| A39 | recommended | Third-party licensing and attribution | pass | pass | found: THIRD_PARTY_NOTICES.md |
| A40 | core | AI components pinned, evaluated and budgeted | pass | pass | matched in docs/ai.md |
| A41 | advanced | Deprecation and upgrade path | na | na | declared n/a in repo.yaml |
| A42 | recommended | Maintenance status | pass | pass | matched in README.md |
| A43 | recommended | examples/ directory | na | na | declared n/a in repo.yaml |
| A44 | recommended | FAQ and glossary | pass | pass | found: docs/faq.md, docs/glossary.md |
| A45 | core | Privacy and personal-data handling | na | na | declared n/a in repo.yaml |
| B01 | core | Reproducible build from a clean clone | pass | pass | matched in justfile |
| B02 | core | Pinned toolchains and lockfiles | na | na | declared n/a in repo.yaml |
| B03 | core | Determinism checks | pass | pass | declared done in repo.yaml |
| B04 | core | CLAIMS.md ledger | pass | pass | found: CLAIMS.md |
| B05 | core | Falsifiable tests per claim | pass | pass | declared done in repo.yaml |
| B06 | core | Negative tests | pass | pass | declared done in repo.yaml |
| B07 | core | Regression test per fixed bug | pass | pass | declared done in repo.yaml |
| B08 | recommended | Golden and snapshot tests | pass | pass | declared done in repo.yaml |
| B09 | recommended | Contract and API tests | na | na | declared n/a in repo.yaml |
| B10 | core | Property-based tests | pass | pass | evidence found in code or config |
| B11 | recommended | Differential testing | pass | pass | declared done in repo.yaml |
| B12 | recommended | Reference implementation as test oracle | pass | pass | declared done in repo.yaml |
| B13 | recommended | Mutation testing | pass | pass | evidence found in code or config |
| B14 | advanced | Metamorphic testing | pass | pass | declared done in repo.yaml |
| B15 | recommended | Fuzzing | na | na | declared n/a in repo.yaml |
| B16 | core | Sanitizers and runtime checkers | na | na | declared n/a in repo.yaml |
| B17 | recommended | Static analysis and linters, report-only | pass | pass | evidence found in code or config |
| B18 | recommended | Strict type checking | pass | pass | evidence found in code or config |
| B19 | advanced | Concurrency and race testing | na | na | declared n/a in repo.yaml |
| B20 | advanced | Numeric and floating-point stability | pass | pass | declared done in repo.yaml |
| B21 | advanced | Failure injection | na | na | declared n/a in repo.yaml |
| B22 | advanced | Formal specification and proof | pass | pass | found: lean/ |
| B23 | advanced | Design model checking | pass | pass | evidence found in code or config |
| B24 | advanced | Verified implementation language | partial | partial | declared partial in repo.yaml |
| B25 | advanced | Bounded model checking of real code | pass | pass | evidence found in code or config |
| B26 | core | Honest benchmarks | na | na | declared n/a in repo.yaml |
| B27 | advanced | Performance tracking over time, report-only | na | na | declared n/a in repo.yaml |
| B28 | core | Controls and multiple seeds | partial | partial | declared partial in repo.yaml |
| B29 | core | Significance testing | na | na | declared n/a in repo.yaml |
| B30 | core | Effect sizes and confidence intervals | na | na | declared n/a in repo.yaml |
| B31 | recommended | Multiple-comparison correction | na | na | declared n/a in repo.yaml |
| B32 | advanced | Pre-registration of hypotheses | pass | pass | found: PREREGISTRATION.md |
| B33 | core | ML evaluation on held-out data | na | na | declared n/a in repo.yaml |
| B34 | core | AI hallucination and regression evals | pass | pass | found: evals/ |
| B35 | recommended | Security scanning, report-only, with optional SBOM | pass | pass | matched in .github/workflows/ci.yml |
| B36 | recommended | Threat model | pass | pass | found: docs/threat-model.md |
| B37 | core | Release hashes and checksums | pass | pass | matched in .github/workflows/ci.yml |
| B38 | recommended | Build provenance and attestations | pass | pass | matched in .github/workflows/ci.yml |
| B39 | recommended | Data checksums and dataset versioning | pass | pass | found: data/MANIFEST.sha256 |
| B40 | recommended | Audit trail | pass | pass | found: docs/run-log.md |
| B41 | core | Limitations and real-vs-metaphor | pass | pass | limitations documented |
| B42 | core | What would prove us wrong | pass | pass | matched in CLAIMS.md |
| B43 | core | Replication protocol | pass | pass | found: REPLICATION.md |
| B44 | advanced | Independent replication | pass | pass | matched in REPLICATION.md |
| B45 | recommended | Peer and red-team review | pass | pass | found: docs/reviews/2026-11-30-redteam-mcode.md |

## Part B. Gold Standard Release Checklist for the Grok white paper

"before → after" marks an item this release changed.

| # | item | status | note |
|---|---|---|---|
| 1 | Claims ledger with tags | partial | yes for the Grok paper: front-matter ledger (18 claims, K/C/P/N/R/X tags) and `seats/grok-claims.md` (GC01–GC11); the atlas `CLAIMS.md` is generated from the registers |
| 2 | Zero sorry/admit/native_decide | no | no change: the fence audit counts 22 sorries in 7 fenced draft files and 0 in the 24 proved-tier files (209 theorems); 8 of them are the quarantined Mathlib-draft sorries (`grok-dossier/lean-ci/README.md`); the patched #142 statement uses `sorryAx`. CI fence audit reports them |
| 3 | `#print axioms` within the standard three | yes (Neon project) | unchanged; Neon CI job |
| 4 | Exact axiom lines in README, regenerated in CI | partial | unchanged; Neon's CI regenerates them, the root README does not paste them |
| 5 | Lean linters clean | unknown | not run this edition |
| 6 | Clean build from empty .lake | partial | Neon CI builds; tracked `.lake` artefacts under `neon4-dossier/lean/.lake` remain (B5) |
| 7 | `lake check --paranoid`, second kernels | no | not run (nanoda/lean4lean absent from box) |
| 8 | Non-vacuity witnesses | partial | Opus/Neon vacuity audit exists (Prop. 5.19); no witness lemma for every bundle |
| 9 | Comparator / Palomar rules | no | not attempted |
| 10 | Statement-fidelity table signed off by the maintainer | no | table exists (Opus/Neon), no human sign-off |
| 11 | Blueprint | no | recorded reason: no headline Lean theorem about #142 itself |
| 12 | Adversarial definition test | yes | tamper tests (Neon `NegativeTamperTest`, Grok `TamperMustFail.lean`); small cases checked against OEIS |
| 13 | drat-trim → LRAT → cake_lpr | no | only drat-trim; cake_lpr not run (B3) |
| 14 | CNF encoder tested two ways | yes | `lab/astra_audit/verify_grok_encoding.py` (CI) re-derives 312 CNF hashes |
| 15 | Literature search logged with dates | partial → yes (Grok paper) | §7 logs sources and dates; MathSciNet/zbMATH not searched (stated) |
| 16 | Every reference resolves; retraction check | partial → yes (Grok paper) | all 30 identifiers resolved (`white-paper-build/refs_verified.json`); Crossref `update-to`/`relation` fields empty for every DOI, i.e. no retraction or correction notice recorded |
| 17 | Pre-registration hash | partial | `PREREGISTRATION.md` exists; not hash-cited in the paper |
| 18 | Deviations log | partial | errata §8 and CHANGELOG serve; no separate deviations log |
| 19 | Negative results reported | yes | ripple refutation, MB threshold 12 refuted, E01–E27 |
| 20 | Pre-specified statistics | n/a | no inferential statistics; fits are descriptive (Thm 5.5) |
| 21 | Blinded scoring | n/a | — |
| 22 | Seeds, hardware, run counts | partial | seed declaration corrected in 0.3.5; box hardware not recorded per run |
| 23 | Container/Nix by digest; lockfiles | partial | `requirements.txt`, `lake-manifest.json`; no container digest |
| 24 | Third-party credit and licences | yes | `THIRD_PARTY_NOTICES.md` |
| 25 | MANIFEST.sha256 | yes | regenerated in this release |
| 26 | OpenTimestamps / RFC 3161 | no | not done (needs an external service; not done without approval) |
| 27 | Release tag | no → yes | annotated tags `v0.3.5` (d671df9) and `v0.3.6` |
| 28 | Artifact attestation | partial | ci.yml release job attests SHA256SUMS on a `release` event; no GitHub release was created (needs the maintainer) |
| 29 | Zenodo DOI and SWHID | no | not minted (maintainer action; Zenodo eligibility of AI-generated work is a dilemma, playbook item 2) |
| 30 | CITATION.cff valid with DOI/SWHID | partial | valid, version 0.3.6; no DOI/SWHID yet |
| 31 | ORCID by DOI | no | no DOI yet |
| 32 | AI statement + CRediT; no AI authors | partial → yes (Grok paper) | §13; CRediT lists only roles the maintainer performed |
| 33 | Prompt/transcript logs archived with hash | partial | seat logs in repo and MANIFEST; no archival DOI |
| 34 | COI statement | no → yes (Grok paper) | §13 |
| 35 | CC-BY-4.0 text / Apache-2.0 code, SPDX | no | repository is MIT; relicensing is the maintainer's decision (not changed) |
| 36 | Limitations section | yes | §12 and `LIMITATIONS.md` |
| 37 | Export-control screen | n/a | pure mathematics |
| 38 | Title/abstract within ledger | yes | abstract states #142 is open and lists only finite/method results |
| 39 | Versioning and corrections | partial → yes | paper edition 2.0 ↔ tag v0.3.6; errata §8; no DOI version |
| 40 | Venue-specific AI disclosure | n/a | no submission planned |
| 41 | Outside reproduction | no | none |
| 42 | 10 review passes recorded | partial | passes 1, 4, 5, 8 run by the Grok seat for this edition (§7, §8, references); no human passes |
| 43 | Release order | no | no DOI/archive release attempted |

Count after this release: 14 yes, 12 partial, 12 no, 4 n/a and 1 unknown (43 items). Six items moved to yes: 15, 16, 27, 32, 34 and 39. Item 1 is yes for the Grok paper but stays partial for the atlas as a whole. Under the playbook's own rule a "no" means "do not cut a DOI release yet". Nothing here blocks a commit or a push.

## What this release changed for compliance

| change | files | logged |
|---|---|---|
| CI register fixed point repaired (E17) | `FINDINGS.tsv` regenerated | MERGE_LOG, GR182 |
| CLAIMS.md version header read from `VERSION` (E18) | `scripts/make_standard_docs.py` (3 lines), `CLAIMS.md` | MERGE_LOG, GR183 |
| `just clean` made non-destructive: it no longer deletes `lab/out` (evidence) or the committed registers | `justfile` | MERGE_LOG |
| Evidence logs kept: `!**/results/*.log`, `!**/logs/*.log`, `!lab/out/**` | `.gitignore` (append only) | MERGE_LOG |
| LF pinned for `*.sha256`, `SHA256SUMS`, `*.cff` (already LF via `* text=auto eol=lf`; now explicit) | `.gitattributes` (3 lines) | MERGE_LOG |
| Version 0.3.6, CHANGELOG entry, CITATION.cff version and date, README status line | `VERSION`, `CHANGELOG.md`, `CITATION.cff`, `README.md:9` | MERGE_LOG |
| Annotated tags `v0.3.5` (at d671df9, Astra's attested release) and `v0.3.6` | git tags | CHANGELOG |
| Grok claims ledger | `seats/grok-claims.md` (new) | — |
| White paper edition 2.0 with claims ledger, verified references, errata, limitations, AI/CRediT/COI statements | `grok-dossier/WHITE_PAPER.*`, `grok-dossier/white-paper-build/` | MERGE_LOG |
| Manifests regenerated | `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`, `data/MANIFEST.sha256` | — |

## Not fixed, and why

* **Tracked binaries.** `neon4-dossier/rust/*.exe`, `*.pdb` and `neon4-dossier/lean/.lake/**` are tracked although that seat's `.gitignore` excludes them. `Erdos-142-research-packet.zip` and `Erdos-142-research.pdf` sit at the root. They belong to other lanes and are listed in `MANIFEST.sha256`, which other seats cite, so `git rm --cached` was not judged clearly safe. Documented here and in the paper (B5).
* **A24** false positive: Neon's renderer would have to link its figures instead of inlining them (MC23).
* **Lean**: the 8 quarantined sorries, the missing second kernels and the Comparator run (items 2, 7, 9) need Lean work beyond this release.
* **SAT**: the `cake_lpr` chain was not run (item 13).
* **Archival**: OpenTimestamps, Zenodo DOI, SWHID, ORCID and attestation of a GitHub release (items 26, 28–31, 43) need the maintainer's accounts and decisions.
* **Licence**: changing MIT to CC-BY-4.0/Apache-2.0 is the maintainer's call (item 35).
* **Human review**: no outside reproduction and no human review passes (items 10, 41, 42).
* **Other lanes' residual errata** (E07, E08, E10, E11, E19, E21, E26, E27) were handed off rather than edited (GR184–GR189).
