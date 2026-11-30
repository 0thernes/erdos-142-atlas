# Grok compliance report, atlas v0.3.7 (30 Nov 2026, US Pacific)

Scores the repository against Build Standard v1.2.0 (Part A, the vendored `scripts/audit-repo.sh`) and the Grok white paper against the playbook's 43-item Gold Standard Release Checklist (Part B). The v0.3.6 version of this report is at tag `v0.3.6`.

## Part A. Build Standard audit, v0.3.6 → v0.3.7

| | pass | partial | fail | n/a | core completion |
|---|---|---|---|---|---|
| v0.3.6 (box bash audit on `main`) | 66 | 2 | 1 | 21 | 93.3% |
| v0.3.7 (box bash audit on `main`) | 69 | 0 | 0 | 21 | 100.0% |

Who moved the score: A24, B24 and B28 were closed by the owner lanes' commits a71ded0, f6a94a2 and 9924ab3 (15:14–15:16 PST), not by Grok. Grok's v0.3.7 additions do not change any automatic check. The audit still reports B02 as n/a because it finds no package manifest, although the repo pins its toolchains; `repo.yaml` is written by `scripts/audit_build_standard.py`, so Grok handed the correction off (OI02, GR195) instead of editing it. Items marked ← changed.

| id | tier | check | v0.3.6 | v0.3.7 | detail (v0.3.7) |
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
| A23 | core | Clean history and correct identity | pass | pass | on main; author identities look real |
| A24 | core | No secrets, build output or huge files committed | fail | pass ← | no big files, build output, .env or obvious secrets |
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
| B24 | advanced | Verified implementation language | partial | pass ← | declared done in repo.yaml |
| B25 | advanced | Bounded model checking of real code | pass | pass | evidence found in code or config |
| B26 | core | Honest benchmarks | na | na | declared n/a in repo.yaml |
| B27 | advanced | Performance tracking over time, report-only | na | na | declared n/a in repo.yaml |
| B28 | core | Controls and multiple seeds | partial | pass ← | declared done in repo.yaml |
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

| # | item | v0.3.6 | v0.3.7 | note (v0.3.7) |
|---|---|---|---|---|
| 1 | Claims ledger with tags | partial | partial | unchanged for the atlas; the Grok paper's ledger row 16 tag corrected (P-1) |
| 2 | Zero sorry/admit/native_decide | no | no | unchanged; no change: the fence audit counts 22 sorries in 7 fenced draft files and 0 in the 24 proved-tier files (209 theorems); 8 of them are the quarantined Mathlib-draft sorries (`grok-dossier/lean-ci/README.md`); the patched #142 statement uses `sorryAx`. CI fence audit reports them |
| 3 | `#print axioms` within the standard three | yes (Neon project) | yes (Neon project) | unchanged; Neon CI job |
| 4 | Exact axiom lines in README, regenerated in CI | partial | partial | unchanged; Neon's CI regenerates them, the root README does not paste them |
| 5 | Lean linters clean | unknown | unknown | unchanged; not run this edition |
| 6 | Clean build from empty .lake | partial | partial | unchanged; Neon CI builds; tracked `.lake` artefacts under `neon4-dossier/lean/.lake` remain (B5) |
| 7 | `lake check --paranoid`, second kernels | no | no | unchanged; not run (nanoda/lean4lean absent from box) |
| 8 | Non-vacuity witnesses | partial | partial | unchanged; Opus/Neon vacuity audit exists (Prop. 5.19); no witness lemma for every bundle |
| 9 | Comparator / Palomar rules | no | no | unchanged; not attempted |
| 10 | Statement-fidelity table signed off by the maintainer | no | no | unchanged; table exists (Opus/Neon), no human sign-off |
| 11 | Blueprint | no | no | unchanged; recorded reason: no headline Lean theorem about #142 itself |
| 12 | Adversarial definition test | yes | yes | unchanged; tamper tests (Neon `NegativeTamperTest`, Grok `TamperMustFail.lean`); small cases checked against OEIS |
| 13 | drat-trim → LRAT → cake_lpr | no | no | unchanged; only drat-trim; cake_lpr not run (B3) |
| 14 | CNF encoder tested two ways | yes | yes | unchanged; `lab/astra_audit/verify_grok_encoding.py` (CI) re-derives 312 CNF hashes |
| 15 | Literature search logged with dates | yes (Grok paper) | yes (Grok paper) | unchanged; §7 logs sources and dates; MathSciNet/zbMATH not searched (stated) |
| 16 | Every reference resolves; retraction check | yes (Grok paper) | yes | no reference added; preprints labelled; style stated (§12, References style) |
| 17 | Pre-registration hash | partial | partial | unchanged; `PREREGISTRATION.md` exists; not hash-cited in the paper |
| 18 | Deviations log | partial | partial | `docs/ERRATA.md` (versioned, generated) and the paper's errata to edition 2.0 (P-1–P-3); still no separate deviations-from-plan log |
| 19 | Negative results reported | yes | yes | unchanged; ripple refutation, MB threshold 12 refuted, E01–E27 |
| 20 | Pre-specified statistics | n/a | n/a | unchanged; no inferential statistics; fits are descriptive (Thm 5.5) |
| 21 | Blinded scoring | n/a | n/a | unchanged; — |
| 22 | Seeds, hardware, run counts | partial | partial | the paper's Appendix A records the build environment and artifact digests; machine hardware per run still not recorded |
| 23 | Container/Nix by digest; lockfiles | partial | partial | `requirements.lock` (hashes) and `.python-version` added; Lean pinned in `grok-dossier/lean-ci`; no container digest |
| 24 | Third-party credit and licences | yes | yes | unchanged; `THIRD_PARTY_NOTICES.md` |
| 25 | MANIFEST.sha256 | yes | yes | regenerated (repo, release and `grok-dossier/MANIFEST.sha256`; two stale Grok entries fixed) |
| 26 | OpenTimestamps / RFC 3161 | no | no | unchanged; not done (needs an external service; not done without approval) |
| 27 | Release tag | yes | yes | annotated tag `v0.3.7` |
| 28 | Artifact attestation | partial | partial | unchanged; ci.yml release job attests SHA256SUMS on a `release` event; no GitHub release was created (needs the maintainer) |
| 29 | Zenodo DOI and SWHID | no | no | unchanged; not minted (maintainer action; Zenodo eligibility of AI-generated work is a dilemma, playbook item 2) |
| 30 | CITATION.cff valid with DOI/SWHID | partial | partial | valid (cffconvert, schema 1.2.0); version 0.3.7, ORCID and three references added; no DOI/SWHID |
| 31 | ORCID by DOI | no | no | ORCID iD now in CITATION.cff and `.zenodo.json`; linking a work needs a DOI and the maintainer's login |
| 32 | AI statement + CRediT; no AI authors | yes (Grok paper) | yes (Grok paper) | unchanged; §13; CRediT lists only roles the maintainer performed |
| 33 | Prompt/transcript logs archived with hash | partial | partial | unchanged; seat logs in repo and MANIFEST; no archival DOI |
| 34 | COI statement | yes (Grok paper) | yes (Grok paper) | unchanged; §13 |
| 35 | CC-BY-4.0 text / Apache-2.0 code, SPDX | no | no | unchanged; README says text is CC-BY-4.0 but LICENSE, CITATION.cff and `.zenodo.json` say MIT (OI25) |
| 36 | Limitations section | yes | yes | unchanged; §12 and `LIMITATIONS.md` |
| 37 | Export-control screen | n/a | n/a | unchanged; pure mathematics |
| 38 | Title/abstract within ledger | yes | yes | unchanged; abstract states #142 is open and lists only finite/method results |
| 39 | Versioning and corrections | yes | yes | paper edition 2.1 ↔ tag v0.3.7; edition 2.0 kept; `docs/ERRATA.md` |
| 40 | Venue-specific AI disclosure | n/a | n/a | unchanged; no submission planned |
| 41 | Outside reproduction | no | no | unchanged; none |
| 42 | 10 review passes recorded | partial | partial | passes 1, 4, 8 and a numbers pass (found P-2: rounded-down bounds) by the Grok seat; no human passes |
| 43 | Release order | no | no | unchanged; `.zenodo.json` metadata prepared, no deposit |

Count at v0.3.7: 4 n/a, 12 no, 12 partial, 1 unknown, 14 yes (43 items), the same as at v0.3.6. No item changed state this release; items 18, 22, 23, 25, 30 and 39 improved within their state.

## What this release changed

| change | files | logged |
|---|---|---|
| Open-issues register: every open item with id, class, label, status, owner, evidence and next step | `grok-dossier/OPEN_ISSUES_REGISTER.md` (generated), `open_issues_sweep.tsv`, `errata_status.tsv`, `alex_only.tsv`, `tools/make_open_issues.py` | MERGE_LOG |
| Versioned errata page and every `Corrects:` row | `docs/ERRATA.md` (generated) | MERGE_LOG |
| Docs index, verification guide, data dictionary, examples | `docs/index.md`, `docs/verification.md`, `docs/DATA_DICTIONARY.md`, `examples/README.md` | MERGE_LOG |
| Question issue form; gitleaks allowlist for the old false positive | `.github/ISSUE_TEMPLATE/question.yml`, `.gitleaks.toml` | MERGE_LOG |
| Hash lockfile and Python pin; Zenodo metadata (no deposit) | `requirements.lock`, `.python-version`, `.zenodo.json` | MERGE_LOG |
| CITATION.cff: ORCID, type, url, references; version 0.3.7 | `CITATION.cff` | MERGE_LOG |
| README: documentation/errata section and status line | `README.md` | MERGE_LOG |
| Register rows GR194–GR199; LC row N = 85 and Neon cross-check of rows 70–86 | `seats/grok-tsotchke-findings.tsv`, `grok-dossier/white-paper-build/lc_table.json`, `grok-dossier/tsotchke-lab/results/` | CHANGELOG |
| White paper edition 2.1 (keywords, MSC 2020, author block, figure/table and reference conventions, reproducibility appendix, errata to 2.0) | `grok-dossier/WHITE_PAPER.*`; edition 2.0 kept as `WHITE_PAPER_edition2.0.*` | CHANGELOG |

## Not fixed, and why

* **Other lanes' files** (handoffs, not edits): repo.yaml declarations via the audit driver (OI02), the redaction script (OI28), Astra's exports with the old decimal (OI03), the 0.480612 rounding (OI32), the OEIS licence lines (OI31), the errata residuals E07, E08, E10, E11, E19, E21, E22, E26, E27 (OI04–OI08), WAVE7's range (OI30).
* **Lean**: the 8 quarantined sorries, second kernels and Comparator (items 2, 7, 9); linters not run (item 5).
* **SAT**: `cake_lpr` not run (item 13).
* **Archival and identity**: OpenTimestamps, Zenodo DOI, SWHID, ORCID work link, GitHub release attestation (items 26, 28–31, 43) need the maintainer's accounts; see `grok-dossier/alex_only.tsv`.
* **Licence**: the README/LICENSE/CITATION disagreement and any move to CC-BY-4.0/Apache-2.0 are the maintainer's call (item 35, OI25).
* **Human review**: no outside reproduction or human review passes (items 10, 41, 42).
* **CI runner images** use `*-latest` labels (OI19).
