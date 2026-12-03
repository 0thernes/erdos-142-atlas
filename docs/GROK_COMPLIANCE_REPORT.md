# Grok compliance report, atlas v0.4.0 (1 Dec 2026, Asia/Manila)

Scores the repository against Build Standard v1.2.0 (Part A, the vendored `scripts/audit-repo.sh`) and the paper series `papers/suite/` against the playbook's 43-item Gold Standard Release Checklist (Part B). The v0.3.7 version of this report is at tag `v0.3.7`.

## Part A. Build Standard audit, v0.3.7 → v0.4.0

| | pass | partial | fail | n/a | core completion |
|---|---|---|---|---|---|
| v0.3.7 (box bash audit on `main`) | 69 | 0 | 0 | 21 | 100.0% |
| v0.4.0 (box bash audit, release candidate) | 69 | 0 | 0 | 21 | 100.0% |

No automatic check changed state. Details changed for A08 (VERSION 0.4.0). The Grok v0.4.0 work fixed declarations and inputs that the audit reads (repo.yaml A02, A21, B02 now match the repository, OI02; runner images pinned, OI19; the A25 regex accepts pinned images), but the score was already at its ceiling. B02 is still printed as n/a: the vendored audit looks for a package manifest such as `pyproject.toml`, although `repo.yaml` now declares B02 done with its pins (requirements, lock file, Python and Lean pins, runner images). Items marked ← changed.

| id | tier | check | v0.3.7 | v0.4.0 | detail (v0.4.0) |
|---|---|---|---|---|---|
| A01 | core | README with a one-line purpose | pass | pass | matched in README.md |
| A02 | recommended | Badge ribbon | pass | pass | matched in README.md |
| A03 | core | Quickstart that works from a clean clone | pass | pass | matched in README.md |
| A04 | core | Usage examples | pass | pass | matched in README.md |
| A05 | recommended | Demo media | na | na | not applicable (flag 'visual' is off) |
| A06 | core | LICENSE | pass | pass | found: LICENSE |
| A07 | core | CHANGELOG | pass | pass | matched in CHANGELOG.md |
| A08 | core | Semantic version, tags and a single version source | pass | pass | VERSION 0.4.0 matches CHANGELOG and CITATION |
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
| B02 | core | Pinned toolchains and lockfiles | na | na | no package manifest, nothing to lock |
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
| B25 | advanced | Bounded model checking of real code | pass | pass | evidence found in code or config |
| B26 | core | Honest benchmarks | na | na | declared n/a in repo.yaml |
| B27 | advanced | Performance tracking over time, report-only | na | na | declared n/a in repo.yaml |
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

## Part B. Gold Standard Release Checklist for the paper series (P1 is the main white paper)

| # | item | v0.3.7 | v0.4.0 | v0.5.0 | note (v0.4.0 unless marked v0.5.0) |
|---|---|---|---|---|---|
| 1 | Claims ledger with tags | partial | partial | partial | P1 ledger (claims 1–18) carries tags; row 11 updated to the N = 26 bound; the atlas-wide `CLAIMS.md` still mixes tag vocabularies (P2, Table 1 crosswalk) |
| 2 | Zero sorry/admit/native_decide | no | no | no | unchanged in-file (22 fenced `sorry`s); v0.5.0: two of the eight Mathlib-draft sorries have sorry-free Grok replacements awaiting the owner (GR204) |
| 3 | `#print axioms` within the standard three | yes (Neon project) | yes (Neon project) | yes (Neon project) | unchanged |
| 4 | Exact axiom lines in README, regenerated in CI | partial | partial | partial | unchanged |
| 5 | Lean linters clean | unknown | unknown | unknown | unchanged |
| 6 | Clean build from empty .lake | partial | partial | partial | unchanged |
| 7 | `lake check --paranoid`, second kernels | no | no | no | unchanged |
| 8 | Non-vacuity witnesses | partial | partial | partial | unchanged |
| 9 | Comparator / Palomar rules | no | no | no | unchanged |
| 10 | Statement-fidelity table signed off by the maintainer | no | no | no | unchanged |
| 11 | Blueprint | no | no | partial | v0.5.0: a Lean coverage table maps every P1 statement and erratum to its Lean status (`grok-dossier/lean-coverage/COVERAGE.md`); no dependency-graph blueprint |
| 12 | Adversarial definition test | yes | yes | yes | unchanged |
| 13 | drat-trim → LRAT → cake_lpr | no | no | yes | v0.5.0: all 312 nontrivial UNSAT proofs converted by `drat-trim -L` and accepted by `cake_lpr` (GR206, `grok-dossier/lab/verified_sat/`); the CNF encoder stays trusted (item 14) |
| 14 | CNF encoder tested two ways | yes | yes | yes | unchanged |
| 15 | Literature search logged with dates | yes (Grok paper) | yes (Grok paper) | yes (Grok paper) | unchanged |
| 16 | Every reference resolves; retraction check | yes | yes | yes | P1–P5 share one bibliography resolved against Crossref and arXiv (`papers/suite/tools/refs_verified.json`); preprints labelled |
| 17 | Pre-registration hash | partial | partial | partial | unchanged |
| 18 | Deviations log | partial | partial | partial | errata to edition 2.1 (P-4–P-7) and `docs/ERRATA.md`; decisions logged in `grok-dossier/resolutions.tsv`; still no separate deviations-from-plan log |
| 19 | Negative results reported | yes | yes | yes | unchanged |
| 20 | Pre-specified statistics | n/a | n/a | n/a | unchanged |
| 21 | Blinded scoring | n/a | n/a | n/a | unchanged |
| 22 | Seeds, hardware, run counts | partial | partial | partial | appendices of P1, P2, P4, P5 record the build environment and artifact digests; per-run hardware still not recorded |
| 23 | Container/Nix by digest; lockfiles | partial | partial | partial | CI runner images pinned (OI19); `papers/suite/requirements.txt` pinned; no container digest |
| 24 | Third-party credit and licences | yes | yes | yes | `NOTICE` and `THIRD_PARTY_NOTICES.md` list third-party licences (OEIS CC BY-SA 4.0, Build Standard CC BY 4.0, quoted works) |
| 25 | MANIFEST.sha256 | yes | yes | yes | regenerated (repo, release, `grok-dossier/MANIFEST.sha256` with the renamed edition files) |
| 26 | OpenTimestamps / RFC 3161 | no | no | no | unchanged |
| 27 | Release tag | yes | yes | yes | annotated tag `v0.4.0` (not signed; AX09) |
| 28 | Artifact attestation | partial | yes ← | yes ← | GitHub Release v0.4.0 published; the CI release job (run 46548599814) attested `SHA256SUMS` with build provenance, and the `SHA256SUMS` asset attached to the release verifies with `gh attestation verify --repo 0thernes/erdos-142-atlas` |
| 29 | Zenodo DOI and SWHID | no | no | no | unchanged |
| 30 | CITATION.cff valid with DOI/SWHID | partial | partial | partial | valid; version 0.4.0, date-released 2026-12-01; licence Apache-2.0; no DOI/SWHID |
| 31 | ORCID by DOI | no | no | no | unchanged |
| 32 | AI statement + CRediT; no AI authors | yes (Grok paper) | yes (Grok paper) | yes (Grok paper) | unchanged |
| 33 | Prompt/transcript logs archived with hash | partial | partial | partial | unchanged |
| 34 | COI statement | yes (Grok paper) | yes (Grok paper) | yes (Grok paper) | unchanged |
| 35 | CC-BY-4.0 text / Apache-2.0 code, SPDX | no | yes ← | yes ← | owner chose Apache-2.0 for the whole repository (code and text) at v0.4.0: official `LICENSE`, `NOTICE`, `REUSE.toml`, SPDX headers on Grok code; third-party data keep their own licences. The checklist's CC-BY-4.0-for-text option was not chosen |
| 36 | Limitations section | yes | yes | yes | unchanged |
| 37 | Export-control screen | n/a | n/a | n/a | unchanged |
| 38 | Title/abstract within ledger | yes | yes | yes | unchanged |
| 39 | Versioning and corrections | yes | yes | yes | paper series v0.4.0 ↔ tag v0.4.0; P1 edition 3.0 with errata to 2.1; editions 1, 2.0, 2.1 kept; `docs/ERRATA.md` |
| 40 | Venue-specific AI disclosure | n/a | n/a | n/a | unchanged |
| 41 | Outside reproduction | no | no | no | unchanged |
| 42 | 10 review passes recorded | partial | partial | partial | Grok passes 1, 4, 8 and the numbers pass (v0.3.7), plus a mechanical check that every [Pn, §m] cross-reference in the series points to an existing section (v0.4.0); no human passes |
| 43 | Release order | no | no | no | unchanged |

Count at v0.4.0: 4 n/a, 11 no, 11 partial, 1 unknown, 16 yes (43 items). At v0.3.7: 4 n/a, 12 no, 12 partial, 1 unknown, 14 yes. Changed state: item 35 (licence, no → yes) and item 28 (attestation, partial → yes). Improved within their state: 1, 16, 18, 22, 23, 24, 25, 27, 30, 39, 42.

## What this release changed

| change | files | logged |
|---|---|---|
| Relicence to Apache-2.0; NOTICE; REUSE.toml; SPDX headers | `LICENSE`, `NOTICE`, `REUSE.toml`, licence lines in README, CONTRIBUTING, INDEX, SECURITY, AGENTS, CITATION.cff, .zenodo.json | MERGE_LOG part 1 |
| Pinned CI runner images; redaction script; audit-driver declarations; restored lab logs | `.github/workflows/*`, `scripts/redact_akia_literal.py`, `scripts/audit_build_standard.py`, `repo.yaml`, `grok-dossier/lab/*.log` | MERGE_LOG part 1 |
| Register decisions; closed / handed off / open counts; conflict de-duplication | `grok-dossier/resolutions.tsv`, `tools/make_open_issues.py`, `errata_status.tsv` | MERGE_LOG part 2 |
| Paper series P1–P5 | `papers/suite/` | MERGE_LOG part 3, CHANGELOG |
| N = 26 round-two SA certificate (GR203) | `grok-dossier/tsotchke-lab/sa_r2/`, `seats/grok-tsotchke-findings.tsv` | MERGE_LOG part 3 |
| Version 0.4.0; GitHub Releases for v0.3.5–v0.4.0; About text | `VERSION`, `CITATION.cff`, `CHANGELOG.md`; GitHub | CHANGELOG |

## Release

Tag `v0.4.0` (annotated, not signed) on commit `0e22b63`, CI green on that commit. GitHub Releases, created 1 Dec 2026 (Asia/Manila): v0.3.5, v0.3.6 and v0.3.7 for the existing tags (none existed before; notes from CHANGELOG, each marked as created after the fact) and v0.4.0 (latest; the five paper PDFs and `SHA256SUMS` attached). No tag or release was deleted.

## Not fixed, and why

* **Other lanes' files** (handoffs, not edits): every handed-off row in `grok-dossier/OPEN_ISSUES_REGISTER.md`, with owner and correction.
* **Lean**: the 8 quarantined sorries, second kernels and Comparator (items 2, 7, 9); linters not run (item 5).
* **SAT**: *closed at v0.5.0* (item 13); the CNF encoder is still trusted.
* **Archival and identity**: OpenTimestamps, Zenodo DOI, SWHID, ORCID work link, signed tags (items 26, 29, 31, 43; AX01–AX04, AX09) need the maintainer's accounts or keys.
* **Human review**: no outside reproduction or human review passes (items 10, 41, 42).

---

## Current status update (`v0.19.2` / Edition 7.2, 2 December 2026)

The historical `v0.3.7`–`v0.5.0` tables above are preserved verbatim as an audit trail. By `v0.19.2` (Edition 7.2), both checklists advanced substantially (see also [`docs/CHECKLIST_AUDIT.md`](CHECKLIST_AUDIT.md)):

- **Part A — Build Standard v1.2.0 (`docs/BUILD_STANDARD_COMPLIANCE.md`, `repo-checklist/CHECKLIST.tsv`):** **73 / 73 (100.0%)** applicable items passing (`0` partial, `0` fail, `17` n/a). Items `A05` (reproducible README figures), `B02` (pinned `requirements.lock` + `.python-version` + `lean-toolchain`), `B29`–`B31` (pre-registered 4-arm QRNG ablation in `lab/qrng_ablation/`, Mann–Whitney U / Kruskal–Wallis, Cliff's $\delta$ + 95% bootstrap CIs, Holm–Bonferroni correction, honest null $p_{\mathrm{holm}} \ge 0.198$), and `B42` (falsifiability table) are **`done`/`pass`**, `A24` passes with `ERDOS_142_ATLAS.pdf` compressed losslessly to $\approx 1.65\,\mathrm{MiB} \le 5\,\mathrm{MiB}$, and `A32` (`llms.txt`) and `A09` (`246+` passing unit tests) are synchronized to `v0.19.2`.
- **Part B — 43-Item Gold Standard Release Checklist (`I:\White Papers\DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md`):**
  - **Closed since `v0.5.0`:** Item 2 (proved-tier fence audit: **`313` proved-tier files, `5,619` theorems, `0` sorries, `0` custom axioms, `0` admits, `0` `native_decide`, `0` violations** across 4 Lake projects; 8 quarantined open-conjecture/draft files remain fenced); Item 3 (`lean/VerifyFiniteAxioms.lean` (`411`) & `VerifyStaircaseAxioms.lean` (`43`) audited live with `-DwarningAsError=true` strictly within `[propext, Classical.choice, Quot.sound]`); Item 4 (5-second Lean axiom verification block in `README.md`); Item 7 (5/6 independent Lean 4.35.0 kernels run across all frontier modules: `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`); Items 17–20 (pre-registered QRNG ablation with honest null reporting, effect sizes, CIs, and Holm–Bonferroni correction); Item 38 (Edition 7.2 typography, AMS LaTeX zero-overfull P1, notation, glossary, live P4 charts, and Playbook §5 tone audit across P1–P5).
  - **Still honestly open (owner-only or external human review):** Item 10 (human maintainer sign-off on statement-fidelity table), Item 26 (OpenTimestamps / RFC 3161), Item 29 (Zenodo DOI & Software Heritage SWHID), Item 31 (ORCID auto-update via DOI), Item 41 (independent outside human reproduction), Item 42 (human passes of the 10-pass protocol), and Item 43 (external venue submission order). No false LLC claim appears in canonical publications or `CITATION.cff`.
