## Build Standard v1.2.0 audit

Structure **98.6%** · Completion **98.6%** · Core complete **97.0%** · pass 72, partial 0, fail 1, n/a 17, unknown 0

| Result | ID | Tier | Item | Detail |
|---|---|---|---|---|
| pass | A01 | core | README with a one-line purpose | matched in README.md |
| pass | A02 | recommended | Badge ribbon | matched in README.md |
| pass | A03 | core | Quickstart that works from a clean clone | matched in README.md |
| pass | A04 | core | Usage examples | matched in README.md |
| pass | A06 | core | LICENSE | found: LICENSE |
| pass | A07 | core | CHANGELOG | matched in CHANGELOG.md |
| pass | A08 | core | Semantic version, tags and a single version source | VERSION 0.14.0 matches CHANGELOG and CITATION |
| pass | A09 | core | Automated tests that pass | test files found |
| pass | A10 | core | Informational CI | workflow runs on push |
| pass | A11 | recommended | Releases | matched in .github/workflows/ci.yml |
| pass | A12 | core | .gitignore | found: .gitignore |
| pass | A13 | recommended | .gitattributes and .editorconfig | found: .gitattributes, .editorconfig |
| pass | A14 | recommended | CONTRIBUTING guide | found: CONTRIBUTING.md |
| pass | A15 | recommended | CODE_OF_CONDUCT | found: CODE_OF_CONDUCT.md |
| pass | A16 | core | SECURITY.md | found: SECURITY.md |
| pass | A17 | recommended | SUPPORT.md | found: SUPPORT.md |
| pass | A18 | recommended | Issue templates | issue forms present, no PR template |
| pass | A19 | core | About description and topics | declared done in repo.yaml |
| pass | A20 | recommended | docs/ folder | found: docs/architecture.md |
| pass | A21 | recommended | Architecture Decision Records | found: docs/adr/0001-the-d-flow-is-the-computational-laboratory.md |
| pass | A22 | advanced | CITATION.cff | found: CITATION.cff |
| pass | A23 | core | Clean history and correct identity | on main; author identities look real |
| fail | A24 | core | No secrets, build output or huge files committed | file over 5 MB: lab/affine_folner_suite/certs/order64/q64_z32_anti/z32_anti_ge12.lrat; declared done but not detected |
| pass | A25 | recommended | Cross-platform CI | matched in .github/workflows/ci.yml |
| pass | A26 | recommended | Social preview image | found: docs/media/social-preview.png |
| pass | A27 | advanced | Pages demo or docs site | matched in .github/workflows/pages.yml |
| pass | A29 | recommended | ROADMAP.md | found: ROADMAP.md |
| pass | A30 | recommended | Labels for the finding classes | matched in .github/labels.yml |
| pass | A31 | core | Task runner with one-word commands | found: justfile |
| pass | A32 | core | Agent entry points: AGENTS.md canonical, plus CLAUDE.md, GEMINI.md, Cursor rules, llms.txt | AGENTS.md canonical; pointers consistent; llms.txt present |
| pass | A33 | core | Environment and configuration documented | found: .env.example |
| pass | A35 | recommended | Data, migrations, backups and an offsite repo mirror | matched in docs/operations.md |
| pass | A39 | recommended | Third-party licensing and attribution | found: THIRD_PARTY_NOTICES.md |
| pass | A40 | core | AI components pinned, evaluated and budgeted | matched in docs/ai.md |
| pass | A42 | recommended | Maintenance status | matched in README.md |
| pass | A44 | recommended | FAQ and glossary | found: docs/faq.md, docs/glossary.md |
| pass | B01 | core | Reproducible build from a clean clone | matched in justfile |
| pass | B02 | core | Pinned toolchains and lockfiles | found exact dependency pins in requirements.lock and a .python-version pin |
| pass | B03 | core | Determinism checks | declared done in repo.yaml |
| pass | B04 | core | CLAIMS.md ledger | found: CLAIMS.md |
| pass | B05 | core | Falsifiable tests per claim | declared done in repo.yaml |
| pass | B06 | core | Negative tests | declared done in repo.yaml |
| pass | B07 | core | Regression test per fixed bug | declared done in repo.yaml |
| pass | B08 | recommended | Golden and snapshot tests | declared done in repo.yaml |
| pass | B10 | core | Property-based tests | evidence found in code or config |
| pass | B11 | recommended | Differential testing | declared done in repo.yaml |
| pass | B12 | recommended | Reference implementation as test oracle | declared done in repo.yaml |
| pass | B13 | recommended | Mutation testing | evidence found in code or config |
| pass | B14 | advanced | Metamorphic testing | declared done in repo.yaml |
| pass | B17 | recommended | Static analysis and linters, report-only | evidence found in code or config |
| pass | B18 | recommended | Strict type checking | evidence found in code or config |
| pass | B20 | advanced | Numeric and floating-point stability | declared done in repo.yaml |
| pass | B22 | advanced | Formal specification and proof | found: lean/ |
| pass | B23 | advanced | Design model checking | evidence found in code or config |
| pass | B24 | advanced | Verified implementation language | declared done in repo.yaml |
| pass | B25 | advanced | Bounded model checking of real code | evidence found in code or config |
| pass | B28 | core | Controls and multiple seeds | declared done in repo.yaml |
| pass | B29 | core | Significance testing | declared done in repo.yaml |
| pass | B30 | core | Effect sizes and confidence intervals | declared done in repo.yaml |
| pass | B31 | recommended | Multiple-comparison correction | declared done in repo.yaml |
| pass | B32 | advanced | Pre-registration of hypotheses | found: PREREGISTRATION.md |
| pass | B34 | core | AI hallucination and regression evals | found: evals/ |
| pass | B35 | recommended | Security scanning, report-only, with optional SBOM | matched in .github/workflows/ci.yml |
| pass | B36 | recommended | Threat model | found: docs/threat-model.md |
| pass | B37 | core | Release hashes and checksums | matched in .github/workflows/ci.yml |
| pass | B38 | recommended | Build provenance and attestations | matched in .github/workflows/ci.yml |
| pass | B39 | recommended | Data checksums and dataset versioning | found: data/MANIFEST.sha256 |
| pass | B40 | recommended | Audit trail | found: docs/run-log.md |
| pass | B41 | core | Limitations and real-vs-metaphor | limitations documented |
| pass | B42 | core | What would prove us wrong | matched in CLAIMS.md |
| pass | B43 | core | Replication protocol | found: REPLICATION.md |
| pass | B44 | advanced | Independent replication | matched in REPLICATION.md |
| pass | B45 | recommended | Peer and red-team review | found: docs/reviews/2026-11-30-redteam-mcode.md |
