## Build Standard v1.2.0 audit

Structure **45.8%** · Completion **45.8%** · Core complete **53.1%** · pass 33, partial 0, fail 39, n/a 18, unknown 0

| Result | ID | Tier | Item | Detail |
|---|---|---|---|---|
| pass | A01 | core | README with a one-line purpose | matched in README.md |
| fail | A02 | recommended | Badge ribbon | no match for /(shields\.io\|badge\.svg)/ in README.md |
| pass | A03 | core | Quickstart that works from a clean clone | matched in README.md |
| fail | A04 | core | Usage examples | no match for /^#+ .*(usage\|examples)/ in README.md |
| pass | A06 | core | LICENSE | found: LICENSE |
| pass | A07 | core | CHANGELOG | matched in CHANGELOG.md |
| pass | A08 | core | Semantic version, tags and a single version source | VERSION 0.1.0 matches CHANGELOG and CITATION |
| pass | A09 | core | Automated tests that pass | test files found |
| pass | A10 | core | Informational CI | workflow runs on push |
| fail | A11 | recommended | Releases | no match for /tags:/ in .github/workflows/*.y*ml |
| pass | A12 | core | .gitignore | found: .gitignore |
| pass | A13 | recommended | .gitattributes and .editorconfig | found: .gitattributes, .editorconfig |
| pass | A14 | recommended | CONTRIBUTING guide | found: CONTRIBUTING.md |
| pass | A15 | recommended | CODE_OF_CONDUCT | found: CODE_OF_CONDUCT.md |
| pass | A16 | core | SECURITY.md | found: SECURITY.md |
| pass | A17 | recommended | SUPPORT.md | found: SUPPORT.md |
| pass | A18 | recommended | Issue templates | issue forms present, no PR template |
| fail | A19 | core | About description and topics | declared todo in repo.yaml |
| pass | A20 | recommended | docs/ folder | found: docs/architecture.md |
| fail | A21 | recommended | Architecture Decision Records | missing: docs/adr/0*.md\|docs/decisions/0*.md |
| pass | A22 | advanced | CITATION.cff | found: CITATION.cff |
| pass | A23 | core | Clean history and correct identity | on main; author identities look real |
| pass | A24 | core | No secrets, build output or huge files committed | no big files, build output, .env or obvious secrets |
| fail | A25 | recommended | Cross-platform CI | no match for /(windows-latest\|macos-latest)/ in .github/workflows/*.y*ml |
| fail | A26 | recommended | Social preview image | missing: docs/media/social-preview.*\|.github/social-preview.* |
| fail | A27 | advanced | Pages demo or docs site | no match for /deploy-pages/ in .github/workflows/*.y*ml |
| pass | A29 | recommended | ROADMAP.md | found: ROADMAP.md |
| fail | A30 | recommended | Labels for the finding classes | no match for /^blindspot\|name: *blindspot/ in .github/labels.* |
| pass | A31 | core | Task runner with one-word commands | found: justfile |
| pass | A32 | core | Agent entry points: AGENTS.md canonical, plus CLAUDE.md, GEMINI.md, Cursor rules, llms.txt | AGENTS.md canonical; pointers consistent; llms.txt present |
| fail | A33 | core | Environment and configuration documented | missing: .env.example\|docs/configuration.md |
| fail | A35 | recommended | Data, migrations, backups and an offsite repo mirror | no match for /(mirror\|bundle)/ in docs/operations.md |
| fail | A39 | recommended | Third-party licensing and attribution | missing: THIRD_PARTY_NOTICES*\|NOTICE\|NOTICE.md |
| fail | A40 | core | AI components pinned, evaluated and budgeted | no match for /budget/ in docs/ai.md |
| pass | A42 | recommended | Maintenance status | matched in README.md |
| fail | A44 | recommended | FAQ and glossary | missing: docs/faq.md |
| fail | B01 | core | Reproducible build from a clean clone | no match for /^reproduce/ in justfile; declared done but not detected |
| fail | B03 | core | Determinism checks | declared todo in repo.yaml |
| fail | B04 | core | CLAIMS.md ledger | missing: CLAIMS.md; declared done but not detected |
| pass | B05 | core | Falsifiable tests per claim | declared done in repo.yaml |
| pass | B06 | core | Negative tests | declared done in repo.yaml |
| pass | B07 | core | Regression test per fixed bug | declared done in repo.yaml |
| fail | B08 | recommended | Golden and snapshot tests | declared todo in repo.yaml |
| pass | B10 | core | Property-based tests | evidence found in code or config |
| fail | B11 | recommended | Differential testing | declared todo in repo.yaml |
| fail | B12 | recommended | Reference implementation as test oracle | declared todo in repo.yaml |
| pass | B13 | recommended | Mutation testing | evidence found in code or config |
| fail | B14 | advanced | Metamorphic testing | declared todo in repo.yaml |
| pass | B17 | recommended | Static analysis and linters, report-only | evidence found in code or config |
| pass | B18 | recommended | Strict type checking | evidence found in code or config |
| fail | B20 | advanced | Numeric and floating-point stability | declared todo in repo.yaml |
| pass | B22 | advanced | Formal specification and proof | found: lean/ |
| pass | B23 | advanced | Design model checking | evidence found in code or config |
| fail | B24 | advanced | Verified implementation language | declared todo in repo.yaml |
| pass | B25 | advanced | Bounded model checking of real code | evidence found in code or config |
| fail | B28 | core | Controls and multiple seeds | declared todo in repo.yaml |
| fail | B29 | core | Significance testing | declared todo in repo.yaml |
| fail | B30 | core | Effect sizes and confidence intervals | declared todo in repo.yaml |
| fail | B31 | recommended | Multiple-comparison correction | declared todo in repo.yaml |
| fail | B32 | advanced | Pre-registration of hypotheses | missing: PREREGISTRATION.md\|docs/preregistration.md |
| fail | B34 | core | AI hallucination and regression evals | missing directory: evals |
| pass | B35 | recommended | Security scanning, report-only, with optional SBOM | matched in .github/workflows/ci.yml |
| fail | B36 | recommended | Threat model | missing: docs/threat-model.md\|THREAT_MODEL.md |
| fail | B37 | core | Release hashes and checksums | no match for /SHA256SUMS/ in .github/workflows/*.y*ml |
| fail | B38 | recommended | Build provenance and attestations | no match for /attest-build-provenance/ in .github/workflows/*.y*ml |
| fail | B39 | recommended | Data checksums and dataset versioning | missing: data/MANIFEST.sha256\|data/manifest.sha256 |
| fail | B40 | recommended | Audit trail | missing: docs/run-log.md\|runs |
| fail | B41 | core | Limitations and real-vs-metaphor | no LIMITATIONS.md or README Limitations section; declared done but not detected |
| fail | B42 | core | What would prove us wrong | no match for /(refut\|falsif\|prove us wrong\|proves us wrong)/ in CLAIMS.md |
| fail | B43 | core | Replication protocol | missing: REPLICATION.md; declared done but not detected |
| fail | B44 | advanced | Independent replication | no match for /^\\| *[0-9]{4}-/ in REPLICATION.md |
| fail | B45 | recommended | Peer and red-team review | missing: docs/reviews/*.md |
## Build Standard v1.2.0 audit

Structure **80.6%** · Completion **80.6%** · Core complete **84.4%** · pass 58, partial 0, fail 14, n/a 18, unknown 0

| Result | ID | Tier | Item | Detail |
|---|---|---|---|---|
| pass | A01 | core | README with a one-line purpose | matched in README.md |
| pass | A02 | recommended | Badge ribbon | matched in README.md |
| pass | A03 | core | Quickstart that works from a clean clone | matched in README.md |
| pass | A04 | core | Usage examples | matched in README.md |
| pass | A06 | core | LICENSE | found: LICENSE |
| pass | A07 | core | CHANGELOG | matched in CHANGELOG.md |
| pass | A08 | core | Semantic version, tags and a single version source | VERSION 0.1.0 matches CHANGELOG and CITATION |
| pass | A09 | core | Automated tests that pass | test files found |
| pass | A10 | core | Informational CI | workflow runs on push |
| fail | A11 | recommended | Releases | no match for /tags:/ in .github/workflows/*.y*ml |
| pass | A12 | core | .gitignore | found: .gitignore |
| pass | A13 | recommended | .gitattributes and .editorconfig | found: .gitattributes, .editorconfig |
| pass | A14 | recommended | CONTRIBUTING guide | found: CONTRIBUTING.md |
| pass | A15 | recommended | CODE_OF_CONDUCT | found: CODE_OF_CONDUCT.md |
| pass | A16 | core | SECURITY.md | found: SECURITY.md |
| pass | A17 | recommended | SUPPORT.md | found: SUPPORT.md |
| pass | A18 | recommended | Issue templates | issue forms present, no PR template |
| fail | A19 | core | About description and topics | declared todo in repo.yaml |
| pass | A20 | recommended | docs/ folder | found: docs/architecture.md |
| pass | A21 | recommended | Architecture Decision Records | found: docs/adr/0001-the-d-flow-is-the-computational-laboratory.md |
| pass | A22 | advanced | CITATION.cff | found: CITATION.cff |
| pass | A23 | core | Clean history and correct identity | on main; author identities look real |
| pass | A24 | core | No secrets, build output or huge files committed | no big files, build output, .env or obvious secrets |
| pass | A25 | recommended | Cross-platform CI | matched in .github/workflows/ci.yml |
| fail | A26 | recommended | Social preview image | missing: docs/media/social-preview.*\|.github/social-preview.* |
| pass | A27 | advanced | Pages demo or docs site | matched in .github/workflows/ci.yml |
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
| fail | B03 | core | Determinism checks | declared todo in repo.yaml |
| pass | B04 | core | CLAIMS.md ledger | found: CLAIMS.md |
| pass | B05 | core | Falsifiable tests per claim | declared done in repo.yaml |
| pass | B06 | core | Negative tests | declared done in repo.yaml |
| pass | B07 | core | Regression test per fixed bug | declared done in repo.yaml |
| fail | B08 | recommended | Golden and snapshot tests | declared todo in repo.yaml |
| pass | B10 | core | Property-based tests | evidence found in code or config |
| fail | B11 | recommended | Differential testing | declared todo in repo.yaml |
| fail | B12 | recommended | Reference implementation as test oracle | declared todo in repo.yaml |
| pass | B13 | recommended | Mutation testing | evidence found in code or config |
| fail | B14 | advanced | Metamorphic testing | declared todo in repo.yaml |
| pass | B17 | recommended | Static analysis and linters, report-only | evidence found in code or config |
| pass | B18 | recommended | Strict type checking | evidence found in code or config |
| fail | B20 | advanced | Numeric and floating-point stability | declared todo in repo.yaml |
| pass | B22 | advanced | Formal specification and proof | found: lean/ |
| pass | B23 | advanced | Design model checking | evidence found in code or config |
| fail | B24 | advanced | Verified implementation language | declared todo in repo.yaml |
| pass | B25 | advanced | Bounded model checking of real code | evidence found in code or config |
| fail | B28 | core | Controls and multiple seeds | declared todo in repo.yaml |
| fail | B29 | core | Significance testing | declared todo in repo.yaml |
| fail | B30 | core | Effect sizes and confidence intervals | declared todo in repo.yaml |
| fail | B31 | recommended | Multiple-comparison correction | declared todo in repo.yaml |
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
## Build Standard v1.2.0 audit

Structure **80.6%** · Completion **80.6%** · Core complete **84.4%** · pass 58, partial 0, fail 14, n/a 18, unknown 0

| Result | ID | Tier | Item | Detail |
|---|---|---|---|---|
| pass | A01 | core | README with a one-line purpose | matched in README.md |
| pass | A02 | recommended | Badge ribbon | matched in README.md |
| pass | A03 | core | Quickstart that works from a clean clone | matched in README.md |
| pass | A04 | core | Usage examples | matched in README.md |
| pass | A06 | core | LICENSE | found: LICENSE |
| pass | A07 | core | CHANGELOG | matched in CHANGELOG.md |
| pass | A08 | core | Semantic version, tags and a single version source | VERSION 0.1.0 matches CHANGELOG and CITATION |
| pass | A09 | core | Automated tests that pass | test files found |
| pass | A10 | core | Informational CI | workflow runs on push |
| fail | A11 | recommended | Releases | no match for /tags:/ in .github/workflows/*.y*ml |
| pass | A12 | core | .gitignore | found: .gitignore |
| pass | A13 | recommended | .gitattributes and .editorconfig | found: .gitattributes, .editorconfig |
| pass | A14 | recommended | CONTRIBUTING guide | found: CONTRIBUTING.md |
| pass | A15 | recommended | CODE_OF_CONDUCT | found: CODE_OF_CONDUCT.md |
| pass | A16 | core | SECURITY.md | found: SECURITY.md |
| pass | A17 | recommended | SUPPORT.md | found: SUPPORT.md |
| pass | A18 | recommended | Issue templates | issue forms present, no PR template |
| fail | A19 | core | About description and topics | declared todo in repo.yaml |
| pass | A20 | recommended | docs/ folder | found: docs/architecture.md |
| pass | A21 | recommended | Architecture Decision Records | found: docs/adr/0001-the-d-flow-is-the-computational-laboratory.md |
| pass | A22 | advanced | CITATION.cff | found: CITATION.cff |
| pass | A23 | core | Clean history and correct identity | on main; author identities look real |
| pass | A24 | core | No secrets, build output or huge files committed | no big files, build output, .env or obvious secrets |
| pass | A25 | recommended | Cross-platform CI | matched in .github/workflows/ci.yml |
| fail | A26 | recommended | Social preview image | missing: docs/media/social-preview.*\|.github/social-preview.* |
| pass | A27 | advanced | Pages demo or docs site | matched in .github/workflows/ci.yml |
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
| fail | B03 | core | Determinism checks | declared todo in repo.yaml |
| pass | B04 | core | CLAIMS.md ledger | found: CLAIMS.md |
| pass | B05 | core | Falsifiable tests per claim | declared done in repo.yaml |
| pass | B06 | core | Negative tests | declared done in repo.yaml |
| pass | B07 | core | Regression test per fixed bug | declared done in repo.yaml |
| fail | B08 | recommended | Golden and snapshot tests | declared todo in repo.yaml |
| pass | B10 | core | Property-based tests | evidence found in code or config |
| fail | B11 | recommended | Differential testing | declared todo in repo.yaml |
| fail | B12 | recommended | Reference implementation as test oracle | declared todo in repo.yaml |
| pass | B13 | recommended | Mutation testing | evidence found in code or config |
| fail | B14 | advanced | Metamorphic testing | declared todo in repo.yaml |
| pass | B17 | recommended | Static analysis and linters, report-only | evidence found in code or config |
| pass | B18 | recommended | Strict type checking | evidence found in code or config |
| fail | B20 | advanced | Numeric and floating-point stability | declared todo in repo.yaml |
| pass | B22 | advanced | Formal specification and proof | found: lean/ |
| pass | B23 | advanced | Design model checking | evidence found in code or config |
| fail | B24 | advanced | Verified implementation language | declared todo in repo.yaml |
| pass | B25 | advanced | Bounded model checking of real code | evidence found in code or config |
| fail | B28 | core | Controls and multiple seeds | declared todo in repo.yaml |
| fail | B29 | core | Significance testing | declared todo in repo.yaml |
| fail | B30 | core | Effect sizes and confidence intervals | declared todo in repo.yaml |
| fail | B31 | recommended | Multiple-comparison correction | declared todo in repo.yaml |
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
## Build Standard v1.2.0 audit

Structure **80.6%** · Completion **80.6%** · Core complete **84.4%** · pass 58, partial 0, fail 14, n/a 18, unknown 0

| Result | ID | Tier | Item | Detail |
|---|---|---|---|---|
| pass | A01 | core | README with a one-line purpose | matched in README.md |
| pass | A02 | recommended | Badge ribbon | matched in README.md |
| pass | A03 | core | Quickstart that works from a clean clone | matched in README.md |
| pass | A04 | core | Usage examples | matched in README.md |
| pass | A06 | core | LICENSE | found: LICENSE |
| pass | A07 | core | CHANGELOG | matched in CHANGELOG.md |
| pass | A08 | core | Semantic version, tags and a single version source | VERSION 0.1.0 matches CHANGELOG and CITATION |
| pass | A09 | core | Automated tests that pass | test files found |
| pass | A10 | core | Informational CI | workflow runs on push |
| fail | A11 | recommended | Releases | no match for /tags:/ in .github/workflows/*.y*ml |
| pass | A12 | core | .gitignore | found: .gitignore |
| pass | A13 | recommended | .gitattributes and .editorconfig | found: .gitattributes, .editorconfig |
| pass | A14 | recommended | CONTRIBUTING guide | found: CONTRIBUTING.md |
| pass | A15 | recommended | CODE_OF_CONDUCT | found: CODE_OF_CONDUCT.md |
| pass | A16 | core | SECURITY.md | found: SECURITY.md |
| pass | A17 | recommended | SUPPORT.md | found: SUPPORT.md |
| pass | A18 | recommended | Issue templates | issue forms present, no PR template |
| fail | A19 | core | About description and topics | declared todo in repo.yaml |
| pass | A20 | recommended | docs/ folder | found: docs/architecture.md |
| pass | A21 | recommended | Architecture Decision Records | found: docs/adr/0001-the-d-flow-is-the-computational-laboratory.md |
| pass | A22 | advanced | CITATION.cff | found: CITATION.cff |
| pass | A23 | core | Clean history and correct identity | on main; author identities look real |
| pass | A24 | core | No secrets, build output or huge files committed | no big files, build output, .env or obvious secrets |
| pass | A25 | recommended | Cross-platform CI | matched in .github/workflows/ci.yml |
| fail | A26 | recommended | Social preview image | missing: docs/media/social-preview.*\|.github/social-preview.* |
| pass | A27 | advanced | Pages demo or docs site | matched in .github/workflows/ci.yml |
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
| fail | B03 | core | Determinism checks | declared todo in repo.yaml |
| pass | B04 | core | CLAIMS.md ledger | found: CLAIMS.md |
| pass | B05 | core | Falsifiable tests per claim | declared done in repo.yaml |
| pass | B06 | core | Negative tests | declared done in repo.yaml |
| pass | B07 | core | Regression test per fixed bug | declared done in repo.yaml |
| fail | B08 | recommended | Golden and snapshot tests | declared todo in repo.yaml |
| pass | B10 | core | Property-based tests | evidence found in code or config |
| fail | B11 | recommended | Differential testing | declared todo in repo.yaml |
| fail | B12 | recommended | Reference implementation as test oracle | declared todo in repo.yaml |
| pass | B13 | recommended | Mutation testing | evidence found in code or config |
| fail | B14 | advanced | Metamorphic testing | declared todo in repo.yaml |
| pass | B17 | recommended | Static analysis and linters, report-only | evidence found in code or config |
| pass | B18 | recommended | Strict type checking | evidence found in code or config |
| fail | B20 | advanced | Numeric and floating-point stability | declared todo in repo.yaml |
| pass | B22 | advanced | Formal specification and proof | found: lean/ |
| pass | B23 | advanced | Design model checking | evidence found in code or config |
| fail | B24 | advanced | Verified implementation language | declared todo in repo.yaml |
| pass | B25 | advanced | Bounded model checking of real code | evidence found in code or config |
| fail | B28 | core | Controls and multiple seeds | declared todo in repo.yaml |
| fail | B29 | core | Significance testing | declared todo in repo.yaml |
| fail | B30 | core | Effect sizes and confidence intervals | declared todo in repo.yaml |
| fail | B31 | recommended | Multiple-comparison correction | declared todo in repo.yaml |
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
## Build Standard v1.2.0 audit

Structure **100.0%** · Completion **97.1%** · Core complete **96.7%** · pass 67, partial 2, fail 0, n/a 21, unknown 0

| Result | ID | Tier | Item | Detail |
|---|---|---|---|---|
| pass | A01 | core | README with a one-line purpose | matched in README.md |
| pass | A02 | recommended | Badge ribbon | matched in README.md |
| pass | A03 | core | Quickstart that works from a clean clone | matched in README.md |
| pass | A04 | core | Usage examples | matched in README.md |
| pass | A06 | core | LICENSE | found: LICENSE |
| pass | A07 | core | CHANGELOG | matched in CHANGELOG.md |
| pass | A08 | core | Semantic version, tags and a single version source | VERSION 0.1.0 matches CHANGELOG and CITATION |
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
| pass | A24 | core | No secrets, build output or huge files committed | no big files, build output, .env or obvious secrets |
| pass | A25 | recommended | Cross-platform CI | matched in .github/workflows/ci.yml |
| pass | A26 | recommended | Social preview image | found: docs/media/social-preview.png |
| pass | A27 | advanced | Pages demo or docs site | matched in .github/workflows/ci.yml |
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
| partial | B24 | advanced | Verified implementation language | declared partial in repo.yaml |
| pass | B25 | advanced | Bounded model checking of real code | evidence found in code or config |
| partial | B28 | core | Controls and multiple seeds | declared partial in repo.yaml |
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
