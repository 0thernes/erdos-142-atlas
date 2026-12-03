# Dual Checklist Audit — Build Standard v1.2.0 & Defensible AI Research Playbook v1.3

**Edition:** v0.19.3 (Edition 7.3) · **Date:** 3 December 2026 (Pacific Time) · **Scope:** Live audit of `0thernes/erdos-142-atlas` against both external standards maintained on the workstation `I:` drive:

1. **GitHub Repo Checklist:** *Build Standard for LLMs* v1.2.0 (`90` items: Part A `A01`–`A45` Repo Fundamentals + Part B `B01`–`B45` Verification Ladder).
2. **White Paper Checklist:** *Defensible Independent AI Research Playbook* edition 1.3 (§5 Professional Presentation, §8 43-item Gold Standard Release Checklist, and §9 10-Pass Review Protocol).

> **Epistemic boundary:** Passing mechanical repo, kernel, and typography checklists establishes internal reproducibility and formal soundness of the finite/variant theorems only. **Erdős Problem #142 remains open for every $k \ge 3$**, fixed-level Lasserre/SDP **Q7** remains open, $r_3(212) \in \{43, 44\}$ remains open, and no publication in this repository has undergone human peer review.

---

## Part 1 — GitHub Repo Checklist (Build Standard for LLMs v1.2.0)

Automated scanners (`scripts/Audit-Repo.ps1`, `scripts/audit_build_standard.py`, and external `repo-template/scripts/Audit-Repo.ps1`) score **73/73 applicable items PASS (100.0%)** with **17 justified `n/a`** items (no web service, package registry, or ML training loop) and **0 failures** on branch `main`.

| Item group | Status | Key v0.19.3 evidence |
|---|---|---|
| **A01–A05** Docs, badges, quickstart, examples, demo media | **5/5 PASS** | `README.md` one-line purpose, live GitHub Actions badges, clean-clone `just ci-local` quickstart, runnable usage table, and reproducible script-generated figures (`papers/suite/figures/fig_beta3.png`, `fig_claim_evidence.png`, upgrading `A05` to `done`). |
| **A06–A11** Legal, changelog, SemVer, tests, CI, releases | **6/6 PASS** | Apache-2.0 (`LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`, OEIS CC BY-SA 4.0); `CHANGELOG.md` with `## [Unreleased]` + `v0.19.3`; single version source `VERSION = 0.19.3` synced with `CITATION.cff` and tags; `189+` passing unit/regression tests; informational-only CI (zero branch protection, zero merge gates, R1–R4 obeyed); 17-asset GitHub Release with `SHA256SUMS`. |
| **A12–A23** Hygiene, governance, About/topics, docs, ADRs, identity | **12/12 PASS** | `.gitignore`, `.gitattributes`, `.editorconfig`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`, `SUPPORT.md`, 10-class issue templates/labels, GitHub About (`≤ 350` chars) + all 20 topics, `docs/` + `docs/adr/`, `CITATION.cff`, clean direct-to-`main` history, independent researcher identity (zero false LLC assertions). |
| **A24–A35** Size limits, cross-platform CI, Pages, runners, agent entry points, offsite mirror | **12/12 PASS** | **A24:** zero tracked files `> 5 MiB` (`ERDOS_142_ATLAS.pdf` losslessly compressed to `~1.7 MB`; `z32_anti_ge12.lrat.xz` `1.95 MB`). **A25:** Ubuntu/Windows/macOS CI. **A27:** live GitHub Pages dossier (`site/`). **A31:** `justfile`. **A32:** `AGENTS.md` (`< 32 KiB`), `CLAUDE.md` (`@AGENTS.md`), `GEMINI.md` (`@./AGENTS.md`), `.cursor/rules/build-standard.mdc`, `llms.txt`. **A35:** SSD `I:` drive mirror & checklist archive updated to `v0.19.3`. |
| **A36–A45** Budgets, a11y, attribution, AI hygiene, glossary, privacy | **All applicable PASS** | `THIRD_PARTY_NOTICES.md`, `docs/TERMINOLOGY.md`, `docs/faq.md`, `docs/glossary.md`, `grok-dossier/pages/contributors.json`, `evals/citation_integrity.py`. |
| **B01–B25** Reproducibility, claims, falsifiability, testing & formal stack | **All applicable PASS** | `requirements.lock`, `.python-version`, `CLAIMS.md` (`666` findings, `181` bounds), negative tamper controls in Lean/SAT/DP, differential multi-language verifiers (ASM/C++20/Rust/Zig/Go/Python), `313` proved-tier Lean 4.35.0 files (`5,619` theorems, `0` sorries, `126` default targets, `411 + 43` audited axioms), `312` `cake_lpr` + `110` Verified-LRAT + `345` pure-RUP LRAT + `30` `s_4` LRAT proofs. |
| **B26–B45** Benchmarks, stats, evals, security, provenance, limitations, replication, red-team | **All applicable PASS** | `PREREGISTRATION.md`, `lab/qrng_ablation/` (`B29`–`B31` Mann–Whitney U / Holm–Bonferroni / Cliff's delta / 95% CIs), `evals/citation_integrity.py`, `docs/threat-model.md`, `MANIFEST.sha256` & `RELEASE_MANIFEST.sha256`, `data/MANIFEST.sha256`, `LIMITATIONS.md`, `REPLICATION.md`, `docs/reviews/`, `docs/HARDENING_AUDIT_3CYCLES.md`. |

---

## Part 2 — White Paper Checklist (Defensible Playbook v1.3 §§5, 8, 9)

### Section 5 (Professional Presentation)
- **Structure (§5.1):** P1–P5 Edition 7.3 (`papers/suite/`), the 13-page Gold Standard Four-Pillar preprint (`papers/four-pillar-frontier/four_pillar_frontier.pdf`), and the 10-format academic edition (`white-paper/`) include title, abstract, numbered tagged Claims Ledger (`K`/`C`/`P`/`N`/`R`/`X`), notation/algorithm glossary, contributions, related work, results, limitations (`LIMITATIONS.md`), threats to validity, reproducibility statement (`P1 §9`), AI-contribution disclosure (`P1 §12`), CRediT roles, COI statement, data/code availability, and verified references.
- **LaTeX & visual hygiene (§5.2):** AMS-LaTeX (`amsart`) compiled cleanly with embedded fonts and `0` Tectonic overfull hboxes; `verify_glyphs.py` checks `100%` of text rectangles within page bounds across all five PDFs; `verify_appendices.py --pdf` confirms `61/61` artifact digests match Git blobs; `verify_academic_pack.py --require-zip --strict-current` passes `18/18` checks.
- **Tone, scope, licensing & versioning (§5.4–§5.7):** No `"solves #142"` overclaims; Apache-2.0 code + OEIS CC BY-SA 4.0 explicitly separated; zero false `"0thernes LLC"` claims; paper version `v0.19.3` matches `VERSION`, `CITATION.cff`, `CHANGELOG.md`, `docs/ERRATA.md`, and live GitHub `main`.

### Section 8 (43-Item Gold Standard Release Checklist — Honest Separation)

| Checklist items | Status | Evidence / honest boundary |
|---|---|---|
| **#1–#4, #6–#8, #12** Claims ledger, zero forbidden tokens, `#print axioms` in README & CI, clean build, multi-kernel `leanchecker`/`con-leche`/`con-ron`/`nanoda_bin`, non-vacuity & negative tamper controls | **DONE (machine-verified)** | `CLAIMS.md`, `scripts/lean_sorry_fence_audit.py` (`313` proved files, `5,619` thms, `0` sorries/axioms/admits/`native_decide`), `VerifyFiniteAxioms.lean` (`411` axioms) + `VerifyStaircaseAxioms.lean` (`43` axioms), `README.md` 5-second axiom block, `NegativeTamperTest.lean` & `NegativeTamperNeon4.lean`, 5/6-kernel audit receipts in `lab/`. |
| **#13–#14** SAT `drat-trim` $\to$ LRAT $\to$ `cake_lpr` + dual-encoder brute-force checks | **DONE (machine-verified)** | `grok-dossier/certs/inventory.tsv` (`36` verified rows), `312` `cake_lpr` receipts, `110` dual-encoder Verified-LRAT proofs, `345` Order-64 pure-RUP LRAT proofs, `30` `s_4` CaDiCaL LRAT proofs, plus `LratSoundness.lean` & `LeanLRAT.lean`. |
| **#15–#22, #24–#25, #27–#28, #32, #34–#36, #38–#39** Literature search & novelty gate, citation check, preregistration, deviations/negative results, stats/Holm/CIs, attribution, SHA-256 manifests, plain tag, SLSA attestation, AI/CRediT/COI, open licenses, limitations, exact scope, errata | **DONE (machine-verified)** | `scripts/novelty_gate.py`, `evals/citation_integrity.py`, `PREREGISTRATION.md`, `lab/qrng_ablation/`, `THIRD_PARTY_NOTICES.md`, `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`, `.github/workflows/ci.yml` (`attest-build-provenance`), `P1 §12`, `LIMITATIONS.md`, `docs/ERRATA.md`. |
| **#5, #9–#11** Mathlib `#lint` / `lake comparator --paranoid` `Challenge.lean` / `leanblueprint` / author line-by-line fidelity sign-off | **PARTIAL (in progress)** | `lab/neon_spectral_sos/lean/` already ships `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, and `STATEMENT_FIDELITY.md` (`5`-kernel audited); root `lean/` stays zero-Mathlib by design (Playbook Finding 12). Full `leanblueprint` site and maintainer line-by-line sign-off remain open (`owner-only`). |
| **#23, #26, #29–#31, #33, #37, #40–#43** Container digest, OpenTimestamps/RFC 3161, Zenodo/OSF DOI & SWHID, ORCID DOI sync, private redacted prompt archive, export-control/legal counsel, outside-human clean replication, external venue sequence | **OWNER-ONLY / EXTERNAL** | Explicitly tracked in `grok-dossier/alex_only.tsv` and `LIMITATIONS.md`; never fabricated by agents. |

### Section 9 (10-Pass Review Protocol)
Passes 1–6 and 8–9 are continuously executed across multi-seat adversarial audits (`docs/HARDENING_AUDIT_3CYCLES.md`, `docs/reviews/HARDENING_3CYCLE_REPORT.md`, `docs/reviews/2026-11-30-redteam-mcode.md`, `scripts/novelty_gate.py`, `evals/citation_integrity.py`, `scripts/lean_sorry_fence_audit.py`). Passes 7 (outside human clean-machine replication) and 10 (external domain specialist / Palomar / PREreview) remain open external milestones.
