# Tests and continuous integration

## The ladder

Table 2: The check ladder, cheapest first. "Where" is the CI job or the command; CI is informational by the maintainer's rule ("a red run is a finding, not a barrier"), so a failing run is recorded and fixed, never hidden.

| rung | what it checks | where |
|---|---|---|
| 1. Register fixed point | regenerating `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` from their generators changes no byte | CI `lab`: `python scripts/gen_tables.py && git diff --exit-code -- …` |
| 2. Unit and regression tests | `178` tests in `lab/tests/`, `54` in `lab/sat/`, `26` in `site/`, `10` in `neon4-dossier/sat/`, `10` in `lab/neon_spectral_sos/tests/`, `6` in `lab/affine_folner_suite/`, and `3` cross-shell checklist tests in `scripts/test_repo_checklist.py` (`287` core total: schema whitelists, golden tables, negative paths, digest regeneration, manifest content, chained-frontier checks) | `python -m unittest discover -s lab/tests` (CI `lab`, and on Ubuntu, Windows, macOS in `cross-platform`) |
| 3. Lab re-run | the canonical lab regenerates `lab/out/` and the claim graph | CI `lab`: `python lab/analysis.py`, `python -B lab/dedupe.py` |
| 4. Certificate verifiers | prior certificates, cutoff-28 enumeration, all-length linear relaxation, half-extension, sparse-difference certificates, both sets of second-round Sherali–Adams certificates (zero-float, `--require-below-half`) | CI `lab`, one step each; Table 3 |
| 5. Lean | Kernel replay, axiom checks and a falsified test case. The source audit counts {{lean_fence.proved_theorems}} theorem and lemma declarations across {{lean_fence.proved_files}} proved-tier files, with {{lean_fence.proved_sorries}} explicit `sorry` sites. The {{lean_fence.fenced_files}} designated open or draft files contain {{lean_fence.fenced_sorries}} such sites. Since v0.5.0, 70 further finite facts are checked by `decide +kernel` in core Lean with a tamper test (`grok-dossier/lean-core`). | CI `lean 4.35.0 kernel audit`, `scripts/lean_sorry_fence_audit.py`, optional `grok-lean-mathlib.yml` |
| 6. Integrity evals | every registered arXiv/DOI identifier resolves with a title; no uncited novelty wording | `evals/citation_integrity.py`; `scripts/novelty_gate.py`, `scripts/novelty_check.py`; CI `novelty-gate` |
| 7. Independent cross-check | the MCode seat's independent probe | CI `lab` step "Independent cross-check (MCode seat)" |
| 8. Build Standard audit | 90 items of the maintainer's Build Standard v1.2.0 | `bash scripts/audit-repo.sh` or `pwsh scripts/Audit-Repo.ps1`; CI step (report only) |
| 9. Manifests | SHA-256 of each tracked Git blob except the two outer manifests | `sha256sum -c MANIFEST.sha256` and the per-directory manifests (§7) |
| 10. Release attestation | GitHub build-provenance attestation of `SHA256SUMS` for the papers and the Astra edition | CI `release hashes and attestation`, on a published release |

Since v0.4.0 every CI runner image is pinned (`ubuntu-24.04`, `windows-2025`, `macos-15`) so that a silent image upgrade cannot change outputs (OI19). The Build Standard v1.2.0 audit at `v{{version}}` passes **73 items**, with 0 partial, 0 failing, and 17 not applicable (`docs/BUILD_STANDARD_COMPLIANCE.md`); the dual Build Standard + Playbook v1.3 summary is in `docs/CHECKLIST_AUDIT.md` and the full 43-item Gold Standard Release Checklist of *Defensible Independent AI Research Playbook* (v1.3) is scored at `v{{version}}` in `docs/PLAYBOOK_V13_COMPLIANCE.md` (with the historical `v0.4.0`–`v0.5.0` Grok baseline kept unchanged in `docs/GROK_COMPLIANCE_REPORT.md`).

## What the tests do not cover

The tests check the registers, the lab and the certificates. They do not check prose: a sentence in a seat's Markdown file can be wrong while every test passes, which is exactly how the residual errata of [P5, §3] survived. They do not check that a formal statement means what its English gloss says (the vacuity of the original #142 formal statement, [P1, Prop. 5.19], was found by reading, not by testing).
