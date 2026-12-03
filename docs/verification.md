# Verification

How this atlas checks itself, rung by rung, following Part B of Build Standard v1.2.0 (`73/73 = 100.0%` passing at `v0.19.10` / Edition 7.10). Statuses reflect [repo.yaml](../repo.yaml), [BUILD_STANDARD_COMPLIANCE.md](BUILD_STANDARD_COMPLIANCE.md), [CHECKLIST_AUDIT.md](CHECKLIST_AUDIT.md), [PLAYBOOK_V13_COMPLIANCE.md](PLAYBOOK_V13_COMPLIANCE.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), [ALGORITHMS_AND_COMPLEXITY.md](ALGORITHMS_AND_COMPLEXITY.md), and [formalization.yaml](../formalization.yaml); run `bash scripts/audit-repo.sh` or `pwsh scripts/Audit-Repo.ps1` to score a checkout directly. A red CI run is a finding, not a barrier (CI is informational).

| Rung | What | Command or artifact | Status |
|---|---|---|---|
| B01 | Reproducible build from a clean clone | `just reproduce`; `python -B lab/analysis.py` | done |
| B02 | Pinned toolchains and lockfiles | `requirements.txt` (`==`), `requirements.lock` (SHA-256 hashes), `.python-version`, `lean/lean-toolchain` (`v4.35.0`), `grok-dossier/lean-ci/lean-toolchain` (`v4.33.1`) + `lake-manifest.json`, `papers/suite/requirements.txt`; CI runner images pinned (`ubuntu-24.04`, `windows-2025`, `macos-15`) | done |
| B03 | Determinism | `lab/tests/test_standard_verification.py`; CI "Register fixed point" (`python scripts/gen_tables.py && git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv`) | done |
| B04–B05 | Claims ledger and falsifiable tests | [CLAIMS.md](../CLAIMS.md) (668 findings, 181 bounds); `lab/tests/test_registry_schema.py` | done |
| B06–B08 | Negative, regression, golden tests | `python -B -m unittest discover -s lab/tests`, `discover -s lab/sat` (54 tests), `discover -s site` (26 tests), `lab/affine_folner_suite` (6 tests), `lab/neon_spectral_sos/tests` (10 tests), `scripts` (33 tests) — 282+ tests total | done |
| B09 | Contract and API tests | no API | n/a |
| B10–B14 | Property-based, differential, reference oracle, mutation, metamorphic | multi-language independent verifiers (C++20/ASM, Safe Rust, Zig 0.17, Go, Python, Eshkol) across `lab/`, `grok-dossier/`, and `mcode-lab/`; differential SAT checks (`lab/sat/test_cross_verifier.py`) | done |
| B15, B16, B19, B21 | Fuzzing, sanitizers, races, failure injection | no long-running service or concurrent core | n/a |
| B17–B18 | Static analysis, types | `scripts/lint_math_prose.py --check`, `papers/suite/tools/lint_text.py --repo`, `lean -DwarningAsError=true` | done |
| B20 | Numeric stability | exact integer and rational arithmetic certificates; zero-float Sherali–Adams, Lasserre, and Rook-Placement dual verification | done |
| B22–B25 | Formal methods | `126` default Lean 4.35.0 targets (`201` `lean_lib`) + standalone 18-module `lab/neon_spectral_sos/` (`325` `.lean` files across 4 Lake projects, `313` proved-tier files, `5,619` proved theorems, `411 + 43` audited axioms, `0` sorries / `0` custom axioms / `0` admits / `0` `native_decide`); `scripts/lean_sorry_fence_audit.py`; `lean/VerifyFiniteAxioms.lean` & `VerifyStaircaseAxioms.lean`; [formalization.yaml](../formalization.yaml); [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md); [ALGORITHMS_AND_COMPLEXITY.md](ALGORITHMS_AND_COMPLEXITY.md); 5/6-kernel audits; [implementation-language.md](implementation-language.md) | done |
| B26–B27 | Benchmarks | no speed claims | n/a |
| B28 | Controls and seeds | full-range seed sweep `lab/tsotchke_fit/seed_sweep_full.json` (63 trials, $N \in \{20,\dots,40\}$); hard-length control `lab/tsotchke_fit/seed_control.json`; 4-arm QRNG ablation seeds (`lab/qrng_ablation/`) | done |
| B29–B31 | Significance testing, effect sizes, multiple-comparison correction | pre-registered 4-arm QRNG/RDSEED/PRNG/greedy ablation (`lab/qrng_ablation/ablation_summary.json`, 240 held-out runs): two-sided Mann–Whitney U & Kruskal–Wallis tests, Cliff's $\delta$ with 95% bootstrap CIs (5,000 resamples), and Holm–Bonferroni correction ($p_{\mathrm{holm}} \ge 0.198$, honest null) | done |
| B32 | Pre-registration | [PREREGISTRATION.md](../PREREGISTRATION.md) | done |
| B33 | ML evaluation on held-out data | no ML model training | n/a |
| B34 | AI hallucination evals | `python -B evals/citation_integrity.py`; `python -B scripts/novelty_gate.py`; `python -B scripts/check_front_door.py` | done |
| B35–B36 | Security scanning, threat model | [threat-model.md](threat-model.md); `.gitleaks.toml`; A24 hygiene passes (`ERDOS_142_ATLAS.pdf` $\le 5\,\mathrm{MiB}$) | done |
| B37–B40 | Checksums, provenance, data hashes, audit trail | `python -B scripts/audit_build_standard.py --check
python -B scripts/make_manifest.py --check` (`MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`); `data/MANIFEST.sha256`; `papers/suite/tools/verify_appendices.py --pdf` (`61/61` digests); CI `attest-build-provenance`; [run-log.md](run-log.md) | done |
| B41–B43 | Limitations, refutation conditions, replication | [LIMITATIONS.md](../LIMITATIONS.md), [CLAIMS.md](../CLAIMS.md), [P2 §6 Falsifiability](../papers/suite/p2/src/06_falsify.md), [REPLICATION.md](../REPLICATION.md) | done |
| B44–B45 | Independent replication, review | cross-seat multi-language & 5/6-kernel Lean replication (`REPLICATION.md`, `docs/reviews/`); external human peer review remains open (`OI26`) | done (internal cross-seat) |

## Verify a checkout

```bash
python -B scripts/gen_tables.py && git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv
python -B scripts/check_front_door.py
python -B scripts/novelty_gate.py
python -B scripts/lean_sorry_fence_audit.py
python -B grok-dossier/certs/inventory.py --check
python -B grok-dossier/lean-coverage/lean_coverage.py
python -B grok-dossier/tools/make_open_issues.py --check
python -B site/build_site.py --check
python -B papers/suite/tools/lint_text.py --repo
python -B papers/suite/tools/check_numbers.py
python -B papers/suite/tools/check_constants.py
python -B papers/suite/tools/verify_appendices.py --pdf
python -B papers/suite/tools/verify_glyphs.py
python -B scripts/verify_academic_pack.py . --strict-current --require-zip
python -B scripts/make_manifest.py --check
python -B -m unittest discover -s site
python -B -m unittest discover -s lab/sat
python -B -m unittest discover -s lab/tests
(cd lean && lake build && lake env lean -DwarningAsError=true VerifyFiniteAxioms.lean)
```

Install the optional pack-builder dependencies reproducibly with `python -m pip install --require-hashes -r requirements.lock`.
