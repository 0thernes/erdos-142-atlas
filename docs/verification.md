# Verification

How this atlas checks itself, rung by rung, following Part B of Build Standard v1.2.0. Statuses are the declarations in [repo.yaml](../repo.yaml) at v0.4.0 (written by `scripts/audit_build_standard.py`); `bash scripts/audit-repo.sh` (or `pwsh scripts/Audit-Repo.ps1`) prints the current audit. A red CI run is a finding, not a barrier (CI is informational).

| Rung | What | Command or artifact | Status |
|---|---|---|---|
| B01 | Reproducible build from a clean clone | `just reproduce`; `python lab/analysis.py` | done |
| B02 | Pinned toolchains and lockfiles | `requirements.txt` (==), `requirements.lock` (hashes), `.python-version`, `grok-dossier/lean-ci/lean-toolchain` + `lake-manifest.json`, `papers/suite/requirements.txt`; CI runner images pinned (`ubuntu-24.04`, `windows-2025`, `macos-15`; OI19) | done as declared (OI02 fixed); the vendored audit still prints n/a because it looks for a package manifest such as `pyproject.toml` |
| B03 | Determinism | `lab/tests/test_standard_verification.py` (regenerate, compare digests); CI "Register fixed point" (`python scripts/gen_tables.py && git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv`) | done |
| B04–B05 | Claims ledger and falsifiable tests | [CLAIMS.md](../CLAIMS.md); `lab/tests/test_registry_schema.py` | done |
| B06–B08 | Negative, regression, golden tests | `python -m unittest discover -s lab/tests -v` | done |
| B09 | Contract and API tests | no API | n/a |
| B10–B14 | Property-based, differential, reference oracle, mutation, metamorphic | lab tests; independent re-implementations (C, Python, Eshkol, Lean replays) with logs under `grok-dossier/tsotchke-lab/` and `lab/*/` | done |
| B15, B16, B19, B21 | Fuzzing, sanitizers, races, failure injection | no service or concurrent core | n/a |
| B17–B18 | Static analysis, types | declared done in repo.yaml; CI has no separate lint step | done (declared) |
| B20 | Numeric stability | exact rational certificates; zero-float Sherali-Adams verification (CI step) | done |
| B22–B25 | Formal methods | Lean 4 kernel audit (CI job), `scripts/lean_sorry_fence_audit.py`; [implementation-language.md](implementation-language.md) lists the languages and verification commands | done |
| B26–B27 | Benchmarks | no speed claims | n/a |
| B28 | Controls and seeds | full-range seed sweep `lab/tsotchke_fit/seed_sweep_full.json` (63 trials, N = 20..40); hard-length control `lab/tsotchke_fit/seed_control.json` | done |
| B29–B31, B33 | Significance tests, effect sizes, multiple comparisons, ML held-out | exact finite claims, no hypothesis tests | n/a |
| B32 | Pre-registration | [PREREGISTRATION.md](../PREREGISTRATION.md) | done |
| B34 | AI hallucination evals | `python evals/citation_integrity.py`; `python scripts/novelty_gate.py` (prior-art gate) | done |
| B35–B36 | Security scanning, threat model | [threat-model.md](threat-model.md); A24 passes since 7a6707f (OI01); `.gitleaks.toml` for history scans | done (declared) |
| B37–B40 | Checksums, provenance, data hashes, audit trail | `sha256sum -c MANIFEST.sha256`; `RELEASE_MANIFEST.sha256`; `grok-dossier/MANIFEST.sha256`; CI attestation step; [run-log.md](run-log.md) | done |
| B41–B43 | Limitations, refutation conditions, replication | [LIMITATIONS.md](../LIMITATIONS.md), CLAIMS.md "what would prove us wrong", [REPLICATION.md](../REPLICATION.md) | B42 partial (no human reviewer), others done |
| B44–B45 | Independent replication, review | cross-seat AI replication and proof checkers; no human reviewer yet (open issue OI26) | done (declared) |

## Verify a checkout

```bash
python scripts/gen_tables.py && git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv
python -m unittest discover -s lab/tests
python scripts/novelty_gate.py
python grok-dossier/tools/make_open_issues.py --check
sha256sum -c MANIFEST.sha256
(cd grok-dossier && sha256sum -c MANIFEST.sha256)
bash scripts/audit-repo.sh
```

Install the optional pack-builder dependencies reproducibly with `python -m pip install --require-hashes -r requirements.lock`.
