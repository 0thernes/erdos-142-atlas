# Audit trail for the Erdős #142 atlas

An append-only record of what was run, what it produced, and what it changed. Newest
last.

| Date (PT) | What ran | Result | Changed |
|---|---|---|---|
| 2026-11-29 | finite_range.py verify | 24/24 certificates verified | - |
| 2026-11-29 | constraint_cores.py verify | 54 target-density families, 202 higher-density families | - |
| 2026-11-29 | verify_halves.py | 50/50 interval optima, histograms and witnesses | - |
| 2026-11-29 | lab/analysis.py | exact values, defect, D-flow, dedupe | lab/out/* |
| 2026-11-30 | mcode_verify.py --all (MCode seat, independent solver) | 24/24 certificates, 256/256 families, 13 + 19 frontier lists identical, 69 r_k values cross-validated, 0 conflicts | mcode-lab/results/* |
| 2026-11-30 | mcode_roth_escape.py (MCode seat) | cyclic Roth function for 59 periods; Roth-escape dichotomy | mcode-lab/results/roth_*.json, ATLAS 3.7 |
| 2026-11-30 | scripts/build_white_paper.py | pack rebuilt: 280 findings, 78 bounds, PDF ok | white-paper/* |
| 2026-11-30 | scripts/make_manifest.py | 810 tracked files hashed | MANIFEST.sha256, RELEASE_MANIFEST.sha256 |
| 2026-11-30 | Audit-Repo.ps1 (Build Standard v1.2.0) | first pass: 33 pass, 39 fail, 18 n/a | drove the document set below |
| 2026-11-30 | scripts/audit_build_standard.py | two-pass audit: declarations set from the mechanical result | repo.yaml, docs/BUILD_STANDARD_COMPLIANCE.md |
| 2026-11-30 | scripts/make_standard_docs.py | generated the standard document set | CLAIMS.md, LIMITATIONS.md, REPLICATION.md, docs/* |
| 2026-11-30 | python -m unittest discover -s lab/tests | all tests pass | - |

## Reading the trail

- A run absent from this table was not performed here.
- A row saying "no conflicts" means two independent implementations agreed; it is not a
  proof that either is correct.
- The Python runs recorded MemoryError in lab/out/beta3_D19.err and lab/out/beta3_D20.err.
  The Rust attempt at cutoff 27 failed to allocate memory. The independent results are
  B052 and ASB10. Run `python scripts/record_d27_and_drift.py` to reconstruct the failure records.
