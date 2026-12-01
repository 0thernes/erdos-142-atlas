# Change in inventory coverage

Comparison with the inventory deposited at `0a9305ace2507e614bf83c635d9a6a0bd7c4c2eb`. [New inventory and source revision](AUDIT_REVIEW.md)

Added and removed paths describe the difference between the two inventories. Earlier working-tree inventories included local files outside the published Git snapshot. A change in coverage can also reflect the scanner's recognition of additional source formats.

| Metric | Previous inventory | New inventory | Delta |
|---|---:|---:|---:|
| Files | 1642 | 1706 | +64 |
| MB | 59.38 | 61.19 | +1.81 |
| Text lines | 394,514 | 407,142 | +12,628 |
| Added paths | — | 64 | |
| Removed paths | — | 0 | |

## Added paths (first 80)

- `.github/workflows/grok-certs.yml`
- `LEAN_WILLS.md`
- `docs/research/INVENTORY_REPLAY.md`
- `erdos142-opus-computation/delta_d2lo/ap4block_check.cpp`
- `erdos142-opus-computation/delta_d2lo/oeis/README.txt`
- `erdos142-opus-computation/delta_d2lo/oeis/b003003.txt`
- `erdos142-opus-computation/delta_d2lo/oeis/b003004.txt`
- `erdos142-opus-computation/delta_d2lo/oeis/b051013.txt`
- `erdos142-opus-computation/delta_d2lo/oeis/b262347.txt`
- `erdos142-opus-computation/delta_d2lo/sat_check.cpp`
- `erdos142-opus-computation/delta_d2rb/ap4_cert_check.cpp`
- `erdos142-opus-computation/delta_d2rb/results_cut_53faf82_2026-11-30.json`
- `erdos142-opus-computation/lean_ci_windows/.gitignore`
- `erdos142-opus-computation/lean_ci_windows/README.md`
- `erdos142-opus-computation/lean_ci_windows/lean_ci_replay.ps1`
- `erdos142-opus-computation/lean_ci_windows/lean_elab.ps1`
- `erdos142-opus-computation/lean_ci_windows/mathlib_lock.ps1`
- `erdos142-opus-computation/lean_ci_windows/receipts_2026-12-01.txt`
- `grok-dossier/ROUND6_AUDIT.md`
- `grok-dossier/ROUND7_PROGRESS.md`
- `grok-dossier/certs/cyclic_k4_d22/README.md`
- `grok-dossier/certs/cyclic_k4_d22/check_receipts.py`
- `grok-dossier/certs/cyclic_k4_d22/prove_cyclic.py`
- `grok-dossier/certs/cyclic_k4_d22/results.jsonl`
- `grok-dossier/certs/inventory.py`
- `grok-dossier/certs/inventory.tsv`
- `grok-dossier/certs/verify_sa_certs.py`
- `grok-dossier/lab/r3_212/check_model.py`
- `grok-dossier/lab/r3_212/model-replay.json`
- `grok-dossier/lean-ci/proofs/BehrendRounding.lean`
- `grok-dossier/lean-ci/proofs/GrokChallenges.lean`
- `grok-dossier/lean-ci/proofs/GrokCor54.lean`
- `grok-dossier/lean-ci/proofs/GrokU.lean`
- `grok-dossier/lean-core/GrokWitness.lean`
- `grok-dossier/lean-coverage/missing_inventory.tsv`
- `grok-dossier/pages/README.md`
- `grok-dossier/pages/build.py`
- `grok-dossier/pages/contributors.json`
- `grok-dossier/pages/static/style.css`
- `lab/astra_audit/check_lean_clauses.py`
- `lab/entropy_benchmark.md`
- `lab/tests/test_entropy_count.py`
- `lab/tests/test_lean_wills.py`
- `lab/tests/test_r3_frontier_model.py`
- `lab/tests/test_r3_prefix_dimacs.py`
- `lab/tests/test_saturation4_bitsets.py`
- `lean/ExportProgressionClauses.lean`
- `lean/ProgressionClauses.lean`
- `lean/SatPrefixCounter.lean`
- `lean/SaturationCensusCriterion.lean`
- `scripts/check_audit_archive.py`
- `scripts/lean_wills.py`
- `site/assemble_pages.py`
- `site/atlas.html`
- `site/certificates.html`
- `site/diagrams.html`
- `site/lean.html`
- `site/live_status.py`
- `site/pages_extra.py`
- `site/papers.html`
- `site/principles.html`
- `site/synthesis.py`
- `site/test_pages.py`
- `site/test_synthesis.py`

## Removed paths

- (none)

## Folder deltas

| Folder | Files then | Files now | Delta |
|---|---:|---:|---:|
| `(root)` | 74 | 75 | +1 |
| `.cursor` | 1 | 1 | +0 |
| `.github` | 11 | 12 | +1 |
| `LICENSES` | 1 | 1 | +0 |
| `data` | 1 | 1 | +0 |
| `docs` | 38 | 39 | +1 |
| `erdos142-codex-computation` | 6 | 6 | +0 |
| `erdos142-opus-computation` | 263 | 278 | +15 |
| `evals` | 1 | 1 | +0 |
| `examples` | 1 | 1 | +0 |
| `google-ai-search` | 9 | 9 | +0 |
| `grok-dossier` | 227 | 248 | +21 |
| `lab` | 298 | 305 | +7 |
| `lean` | 17 | 21 | +4 |
| `mcode-lab` | 47 | 47 | +0 |
| `neon4-dossier` | 109 | 109 | +0 |
| `opus-dossier` | 35 | 35 | +0 |
| `papers` | 158 | 158 | +0 |
| `repo-checklist` | 8 | 8 | +0 |
| `reports` | 1 | 1 | +0 |
| `research_notes` | 186 | 186 | +0 |
| `scripts` | 49 | 51 | +2 |
| `seats` | 46 | 46 | +0 |
| `site` | 4 | 16 | +12 |
| `tsotchke` | 32 | 32 | +0 |
| `white-paper` | 19 | 19 | +0 |

The [audit findings](AUDIT_FINDINGS.tsv) give the registry checks for the new inventory.
