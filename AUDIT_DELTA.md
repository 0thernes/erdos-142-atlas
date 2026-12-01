# Change in inventory coverage

Comparison with the inventory deposited at `19b251ba955560c2474137db12ee5db503b33e38`. [New inventory and source revision](AUDIT_REVIEW.md)

Added and removed paths describe the difference between the two inventories. Earlier working-tree inventories included local files outside the published Git snapshot. A change in coverage can also reflect the scanner's recognition of additional source formats.

| Metric | Previous inventory | New inventory | Delta |
|---|---:|---:|---:|
| Files | 1727 | 1797 | +70 |
| MB | 60.98 | 63.04 | +2.06 |
| Text lines | 413,771 | 427,576 | +13,805 |
| Added paths | — | 70 | |
| Removed paths | — | 0 | |

## Added paths (first 80)

- `docs/research/AUDIT_20261201_laneA.md`
- `docs/research/AUDIT_20261201_laneA.tsv`
- `docs/research/AUDIT_20261201_laneC.md`
- `docs/research/AUDIT_20261201_laneC.tsv`
- `docs/research/AUDIT_20261201_laneE.md`
- `docs/research/AUDIT_20261201_laneE.tsv`
- `docs/research/DELTA_20261201.md`
- `docs/research/FOLLOWUP-2026-12-01.md`
- `docs/research/LOCAL_WORKTREE_20261201.tsv`
- `docs/research/laneE_consistency.py`
- `docs/research/tsotchke-web-20261201.csv`
- `grok-dossier/WHITE_PAPER_ERRATA_2026-12-01.md`
- `grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md`
- `grok-dossier/certs/cyclic_k4_d22/independent-replay/hash-measurements.json`
- `grok-dossier/certs/cyclic_k4_d22/independent-replay/provenance.json`
- `grok-dossier/certs/cyclic_k4_d22/independent-replay/results.jsonl`
- `grok-dossier/certs/cyclic_k4_d22/independent-replay/verify.py`
- `grok-dossier/certs/cyclic_k4_d22/period35-replay.json`
- `grok-dossier/certs/cyclic_k4_d22/test_cyclic_replay.py`
- `grok-dossier/lean-ci/proofs/GrokBeta3.lean`
- `lab/cloud_replay_20261201/README.md`
- `lab/cloud_replay_20261201/out/export.sha256`
- `lab/cloud_replay_20261201/out/logs/CertificateGap.log`
- `lab/cloud_replay_20261201/out/logs/Cutoff22Induction.log`
- `lab/cloud_replay_20261201/out/logs/Cutoff23Plateau.log`
- `lab/cloud_replay_20261201/out/logs/CutoffWindow.log`
- `lab/cloud_replay_20261201/out/logs/Debug.log`
- `lab/cloud_replay_20261201/out/logs/Erdos142Patched.log`
- `lab/cloud_replay_20261201/out/logs/ExportProgressionClauses.log`
- `lab/cloud_replay_20261201/out/logs/FiniteFrontier.log`
- `lab/cloud_replay_20261201/out/logs/GapHistory.log`
- `lab/cloud_replay_20261201/out/logs/IntervalLaws.log`
- `lab/cloud_replay_20261201/out/logs/IntervalMaximum.log`
- `lab/cloud_replay_20261201/out/logs/ProgressionClauses.log`
- `lab/cloud_replay_20261201/out/logs/SatPrefixCounter.log`
- `lab/cloud_replay_20261201/out/logs/SaturationCensusCriterion.log`
- `lab/cloud_replay_20261201/out/logs/SaturationEndpoints.log`
- `lab/cloud_replay_20261201/out/logs/SaturationIncidence.log`
- `lab/cloud_replay_20261201/out/logs/VerifyAxioms.log`
- `lab/cloud_replay_20261201/out/logs/VerifyFiniteAxioms.log`
- `lab/cloud_replay_20261201/out/replay.tsv`
- `lab/cloud_replay_20261201/replay_lean.py`
- `lab/cutoff27-period54/README.md`
- `lab/cutoff27-period54/cyclic18.cnf`
- `lab/cutoff27-period54/cyclic18.drup`
- `lab/cutoff27-period54/cyclic18.lrat`
- `lab/cutoff27-period54/receipt.json`
- `lab/cutoff27-period54/verify.py`
- `lab/cutoff27-period54/verify_period54.py`
- `lab/szekeres365-neighborhood/README.md`
- `lab/szekeres365-neighborhood/crosscheck.py`
- `lab/szekeres365-neighborhood/minisat365.txt`
- `lab/szekeres365-neighborhood/results.json`
- `lab/szekeres365-neighborhood/verify.py`
- `lean/BlockTransfer.lean`
- `lean/Cutoff27Period54.lean`
- `lean/ExportG2Counter.lean`
- `lean/G2SequentialCounter.lean`
- `mcode-lab/WHITE_PAPER_Erdos142.ERRATA_2026-12-01.md`
- `neon4-dossier/paper/ERRATA_2026-12-01.md`
- `papers/local-density/ERRATA_2026-12-01.md`
- `papers/suite/common/fonts.conf`
- `papers/suite/tools/check_constants.py`
- `papers/suite/tools/check_cyclic_scope.py`
- `site/dossier.html`
- `site/dossier.py`
- `site/notation.py`
- `site/test_coverage_math.py`
- `site/test_dossier.py`
- `tsotchke/verification-2026-12-01.json`

## Removed paths

- (none)

## Folder deltas

| Folder | Files then | Files now | Delta |
|---|---:|---:|---:|
| `(root)` | 75 | 75 | +0 |
| `.cursor` | 1 | 1 | +0 |
| `.github` | 12 | 12 | +0 |
| `LICENSES` | 1 | 1 | +0 |
| `data` | 1 | 1 | +0 |
| `docs` | 39 | 50 | +11 |
| `erdos142-codex-computation` | 6 | 6 | +0 |
| `erdos142-opus-computation` | 278 | 278 | +0 |
| `evals` | 1 | 1 | +0 |
| `examples` | 1 | 1 | +0 |
| `google-ai-search` | 9 | 9 | +0 |
| `grok-dossier` | 253 | 262 | +9 |
| `lab` | 314 | 348 | +34 |
| `lean` | 24 | 28 | +4 |
| `mcode-lab` | 47 | 48 | +1 |
| `neon4-dossier` | 109 | 110 | +1 |
| `opus-dossier` | 35 | 35 | +0 |
| `papers` | 160 | 164 | +4 |
| `repo-checklist` | 9 | 9 | +0 |
| `reports` | 1 | 1 | +0 |
| `research_notes` | 186 | 186 | +0 |
| `scripts` | 52 | 52 | +0 |
| `seats` | 46 | 46 | +0 |
| `site` | 16 | 21 | +5 |
| `tsotchke` | 32 | 33 | +1 |
| `white-paper` | 19 | 19 | +0 |

The [audit findings](AUDIT_FINDINGS.tsv) give the registry checks for the new inventory.
