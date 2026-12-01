# Change in inventory coverage

Comparison with the inventory deposited at `945db368a8bb183e5fae1742ae703938cc565fb3`. [New inventory and source revision](AUDIT_REVIEW.md)

Added and removed paths describe the difference between the two inventories. Earlier working-tree inventories included local files outside the published Git snapshot. A change in coverage can also reflect the scanner's recognition of additional source formats.

| Metric | Previous inventory | New inventory | Delta |
|---|---:|---:|---:|
| Files | 1590 | 1629 | +39 |
| MB | 53.93 | 58.88 | +4.95 |
| Text lines | 383,446 | 388,343 | +4,897 |
| Added paths | — | 39 | |
| Removed paths | — | 0 | |

## Added paths (first 80)

- `docs/research/ATLAS_ABSTRACT.md`
- `docs/research/HISTORICAL_REPLAY.md`
- `docs/research/HistoricalFindings.lean`
- `docs/research/finding_dispositions.tsv`
- `grok-dossier/lean-ci/proofs/GrokFixedIndex.lean`
- `lab/astra_moonlab/circuit/README.md`
- `lab/astra_moonlab/circuit/circuit.cjs`
- `lab/astra_moonlab/circuit/replay.py`
- `lab/astra_moonlab/circuit/results.json`
- `lab/cutoff22-23-55/Cutoff22Replay.lean`
- `lab/cutoff22-23-55/check_lean_replay.py`
- `lab/cutoff22-23-55/lean-replay.json`
- `lab/cutoff22-future/BlockInduction.lean`
- `lab/cutoff22-future/Compression.lean`
- `lab/cutoff22-future/LEAN-REPLAY.md`
- `lab/cutoff22-future/README.md`
- `lab/cutoff22-future/ReplayBlocks.lean`
- `lab/cutoff22-future/checkpoint.cpp`
- `lab/cutoff22-future/cutoff22.ap4.xz`
- `lab/cutoff22-future/replay.py`
- `lab/cutoff22-future/timings.json`
- `lab/cutoff22-future/verify.cpp`
- `lab/cutoff22-lower/Period78.lean`
- `lab/cutoff22-lower/README.md`
- `lab/cutoff22-lower/period_search.cpp`
- `lab/cutoff22-lower/periods.tsv`
- `lab/cutoff22-lower/verify.py`
- `lab/cutoff23-26/README.md`
- `lab/cutoff23-26/certificates.json`
- `lab/cutoff23-26/cutoff23.ap4.xz`
- `lab/cutoff23-26/cutoff24.ap4.xz`
- `lab/cutoff23-26/cutoff25.ap4.xz`
- `lab/cutoff23-26/cutoff26.ap4.xz`
- `lab/cutoff23-26/verify.py`
- `lab/fixed_index_density/README.md`
- `lab/tests/test_mathlib_receipts.py`
- `lean/Cutoff22Induction.lean`
- `lean/Cutoff23Plateau.lean`
- `scripts/paper_snapshot.py`

## Removed paths

- (none)

## Folder deltas

| Folder | Files then | Files now | Delta |
|---|---:|---:|---:|
| `(root)` | 74 | 74 | +0 |
| `.cursor` | 1 | 1 | +0 |
| `.github` | 10 | 10 | +0 |
| `LICENSES` | 1 | 1 | +0 |
| `data` | 1 | 1 | +0 |
| `docs` | 34 | 38 | +4 |
| `erdos142-codex-computation` | 6 | 6 | +0 |
| `erdos142-opus-computation` | 263 | 263 | +0 |
| `evals` | 1 | 1 | +0 |
| `examples` | 1 | 1 | +0 |
| `google-ai-search` | 9 | 9 | +0 |
| `grok-dossier` | 223 | 224 | +1 |
| `lab` | 262 | 293 | +31 |
| `lean` | 15 | 17 | +2 |
| `mcode-lab` | 47 | 47 | +0 |
| `neon4-dossier` | 109 | 109 | +0 |
| `opus-dossier` | 35 | 35 | +0 |
| `papers` | 158 | 158 | +0 |
| `repo-checklist` | 8 | 8 | +0 |
| `reports` | 1 | 1 | +0 |
| `research_notes` | 186 | 186 | +0 |
| `scripts` | 48 | 49 | +1 |
| `seats` | 46 | 46 | +0 |
| `tsotchke` | 32 | 32 | +0 |
| `white-paper` | 19 | 19 | +0 |

The [audit findings](AUDIT_FINDINGS.tsv) give the registry checks for the new inventory.
