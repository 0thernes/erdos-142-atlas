# Replication Guide

## 1. Zero-Mathlib Lean 4 Formalization (`ConcreteAG35`)
Requires only Lean `v4.35.0` (pinned in `lean-toolchain`; zero external Lean dependencies!):
```bash
lake build ConcreteAG35 ConcreteAG35.VerifyAxioms
```
Confirm: `Build completed successfully (6 jobs)`, 0 errors, 0 warnings, and all 11 declarations print strictly `[propext, Classical.choice, Quot.sound]`.

## 2. Independent Replay of the 25 Archived ASCII DRAT Specimens
On Linux / WSL with unmodified `drat-trim` compiled from source:
```bash
python3 replay_drat_specimens.py
```
Note: The 25 archived ASCII `.cnf`/`.drat` specimens (~358 MB) reside in `drat_specimens/` locally and are excluded from git tracking per Build Standard A24 (archived via release assets; all 25 per-file SHA-256 digests and Merkle root `7883877328ac7c27d6b8a5e7253b2b801665395ab19406ea32ca979fe8fc05b1` are recorded in `drat_specimens_replay_receipt.json`).

## 3. Full 2,759-Pair Binary DRAT Certification
Requires Linux / WSL with `cadical` (v1.7.3+) and unmodified `drat-trim`:
```bash
python3 certify_b53_wsl.py
```
The script reads `canonical_pairs_2759.json`, builds exact Sinz (2005) sequential-counter CNFs for each pair, generates DRAT proofs via CaDiCaL, verifies every proof with `drat-trim` (`rc = 0`, `s VERIFIED`), appends per-pair hashes to `b53_drat_progress.jsonl`, and writes `b53_drat_certification_receipt.json`. Total compute is ~19.92 CPU-hours (~2 hours wall time on 10 cores).

## 4. Paper & Checksums
```bash
tectonic paper/main.tex
sha256sum -c CHECKSUMS.sha256
```
