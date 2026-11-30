# Hardening log — Erdős #142

Dated record of verification runs, failures, and fixes. Every entry has a command and a result.

## 2026-11-29 — initial hardening

### H01 — Prior half-extension verification
**Command:** `python -B verify_halves.py`
**Result:** `Verified all 50 interval optima, extension histograms, and witnesses.`
**Status:** pass. **Artifact:** `half_extension.json`, `verify_halves.py`.

### H02 — Prior finite-range certificates
**Command:** `cd erdos142-codex-computation && python -B finite_range.py verify`
**Result:** `Verified all 24 certificates.`
**Status:** pass. **Artifact:** `certificates.json`.

### H03 — Prior constraint lattice
**Command:** `cd erdos142-codex-computation && python -B constraint_cores.py verify`
**Result:** `Verified 54 target-density families and 202 higher-density families.`
**Status:** pass. **Artifact:** `constraint_cores.json`; 13 minimal sufficient, 19 maximal insufficient.

### H04 — Canonical tables
**Command:** `python scripts/gen_tables.py`
**Result:** `BOUND_ZOO.csv: 42 rows; ZONES.csv: 80 rows; PORTALS.csv: 60 rows; FINDINGS.tsv: 154 rows.`
**Status:** pass.

### H05 — Canonical lab
**Command:** `python lab/analysis.py`
**Result:** exact values 211/43, 142/58, 115/67, 147/95; plateau 174..193/40; dyadic identity J=1..7; β_3(D) table D=1..13; dedupe 13/19.
**Status:** pass. **Artifact:** `lab/out/results.json`, `lab/out/beta3.csv`, `lab/out/summary.md`.

### H06 — Regression tests
**Command:** `python -m unittest discover -s lab/tests -v`
**Result:** `Ran 12 tests ... OK`.
**Status:** pass.

### H07 — Plateau off-by-one fix
**Issue:** the first lab run printed the k=3 plateau as 175..194 because the b-file starts at n=0 and the code used the list index.
**Fix:** `plateaus` and `records` now use the actual `n` values.
**Result:** 174..193/40; tests assert it.
**Status:** fixed.

### H08 — D-flow timing
**Observation:** D=13 takes ~31 s CPU; D=1..13 takes ~1–2 min. The 204,380-vertex graph is the bottleneck.
**Status:** accepted; P1 needs a faster max-plus implementation for D≥14.

### H09 — Manifest fix (fresh-clone verifiability)
**Issue:** the first manifest hashed the working tree (CRLF) and included untracked `*.log` files; a fresh clone failed with 57 bad and 23 missing.
**Fix:** `scripts/make_manifest.py` now hashes `git cat-file blob :0:<path>` (git-indexed, LF) over `git ls-files` (tracked only).
**Result:** fresh-clone verification: 272/272 ok, 0 bad, 0 missing.
**Status:** fixed.

## Known issues (open)

| ID | Issue | Severity | Next |
|---|---|---|---|
| I01 | β_3(D) only to D=13 | high | P1: faster code; D=14..20 |
| I02 | small-D fit cannot discriminate | high | P2: local slopes, larger D |
| I03 | Kıral claim unverified | medium | P9 audit |
| I04 | Raghavan constant not explicit | medium | P9 audit |
| I05 | formula-class fix not accepted | medium | P10 submit |
| I06 | 44-set at N=212 not excluded | low (asymptotic) | P5 replicate |
| I07 | all-N entropy ratio open | high | P4 compute |
| I08 | no-limit theorem open | high | P3/P8 |
| I09 | k≥4 1/6 transfer open | high | P1/P11 |
| I10 | `Unusual` zone under-sourced | medium | P15 |
