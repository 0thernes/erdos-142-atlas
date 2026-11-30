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

### H10 — β table extension (new exact values)
**Command:** `finite_range.py case --k 3 --cutoff {14,15,16}` (cached to `lab/out/beta3_D{14,15,16}.json`)
**Result:** β₃(14) = β₃(15) = β₃(16) = **6/19**; period-19 word `0000000101001100101`; first newly-allowed step 19; states 425,859 / 880,288 / 1,794,256.
**Status:** pass — the 6/19 plateau extends to D=16 with full upper+lower certificates (previously only monotonicity from D=13).

### H11 — Entropy DFS with double cross-check
**Command:** `python lab/entropy_count.py --max-n 32`
**Result:** I₃(N) exact for N=1..32; `neon4_match: true` (N≤24 vs Neon4's independent partition table); `state_identity_match: true` (I₃(2D) = automaton states for D=1..16).
**Status:** pass — two independent methods agree on 16 overlapping values.

### H12 — State-space identity discovered by dedupe
**Finding:** `|states(β₃(D))| = I₃(2D)` for D=1..16 (proved in `ATLAS.md` §3.5; consequence: the D-flow cost is governed by the counting function; the D-flow decay is locked to the N-flow up to an additive constant).
**Status:** recorded; `CROSS_MODEL.md` R5.

### H13 — Lean P10 patch green (2026-11-30)
**Artifact:** `lean/` — standalone zero-Mathlib Lean 4.35.0 project; `lake build` exits clean.
**Kernel-checked:** `r_three_one : r 3 1 = 1`; `relOne_refl`; `zero_answer_fails : ¬ RelOne (fun _ => 1) (fun _ => 0)`; `class_nonempty` (no axioms).
**Statement:** `erdos_142_patched (k) (hk : 3 ≤ k) : ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N)` — `sorry` on purpose (the open problem).
**Axioms** (`lab/out/lean_axioms.log`): `r_three_one` = [propext, Classical.choice, Quot.sound]; `relOne_refl`, `zero_answer_fails` = [propext, Quot.sound]; `class_nonempty` = none.
**Dedupe:** Astra's `seats/astra-formula-audit.md` (Mathlib) supersedes the grammar motivation and refutes the T2 formula shape for k=3; this artifact contributes the `3 ≤ k` hypothesis and zero-Mathlib portability. See `FORMALIZATION.md` §8.

### H15 — β table to D=18 + the Neon 8/27 plateau absorbed (2026-11-30)
**New exact certificates (canonical Python):** `β₃(17) = β₃(18) = 6/19` (3,623,774 and 7,207,773 states = I₃(34), I₃(36)); the 6/19 plateau now spans D=13..18.
**Absorbed (cross-model):** `β₃(D) = 8/27` exactly for D=19..26 — Neon4 Rust solver, independent Rust verifier, and a C++ replay (`lab/neon_plateau_replay/`, 14,273,328 vertices, 19,925,242 edges, 129 rounds; period-27 word `000001011010001000010000011`). This settles the D=19 question (`8/27 ≤ α ≤ 875/2774` → exactly 8/27).
**Pending:** the canonical pure-Python D=19/20 runs die with `MemoryError` under concurrent agent load (~7.2M states is the pure-Python ceiling); a compiled max-plus implementation (P1) is the path to D=27+.
**Status:** pass; `ATLAS.md` §3.2, `BOUND_ZOO.csv` B043/B052.

### H14 — Frontier updates absorbed from the seats (2026-11-30)
- **555tery/Astra:** k=3 lower-bound constant improved to `2√ln(250/73) ≈ 2.219010` (kernel-checked replay; EHPS was `2√ln(24/7) ≈ 2.220039`). `BOUND_ZOO.csv` B050.
- **Astra:** T2 (fixed log-power) refuted as a ratio-1 formula for k=3. `BOUND_ZOO.csv` B049; `HYPOTHESES.md` T2.
- **MiniMax 3.1 Pro** joined the roster (`seats/PROVENANCE.md`); mcode-lab white paper pending canonical merge (P14).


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
