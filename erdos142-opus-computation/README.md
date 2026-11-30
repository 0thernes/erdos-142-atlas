# Erdős #142 — computational experiments (Opus track)

Everything in this folder was produced by the Opus computational-experiments agent on
2026-11-29, except the subfolder `cross_model_audit/`, which another agent created and
which is not part of this package (not edited, not listed in `MANIFEST.sha256`).

Narrative write-up: `..\research_notes\Erdős 142 Opus research dossier\C1_computation_experiments.md`.

## What is here

| Path | Content |
|---|---|
| `src/rk_exact.c` | exact solver for r_k(N) (bitset branch-and-bound, OpenMP), decision and max-set counting modes |
| `rk_exact.exe`, `src/rk_exact.exe` | the binary actually used (identical copies) |
| `src/verify_exact.py` | independent pure-Python re-check of every witness + comparison with OEIS |
| `src/constructions.py` | base-3 (= greedy), Behrend (exact digit DP), product construction, random greedy |
| `src/inductive.py` | tables and model fits of L(N) = ln(N/r_k(N)) with uncertainty and out-of-sample tests |
| `src/uncanny.py` | lower/upper bound deficits at N = 10^10 … 10^10000 (mpmath), crossovers |
| `src/structure.py` | subadditivity, increments, doubling, Szekeres values, density shape, max-set counts |
| `src/finalize.py` | writes `results/summary_all.json` and `MANIFEST.sha256` |
| `data/oeis/` | OEIS b-files A003002 (k=3, n≤211), A003003 (k=4, n≤142), A003004 (k=5, n≤115), A003005 (k=6, n≤147), A262347 (number of maximum 3-AP-free sets, n≤140), as fetched 2026-11-29 (data lines only) |
| `results/` | all CSV/JSON outputs (listed below) |
| `logs/` | stderr/timing logs of every run |

## Machine and toolchain

* Windows 11 Pro 10.0.29704, Intel Core Ultra 9 275HX (24 cores), 47 GB RAM.
* gcc 16.1.0 (WinLibs MinGW-w64 x86_64-ucrt-posix-seh, r2).
* Python 3.12.10 (`py -3.12`), numpy 2.5.4, scipy 1.18.1, mpmath 1.3.0.
* Other agents were using the same machine during these runs; wall times are indicative only.

## Build

```text
cd src
gcc -O3 -march=native -fopenmp -Wa,-muse-unaligned-vector-move -o rk_exact.exe rk_exact.c
copy rk_exact.exe ..\rk_exact.exe
```

The assembler flag `-Wa,-muse-unaligned-vector-move` is required with this MinGW toolchain:
without it, `-O3 -march=native` builds crash (segfault at N=4) because GCC spills 32-byte AVX
values to a stack that Windows only aligns to 16 bytes. `-O0` builds run correctly but slowly.

## Re-run (from this folder; exact commands used)

```text
rk_exact.exe dec 3 211 300 720 24  > results\k3_exact_raw.csv  2> logs\k3_exact.log
rk_exact.exe dec 4 142 300 480 12  > results\k4_exact_raw.csv  2> logs\k4_exact.log
rk_exact.exe dec 5 115 300 480 12  > results\k5_exact_raw.csv  2> logs\k5_exact.log
rk_exact.exe count 3 100 90 270 24 > results\k3_maxsets_raw.csv 2> logs\k3_maxsets.log
rk_exact.exe count 3 125 150 300 24 101 > results\k3_maxsets_raw_part2.csv 2> logs\k3_maxsets_part2.log
py -3.12 -I src\verify_exact.py
py -3.12 -I src\constructions.py
py -3.12 -I src\inductive.py
py -3.12 -I src\uncanny.py
py -3.12 -I src\structure.py
py -3.12 -I src\finalize.py
```

Arguments of `rk_exact.exe`: `mode k nmax per_n_limit_s total_limit_s threads [nstart]`
(`nstart` = first N to count, count mode only; the binary hashed in the manifest is the
rebuilt one with this option, which reproduced every decision value and every UNSAT node
count of the first k=3 run for N ≤ 100). The k=4 and k=5 decision runs were executed
concurrently (12 threads each). A run stops at the first N whose
search hits a time limit (status `TIMEOUT`); every earlier row is exact.

Measured: k=3 reached N=152 in the 720 s cap (1.40·10^11 nodes; hardest N=149, 101 s);
k=4 reached N=109 (2.5·10^10 nodes; N=110 stopped by the total cap); k=5 reached N=107
(3.7·10^9 nodes; N=108 exceeded the 300 s per-N cap). Maximum-set counting covered
N = 1–100 in 191 s and N = 101–108 in the next 300 s (N=109 stopped by the cap); all 108
counts equal OEIS A262347. The Python scripts take 2–15 s each.

## Method of the exact solver (short)

For each N, T = r(N−1)+1 is tested; a T-set must contain 1 and N. Elements are added left to
right with (i) a bitset of positions that would complete a k-AP (k=3: reflections via a reversed
bitset shift), (ii) the bound "an interval of length ℓ holds ≤ r(ℓ)", (iii) a free-position scan
bound #free(y,z) + r(N−z+1) for every free z, (iv) reflection symmetry |A∩L| ≥ |A∩R|, and
(v) a subadditivity shortcut (if r(a)+r(N−a) < T for some a then r(N)=r(N−1)). Only values the
program computed itself are used as bounds. Every SAT witness is re-checked in C and again in
Python. The counting mode enumerates all maximum sets with no endpoint forcing and no symmetry
breaking, re-checks each set, removes nothing, and groups sets into orbits of x → N+1−x.

## Results files

* `results/k{3,4,5}_exact_raw.csv` — solver output: k, n, r, status, nodes, seconds, witness.
* `results/exact_values.csv`, `results/exact_summary.json` — merged values, OEIS comparison,
  status counts, node-growth rate. **No discrepancy with OEIS was found.**
* `results/k3_maxsets_raw.csv`, `results/k3_maxsets_raw_part2.csv`, `results/k3_maxsets.csv`
  — number of maximum 3-AP-free sets, reflection orbits, self-symmetric sets, compared with
  OEIS A262347.
* `results/k{3,4,5}_inductive_table.csv`, `results/inductive_fits.json` — N, r, r/N, L,
  L/sqrt(lnN), L/(lnN)^(1/9), lnL/lnlnN; fits, out-of-sample and sensitivity results.
* `results/constructions_small.csv`, `results/constructions_large.csv`,
  `results/constructions_summary.json` — constructions versus exact values and each other.
* `results/uncanny_bounds.json`, `results/uncanny_bounds.csv` — bound deficits and gaps.
* `results/structure_checks.json` — structural checks.
* `results/summary_all.json` — one-file digest of the headline numbers.
* `MANIFEST.sha256` — SHA-256 of every file created here (plus the notes file).
