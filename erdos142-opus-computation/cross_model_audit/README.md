# cross_model_audit — Opus audit of the Codex ("Astra 6.2") Erdős #142 computations

The write-up is
`..\..\research_notes\Erdős 142 Opus research dossier\C2_cross_model_audit.md`.

Everything in this folder was created by the Opus cross-model audit agent on 2026-11-29.
Files written by other models were **only copied** into `copies/`, byte-identical (hashes
listed in `MANIFEST.sha256`). Every Codex script was run on a copy, never in place. No file
outside this folder was edited, moved, renamed or deleted.

## Layout

| Path | Content |
|---|---|
| `independent_density.py` | Independent δ_k(D): DFS window graph (oldest-bit-first encoding), Howard policy iteration (max-plus, exact integers), edge-by-edge check of an independent "future" potential, Karp's theorem (V ≤ 5000), exhaustive periodic search |
| `half_extension_independent.py` | Independent half-extension experiment (right-to-left binary branching, test at the smallest term), plus the distribution of left-half sizes over all global optima and the price of commitment |
| `sandwich_and_prefix.py` | Exact R_{k,D}(n) by max-plus DP with proven repeat; R = r_k for n ≤ L (OEIS); exact optimal constant C*; quasi-periods and transients; r_k-only sandwich bounds (Theorem A) |
| `prefix_bruteforce_check.py` | Graph-free branch-and-bound re-check of R_{k,D}(n) (381 values) |
| `uniqueness_check.py` | Classification of all optimal periodic orbits (tight subgraph under the Howard potential, then Tarjan SCC) |
| `constraint_cores_independent.py` | Exact density of all 256 step families S ⊆ {1..8}, k = 3 |
| `period_check_D19.py` | Periodic words at D = 19: exact maxima for p ≤ 40, and "can 8/27 be beaten?" up to the period reached in the time box |
| `oeis_crosscheck.py` | Codex outputs vs A003002/3/4, A262347, A051013, A066369 (+ own k = 5 counts) |
| `doubling_defects.py` | Δ(m) = 2r_k(m) − r_k(2m) from the OEIS b-files (k = 3..6) |
| `results_*.json` | Outputs of the scripts above |
| `logs/` | stdout/stderr and timings of every run, including the reproduction runs of the Codex scripts |
| `copies/` | `codex_verify/` (verify mode, critical_orbit, constraint_cores), `codex_generate/` (regenerated `certificates.json`), `half_extension_run/` (regenerated JSON), `period19_run/` |
| `oeis_downloads/` | OEIS b-files fetched 2026-11-29 (untrusted data; read only by `-I` scripts) |
| `literature_downloads/` | Raff–Zeilberger 2024 addendum input/output (`inENDREplus1.txt`, `oENDREplus1.txt`) |
| `inventory/` | Recursive SHA-256 inventories of the whole project folder at start and end, plus their diff |
| `MANIFEST.sha256` | SHA-256 of every file in this folder (except itself) |

## Reproduce (Python 3.12; numpy needed only by `sandwich_and_prefix.py`)

```text
cd erdos142-opus-computation\cross_model_audit
py -3.12 -B independent_density.py --codex copies/codex_verify/certificates.json --out results_independent_density.json --periodic 24
py -3.12 -B half_extension_independent.py --codex copies/half_extension_run/half_extension.json --out results_half_extension_independent.json
py -3.12 -I -B sandwich_and_prefix.py --codex copies/codex_verify/certificates.json --oeis oeis_downloads --out results_sandwich_prefix.json
py -3.12 -B prefix_bruteforce_check.py
py -3.12 -B uniqueness_check.py --out results_uniqueness.json
py -3.12 -B constraint_cores_independent.py results_constraint_cores_independent.json
py -3.12 -B period_check_D19.py --D 19 --pmax 72 --out results_period_check_D19.json
py -3.12 -I -B oeis_crosscheck.py --codex-half copies/half_extension_run/half_extension.json --codex-cert copies/codex_verify/certificates.json --oeis oeis_downloads --mine results_half_extension_independent.json --out results_oeis_crosscheck.json
py -3.12 -I -B doubling_defects.py oeis_downloads results_doubling_defects.json
```

Reproduction of the Codex scripts (run inside the respective `copies/` subfolder):
`py -3.12 -B half_extension.py --output half_extension_regenerated.json`, `py -3.12 -B verify_halves.py`,
`py -3.12 -B finite_range.py generate`, `py -3.12 -B finite_range.py verify`, `py -3.12 -B critical_orbit.py`,
`py -3.12 -B constraint_cores.py verify`, `py -3.12 -B period19.py`.

Wall times on the shared 24-core machine: about 68 s, 2 s, 23 s, 90 s, 31 s, 34 s, ≤ 20 min (time-boxed), 4 s.

## Changes to copied code

None. The copies are byte-identical to the originals (see `MANIFEST.sha256` and `inventory/`). Running
`generate` inside `copies/codex_generate/` wrote a new `certificates.json` there, byte-identical to the
original. Running `half_extension.py` inside `copies/half_extension_run/` wrote
`half_extension_regenerated.json` and `half_extension_regen_timed.json`, both byte-identical to
`half_extension.json`.
