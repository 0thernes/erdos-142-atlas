# Grok seat lab

Everything here is reproducible on a small Linux box with about 2 GB of RAM. No asymptotic fits are made: every result is a statement about the finite range it covers. Hashes of all files are in `MANIFEST.sha256`.

## Environment (as run 2026-11-29 PT)
- Python 3.13.5 in a venv. Packages: python-sat 1.9.dev25 (Glucose 4 with DRUP output, CaDiCaL 1.9.5), ortools 9.15.6755 (CP-SAT), mpmath 1.4.1.
- drat-trim, git HEAD 2e3b2dc0ecf938addbd779d42877b6ed69d9a985 (2024-11-25), built with gcc 14.2.0: `gcc -O2 -o drat-trim drat-trim.c`.
- Memory watchdog: lab jobs above 1.6 GB RSS were killed and logged in `watchdog.log`.
- Set up with `python3 -m venv venv && venv/bin/pip install python-sat ortools mpmath`. Edit the `DT=` path in `g2_sat_cert.py` to point at your drat-trim.

## Inputs
OEIS b-files, fetched 2026-11-29 PT with a browser user-agent (the first, plain fetch came back empty):

| file | sha256 |
|---|---|
| bA003002.txt (r_3, N≤211) | 6efd1e6a5cb92fe7… (full hash in MANIFEST) |
| bA003003.txt (r_4) | d6c2fd25967bbaaf… |
| bA003004.txt (r_5) | 4411f3d82de622fa… |
| bA003005.txt (r_6) | 4049431372f639f2… |

These match the copies in the Opus dossier.

## Scripts
| id | script | command | output | what it shows |
|---|---|---|---|---|
| G1 | g1_consistency.py | `python3 g1_consistency.py` | g1_consistency.json | increments in {0,1}, subadditivity, k-monotonicity, the β sandwich on all 24 atlas entries, and the random-alteration heuristic at N=211 |
| G2 | g2_sat_cert.py | `python g2_sat_cert.py k Nmin Nmax` (run as k=3 1..211, k=4 1..142, k=5 1..115, k=6 1..147 under `timeout 10800`; the k=3 run was split 1..40 and 41..211) | g2_k{k}.jsonl, g2_k{k}.log | SAT witness at r(N), re-checked in Python; Glucose 4 DRUP UNSAT proof at r(N)+1, checked by drat-trim; CNF and proof sha256 for each N. The large CNF and proof files lived in /tmp and are **not** shipped. Regenerate them and compare the hashes. |
| G3 | g3_maker_breaker.py, g3_validate.py | `python3 g3_maker_breaker.py` then `python3 g3_validate.py` | g3_maker_breaker.json, g3.log | exact Maker–Breaker thresholds; the naive minimax cross-check covers k=3 and k=4 Maker-first |
| G3b | g3b_k5.py | `python3 g3b_k5.py` | g3b.log | k=5 Maker-first loses for N≤19; the N=20 run was killed at 1.6 GB |
| G4 | g4_supersat.py | `python g4_supersat.py 3 80` (stopped by timeout or by hand; see the max N in the JSON) | g4_supersat_3_80.json, g4.log | exact minimum number of 3-APs at sizes r+1 and r+2 (CP-SAT OPTIMAL; trusted solver, no certificate) |
| G5 | g5_salem_spencer_limitset.py | `python3 g5_salem_spencer_limitset.py` | g5_salem_spencer_limitset.json | the Salem–Spencer ratio sweeps [1, 2^{log₃2}] |
| G6 | g6_formula_screen.py | `python3 g6_formula_screen.py` | g6_formula_screen.json | exact necessary-condition screen for candidate formulas |
| build | ../tools/build.py | `python3 ../tools/build.py` | ../FINDINGS_PROPOSED.tsv, ../tools/report_table.md, ../tools/build_summary.json | the R-row table; whitelist checks on classes and labels |

## Trust boundaries
- **G2.** drat-trim checks that the hashed CNF is UNSAT. Whether that CNF faithfully encodes the problem depends on `cnf()` in g2_sat_cert.py and on pysat CardEnc (seqcounter). That encoder is unverified (R70). Witnesses are checked independently in plain Python.
- **G4.** Results rely on CP-SAT's optimality claim. No certificate.
- **G3.** Results come from exhaustive search code. The k=4 Breaker-first value 17 has no independent cross-check.
- Everything was run in one session on one machine. No independent re-run yet.

## Results snapshot
See `../tools/build_summary.json`, which is generated from the result files, and WHITE_PAPER §5.
