# r₃(212) cube-and-conquer attempt, 2 December 2026 (US Pacific) — partial, undecided

**unchecked.** This run did not decide r₃(212). Its value stays in {43, 44}. No SAT witness was found and
no cube has a verified UNSAT proof. Nothing here is a certificate for r₃(212).

## Instance

`r3_212_44_sb.cnf` (8,594 variables, 575,259 clauses, SHA-256
`411c4be14ee53cd2343bba7c12998928d48d90b274b4d5578c11a85c64c958ef`) is the `gen_cnf.py 212 44` instance
(SHA-256 `af8b5e34648664243d74dbaa5d37ee1bdcd31fd66d6833b3d2f9eb903d463c7e`) plus two unit clauses `x_1`, `x_212`.
The units are sound: a 44-element 3-AP-free subset of [1,212] that omits either endpoint lies in an interval of
length 211, and r₃(211) = 43. Sites 1 and 212 form a reflection pair, so the units are compatible with the
encoder's reflection constraint. Rebuild byte-for-byte:

```sh
python -B grok-dossier/lab/r3_212/gen_cnf.py 212 44 grok-dossier/lab/bA003002.txt base.cnf
python -B grok-dossier/lab/r3_212/cnc-20261202/make_sb.py base.cnf r3_212_44_sb.cnf
```

## Cubes and cover

`march_cu` (github.com/marijnheule/CnC, `-l 128 -d 8`) produced 128 cubes in 1.0 s (`march_cubes.icnf`, SHA-256
`353491fc3a08052d913e986454907d8d183a37d0e64eb3bfe3fbfb2046ed800f`). **verified.** The cubes cover every assignment:
`cover.cnf` is exactly the 128 negated cubes, and CaDiCaL's binary LRAT `cover.lrat` for it is accepted by `cake_lpr`
(`s VERIFIED UNSAT`). If every cube were UNSAT with a checked proof, this cover would complete the argument. That did not happen.

```sh
cake_lpr grok-dossier/lab/r3_212/cnc-20261202/cover.cnf grok-dossier/lab/r3_212/cnc-20261202/cover.lrat
```

## What ran (all times US Pacific, 2 Dec 2026)

| Step | Result |
|---|---|
| Single kissat `--unsat` on the whole SB instance, 06:20:47 → about 08:20 | `s UNKNOWN` after 7,193.15 s, 54 MB RSS ([excerpt](single_kissat_2h.txt)). The 7.4 GB incomplete binary DRAT was deleted. |
| CaDiCaL with live LRAT, 7 workers, from 08:40:10 | Aborted after about 100 s: each proof grew about 5 MB/s. |
| kissat no-proof probe, 180 s per cube, from 08:47:14 | 21 of 21 cubes UNKNOWN at 180 s; stopped at 08:57:24. |
| kissat with DRAT, 7 workers, from 08:57:24 | Aborted at 09:00:19: about 2.2 MB/s per job (2.5 GB in 160 s) would have filled the disk before the deadline. |
| Hybrid farm ([cnc_hybrid.py](cnc_hybrid.py)), 09:00:31 → 11:55:28, deadline 11:39:59 | 7 cubes attempted (0–6), each UNKNOWN at the 9,567 s limit. 121 cubes skipped after the deadline (about 929 s past it). 0 UNSAT, 0 SAT, 0 proofs. |

The hybrid farm ran up to 7 no-proof kissat jobs and would have re-solved any UNSAT cube with a binary DRAT, one at a
time, checked it with `drat-trim`, hashed it and deleted it. No cube reached UNSAT, so no proof was written.
[summary.json](summary.json): `A_counts` `{"UNKNOWN": 7, "SKIPPED": 121}`; `A_unsat`, `A_sat`, `B_verified`, `B_sat`,
`B_other` all empty. Per-cube rows are in [receipts.jsonl](receipts.jsonl) (including the 21 probe rows) and the event
log is [run_log.txt](run_log.txt) (the box's `kissat_run.log`, renamed because `.gitignore` drops `*.log`). The script records the box paths it ran with.

## Bottom line

Solved 0 of 128 cubes. Each of the seven easiest-indexed cubes resisted about 2 h 39 min of kissat. A decision needs
far more compute per cube, a finer split, or a stronger encoding. Status of r₃(212): **open**.
