# verified_sat — formally verified re-check of the G2 UNSAT certificates (Grok lane, round 4)

**December 1 replay (computer-assisted).** The independent run regenerated and verified all 312 finite proofs, matching 6,714,592,070 LRAT bytes to the historical digests. Its reader also checks the lower-bound witnesses for all 326 input rows and distinguishes the 14 trivial upper thresholds. [Per-case receipts, methods and verifier](replay-2026-12-01/README.md)


**Result (30 Nov 2026 PT, box):** all **312 of 312** nontrivial UNSAT rows of `../g2_k{3,4,5,6}.jsonl`
(the r_k(N) upper bounds "no k-AP-free subset of [1, N] with `threshold` = r_k(N)+1 elements") were checked
by **cake_lpr**, the CakeML LRAT checker whose correctness is proved in HOL4 down to machine code:
every row gives `s VERIFIED UNSAT`.

| k | rows | N range | drat-trim s | cake_lpr s | largest LRAT |
|---|---|---|---|---|---|
| 3 | 75 | 3–77 | 784.7 | 106.2 | 323 MB |
| 4 | 64 | 4–67 | 1051.8 | 112.9 | 463 MB |
| 5 | 98 | 5–102 | 603.5 | 62.6 | 596 MB |
| 6 | 75 | 6–80 | 435.6 | 60.8 | 431 MB |

Chain per row (`lrat_replay.py`): rebuild the CNF with `../g2_sat_cert.py` and match the archived CNF
SHA-256 (312/312 match); regenerate the glucose4 DRUP proof and match the archived proof SHA-256 (312/312
match, i.e. the archived proof byte for byte); `drat-trim -L` → LRAT (VERIFIED); `cake_lpr` on the LRAT.
`results.jsonl` holds one line per row, including the LRAT SHA-256 (proof files are deleted; rerun to
regenerate them).

**Trusted base.** The Lean theorem [satisfies_rows_iff_apFree](../../../lean/ProgressionClauses.lean) checks the progression-clause semantics for all interval lengths and $k\ge 2$. The [G2 counter theorem](../../../lean/G2SequentialCounter.lean) proves that its ordered clauses admit auxiliary values exactly when at least the target number of sites are selected. The combined projection includes the progression restrictions. The [finite replay](../../../lab/astra_audit/check_lean_clauses.py) exports both families, compares the numbered counter rows to an independent Python reconstruction and recovers all 312 archived DIMACS hashes. The numbering, byte serialization and parsing still lack a general correctness proof. The [different order-encoded prefix counter](../r3_212/README.md) used in the $r_3(212)$ experiment has a separate Lean theorem. The CakeML verdict establishes unsatisfiability of the supplied CNF. The lower bounds (witness sets) are separate and checked in Python.

Tools: cake_lpr at CakeML commit 033aad5 ("Final release"; `cake_lpr.S` SHA-256 checked, built with
make; run with `--CML_HEAP_SIZE=2048 --CML_STACK_SIZE=256`); drat-trim 2e3b2dc.

## Check the archive or run a fresh proof

The standard-library command below checks the identities, thresholds, recorded success
flags and coverage of the 312 archived cases. The historical receipts record agreement
with the input hashes. The input ledgers hold the actual CNF and DRUP digests.

```sh
python -B grok-dossier/lab/verified_sat/lrat_replay.py --check-archive
```

For a fresh replay of $k=3$, $N=4$, install the archived solver version
(`python-sat==1.9.dev25`), then supply the two checker executables.

```sh
python -B grok-dossier/lab/verified_sat/lrat_replay.py --case 3 4 \
  --drat-trim /path/to/drat-trim --cake-lpr /path/to/cake_lpr \
  --output replay-k3-n4.jsonl
```

The replay reconstructs the formula at the recorded threshold, requires both input
digests to match, and runs the checkers on that instance and its proof. A success
receipt requires a nonempty LRAT, successful checker exits, and a single matching
verdict from each checker. A timeout aborts that run. New receipts carry the source
and executable hashes. The driver resumes from successful entries matching the
current inputs and executables. To replay the full table in partitions, invoke
`lrat_replay.py WORKER WORKERS` once per worker, selecting a private output file for each run.

**computer-assisted.** A fresh replay reproduced the archived CNF, DRUP and LRAT
hashes of all 16 cases with zero DRUP proof lines, plus $(k,N)=(3,12),(4,13),(5,21),(6,22)$.
Each of the 20 LRATs received `s VERIFIED UNSAT`. The G2 writer serializes a
zero-line DRUP as a single LF byte. Its SHA-256 starts with `01ba4719`.
The empty-proof regression pins that convention to the source row for $(3,4)$.

The program finds `drat-trim` and `cake_lpr` on `PATH` or accepts their paths as shown above.
It compares the translated LRAT's digest and byte length to the historical receipt before saving success.

The default partition balances the recorded checking times. To reproduce the original assignment, use
`--schedule historical` with the original worker number and count. Workers may share a private
`--output` on a filesystem supporting local file locks and atomic replacement. Concurrent attempts
at a case can repeat the computation, and the checkpoint retains one current success for that case.
An interrupted write leaves the previous checkpoint readable. A stale or failed entry is retried.

## December 1 full replay

**Computer-assisted.** Two overlapping runs on one workstation supplied fresh receipts for all 312 archived upper-threshold cases. One stream checked 57 cases and the other checked 295, with 40 in common. The combined run matched all 936 formula, DRUP and LRAT digests. The proofs totaled 6,714,592,070 LRAT bytes. Each accepted case required successful exits and affirmative status lines from both checkers. On an empty LRAT control, CakeML exited zero without its affirmative verdict; the replay rejected it. The [run receipt](full-replay-20261201.json) records the six input hashes, checker versions, disjoint selection of cases from the two streams and the ordered digest. Reproduce the individual cases with the commands above.
