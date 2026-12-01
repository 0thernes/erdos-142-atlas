# Full replay of the finite G2 certificates

**computer-assisted.** For each nontrivial entry in the four finite G2 tables, this replay reconstructs the instance at threshold $r+1$, regenerates its Glucose 4 DRUP, translates that proof into LRAT with `drat-trim`, and runs `cake_lpr` on the instance and LRAT. The tab-separated receipt records the input and both proof digests, the LRAT length, and the two successful checker verdicts. The expected input and DRUP digests come from the original G2 rows. The expected LRAT digest and length come from the earlier CakeML receipts. [Portable receipts](cases.tsv) · [Run provenance](run.json) · [Original certificates and replay instructions](../README.md)

| Progression length $k$ | Interval lengths $N$ | Checked upper bounds |
|---|---|---:|
| 3 | 3–77 | 75 |
| 4 | 4–67 | 64 |
| 5 | 5–102 | 98 |
| 6 | 6–80 | 75 |

**verified.** The following standard-library command compares every new row with both archived tables. It checks identities, threshold, coverage, uniqueness, all three digests, LRAT length, both verdicts, and the digest of the portable table. It also verifies all 326 deposited lower-bound witnesses. For each pair of occupied sites, it takes their positive difference and tests whether they start a full progression in the support. This includes 14 rows where the upper threshold exceeds the interval length. The number of nontrivial upper-bound rows and their LRAT byte sum are printed at the end.

```sh
python -B grok-dossier/lab/verified_sat/replay-2026-12-01/verify.py
```

To regenerate the proofs from source, run this command on Linux with CPython 3.12, `python-sat==1.9.dev25`, and the two named checker executables. With worker zero of one, the driver attempts all cases. Its fresh output can be kept outside the source tree. The original solver inputs and replay driver were taken from atlas commit `a79f973`. The source digests, wheel digests, checker revisions and executable digests are recorded in `run.json`. [Pinned replay driver and archived receipts](https://github.com/0thernes/erdos-142-atlas/tree/a79f97368f35b2ef9899f1f78fc5fb25814a3be3/grok-dossier/lab/verified_sat) Interrupted workers sometimes left complete CNF and DRUP files. On resumption the driver compared both files with the original G2 digests before performing fresh DRAT elaboration and CakeML checking. The run record gives the durable receipt count at each restart and lists the reused inputs identified in the final per-case logs.

```sh
python -B grok-dossier/lab/verified_sat/lrat_replay.py 0 1 \
  --drat-trim /path/to/drat-trim --cake-lpr /path/to/cake_lpr \
  --output /path/to/new-g2-replay.jsonl
```

Each verdict rules out the indicated size for the supplied Boolean instance. The finite extremal equality also uses its matching lower-bound witness and the correspondence between the instance and the interval problem. Lean proves the progression-clause correspondence and the existential projection of the G2 sequential counter onto the selected sites. The executable correspondence check compares the exported signed clauses with each archived DIMACS input. The case $N=212$ for $k=3$ lies outside this table. [Progression-clause theorem](../../../../lean/ProgressionClauses.lean) · [G2 counter projection](../../../../lean/G2SequentialCounter.lean) · [Encoding correspondence](../../../../lab/astra_audit/encoding-proof.md)

**verified.** A positive control used the archived $(k,N)=(3,12)$ proof. Replacing its LRAT with an empty file or replacing its CNF with a satisfiable one-unit formula caused the checker to withhold its success verdict. All three invocations returned process status zero. The driver requires the literal `s VERIFIED UNSAT` and a successful exit. The input hashes, proof hashes, standard output and diagnostics of these controls appear in [run.json](run.json).
