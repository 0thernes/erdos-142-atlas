# Cyclic words at cutoff 22 versus 11/27, periods 23–48

These receipts certify that no cyclic 0/1 word of period \(P\in\{23,\ldots,48\}\)
beats density \(11/27\) while avoiding every 4-term progression of difference
\(1\) through \(22\). For each \(P\), the SAT instance asks for weight at least
\(\lfloor 11P/27\rfloor+1\). CaDiCaL (LRAT, no-binary, `--unsat`) returned
`UNSATISFIABLE` and cake_lpr returned `s VERIFIED UNSAT` on every period.

The exact unrestricted density \(\beta_4(22)=16/39\) comes from the
[period-78 construction and affine upper certificate](../../../lab/cutoff22-future/README.md).
The finite-period SAT result checks the earlier search in
`grok-dossier/lab/prefix_cert/cyclic_lower.py`. The largest LRAT trace,
at period 48, has 1,527,824,995 bytes. The [independent replay](independent-replay/README.md)
gives the tool revisions, per-period digests, positive verdicts and empty-proof control.

## Reproduce

Requires Python 3 with `pysat`, a CaDiCaL binary that writes ASCII LRAT, and
`cake_lpr`. The 1 December 2026 (America/Los_Angeles) replay used:

```
/workspace/tools/venv/bin/python -u grok-dossier/certs/cyclic_k4_d22/prove_cyclic.py \
  --cadical /workspace/tools/cadical/build/cadical \
  --cake-lpr /workspace/tools/cake_lpr/cake_lpr \
  --out /tmp/cyc_k4_d22
```

Timeouts in the script are 300 s for \(P\le 40\) and 1200 s for \(P\ge 41\).
Compare the resulting `/tmp/cyc_k4_d22/results.jsonl` hashes with
`results.jsonl` in this directory. Do not commit the `.lrat` files.

## Independent period-35 replay

**Computer-assisted, 1 December 2026.** With Python 3.12.3 and
`python-sat==1.9.dev25`, the period-35 run regenerated the 216-variable,
1,337-clause CNF with its archived SHA-256. CaDiCaL 2.1.2 emitted a different
44,743,490-byte LRAT for the same formula. The CakeML checker accepted this
proof. This excludes cyclic supports of weight 15 or greater at period 35
and cutoff 22. The [replay receipt](period35-replay.json) records the command,
executable digests, proof digest and exit statuses. Add `--from-P 35 --to-P 35`
to the command above to repeat this case.

The driver requires CaDiCaL to return 20 with one UNSAT verdict, a nonempty
trace for the archived CNF, and the checker to return zero with one verified
UNSAT verdict. It reports whether the new trace matches the archived trace.

## Check (no solvers)

```
python3 -B grok-dossier/certs/cyclic_k4_d22/check_receipts.py
```
