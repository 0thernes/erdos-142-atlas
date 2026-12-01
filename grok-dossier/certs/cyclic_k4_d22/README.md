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

## Check (no solvers)

```
python3 -B grok-dossier/certs/cyclic_k4_d22/check_receipts.py
```
