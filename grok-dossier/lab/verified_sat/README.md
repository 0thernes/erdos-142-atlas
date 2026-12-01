# verified_sat — formally verified re-check of the G2 UNSAT certificates (Grok lane, round 4)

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

**Trusted base.** The Lean theorem [satisfies_rows_iff_apFree](../../../lean/ProgressionClauses.lean) checks the progression-clause semantics for all interval lengths and $k\ge 2$. The [replay](../../../lab/astra_audit/check_lean_clauses.py) exports those clauses and reconstructs all 312 archived CNF hashes with a Python cardinality counter. The G2 sequential cardinality counter and DIMACS serialization remain outside this Lean proof. The [different order-encoded prefix counter](../r3_212/README.md) used in the $r_3(212)$ experiment has a separate Lean theorem. The CakeML verdict establishes unsatisfiability of the supplied CNF. The lower bounds (witness sets) are separate and checked in Python.

Tools: cake_lpr at CakeML commit 033aad5 ("Final release"; `cake_lpr.S` SHA-256 checked, built with
make; run with `--CML_HEAP_SIZE=2048 --CML_STACK_SIZE=256`); drat-trim 2e3b2dc.
