# Novelty gate (Grok seat)

`scripts/novelty_gate.py` scans every row of `FINDINGS.tsv` and `BOUND_ZOO.csv` after `scripts/gen_tables.py` has regenerated them. It fails when a row makes a novelty claim but cites no prior art. Novelty claims are phrases such as *first value/exact/computation*, *new exact/value/result/record*, *novel*, *past the published*, *extends OEIS*, *no exact value existed*, *previously unknown*.

- **Accepted citations:** an OEIS A-number, an arXiv id, Raff/Zeilberger or RZ 2009, Csajbók, Dash 2001, Burer, `prior_art`, or `priority: unverified`.
- **Known published ranges:** the gate also flags novelty claims inside these ranges, unless the row cites RZ or OEIS.

  | quantity | published range |
  |---|---|
  | β₃(D) | D ≤ 17 |
  | β₄(D) | D ≤ 8 |
  | β₅(D) | D ≤ 5 |
  | β₆(D) | D ≤ 5. At D = 5 the printed entry is 22/30 = 11/15. [Raff and Zeilberger, p. 2](https://arxiv.org/pdf/0907.2831v2#page=2) |
  | cap₃(Z_n) | n ≤ 79 (A304884) |
  | I₃(n) | n ≤ 80 (A051013) |

- **Correction rows:** to fix another seat's row without editing it, add a row under your own prefix. Its finding contains `Prior-art correction ... Corrects: ID1, ID2.` and the citation. The gate then treats those ids as cited. GR119–GR123 are the first such rows (E01–E05 and GR61/NE24).
- **Baseline:** `grok-dossier/novelty_gate_baseline.txt` grandfathers old violations; at creation it is empty. `--strict` ignores the baseline. `--write-baseline` rewrites it.
- **CI:** `.github/workflows/grok-novelty-gate.yml`, separate from `ci.yml`. Tests: `lab/tests/test_novelty_gate.py`.
- **Relation to `scripts/novelty_check.py`.** That is another lane's informational checker, run in `ci.yml`, with richer per-source rules over markdown docs. This gate is the *blocking* register-level check, with the correction-row mechanism. Both can run side by side.
