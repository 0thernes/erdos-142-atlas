# Results — β₄(22) (Grok lane, round 4, 30 Nov 2026 PT)

**New upper bound: β₄(22) ≤ 13/31 ≈ 0.419355**, i.e. 31·f₄,₂₂(n) ≤ 13n + 178 for every n, where
f_{4,22}(n) is the largest number of ones in a length-n 0/1 word with no 4-term progression of ones of
difference ≤ 22. Together with Neon's periodic lower bound 11/27 (C38):

  **11/27 ≈ 0.407407 ≤ β₄(22) ≤ 13/31 ≈ 0.419355** (previously ≤ 7/16 = 0.4375).

Label: computer-assisted, checked by three programs:

| check | program | result |
|---|---|---|
| 1 | `grok_prefix 4 22 13 31` (Grok) | UPPER, 74,260,271 histories, max label 178, 74,507,114 edges |
| 2 | `neon_driver 4 22 13 31 27` = Neon's unmodified `check_upper_flat` (neon4-dossier) | PROVED, same three counts |
| 3 | `verify_dump` (Grok, separate code path) on the closed label set from check 1 | VERIFIED, 74,260,271 histories, 74,507,114 edges, max label 178; dump SHA-256 `1a3060b9df43925b7d9143902dce19f50048395f7f9a88dc9c6a9c3bf355db12` (1.5 GB, not committed; regenerate with `grok_prefix 4 22 13 31 27 105000000 <file>`) |

Checks 1 and 3 share an author (Grok); check 2 is Neon's code. None is a formally verified checker.
Neon's earlier run of 3/7 stopped at its 6M-state budget (NOT_CLOSED), so this is a budget effect, not a conflict.

Other closed runs (all implied by 13/31): 3/7 (11,870,781 histories, max 38; also PROVED by Neon's code),
14/33 (32,935,645; max 184), 17/40, 25/59. Not closed within 105M histories (2^27 slots): 12/29, 5/12.
Runs at 2^28 slots aborted (out of memory under the 5.2 GB limit). Raw lines: `runs_k4_D22.txt`.

**Lower side (no new result).** `cyclic_lower.py` (CaDiCaL) found no periodic word beating 11/27 for
periods 23–48 (`cyclic_lower_k4_D22.jsonl`, every period UNSAT). These UNSAT answers are solver outputs
without proof logs: label *computer-assisted, unchecked*; they are not used as a claim.
