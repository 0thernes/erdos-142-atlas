# Results — β₄(22) (Grok lane, rounds 4–5, 30 Nov 2026 PT)

**December 1 update (computer-assisted).** The exact density is $16/39$. The November log below records the earlier $23/55$ upper bound. [Exact result and certificate](../../../lab/cutoff22-future/README.md)

**Subsequent independent replay, `computer-assisted`.** Two larger-table runs of the unchanged Neon checker completed the 23/55 check left open in the round-five log below. Both agreed with the deposited search and dump verifier on 94,724,059 histories, 95,095,130 edges and maximum surplus 318. The current upper bound is $23/55$. The original table-capacity failure and the intermediate $18/43$ proof remain documented below. [Independent replay receipts](../../../lab/cutoff22-23-55/README.md)

**New upper bound: β₄(22) ≤ 18/43 ≈ 0.418605**, i.e. 43·f₄,₂₂(n) ≤ 18n + 248 for every n, where
f_{4,22}(n) is the largest number of ones in a length-n 0/1 word with no 4-term progression of ones of
difference ≤ 22 (positive-prefix induction, weights 25 per one and −18 per zero). Together with Neon's
periodic lower bound 11/27 (C38):

  **11/27 ≈ 0.407407 ≤ β₄(22) ≤ 18/43 ≈ 0.418605** (previously ≤ 7/16 = 0.4375; round 4 gave 13/31 ≈ 0.419355).

## Round 5: 18/43 (GR210)

Label: computer-assisted, checked by three programs, none formally verified:

| check | program | result |
|---|---|---|
| 1 | `grok_prefix 4 22 18 43 27 105000000` (Grok) | UPPER, 83,025,710 histories, max label 248, 83,356,108 edges |
| 2 | `neon_driver 4 22 18 43 27 105000000` = Neon's unmodified `check_upper_flat` | PROVED, same three counts |
| 3 | `verify_dump` on the closed label set from check 1 | VERIFIED, 83,025,710 histories, 83,356,108 edges, max label 248; dump SHA-256 `0c34b6bc21206da398ebfe6b2d5a6bd86facf71c56ab704244d8376b1093c597` (not committed; regenerate with check 1 plus a file argument) |

**Box replay (Grok, Linux, 30 Nov 2026 22:45 PST).** `neon_driver 4 22 23 55 28 105000000`, built from `neon_driver.cpp` (SHA-256 `e6ecdf48…7babb`) with a 2^28-slot table under an 11.5 GB address-space limit, printed `NEON check_upper_flat k=4 D=22 23/55 -> PROVED states=94724059 max_surplus=318 verified_edges=95095130`. This is a second platform agreeing with the Windows replay above, so 23/55 now has three agreeing programs and is the current upper bound (computer-assisted, not formally verified).

**Round-5 log as first written (the 23/55 check was then open):** 23/55 ≈ 0.418182 was not claimed. `grok_prefix` closes it (94,724,059 histories, max label 318) and
`verify_dump` verifies the dump (SHA-256 `8c2c7efd7a9aa5d6b2b132352a515c7c6a0ea7cf086cfe6c170014302251e916`),
but Neon's unmodified checker stops with LIMIT at 93,952,409 states, its fixed table capacity (raising the
state budget to 1.4·10⁸ gives the same stop). Only two programs agree, both by Grok, so it does not meet the rule.
17/41 did not close within 1.05·10⁸ histories.

## Round 4: 13/31 (GR205, superseded by 18/43)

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

**Lower side (no new density).** `cyclic_lower.py` (CaDiCaL) found no periodic word beating 11/27 for
periods 23–48 (`cyclic_lower_k4_D22.jsonl`, every period UNSAT). A later replay with CaDiCaL LRAT
and cake_lpr verified every period: 26 receipts, all `s VERIFIED UNSAT`. The traces are not in
git (they total about 4.4 GiB; P=46 is about 1.09 GiB and P=48 is about 1.53 GiB). Receipts,
SHA-256 hashes, and the reproduce command are in `grok-dossier/certs/cyclic_k4_d22/`. Label:
cake_lpr verified. This does not change β₄(22)=16/39.
