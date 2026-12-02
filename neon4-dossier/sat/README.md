# Neon4 Verified-LRAT SAT Proof Suite (`neon4-dossier/sat`)

Self-contained, zero-dependency, independently replayable **LRAT** (Linear Resolution Asymmetric Tautology) SAT proof suite for Erdős #142 finite-frontier exact values, saturation lower bounds, cyclic capacities, classical van der Waerden numbers, finite-group / cap-set bounds, and finite-interval bounded-difference cross-checks.

## Architecture

1. **Solver (`CaDiCaL 2.1.2`)**: generates UNSAT proofs in ASCII LRAT format (`--lrat`, `--no-binary`) together with exact matching SAT witnesses one cardinality step below every threshold.
2. **Independent Pure-Python LRAT Checker ([lrat_checker.py](lrat_checker.py))**: zero external dependencies; checks DIMACS parsing, clause ID monotonicity/uniqueness, explicit deletion semantics (forbidding reuse of deleted IDs), full RUP and RAT verification with ordered hints, and empty-clause derivation.
3. **Machine-Checked Soundness Bridge ([SatTotalizerSound.lean](../lean/Neon4Erdos142/SatTotalizerSound.lean))**: proves in Lean 4.35.0 (verified across 5 independent Lean kernels, zero `sorry`) that UNSAT of the totalizer + $k$-AP-free CNF implies every valid $k$-AP-free subset $S \subseteq \{0,\dots,N-1\}$ satisfies $|S| < T$.
4. **SB38 Negative-Control Tamper Suite ([test_sat_lrat.py](test_sat_lrat.py))**: replays every saved `.cnf` / `.lrat` certificate on disk against its SHA-256 receipt in `results/lrat_certificates.jsonl` and verifies that 6 distinct proof/CNF corruptions are deterministically rejected:
   - truncated proof,
   - corrupted hint ID,
   - missing/non-empty final clause,
   - reuse of a deleted clause ID,
   - duplicate clause ID,
   - malformed DIMACS header.

## Six Certified Families (78/78 VERIFIED UNSAT + Exact SAT Witnesses)

| Family | Track / Tag | Coverage | Count |
| --- | --- | --- | ---: |
| 1. Dual-encoder $r_k(N)$ | `SB01`–`SB04`, `INF5` | Exact $r_3, r_4, r_5, r_6$ certified under **two independent cardinality encoders** (Sinz sequential counter `seq` and Bailleux–Boufkhad totalizer `tot`), verifying encoder agreement | 44 |
| 2. Exact saturation $s_k(N)$ | `SB25` | Exact minimum maximal $k$-AP-free sets $s_3(8..30)$ and $s_4(8..20)$ | 13 |
| 3. Cyclic 3-AP capacity $\mathrm{cap}_3(\mathbb{Z}_n)$ | `SB26`, `MC01` | Exact OEIS `A304884` values (including even-period order-2 step) for $n \in \{8, 13, 14, 19, 20, 23, 26, 29, 31\}$ | 9 |
| 4. Classical van der Waerden | `SB32` | Exact $W(2;3) = 9$ and $W(2;4) = 35$ | 2 |
| 5. Finite-field & finite-group caps | `SB27`, `SB31` | $\mathrm{cap}_3(\mathbb{F}_3^2) = 4$, $\mathrm{cap}_3(\mathbb{F}_3^3) = 9$, non-abelian Heisenberg $\mathrm{cap}_3(H(\mathbb{Z}_3)) = 9$, and $\mathrm{cap}_4(\mathbb{Z}_4^2) = 10$ | 4 |
| 6. Finite-interval bounded-difference $f_{k,D}(n)$ | `SB36` | Exact cross-checks for $(k,D,n) \in \{(3,1,12), (3,3,16), (3,4,18), (4,4,15), (5,5,15), (6,5,15)\}$ | 6 |

## Reproduction

```bash
# Re-verify all saved compact .cnf/.lrat certificates + all 6 SB38 negative-control tamper tests (< 0.5s, no SAT solver required):
python -B -m unittest discover -s neon4-dossier/sat -p "test_*.py" -v

# Regenerate and verify all 78 LRAT proofs from scratch (requires CaDiCaL, ~9s):
python -B neon4-dossier/sat/lrat_certify.py
```
