# `lab/sa2_exact_limit/` — Exact Zero-Gap `lim U(N)/N = 6/13` & Quadratic All-Round `SA_t` Ladder

Independent exact-arithmetic (`fractions.Fraction`) verification and negative tamper suite accompanying [`lean/SA2ExactSixThirteenths.lean`](../../lean/SA2ExactSixThirteenths.lean).

## What Is Verified

1. **Pointwise 5-Inequality Triple Cancellation (`A_pointwise`, `B_pointwise`)**:
   - `A(t, d) = C1 + C2 + C3 + C4` cancels all degree-3 `y3` terms identically at every shift `t` and scale `d`, with zero degree-3 remainder terms.
   - `B(t, d)` uses a single `ap2_00` on `(t, t+3d, t+6d)` with pair `(t+2d, t+4d)`, where all three degree-3 triples are 3-APs.
   - Combining `8*A + B` yields `39 * S1 ≤ 18 * T * D + [10(G(d)-G(2d)) + 2(G(4d)-G(2d)) + 8(G(9d)-G(d))] + 356 d D`.
   - Summing over `d = 2^a 9^b` (`0 ≤ a, b < L`) collapses all pair sums by 1D telescoping, proving `lim_{N → ∞} U(N)/N = 6/13` with zero gap (matching the exact all-`N` lower bound `(D=13, y1=6, y2=2, y3=0)`).
2. **All-Round Quadratic Sherali–Adams Ladder (`Q7`)**:
   - Verifies `(D = t^2 + 3t + 3, y1 = 2(t+1), y2 = 2, y_{≥3} = 0)` satisfies every local atom and every lifted 3-AP inequality for `t = 0..20`, proving `SA_t(H_3(N)) ≥ 2(t+1)/(t^2+3t+3) * N` and strictly dominating the complete-hypergraph bound `2/(t+3)` for every `t ≥ 1`.
3. **Negative Tamper Controls**:
   - Dropping `C4` leaves surviving degree-3 triples (non-zero remainder).
   - Tightening `Dquad(2) = 13 → 12` violates the lifted 3-AP constraint at `A = [], |B| = 2` (`-2 < 0`).
   - The legacy `E34` vector `(D=7, y1=4, y2=2, y3=0)` violates `C2 = ap2_10((0,3,6), (6,9))` (`-2 < 0`).

## Replay

```powershell
& 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe' lab\sa2_exact_limit\verify_sa2_exact_limit.py
```
