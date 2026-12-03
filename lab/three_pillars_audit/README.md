# Three-Pillar Five-Kernel Lean 4.35.0 Verification Audit

Independent multi-kernel verification suite covering all 34 headline theorems across our three zero-Mathlib Lean 4.35.0 pillars:

1. **Pillar 1 (`lean/SA2ExactSixThirteenths.lean`, 8 headline theorems):** Exact round-2 Sherali–Adams limit $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ (`P5 Q6`) and all-round quadratic barrier $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$.
2. **Pillar 2 (`lean/PrimeBaseSaturation.lean`, 17 headline theorems):** Uniform $k$-independent four-term saturation incidence and energy lower bound for all $k \ge 4$, universal signed carry-free prime-base saturation lift ($p = k + 1$), and the first infinite sub-$N^{4/5}$ $k = 5$ saturation family $s_5(43^t) \le 20^t$ (`P5 Q10`).
3. **Pillar 3 (`lean/Order64AbelianComplete.lean`, 9 headline theorems across a 12-module DAG):** Complete $11/11$ order-64 abelian 4-AP-free closure (`Z_64 = 24`, `Z_8 × Z_8 = 28`, `Z_4 × Z_16 = 26`) and the structural parity obstruction `z2x16_no_7_7` (`P1 Proposition 5.21`).

## Independent Kernels Verified (`leanprover/lean4:v4.35.0`)

Every headline theorem passed all five independent Lean 4 kernel implementations plus a live false-claim negative tamper rejection test:

| Pillar / Cone | `lean` + `#print axioms` | `leanchecker` | `leanchecker-paranoid` | `con-leche --verified` | `con-ron --verified` | `nanoda_bin` | Negative Tamper |
|---|---|---|---|---|---|---|---|
| `SA2ExactSixThirteenths` | PASS (`2.8s`) | PASS (`89.1s`) | PASS (`129.3s`) | PASS (`2.0s`) | PASS (`1.4s`) | PASS (`6.0s`) | REJECTED (`rc=1`) |
| `PrimeBaseSaturation` | PASS (`2.7s`) | PASS (`71.3s`) | PASS (`92.3s`) | PASS (`14.4s`) | PASS (`7.0s`) | PASS (`14.0s`) | REJECTED (`rc=1`) |
| `Order64AbelianComplete` (12-module DAG) | PASS (`3.9s`) | 12/12 PASS | 12/12 PASS | 5/5 cones PASS | 5/5 cones PASS | 5/5 cones PASS | REJECTED (`rc=1`) |

All `#print axioms` outputs lie strictly within `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `_native` / `ofReduceBool`, zero custom axioms). Full machine-readable logs and per-cone timings live in `results.json` and `five_kernel_audit.txt`.

## Reproduction

```powershell
$py = "C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe"
& $py -u lab\three_pillars_audit\verify_five_kernels.py --force
```
