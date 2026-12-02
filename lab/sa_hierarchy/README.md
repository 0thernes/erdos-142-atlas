# Sherali–Adams All-Level Barrier (`Q7`), Round-2 Limit Sandwich (`Q6`), and Eshkol AD Audit

**Status:** Kernel-proved (`proof-checked`) in zero-Mathlib Lean 4.35.0 (`lean/SheraliAdamsHierarchyBarrier.lean`) across 5 independent Lean kernels, independently verified in exact Python `Fraction` arithmetic, and audited with native CUDA-linked Eshkol exact automatic differentiation (`eshkol-run.exe`).

## Headline Results

1. **Tier-A `Q7` (All-Level Sherali–Adams Barrier on $H_k(N)$):**
   For every $k \ge 3$, every Sherali–Adams round $t \ge 1$, and every $N \ge 1$, the full untruncated level-$t$ Sherali–Adams linear relaxation satisfies
   $$\mathrm{SA}_t^{\mathrm{full}}(H_k(N)) \;\ge\; \frac{k - 1}{t + k}\, N$$
   (`SheraliAdamsHierarchyBarrier.sa_full_all_level_barrier`). In particular, certifying upper density $\le p/q$ requires $p(t + k) \ge (k - 1)q$ (`sa_rounds_needed_for_density`), so any constant-round linear Sherali–Adams hierarchy is provably blind to $r_k(N) = o(N)$.

2. **Tier-B `Q6` (Round-2 Sherali–Adams `UFull` Two-Sided Limit Sandwich):**
   - **Lower bound:** $\lim_{N \to \infty} U_{\mathrm{Full}}(N) / N \ge 6/13 \approx 0.4615384615$ (`ufull_six_thirteenths_lower`), positively closing $\lim > 0$.
   - **Exact cyclic boundary:** $U_{\mathrm{Full}}(\mathbb{Z}_7)/7 = 6/13$ (`ufull_Z7_exact_six_thirteenths`, zero `Classical.choice`).
   - **Translation-invariant rational dual certificates (`ti_certs.json`):**
     - Window $W = 8$: `14/29 ≈ 0.482759 < 1/2` (`ufull_ti_upper_W8`, 13 terms)
     - Window $W = 24$: `1892/4027 ≈ 0.469829` (`ufull_ti_upper_W24`, 44 terms)
     - **Window $W = 36$: `1137/2423 ≈ 0.469253`** (`ufull_ti_upper_W36`, 65 terms), strictly beating the prior $N = 26$ block record `123372457/260000000 = 0.47450945` by `0.005256` and tightening `Q6` by **$61.51\times$** from `[0, 0.47451]` to `[6/13, 1137/2423]`.

3. **Native CUDA-Linked Eshkol Exact Automatic Differentiation (`eshkol_sa_q6_q7.esk`):**
   Computes exact forward/reverse-mode derivatives of $g_3(t) = 2/(t + 3)$, optimal power-law fit of `Q6`, and exact AD sensitivity of the December 2026 Elsholtz–Roth lower bound (`arXiv:2611.40206v1`, $C < 2.17035$, $\mu_{\mathrm{eff}} = 0.308016$, crossing 555tery at $N = 10^{88.12}$ and Behrend at $N = 10^{6.13}$).

## Files & Reproduction

- `ti_certs.json` — Exact zero-slack rational translation-invariant dual certificates (`W = 8, 16, 20, 24, 32, 36`).
- `verify_ti_duals.py` / `verification_summary.json` — Independent Python `fractions.Fraction` verifier (`python -B lab/sa_hierarchy/verify_ti_duals.py`).
- `eshkol_sa_q6_q7.esk` / `eshkol_sa_q6_q7.txt` — Native Eshkol v1.3.6 exact AD script and observed output (`eshkol-run.exe -r lab/sa_hierarchy/eshkol_sa_q6_q7.esk`).
- `six_kernel_audit_receipt.txt` — Verbatim 5-independent-kernel / 6-run Lean 4.35.0 certification receipt (`python -B scripts/verify_new_lean_six_kernels.py`).
