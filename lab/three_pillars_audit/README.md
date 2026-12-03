# Five-Kernel Audit Receipts for the `v0.16.0` Three Pillars

This directory stores the multi-kernel Lean 4.35.0 audit driver (`verify_five_kernels.py`) and cached pass receipts across the independent Lean checkers (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) with live negative tamper controls:

- `cache_pillar1_sa2_exact.json` — Pillar 1 (`lean/SA2ExactSixThirteenths.lean`, exact zero-gap closure $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$): `all_passed = true`.
- `cache_pillar2_prime_saturation.json` — Pillar 2 (`lean/PrimeBaseSaturation.lean`, prime-base lifting & $s_5(43^t) \le 20^t < N^{4/5}$): `all_passed = true`.
- `cache_pillar3_order64_complete.json` — Pillar 3 (`lean/Order64AbelianComplete.lean` + 8 shards, all 11/11 order-64 abelian optima in zero-Mathlib Lean): `12/12 leanchecker_dag` passed, `axioms_audit = 0`, `negative_tamper = rejected`, `leanexport = 0`.
