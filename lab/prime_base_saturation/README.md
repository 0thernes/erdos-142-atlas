# `lab/prime_base_saturation/` — Uniform `k`-Independent Incidence, Prime-Base Lifting, & Sub-`N^{4/5}` `k = 5` Saturation

Independent exact-arithmetic verifier and negative tamper suite accompanying [`lean/PrimeBaseSaturation.lean`](../../lean/PrimeBaseSaturation.lean).

## Summary of Results

1. **Uniform `k`-Independent 4-Term Incidence & Energy Bounds (ALL `k ≥ 4`):**
   - `N ≤ |A| + 2 * T11(A) + T12(A) + T21(A)` (eliminates the `k` factor of prior work).
   - `(N - |A|)^2 ≤ 16 * |A| * max(E_{1,1}(A), E_{2,1}(A))` (eliminates `k^2` dependence).
2. **Universal Signed Carry-Free Base-`b` Lifting Theorem (`s_k(b^t) ≤ |G|^t` for all `t ∈ ℕ`):**
   - Universal Prime-Base `p = k + 1` corollary: `s_k((k+1)^t) ≤ (k-1)^t` for every `k ≥ 3` with `k + 1` prime (`k = 4, 6, 10, 12, 16, 18, ...`).
   - First infinite `k = 5` upper bounds breaking composite `k + 1 = 6`:
     - `s_5(23^t) ≤ 13^t` (`N^{0.818037}`),
     - `s_5(31^t) ≤ 16^t` (`N^{0.807396}`),
     - `s_5(37^t) ≤ 18^t` (`N^{0.800453}`),
     - **`s_5(43^t) ≤ 20^t` (`N^{0.796483}` < `N^{4/5}` since `20^5 = 3,200,000 < 3,418,801 = 43^4`)**.
3. **Negative Controls:**
   - `k = 3, N = 4, A = {1, 2}` violates the `k ≥ 4` incidence bound.
   - Composite base `b = 6` fails: `{7, 10, 13, 16, 19} ⊆ {1, 2, 3, 4}^2` is a 5-AP.
   - Deleting digit `5` from `G5_43` breaks saturation and is rejected.

## Replay

```powershell
& 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe' lab\prime_base_saturation\verify_prime_base_saturation.py
```
