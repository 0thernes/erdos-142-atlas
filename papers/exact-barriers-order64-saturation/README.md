# Exact Sherali–Adams Barriers, Complete 11/11 Order-64 Abelian Closure, and Prime-Base Saturation

**Unrefereed independent preprint** accompanying the Erdős #142 Atlas (`0thernes/erdos-142-atlas`).

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **PDF:** [erdos142_barriers_sat_order64.pdf](erdos142_barriers_sat_order64.pdf)
- **LaTeX Source:** [erdos142_barriers_sat_order64.tex](erdos142_barriers_sat_order64.tex)
- **Checksums:** [MANIFEST.sha256](MANIFEST.sha256)
- **License:** Apache-2.0 (`LICENSE`, `NOTICE`); OEIS data remain under CC BY-SA 4.0.

> **Epistemic boundary:** Erdős Problem #142 remains **open** for every $k \ge 3$. No theorem in this preprint proves an asymptotic formula or sharpens the large-$N$ bounds on $r_k(N)$.

## Summary of Machine-Checked Results

1. **Exact Round-2 Sherali–Adams Closure (`Q6`):** Zero-Mathlib Lean 4.35.0 proof of $\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ (`lean/SA2ExactSixThirteenths.lean`, corroborated independently by `lean/SA2ExactLimit.lean`) plus the all-round quadratic lower barrier $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$.
2. **Prime-Base Saturation & Uniform Constant-16 Energy Barrier (`Q10`):** Zero-Mathlib Lean 4.35.0 proofs of the uniform $k$-independent $k \ge 4$ additive-energy barrier $(N - \lvert A\rvert)^2 \le 16\lvert A\rvert \max(E_{1,1}(A), E_{2,1}(A))$ (sharp counterexample at $k=3$), prime-base lifting $s_k((k+1)^t) \le (k-1)^t$, and sub-$N^{4/5}$ $s_5(43^t) \le 20^t \approx N^{0.796483}$ (`lean/PrimeBaseSaturation.lean`).
3. **Complete 11/11 Order-64 Abelian 4-AP Closure (`OI07`):** Complete zero-Mathlib Lean 4.35.0 kernel proof across all 11 abelian groups of order 64 (`lean/Order64AbelianComplete.lean`), cross-checked by 345/345 pure-RUP CaDiCaL LRAT proofs (`lab/order64_lrat/`) and independent `lean/Order64_Z8xZ8_LRAT.lean`.

## Rebuild Command

```powershell
tectonic --only-cached papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.tex
```
