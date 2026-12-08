# Exact Hierarchy Boundaries Verification Lab (v0.22.0 / Paper 14)

Independent multi-language, zero-float, and 6-kernel verification laboratory for the **4-Link Exact Hierarchy Boundaries Chain**:

1. **Link 1 (`lean/UniversalRookDualityAllR.lean`):** Universal all-order symbolic Sherali–Adams Rook-Duality ($\forall r \ge 0,\; \forall k \ge r + 2$), zero-gap falling-factorial Rook primal complementary slackness, and exact non-symmetric cyclic $\mathrm{SA}_1(H_k(\mathbb{Z}/p\mathbb{Z}))/p = \frac{(k-1)^2}{k^2-k+1}$ for every $k \ge 3$ and prime $p > k$ (with phase transition at $p = k$).
2. **Link 2A & 2B (`lean/Lasserre2LocalizingCapSet.lean`, `lean/Lasserre2LocalizingH3.lean`):** Full hyperedge-localizing Order-2 nonnegative Lasserre barriers improving on the $k \ge 2t$ localizing wall at $k = 3 < 2t = 4$: $L_2^{\mathrm{loc}+}(H_3(\mathbb{F}_3^n)) \ge 3^{n-1}$ ($\forall n \ge 1$) via a zero-residual 5-term algebraic SoS identity, and $L_2^{\mathrm{loc}+}(H_3(N)) \ge N/10$ ($\forall N \in \mathbb{N}$).
3. **Link 3 (`lean/Lasserre3LocalizingH4.lean`):** Full hyperedge-localizing Order-3 (Degree-6 SoS) barrier $L_3^{\mathrm{loc}+}(H_4(N)) \ge N/17$ ($\forall N \in \mathbb{N}$, $D_{17} = 193{,}100{,}552$), improving on the $k \ge 2t = 6$ localizing wall by two full steps down to $k = 4$.
4. **Link 4 (`lean/Q8ExactThresholdCert.lean` + 11 lossless `.bin.xz` certificates):** Zero-gap, zero-float closure of Open Question **Q8** for every $1 \le N \le 50$, pinning down the exact first Order-2 Lasserre interval floor-failure threshold $N_0 = 50$ simultaneously for both $L_2(H_3(N))$ and $L_2^+(H_3(N))$ ($\lfloor L_2(H_3(N)) \rfloor = \lfloor L_2^+(H_3(N)) \rfloor = r_3(N)$ for all $1 \le N \le 49$, and $\lfloor L_2(H_3(50)) \rfloor \ge \lfloor L_2^+(H_3(50)) \rfloor \ge 17 > 16 = r_3(50)$).

## Quick Reproducibility

```powershell
$py = "C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe"
& $py -B lab\hierarchy_boundaries\run_all_verifiers.py
& $py -B lab\hierarchy_boundaries\run_6kernel_audit.py
& $py -B -m unittest lab.tests.test_hierarchy_boundaries -v
```

> **Quarantine notice:** `moonlab_qgtl_hierarchy_probe.c` is strictly exploratory (native quantum-simulator entanglement / Fubini–Study diagnostics and a pre-registered 50v50 QRNG vs SplitMix64 null RCT). It is **completely excluded** from pure-mathematics Paper 14 (`papers/journal/paper14-exact-hierarchy-boundaries/`) and is never cited as mathematical proof evidence.
