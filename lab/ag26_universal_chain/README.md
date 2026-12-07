# AG26 Four-Link Universal Frontier Chain — Eight-Language Verification Suite (`lab/ag26_universal_chain/`)

Independent, from-scratch multi-language verification and certification suite for the four interlocked theorems of the Erdős #142 Atlas **AG26 Universal Frontier Chain** (Bounds `AG26B1`–`AG26B5`, Findings `AG26F1`–`AG26F5`, pure-math **Paper 18**).

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0
- **Epistemic Status:** All mathematical theorems in Links 1–4 are kernel-checked in zero-Mathlib Lean 4.35.0; **Erdős Problem #142 on $r_k(N)$ remains open.** Exploratory quantum/QRNG diagnostics (Moonlab, QGTL, `tsotchke/quantum_rng`) are **strictly quarantined** inside this lab directory and excluded from pure-mathematics Paper 18.

## Four Interlocked Mathematical Links

1. **Link 1 — Universal All-$k$ Reducible Towers (`lean/AllKReducibleTowers.lean`, `AG26B1`/`AG26F1`):**
   - Proves universal Dirichlet circle peeling on $[0, m/(m+1)) \subseteq [0,1)_{\mathbb{Q}}$ for every $m \ge 1$ ($k = 2m+1$ and $k = 2m+2$), exact 1D sharpness obstruction for every $H > m/(m+1)$, universal 2-fold half-mod lifting, exact partial-wrap splitting witness `[0, 1/2, 0, 1/2, 0]` at $m = 2$, universal all-$m$ slope-tilted block induction, and explicit $(\mathbb{Z}/M\mathbb{Z})^n$ $(2m+1)$-AP-free lower bounds (`concrete_F7_5ap_lower`, `concrete_F11_5ap_lower`, `concrete_F11_7ap_lower`).
2. **Link 2 — Sharp $3.9\times$ Record Degree-4 Lasserre Barrier on All Odd-Prime $\mathbb{F}_p^n$ (`lean/Lasserre2AllOddAbelian.lean`, `AG26B2`/`AG26F2`):**
   - Proves $L_2^+(H_3(G)) \ge |G|/10$ (`D = 60,000`, off-diagonal row sum `470 < 478`) for every finite abelian group with $\gcd(|G|,30)=1$ or exponent $5$, unifying every odd prime $p \ge 3$ and every dimension $n$ (`lasserre2_Fp_all_odd_primes_tenth`), sharpening Paper 16's $p^n/39$ by $3.9\times$ and cutting the Ellenberg–Gijswijt exponential separation threshold from $n \ge 33$ to **$n \ge 14$** (`eg_uniform_gap_base14`, zero axioms).
3. **Link 3 — General-Round Bitmask `PatTrie` Følner Engine & Sherali–Adams World Records (`lean/RookFolnerFastAnyR.lean` + `lean/SAFrontierH16AndRound3.lean`, `AG26B3`/`AG26F3`):**
   - Extends unbroken Lean exact $\mathrm{SA}_2$ Rook-Duality to **14 rungs ($k = 3$–$16$)** via $\lim_{N\to\infty}\mathrm{SA}_2(H_{16}(N))/N = 3{,}165/3{,}406$ (`250` templates); proves the first Lean Round-3 strict separations for $H_7$ ($\le 130{,}015{,}378{,}166/164{,}982{,}692{,}343 < 186/229$) and $H_8$ ($\le 86{,}004{,}952{,}955{,}446/104{,}735{,}572{,}953{,}807 < 301/358$), and the first Lean sub-$7/20$ Round-5 bound $\limsup \mathrm{SA}_5(H_3(N))/N \le 426{,}956/1{,}221{,}073 < 7/20 < 9/25$.
4. **Link 4 — Universal Composite Cutoff Laws & Complete $k = 10$ Ladder (`lean/CutoffUniversalCompositeLaws.lean`, `AG26B4`/`AG26F4` & `AG26B5`/`AG26F5`):**
   - Proves $\beta_k(D) = (k-1)/k$ for all $k \ge 3$ and $1 \le D < \mathrm{lpf}(k)$, and $\beta_{2m}(D) = (2m-2)/(2m-1)$ for all $m \ge 2$ and $2 \le D < \mathrm{lpf}(2m-1)$ (closing infinitely many prime plateaus including $\beta_{12}(2\text{--}10) = 10/11$ and $\beta_{14}(2\text{--}12) = 12/13$).
   - Closes the entire composite $k = 10$ cutoff staircase across $D = 1\text{--}6$ using balanced BST `CertTree` proofs: $\beta_{10}(1) = 9/10$, $\beta_{10}(2) = 8/9$, isolated prime-23 Roth-escape spike $\beta_{10}(3) = 20/23$ (`481` states), forced double-period-30 optimum $\beta_{10}(4) = 13/15$ (`668` states, with exhaustive machine-checked impossibility of any period-$15$ realization), and prime-7 plateau $\beta_{10}(5) = \beta_{10}(6) = 6/7$ (`1,950` states), plus a C++20/OpenMP discovery $\beta_{10}(7\text{--}10) \ge 9/11$ (`mask = 0x3fe7fc`, period $22$).

## Eight-Language Verification Inventory

All native compilers build inside transient `tempfile.TemporaryDirectory()` folders via [`run_all_native_ag26.py`](run_all_native_ag26.py), leaving **zero compiled binaries** in the repository.

| # | Language / Toolchain | Source | Verbatim Receipt | Scope Verified |
|---|---|---|---|---|
| 1 | **Lean 4.35.0 (6 kernels + Palomar)** | `lean/*` + `lean/palomar_ag26_universal/` + [`run_six_kernels_ag26.py`](run_six_kernels_ag26.py) | [`six_kernel_ag26_receipt.txt`](receipts/six_kernel_ag26_receipt.txt) | 40/40 std axioms (`VerifyAG26UnifiedAxioms`); 6/6 kernels on 4/5 main modules & Palomar (`Challenge` 0 imports); 5/6 on `SAFrontierH16AndRound3` (`nanoda_bin` Windows 1 MiB stack limit honestly recorded); live tamper exit 1 |
| 2 | **Safe Rust (`#![forbid(unsafe_code)]`)** | [`verify_ag26_rust.rs`](verify_ag26_rust.rs) | [`rust_ag26_receipt.txt`](receipts/rust_ag26_receipt.txt) | Links 1–4, Cholesky PD on $\mathbb{Z}/5..17\mathbb{Z}$ & $326\times 326$ $\mathbb{F}_5^2$, bit-exact `i128` verification of all 4 SA certs parsed directly from Lean, `k=10` Bellman–Ford & tampers |
| 3 | **Zig (`-OReleaseSafe`)** | [`verify_ag26_zig.zig`](verify_ag26_zig.zig) | [`zig_ag26_receipt.txt`](receipts/zig_ag26_receipt.txt) | Dirichlet peeling & sharpness `m=1..10`, Cholesky PD, `u128` SA separations, universal `phiEven` `m=2..12`, period-15 max `12/15` |
| 4 | **ISO C11 (`-Werror`) + x86-64 NASM Assembly** | [`verify_ag26_c11_asm.c`](verify_ag26_c11_asm.c) + [`ag26_asm_kernel.asm`](ag26_asm_kernel.asm) | [`c11_nasm_ag26_receipt.txt`](receipts/c11_nasm_ag26_receipt.txt) | Win64 `bt`/`popcnt` assembly kernels verifying $P = 23, 30, 7$, exhaustive period-15 max `12/15`, Bellman–Ford `481/668/1950` states + tampers |
| 5 | **C++20 / OpenMP / BMI2** | [`k10_frontier_cpp20.cpp`](k10_frontier_cpp20.cpp) | [`cpp20_openmp_ag26_receipt.txt`](receipts/cpp20_openmp_ag26_receipt.txt) | Exact `481/668/1950` state proofs + new frontier witness `18/22 = 9/11` (`mask = 0x3fe7fc`, `first_ap = 11`) for $\beta_{10}(7\text{--}10) \ge 9/11$ |
| 6 | **Compiled Eshkol v1.3.6-evolve (AD)** | [`eshkol_ag26_universal_ad.esk`](eshkol_ag26_universal_ad.esk) | [`eshkol_ag26_ad_receipt.txt`](receipts/eshkol_ag26_ad_receipt.txt) | Exact higher-order automatic differentiation across all 4 links (`m/(m+1)` envelope, EG crossover $n^*(10)=13.3430$ vs $n^*(39)=21.2295$, `R(16,2)`, `k=10` defect elasticity) |
| 7–8 | **Quarantined Moonlab + QGTL + `quantum_rng`** | [`moonlab_qgtl_qrng_ag26_rct.c`](moonlab_qgtl_qrng_ag26_rct.c) | [`moonlab_qgtl_qrng_ag26_receipt.txt`](receipts/moonlab_qgtl_qrng_ag26_receipt.txt) | Exploratory-only bipartite partial-trace purity/Rényi-2 on $H_3(\mathbb{Z}/11,13,15\mathbb{Z})$ and $H_5(\mathbb{Z}/11\mathbb{Z})$ (`max_diag_err <= 1.388e-17`) + pre-registered 80v80 paired honest null RCT on $\mathbb{Z}/23\mathbb{Z}$ (zero quantum-advantage claim) |

## Reproducing Locally

```powershell
python lab/ag26_universal_chain/run_all_native_ag26.py
python lab/ag26_universal_chain/run_six_kernels_ag26.py
python -B -m unittest lab/tests/test_ag26_universal_chain.py -v
```
