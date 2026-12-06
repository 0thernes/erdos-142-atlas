# Multi-Language Native Verification & Discovery Suite (`lab/obstruction_chain_engine/`)

Independent multi-language verification, multi-kernel Lean 4 certification, high-speed bitboard exploration, quantum-state entanglement/QGTL diagnostics, and exact automatic differentiation for the **6-Link Algebraic & Polynomial Obstruction Chain**.

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0

## Components & Verbatim Receipts

| Component | Language / Toolchain | Verified Scope | Verbatim Receipt |
|---|---|---|---|
| [`verify_five_kernels_chain.py`](verify_five_kernels_chain.py) | Python 3.12 orchestrating **5 independent Lean 4.35.0 kernels** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) | All **7 headline modules (48/48 theorems)** including the 75.56 MB 50,357-step AE $k=4, N=16$ DAG export + live negative tamper rejection | [`five_kernel_obstruction_chain_receipt.txt`](receipts/five_kernel_obstruction_chain_receipt.txt) / [`.json`](receipts/five_kernel_obstruction_chain_receipt.json) |
| [`verify_obstruction_chain.zig`](verify_obstruction_chain.zig) | **Zig 0.17.0** (`-OReleaseSafe`) | Exact $\mathbb{Q}^2$ 28-line intersection census for $L_2^+(H_3) \ge N/10$ ($52$ nonzero points, $\ell_1 = 416 < 478$, margin $+62$); exhaustive Sabatini Baer bijection on $H_3$ (order 27) & $H_4$ (order 64, $|H_0|=16$) + $S_3$ tamper; exhaustive Csajbók–Nagy verification for ALL $m = 1..2000$ ($\max |A|/\sqrt{m} = 1.999024 < 2$) | [`zig_obstruction_chain_receipt.txt`](receipts/zig_obstruction_chain_receipt.txt) |
| [`verify_obstruction_chain.rs`](verify_obstruction_chain.rs) | **Safe Rust** (`#![forbid(unsafe_code)]`, `rustc -O -D warnings`) | Direct $LDL^\top$ PSD check of $M_2(\mu_{10})$ on $N=5..18$ ($\dim \le 172$, $\min d_j = 467.8405$); Karingula–Lovett $k=4$ full $N^2$ flattening rank across 5 groups $\times$ $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ + $k=3$ $\mathbb{Z}_4$ collisions; independent full-ply verification of all $31{,}729$ AE $k=4, N=16$ DAG nodes ($26{,}191$ exact subset-verified pigeon leaves) + live tampers | [`rust_obstruction_chain_receipt.txt`](receipts/rust_obstruction_chain_receipt.txt) |
| [`search_z4_4_asm.cpp`](search_z4_4_asm.cpp) | **C++20 / OpenMP + x86-64 Inline ASM** (`popcntq`/`tzcntq`, `-static -fopenmp -Wall -Wextra -Werror`) | 24-thread parallel bitboard search (236 M steps/sec) with independent raw $(\mathbb{Z}/4\mathbb{Z})^n$ 4-AP verifier ($(\mathbb{Z}/4\mathbb{Z})^4$: $|S|=120 \le 133$; $(\mathbb{Z}/4\mathbb{Z})^5$: $|S|=412 \le 519$) | [`cpp_asm_z4_receipt.txt`](receipts/cpp_asm_z4_receipt.txt) |
| [`moonlab_sabatini_qgtl.c`](moonlab_sabatini_qgtl.c) | **C11 + Moonlab (`libquantumsim.dll`) + QGTL + `tsotchke/quantum_rng`** (`-Wall -Wextra -Werror`) | Exact 8/16-qubit Moonlab bipartite purity & QGTL susceptibility across 10 class-2 nilpotent groups ($\max|\Delta\rho_{ii}| \le 5.551 \times 10^{-17}$; exact $M_{16} \cong_{\text{4-AP}} \mathbb{Z}_8 \times \mathbb{Z}_2$ match; sharp separation of equal-$\alpha_4=10$ triple $Q_8\times\mathbb{Z}_2$, $C_4\rtimes C_4$, $\mathbb{Z}_4^2$); pre-registered 60-vs-60 QRNG vs PRNG RCT on cyclic 3-AP saturation ($m=101, 151$; honest null equivalence) | [`moonlab_sabatini_qgtl_receipt.txt`](receipts/moonlab_sabatini_qgtl_receipt.txt) |
| [`eshkol_obstruction_ad.esk`](eshkol_obstruction_ad.esk) | **Compiled Eshkol v1.3.6-evolve AD** (`eshkol-run.exe` $\to$ native LLVM binary) | Exact higher-order AD of $L_2^+(H_3)$ $+60\%$ lift, $L_r^+(H_{2r}) \to 1/2$, $(\mathbb{Z}/4\mathbb{Z})^n$ exponential-to-linear excess collapse $(n+3)/2^{n-1}$, and Csajbók–Nagy covering factor sensitivity | [`eshkol_obstruction_ad_receipt.txt`](receipts/eshkol_obstruction_ad_receipt.txt) |

## Reproducible Execution

```powershell
# Run all 5 multi-language native engines (builds into temp dir; zero binaries left in repo)
py -3.12 lab/obstruction_chain_engine/run_all_native_engines.py

# Run 5-independent-kernel Lean 4.35.0 audit on all 7 headline modules (48/48 theorems)
py -3.12 lab/obstruction_chain_engine/verify_five_kernels_chain.py
```

**Epistemic boundary:** Pure mathematical claims rest exclusively on the 5-kernel-certified Lean 4 proofs and exact integer/rational verifiers (Zig, Safe Rust). Exploratory Moonlab/QGTL/QRNG diagnostics provide physical-structural observables and pre-registered null comparisons, never mathematical proof power.
