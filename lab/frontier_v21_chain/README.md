# 5-Link Erdős #142 Frontier Verification & Tsotchke Bridge Suite (`lab/frontier_v21_chain/`)

Author: Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA  
License: Apache-2.0 (`AGENTS.md` Hard Rules R1–R8 compliant; Erdős Problem #142 remains OPEN)

Independent multi-language exact verification, 6-kernel Lean 4.35.0 audit, Palomar standalone bundle, and Tsotchke native bridges (Eshkol LLVM AD, Moonlab `libquantumsim.dll`, QGTL Fubini–Study susceptibility, `tsotchke/quantum_rng`) for the 5-link frontier chain:

1. **Link 1 (`lean/Lasserre3H4LinearBarrier.lean`):** Order-3 nonnegative Lasserre / degree-6 SoS universal linear barrier $L_3(H_4(N)) \ge L_3^+(H_4(N)) \ge N/65$ for all $N \in \mathbb{N}$ via exact 4-AP/5-AP/shared-completion SoS decomposition + universal strict diagonal dominance (`7,626,174 > 2,434,524`).
2. **Link 2 (`lean/Lasserre2CapSetBarrier.lean`):** Order-2 nonnegative Lasserre / degree-4 SoS exponential integrality gap on the ternary cap-set hypergraph $L_2(H_3(\mathbb{F}_3^n)) \ge L_2^+(H_3(\mathbb{F}_3^n)) \ge 3^{n-1}$ for all $n \in \mathbb{N}$ via an exact zero-residual 4-term algebraic SoS identity.
3. **Link 3 (`lean/ExtraspecialExactArfWitt.lean`):** Exact all-$d$ Arf–Witt classification of 3-AP-free and 4-AP-free caps in extraspecial 2-groups $2_\pm^{1+2d}$ ($\alpha_4(E_d^+) = 2^{2d}+2^d$, $\alpha_4(E_d^-) = 2^{2d}+2^{d-1}$, exact splitting $2^{d-1}$, $\alpha_3(E_d^\pm) = 2^{2d}$), real $d$-qubit Pauli stabilizer isomorphism, and exact Order-128 & Order-512 non-abelian optima.
4. **Link 4 (`lean/SabatiniBaerTransfer.lean`):** Sabatini (`arXiv:2611.14464v1`) subgroup density transfer, generalized even-order Baer $k$-AP correspondence on $H_0 = H^2 Z(H)$, and sharp collapse obstruction $H_0(E_d^\pm) = Z(E_d^\pm)$.
5. **Link 5 (`lean/CsajbokNagySaturation.lean`):** Recursive `R`-complete doubling engine proving Csajbók–Nagy (`arXiv:2606.30186v1`) $s_3(\mathbb{Z}/m\mathbb{Z}) < 2\sqrt{m}$ for all $m \ge 1$, universal interval $s_3([0, N)) < \sqrt{6N}$ for all $N \ge 1$ (eliminating the $\sqrt{\log N}$ factor), sharp Cantor $s_3(N_n) < \sqrt{3/2}\sqrt{N_n}$ along $N_n = (2\cdot 4^n + 1)/3$, and matching universal lower bound $2N \le 3|A|^2$.

## Native Verification Engines & Verbatim Receipts (Zero Committed Binaries — A24 Compliant)

| Engine | Toolchain & Flags | Source | Verbatim Receipt |
|---|---|---|---|
| **Safe Rust** | `#![forbid(unsafe_code)]`, `rustc --edition=2021 -O -D warnings` | [`verify_chain.rs`](verify_chain.rs) | [`results/rust_verifier_receipt.txt`](results/rust_verifier_receipt.txt) |
| **Zig** | `zig build-exe -OReleaseSafe` (Zig 0.17.0) | [`verify_chain.zig`](verify_chain.zig) | [`results/zig_verifier_receipt.txt`](results/zig_verifier_receipt.txt) |
| **C++20 + OpenMP + x86-64 ASM** | `g++ -O3 -std=c++20 -fopenmp -mpopcnt -Wall -Wextra -Werror` (24 threads, inline `popcntq`) | [`verify_chain_avx_omp.cpp`](verify_chain_avx_omp.cpp) | [`results/cpp_omp_asm_verifier_receipt.txt`](results/cpp_omp_asm_verifier_receipt.txt) |
| **Compiled Eshkol AD** | Eshkol `v1.3.6-evolve` (`eshkol-run.exe` → native LLVM executable) | [`eshkol_frontier_v22_ad.esk`](eshkol_frontier_v22_ad.esk) | [`results/eshkol_ad_receipt.txt`](results/eshkol_ad_receipt.txt) |
| **C11 + Moonlab + QGTL + QRNG** | `gcc -O3 -std=c11 -Wall -Wextra -Werror` linked to `libquantumsim.dll` + `quantum_rng.c` | [`moonlab_arf_witt_qgtl_qrng.c`](moonlab_arf_witt_qgtl_qrng.c) | [`results/moonlab_qgtl_qrng_receipt.txt`](results/moonlab_qgtl_qrng_receipt.txt) |
| **6-Kernel Lean 4.35.0 Audit** | `lean -DwarningAsError=true`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin` + `NegativeTamperV21.lean` | [`verify_six_kernels.py`](verify_six_kernels.py) | [`results/six_kernel_frontier_v21_receipt.txt`](results/six_kernel_frontier_v21_receipt.txt) |
| **Standalone Palomar Bundle** | Zero-import `Challenge.lean` + `Solution.lean` + `NonVacuity.lean` (`-DwarningAsError=true`, `leanchecker --fresh`) | [`palomar/`](palomar/) | [`results/palomar_receipt.txt`](results/palomar_receipt.txt) |

## Epistemic Boundary Note

All pure-mathematics theorems in Links 1–5 are proved unconditionally inside zero-Mathlib Lean 4.35.0 and cross-checked by 6 independent kernels and 3 independent exact-integer native verifiers (Safe Rust, Zig, C++20/OpenMP/x86-64 ASM). Exploratory quantum-state diagnostics (Moonlab bipartite purity/Rényi-2 entropy, QGTL Fubini–Study susceptibility, and the pre-registered `tsotchke/quantum_rng` vs SplitMix64 RCT on $\mathbb{F}_3^4$ cap sets — which honestly finds statistical equivalence, QRNG $18.733 \pm 0.964$ vs PRNG $18.867 \pm 0.991$, both hitting exact $r_3(\mathbb{F}_3^4) = 20$) are completely isolated from pure-mathematics journal papers.
