# Degree-6 SoS & Sherali–Adams Duality Chain Verification Suite (`lab/degree6_sos_duality/`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA.  
**License:** Apache-2.0.  
**Epistemic Status:** Erdős Problem #142 on $r_k(N)$ remains **OPEN**. Every machine-checked theorem below governs the Lasserre / Sum-of-Squares and Sherali–Adams LP/SDP hierarchies on arithmetic-progression hypergraphs $H_k(N)$ and $H_k(\mathbb{Z}/p\mathbb{Z})$.

## Four-Link Linked Chain (9 New Zero-Mathlib Lean 4.35.0 Modules, 6 Independent Kernels)

| Link | Lean Modules | Headline Theorems (`proof-checked`) |
|---|---|---|
| **Link 1** | `Lasserre3H4Basis`, `Lasserre3LinearBarrierH4`, `Lasserre3H4BarrierMain`, `Lasserre3H4RowSums`, `Lasserre3H4Final` | Unconditional critical-diagonal Order-3 Lasserre barrier $L_3(H_4(N)) \ge L_3^+(H_4(N)) \ge N/17$ for all $N \in \mathbb{N}$ ($D_{17} = 193{,}100{,}552$, $3.82\times$ tighter than $N/65$), crossing $r = k - 1 = 3$ via $Q_1 + C_6$ moment lifting |
| **Link 2** | `RookFolnerSAExt` | Exact $\lim \mathrm{SA}_2(H_6)/N = 105/136$; sharp $\limsup \mathrm{SA}_3(H_3)/N \le 192/497 < 24/61$; universal $r = 1, 2$ Rook-Duality ($\forall k$); exact non-symmetric cyclic $\mathrm{SA}_3(H_3(\mathbb{Z}_p))/p = 8/21$ ($p \in \{11, 13, 17, 19\}$) |
| **Link 3** | `Round3SATowerSharp`, `CyclicSA3H4Transition` | Sharp $\mathrm{SA}_3(H_5) \le 30071800/45541347 < 2/3 < 7/10$, $\mathrm{SA}_3(H_4) \le 12672/23197 < 2589/4642$, $\mathrm{SA}_4(H_3) \le 220840/600631 < 3/8$; universal cubic $r = 3$ Rook-Duality ($\forall k \ge 5$); exact non-symmetric cyclic $H_4(\mathbb{Z}_p)$ integrality-to-Rook collapse at $p = 13$ ($4/7, 6/11 \to 39/73, 39/73$) |
| **Link 4** | `SA2ExactLadderExt` | Exact $\lim \mathrm{SA}_2(H_8)/N = 301/358$, tight $910/1021 \le \mathrm{SA}_2(H_{11}) \le 41/46$ (width $1/46966$), record exact $\lim \mathrm{SA}_2(H_{12})/N = 1221/1354$, and sharp $\mathrm{SA}_3(H_6) \le 9061210/12349019 < 3/4$ |

## Orthogonal Multi-Language Verification & Exploratory Probes

All compiled binaries build into a temporary directory and are removed automatically (Build Standard A24):

```powershell
# 1. All 6 native engines (C11+x86-64 ASM, Safe Rust, Zig, C++20, Eshkol LLVM AD, Moonlab+QGTL+QRNG)
python lab/degree6_sos_duality/run_all_verifiers.py

# 2. Complete 6-kernel Lean 4.35.0 audit + live negative tamper test
python lab/degree6_sos_duality/run_6kernel_audit.py
```

Verbatim receipts live in [`receipts/`](receipts/):
- [`receipts/six_kernel_degree6_chain_receipt.txt`](receipts/six_kernel_degree6_chain_receipt.txt) & `.json`
- [`receipts/c11_asm_l3h4_receipt.txt`](receipts/c11_asm_l3h4_receipt.txt)
- [`receipts/rust_degree6_chain_receipt.txt`](receipts/rust_degree6_chain_receipt.txt)
- [`receipts/zig_degree6_chain_receipt.txt`](receipts/zig_degree6_chain_receipt.txt)
- [`receipts/cpp20_degree6_chain_receipt.txt`](receipts/cpp20_degree6_chain_receipt.txt)
- [`receipts/eshkol_degree6_ad_receipt.txt`](receipts/eshkol_degree6_ad_receipt.txt)
- [`receipts/moonlab_qgtl_h4_phase_receipt.txt`](receipts/moonlab_qgtl_h4_phase_receipt.txt) (exploratory quantum/QRNG diagnostics; isolated from pure-math Paper 8; QRNG vs SplitMix64 RCT confirms honest null expectation $|z| \le 1.05$)
