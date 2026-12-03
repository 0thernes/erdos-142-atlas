# Commutator Rigidity, Infinite Extraspecial Half-Density Escapes, and Super-Square-Root Saturation Separation in the Erdős #142 Program

Standalone AMS-LaTeX specialist preprint (`Edition 1.2`, aligned with `erdos-142-atlas` `v0.19.7` / Edition 7.7).

- **Author:** Alexander S. Donahue (`0thernes` research lab, independent researcher; ORCID `0009-0006-8168-9648`)
- **Status:** Working preprint, AI-assisted, **not human peer-reviewed**. Erdős Problem #142 remains **open**; nothing in this monograph improves the asymptotic upper or lower bounds on $r_k(N)$ for large $N$.
- **Files:**
  - LaTeX source: [erdos142_commutator_staircase.tex](erdos142_commutator_staircase.tex)
  - Compiled PDF (11 pages, 0 TeX warnings): [erdos142_commutator_staircase.pdf](erdos142_commutator_staircase.pdf)

## Numbered Claims Summary

| Claim | Mathematical Result | Label | Primary Verification |
|---|---|---|---|
| **C1** (Link A) | Unconditional triple-coverage and weighted additive-energy bound $(N - \lvert A \rvert)^2 \le k^2 \lvert A \rvert \max(E_{1,1}(A), E_{2,1}(A))$ for all $k \ge 4$; $s_k(N)/\sqrt{N} \to \infty$ from formalized BSG–Freiman and Szemerédi principles; exact $k=4, N=5$ sharpness and $k=3, N=4$ counterexample. | `proof-checked` | `lean/SaturationEnergyGap.lean` (5 independent Lean 4.35.0 kernels) |
| **C2** (Link B) | Simultaneous half-density escape $\alpha_3(E_d^\pm) \ge 2^{2d}$ and $\alpha_4(E_d^\pm) \ge 2^{2d}$ for every $d \ge 1$; complete 14-group order-16 $(\alpha_3, \alpha_4)$ census ($28$ exact values) revealing the opposite-sign $k=3$ boost versus $k=4$ drop at identical order spectrum. | `proof-checked` | `lean/Extraspecial3APEscape.lean` (5 Lean kernels + Zig/Rust/C++20 through $E_3^\pm$) |
| **C3** (Link C) | Unconfounded 5-group order-64 commutator staircase: $\alpha_4(\mathbb{Z}_4^3) = \alpha_4(H_4^{(2)}) = \alpha_4(\mathbb{Z}_2 \times Q_8 \times \mathbb{Z}_4) = 36 > \alpha_4(\mathrm{Twist2}) = 34 > \alpha_4(H_4) = 32$. Groups 1–4 share identical exponent $4$, identical spectrum $(1, 7, 56, 0)$, and identical $448$ unordered $4$-AP hyperedges, eliminating the exponent-$8$ / $832$-hyperedge $H_4$ confounder. | `proof-checked` | `lean/Order64CommutatorStaircase.lean` + 23 Binary-Totalizer LRAT files (`112,319` steps; `lean/VerifyStaircaseAxioms.lean`) |
| **C4** (Control) | Central-square decoupling control $\alpha_4(Q_8 \times Q_8) = 28 < 32 = \lvert G \rvert / 2$ (spectrum $(1, 3, 60, 0)$, $480$ hyperedges), destroying the $Q_8 * Q_8 \cong E_2^+$ half-density escape. | `computer-assisted` | Zig 0.17.1, Safe Rust 1.94.1 (`#![forbid(unsafe_code)]`), C++20/BMI2 (`lab/order64_staircase/multi_lang_verification_receipt.txt`, `30` LRATs, `151,271` steps + live tamper rejection) |

## Reproducibility

```powershell
# Compile PDF (zero warnings)
tectonic -X compile papers/nonabelian_staircase/erdos142_commutator_staircase.tex

# Re-verify Lean axioms and multi-kernel receipts
cd lean
lake env lean VerifyStaircaseAxioms.lean
cd ..
python -B -m unittest discover -s lab/tests -p "test_order64_staircase.py" -v
```

See [lab/order64_staircase/README.md](../../lab/order64_staircase/README.md) for the complete Zig/Rust/C++20 verifier commands and 5-kernel audit driver.
