# Paper 10: Exact Arf–Witt Progression-Free Laws for Extraspecial 2-Groups, Generalized Baer Transfer Obstructions, and Universal Square-Root Saturation

- **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0
- **Epistemic Status:** Unrefereed preprint; no minted DOI. **Erdős Problem #142 on $r_k(N)$ remains open.**
- **Target Venue:** *Journal of Combinatorial Theory, Series A* / *European Journal of Combinatorics* / *Designs, Codes and Cryptography*

## Primary Machine-Checked Lean 4.35.0 Modules (6 Kernels, Zero-Mathlib, Standard Axioms)

1. `lean/ExtraspecialExactArfWitt.lean` — Exact all-$d$ Arf–Witt laws $\alpha_4(E_d^+) = 2^{2d}+2^d$, $\alpha_4(E_d^-) = 2^{2d}+2^{d-1}$, $\alpha_3(E_d^\pm) = 2^{2d}$, strict $z$-transversal stability ($d \ge 2$ / $E_d^-$), sharp $D_8$ escape witness, real $d$-qubit Pauli stabilizer core isomorphism, and exact order-$128$ / order-$512$ optima (`[propext, Classical.choice, Quot.sound]`).
2. `lean/SabatiniBaerTransfer.lean` — Subgroup density transfer (`subgroup_density_transfer_distinct`, `subgroup_density_transfer_nontriv`), generalized even-order Baer correspondence on $H_0 = G^2 Z(G)$ (`baer_even_order_ap_transfer`), and sharp $H_0$ exponent-$2$ obstruction on `Twist2` and $E_d^\pm$ (`sabatini_baer_sharpness_obstruction`).
3. `lean/CsajbokNagySaturation.lean` — Constructive recursive $R$-complete doubling engine proving all-$m$ Csajbók–Nagy $s_3(\mathbb{Z}/m\mathbb{Z}) < 2\sqrt{m}$, universal all-$N$ interval $s_3([0, N)) < \sqrt{6N}$, infinite sharp Cantor sequence $2|A|^2 < 3N_n$, and universal lower bound $2N \le 3|A|^2$ (`[propext, Classical.choice, Quot.sound]`).
4. `lean/VerifyFrontierV21Axioms.lean` — Strict `#print axioms` audit across all headline theorems.

## Build & Verification

```powershell
tectonic -X compile main.tex --outdir build --keep-intermediates
```

Clean-room distribution artifacts live under `dist/`:
- `dist/Donahue_2026_arf_witt_sabatini_saturation.pdf`
- `dist/arxiv_submission.tar.gz` (strictly `["main.bbl", "main.tex", "refs.bib"]`)
- `dist/SHA256SUMS`
