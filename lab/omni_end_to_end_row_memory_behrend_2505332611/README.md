# End-to-End 6-Kernel Lean 4 Formalization of $r_3(N) \ge N \cdot 2^{-2.505332611\sqrt{\log_2 N}}$ (`RowMemoryBehrend`)

**Author:** Alexander Stephen Donahue — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [0thernes](https://github.com/0thernes) · **Contact:** `0_0@0thernes.art`  
**License:** Apache-2.0

## Summary

`RowMemoryBehrend` is a complete, unconditional, **end-to-end Lean 4.35.0 + Mathlib** formalization — audited across **all 6 operational independent Lean 4.35.0 kernels** — of a dated 15 December 2026 candidate bound, proved directly on **verbatim Mathlib definitions** (`rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, `ZMod`) with **zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`/`bv_decide`**. The live [Tao 4c table](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md) accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records. Erdős #142 remains open.

| Theorem (`RowMemoryBehrend.Main`) | Verbatim Statement | Historical comparison |
|---|---|---|
| `behrend_row_memory_rothNumberNat` | `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-2.505332611 * √(log₂ N)) ≤ rothNumberNat N` | Beats `0TH-DISC-018` (`2.505332615*` Python), Gu PR `#840` (`2.505333822*` Python), `0TH-DISC-019` (`2.5053376` Lean), `ZachL111` (`2.5053379476` Python), and `dhrstrijker` (`2.50735` Lean) |
| `behrend_row_memory_Icc_ThreeAPFree` | `∃ N₀, ∀ N ≥ N₀, ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ N * 2 ^ (-2.505332611 * √(log₂ N)) ≤ A.card` | Verbatim `{1,…,N}` `ThreeAPFree` form |
| `behrend_row_memory_natLog` | `∃ N₀, ∀ N ≥ N₀, N * Real.exp (-2.085826218 * √(Real.log N)) ≤ rothNumberNat N` | Beats `0TH-DISC-018` (`2.085826309*`) and `0TH-DISC-019` (`2.0858304`) |
| `behrend_row_memory_asymptotic` | `∀ C > 2.505332611, ∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-C * √(log₂ N)) ≤ rothNumberNat N` | Full strict asymptotic family |
| `behrend_row_memory_odd_modulus` | `∀ odd m ≥ 3, ∃ N₀, ∀ n ≥ N₀, ∃ A ⊆ (ZMod m)^n, ThreeAPFreeZMod m n A ∧ (0.58051834 * m)^n ≤ A.card` | Beats `0TH-DISC-019` (`0.580517 * m`) and `dhrstrijker` (`0.58002 * m`) |
| `beats_behrend4c_2505332615_asymptotic`, `beats_signed_tower_25053376_asymptotic` | Strict asymptotic domination over `2.505332615` and `2.5053376` | Direct formal comparison theorems |

## Key Formalization Innovations

1. **Full Four-Region One-Row-Memory Torus Tower in Lean 4 + Mathlib (`RowTowerGeom.lean`, `RowTowerVol.lean`):** Seam-free shifted coordinates $X_0 \in (0.09, 0.95) \subset (0,1)$, Lemmas 1–3, compact closed $\delta$-trimmed lattice block (`IsLatticeBlock (2^d)`), exact Haar-measure positive integral recursion `rowOp`, and explicit quadratic trimming loss bound $\operatorname{vol}(K_{d+1} \setminus \bar{K}_{d+1,\delta}) \le 10(d+1)^2\delta$ (bypassing Dominated Convergence).
2. **Sharpened 1D Reduction, One-Sided Chord Bound, and Closed-Form Mark Concavity (`ReductionCore.lean`, `ChordLemma.lean`, `MarkConcavity.lean`):** Propositions 2A–2B with affine slope envelope $W'(s) \le \frac{13}{10} + \frac{17}{20}s$, one-sided chord bound ($K_{\mathrm{curv}} = 5/2$) across $22{,}641$ grid nodes + $2$ non-grid breakpoints, and closed-form second derivatives $\Psi''(b) \le -1/32$ and $\Psi_\Delta''(b) \le 1/200$ establishing strict concavity across all $20$ mark pieces ($21$ knots).
3. **24-Module Zero-Mathlib Pure-Kernel Certificate (`CertCore.lean`, `WitnessW/S/S2/S3.lean`, `WitnessChecks.lean`, `MarkChecks.lean`, `Cert00..15.lean`, `CertAll.lean`):** Depth-15 ($32{,}768$-leaf) balanced `NTree` witness & prefix-sum tables, $58$-digit exact common denominator (`D_ORD`), $O(N)$ lockstep walks, and zero-`native_decide` pure-kernel `decide` proofs bridged to real piecewise polynomials $(W, P, H, J)$ in `BridgeCore.lean` & `PiecewiseBridge.lean`.
4. **Genuine Formalization Bug Caught by Lean's Kernel:** While proving the bridge to `WitnessHyp.W_affine_slope`, Lean rejected an initial integer slope check in `WitnessChecks.lean` that omitted one factor of $n = 24{,}576$ (`100 * nC * diff` vs. `100 * nC * nC * diff`); correcting it and re-verifying all `3,951/3,951` affine-slope cells (worst cell `i = 4309`, relative margin `2.704e-7`) eliminated a silent $24{,}576\times$ slack that an unbridged script would have missed.

## 6-Kernel Independent Verification & Independent Oracle

- **Source Footprint:** `37` Lean `v4.35.0` files, **`14,905` lines**, `autoImplicit = false`, `relaxedAutoImplicit = false`, **0** `sorry`, **0** `admit`, **0** custom `axiom`, **0** `native_decide`/`bv_decide`, **0** monolithic `import Mathlib`.
- **Axiom Audit (`AXIOMS.txt`):** All **23/23** audited declarations (plus 5 verbatim Mathlib fidelity checks) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **6/6 Operational Lean `v4.35.0` Kernels PASS (`MULTI_KERNEL_AUDIT.json`):**
  1. `lean.exe` (`VerifyAxioms`): **PASS** (`rc=0`, `9.44s`, `23/23` std axioms).
  2. `leanchecker.exe`: **PASS** (`36/36` submodules `rc=0`, `1,206.26s` total; `VerifyAxioms` `7.67s`).
  3. `leanchecker-paranoid.exe`: **PASS** (`36/36` submodules `rc=0`, `1,506.38s` total; `VerifyAxioms` `7.84s`).
  4. `con-leche.exe --verified --jobs=2`: **PASS** (`rc=0`, `729.85s`, `accepted 44107 declarations (--verified)` on the full `403.8 MB` / `7,680,490`-line Mathlib + certificates export, SHA-256 `e5da78b533608d6d...`).
  5. `con-ron.exe --verified --jobs=2`: **PASS** (`rc=0`, `367.17s`, `accepted 44107 declarations (--verified)` on the full `403.8 MB` export).
  6. `nanoda_bin.exe` (Rust, strict `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`): **PASS** (`rc=0`, `1,259.46s`, `Checked 46018 declarations with no typechecker errors`).
  - *Honest Windows probe:* `lean4lean.exe` fails on Windows elan `v4.35.0` with upstream `.olean` `incompatible header`.
- **Independent Zero-Float Python Oracle (`verify_row_memory_exact.py`, `oracle_receipt.json`):** Re-verifies `witness_24576_e11.json` (`sha256: 5c4e67bbf13bf09d2c5b2b6e0583b02a421d582326117925c494e79471f4ad90`), `22,641/22,641` ordinary nodes (`min_ord_margin_over_aux = 3.322e-14`), `2/2` breakpoints, `21/21` mark knots (`min_mark_ratio = 0.5805183451901506`), and rejects `3/3` adversarial negative controls (`status: PASS`).
- **White Paper:** `paper/main.pdf` (AMS-LaTeX, 7 pages, compiled via Tectonic with zero overfull hboxes and visually audited page-by-page).

## Honest Scope

Erdős Problem #142 remains **OPEN**. This directory records a dated end-to-end Lean 4 + Mathlib formalization of the exponent $2.505332611$ for $r_3(N)$ (`rothNumberNat`) and $(\mathbb{Z}/m\mathbb{Z})^n$ ($m \ge 3$ odd). The separate companion Python-assisted certificate `0TH-DISC-051` reports $C_{4c} < 2.505332603^*$ without formalizing the Haar-measure transfer end-to-end in Lean 4. Neither figure is a current refereed record.
