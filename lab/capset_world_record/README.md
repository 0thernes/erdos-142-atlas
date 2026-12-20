# Seven-dimensional ternary cap-set construction and finite certificates

**Historical comparison.** The constants in this study use Lu’s earlier construction. See the [joint-score audit](../capset_packing/README.md) for the exact matrix comparison and the two packing assumptions. See [Lu v2](https://arxiv.org/abs/2611.30110v2) for the later construction with a larger reported bound. The original title and filenames identify a dated study.

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Paper (PDF)](CapSetWorldRecord.pdf) · [LaTeX](CapSetWorldRecord.tex) · [Axiom audit](AXIOMS.txt) · [Exact Python oracle](verify_capset_record.py) · [Checksums](SHA256SUMS)

*Not peer reviewed. The asymptotic formula sought in Erdős Problem #142 remains open.*

## Summary

This study derives a lower bound on the ternary cap-set growth constant $C_4 = \lim_{n \to \infty} r_3(\mathbb{F}_3^n)^{1/n}$ (Tao's optimization constant `4a`, finite-field counterpart to Erdős Problem #142) under the analytic transfer of Lu's weighted seven-dimensional recursive product framework:

| Result | Flag $\eta$ | Pivot $B(127)$ | Walk $(t_1, t_2)$ | Certified $C_4 >$ | Margin vs. Gu (2026) |
| --- | --- | --- | --- | --- | --- |
| Wu v4 Lean (14 Dec 2026) | `0.3177420795` | `0.320731` | `(14, 14)`, 1D | `2.2296926600` | — |
| Gu paper/Python (14 Dec 2026) | `0.3177420795` | `0.320731` | `(14, 14)`, 1D | `2.2297105630` | `0` |
| Prior 8-row Lean (`capacity27_record`) | `0.3184056344` | `0.322033912` | `(13, 14)`, 1D | `2.2297157343` | `+5.171e-6` |
| **This package (1D, Lean 4 kernel)** | **`0.3184858063`** | **`0.322043210`** | **`(13, 14)`, 1D** | **`2.2297163214`** | **`+5.758e-6`** |
| **This package (2D exact, oracle + Lean)** | **`0.3184858063`** | **`0.322043210`** | **`(13, 14)`, 2D** | **`2.2297163382`** | **`+5.775e-6`** |

## Three Stacked Combinatorial Improvements

1. **`FlagTable22222.lean`**: $5$-block, $10$-row width-$(2,2,2,2,2)$ binary flag table at $m = 4$ ($3{,}125$ profiles, $1{,}379$ directed edges, exact integer mass `370,150,337,740,800`), giving exact $\eta = 175{,}089{,}423{,}675 / 549{,}755{,}813{,}888 = 0.318485806338\ldots$ (`+8.017e-5` over our prior 8-row `(2,2,2,2)` table).
2. **`PivotCodeS28.lean`**: $833$-codeword distance-$4$ integer-partition pivot code of weight $k = 10$ on $\{0,\dots,23\}$ with shift weight $S \le 28$, exact shift sum `299,346,883 / 268,435,456 = 1.1151540391...`, and exact rate $B(127) > 322{,}043{,}210 / 10^9$. Pairwise distance $\ge 4$ across all $346{,}528$ pairs is proved inside the Lean kernel in $O(n \log n)$ via strict monotonicity of all $8{,}330$ sorted $9$-deletions.
3. **`Alphabets7D.lean`, `Sync27.lean`, `BootstrapRecord.lean`, `CapSetTransfer.lean`**: Lu Appendix B alphabets ($|U|=200$, $|M|=182$, $(-M-M) \cap U = \emptyset$), asymmetric $27$-step walk synchronization ($t_1 = 13, t_2 = 14, D = 964$, all $19{,}683$ triples + inductive cyclic proof), 3 exact rational bootstrap rounds (`z_0 = 2 → 2.229369727 → 2.229715824 → 2.2297163214`), exact $1{,}072$-digit dense polynomial transfer matrices, constructive Perron–Collatz–Wielandt dominance for both 1D (`2.2297163214`) and exact 2D inclusion-exclusion (`2.2297163382`), PLUS **`CapSetTransfer.lean`** proving concrete $\mathbb{F}_3^d$ cap-set product supermultiplicativity (`cap3_supermult`), unconditional grounding of the $z_0 = 2$ seed (`cap3_ge_two_pow`), exact unrounded soundness of `powUp`, `powDown`, and all 12 `rateTest` inequalities (`rateTest_sound`), exact unscaled walk-matrix exponential dominance (`perron_matrix_growth_exact`), and end-to-end 3-round composition (`capset_world_record_1d_end_to_end`).

## Verification & Honest Trust Boundary

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib dependencies, `-DwarningAsError=true`).
- **Kernel & Axiom Audit:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. All 46 audited theorems in `VerifyAxioms.lean` (`AXIOMS.txt`) depend strictly on subsets of `{propext, Classical.choice, Quot.sound}`. All six `.olean` artifacts (`FlagTable22222`, `PivotCodeS28`, `Alphabets7D`, `Sync27`, `BootstrapRecord`, `CapSetTransfer`) pass independent re-checking via `leanchecker --fresh` with exit code `0`.
- **Independent Oracle:** `verify_capset_record.py` uses only the Python standard library to replay every combinatorial structure, exact $346{,}528$-pair distance check, all 12 rational rate inequalities, exact $1{,}072$-digit 1D and 2D inclusion-exclusion matrices, Perron dominance, and 3 negative tamper controls.
- **Outside the Lean Kernel:** (i) The published analytic Stirling/entropy weighted-product recursion step of Lu (`arXiv:2611.30110v1`), isolated as the single named `Prop` hypothesis `LuRecursiveCapSetStep` in `capset_world_record_1d_end_to_end`; (ii) the sparse 2D DP computing $B_{1 \cup 2}$ for the 2D refinement `2.2297163382` (verified in exact Python integer arithmetic, with its final $2 \times 2$ Perron dominance kernel-checked in `round2_exact2d_perron`).
- **AI Assistance Disclosure:** Integer-programming search (HiGHS), code generation, and proof drafting were assisted by AI systems under human mathematical oversight; every formal theorem and numerical certificate was mechanically verified from scratch.

## Reproduction

```bash
export LEAN_PATH=.
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o FlagTable22222.olean FlagTable22222.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o PivotCodeS28.olean PivotCodeS28.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o Alphabets7D.olean Alphabets7D.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o Sync27.olean Sync27.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o BootstrapRecord.olean BootstrapRecord.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o CapSetTransfer.olean CapSetTransfer.lean
lean +leanprover/lean4:v4.36.0 VerifyAxioms.lean
for m in FlagTable22222 PivotCodeS28 Alphabets7D Sync27 BootstrapRecord CapSetTransfer; do
  leanchecker +leanprover/lean4:v4.36.0 --fresh "$m"
done
python3 verify_capset_record.py
tectonic CapSetWorldRecord.tex
```
