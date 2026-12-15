# Behrend Constant `4c` World Record: $C_{4c} < 2.505332615$

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Date:** December 15, 2026  
**Status:** Unrefereed research preprint & machine-checked artifact. Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`, zero `sorry`, zero `native_decide`, strictly constructive `[propext, Quot.sound]`) + stdlib zero-float Python `Fraction` certificate (`verify.py`).

---

## Headline Result

$$\lambda = \frac{72{,}564{,}793}{125{,}000{,}000} = 0.580518344, \qquad C_{4c} \le \sqrt{8 \log_2\!\left(\frac{125{,}000{,}000}{72{,}564{,}793}\right)} < \mathbf{2.505332615}, \qquad C_{\mathrm{nat}} < \mathbf{2.085826309}.$$

Strictly improves Alex Gu's `[Gu2026]` merged `teorth/optimizationproblems` PR `#840` (`2.505333822*`, $\lambda = 0.58051804$) by **$\Delta\lambda = +3.04 \times 10^{-7}$** and **$\Delta C_{4c} = -1.207 \times 10^{-6}$**, breaking the `2.505333` barrier while formally verifying all algebraic carry-exclusion lemmas (Lemmas 1–3), all 17 geometry/chord/concavity inequalities, and the exact Taylor logarithm conversion inside standalone zero-Mathlib Lean 4.35.0.

## Quick Verification

```bash
# 1. Exact zero-float Python Fraction certificate + 3/3 adversarial negative controls (~22s + controls)
python3 -I -B verify.py --controls

# 2. Zero-Mathlib Lean 4.35.0 build, strict axiom audit, and fresh leanchecker replay (~3s)
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh Solution
```

## Honest Verification Boundaries

- **Lean 4.35.0 kernel (`lean/`, `[propext, Quot.sound]`):** Certifies Lemmas 1–3 (`t1_lemma1_surplus`, `t2_lemma1_no_high_branch`, `t3_lemma1_children`, `t4_lemma2_midpoint_carry`, `t5_lemma3_height_gap`), all 17 rational geometry/split-$\chi$/mixed-error/chord-allowance/concavity inequalities (`t7_geometry_and_concavity`), and the exact 10-term `atanh` Taylor logarithm conversion certifying $C_{4c} < 2.505332615$ and $C_{\mathrm{nat}} < 2.085826309$ strictly beating `[Gu2026]` (`t6_world_record_conversion`).
- **Zero-float exact Python `Fraction` certificate (`verify.py`):** Certifies the 45,279-node fixed-point inequality $R_B^* W(x_i) \ge \Lambda W(x_i)$, exact grid-cell affine slope envelope $W'(s) \le \frac{13}{10} + \frac{43}{50}s$, exact continuum breakpoint residual check of $S(s) \approx \alpha_0 + \alpha_1 s$, local $\chi$-region bound, and all 21 mark knot integrals $\widehat{G}(t_j) \ge \lambda H(t_j)$, with 3/3 adversarial negative controls rejected.
- **Open scope:** Formalizing the Haar-measure torus transfer and the 49,152-node rational witness end-to-end inside Lean remains future work, and Erdős Problem #142 remains open.
- **AI Disclosure:** AI coding and proof-engineering assistants were used during authoring, parameter search, and Lean 4 formalization; all mathematical proofs, rational certificates, and Lean builds were independently replayed and verified.
