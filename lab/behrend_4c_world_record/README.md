# Behrend constant `4c` dated candidate: $C_{4c} < 2.505332615$

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Date:** December 15, 2026  
**Status:** Unrefereed research preprint and machine-checked artifact. Dated 15 December 2026 candidate. Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`, zero `sorry`, zero `native_decide`, strictly constructive `[propext, Quot.sound]`) + stdlib zero-float Python `Fraction` certificate (`verify.py`).

The live [Tao 4c table](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md) accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records. The figures below remain the certified conversion of this witness.

---

This directory contains 11 Lean dependency reports. The
[standalone correction](https://github.com/0thernes/erdos-142-behrend-4c-world-record/tree/52d3cfa9d90fc1fc72af65f3c2335e0ef2fe7cd3)
also checks seven Palomar declarations. Both copies use the same mathematical
paper and rational certificate. Run the commands below from this directory.

## Correction of 20 December 2026

The [revised proof](paper/main.tex) accounts for a downward jump of
$-2\kappa^2m_{\mathrm{mix}}$ in the derivative at zero. This point is node
24,576, so the jump is outside every open interpolation cell. The proof
also treats the two changes of slope that can occur inside cells.
[Read the compiled paper](dist/Donahue_2026_behrend_4c_world_record.pdf).

The earlier Python code divided two integers with the / operator in the
local $\chi$ estimate. That step rounded the ratio. The corrected verifier
uses a rational number and reports the exact positive slack. Each of the
three controls must fail at its intended check. The target remains unchanged.

The [4c comparison table](https://teorth.github.io/optimizationproblems/constants/4c.html)
lists later, smaller candidate bounds. Comparisons below use the stated
historical inputs. The integral transfer is a paper argument. The finite
witness and the selected Lean lemmas have separate checks.

## Bound

$$\lambda = \frac{72{,}564{,}793}{125{,}000{,}000} = 0.580518344, \qquad C_{4c} \le \sqrt{8 \log_2\!\left(\frac{125{,}000{,}000}{72{,}564{,}793}\right)} < \mathbf{2.505332615}, \qquad C_{\mathrm{nat}} < \mathbf{2.085826309}.$$

Relative to [Alex Gu’s PR 840](https://github.com/teorth/optimizationproblems/pull/840), the growth parameter increases by $3.04 \times 10^{-7}$ from $0.58051804$. The displayed upper thresholds differ by $1.207 \times 10^{-6}$.

## Quick Verification

```bash
# 1. Exact zero-float Python Fraction certificate + 3/3 adversarial negative controls
python3 -I -B verify.py --controls > observed.txt
diff -u expected-certificate.txt observed.txt

# 2. Zero-Mathlib Lean 4.35.0 build, strict axiom audit, and fresh leanchecker replay
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean > actual-axioms.txt
diff -u ../expected-axioms.txt actual-axioms.txt
lake env leanchecker --fresh Solution
```

## Honest Verification Boundaries

- **Lean 4.35.0 kernel (`lean/`, `[propext, Quot.sound]`):** Certifies Lemmas 1–3 (`t1_lemma1_surplus`, `t2_lemma1_no_high_branch`, `t3_lemma1_children`, `t4_lemma2_midpoint_carry`, `t5_lemma3_height_gap`), all 17 rational geometry/split-$\chi$/mixed-error/chord-allowance/concavity inequalities (`t7_geometry_and_concavity`), and the exact 10-term `atanh` Taylor logarithm conversion certifying $C_{4c} < 2.505332615$ and $C_{\mathrm{nat}} < 2.085826309$ against the dated `[Gu2026]` comparison (`t6_world_record_conversion`).
- **Zero-float exact Python `Fraction` certificate (`verify.py`):** Certifies the 45,279-node fixed-point inequality $R_B^* W(x_i) \ge \Lambda W(x_i)$, exact grid-cell affine slope envelope $W'(s) \le \frac{13}{10} + \frac{43}{50}s$, exact continuum breakpoint residual check of $S(s) \approx \alpha_0 + \alpha_1 s$, local $\chi$-region bound, and all 21 mark knot integrals $\widehat{G}(t_j) \ge \lambda H(t_j)$, with 3/3 adversarial negative controls rejected.
- **Scope of this repository.** Formalizing the Haar-measure torus transfer and the 45,279 ordinary nodes and 21 mark knots end-to-end inside Lean remains future work, and Erdős Problem #142 remains open.
- **AI assistance.** Coding and proof assistants contributed to the initial work and this correction. The [original receipt](VERIFICATION_RECEIPT.txt) records the earlier run. Compare the current outputs with [the certificate](expected-certificate.txt) and [the 11 Lean reports](expected-axioms.txt).

For an integrity check on an LF checkout, run `sha256sum -c CHECKSUMS.sha256` at the repository root. The inventory covers the other Git blobs in this revision. It provides a consistency check. For provenance, also record the commit and its GitHub verification status.
