# `erdos-142-planar-notch-obstruction`

**All-$\beta$ Planar Notched-Domain Midpoint-Potential Obstruction and Exponential Arbitrary-Deletion Lower Bounds**

- **Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`, Independent Researcher, Spokane, Washington)
- **Contact / Web / GitHub:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **Status:** Working research package; **not externally peer-reviewed**. Erdős Problem #142 remains **OPEN**.
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` + Mathlib `c47f9ad906c5ec32a953f99911b446cd26dcc123` (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Licenses:** `Apache-2.0` (Lean/Python code) · `CC-BY-4.0` (manuscript & documentation)

## Main Results (All $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$)

Directly over Mathlib's real plane `Pt := ℝ × ℝ` and two-dimensional Lebesgue outer measure `MeasureTheory.volume` (requiring **zero** measurability assumption on the retained set $S$ or potential $f$):

1. **Theorem 1 (`PlanarNotch.Palomar.all_beta_uniform_gap_exponential`):** For every $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$, uniform high-strip gap $g \ge 0$ ($\beta + g \le \tfrac{1}{8}$), multiplicative notch scaling $\lambda \in (0,1]$, and step $\eta > 0$ with $g + (1-\lambda) \le \eta \le (12\beta - 1)/5120$, any midpoint potential $f$ on `UniformRetained β g lam` obeys $K \ge (2^{n(\beta,\eta)} - 1)/36$ where $n(\beta,\eta) = \lfloor (12\beta - 1)/(800\eta) \rfloor$.
2. **Theorem 2 (`PlanarNotch.Palomar.all_beta_full_domain_impossibility`):** For every real $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$ (including both $\beta = \tfrac{1}{10}$ and the exact upper endpoint $\beta = \tfrac{1}{8}$), there exists no bounded midpoint potential on the full planar notched domain $R_\beta = L_\beta \cup H_\beta \cup N_\beta$.
3. **Theorem 3 (`PlanarNotch.Palomar.all_beta_finite_grid_obstruction`):** For every $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$ and integer scale $L_0 \in \mathbb{N}$ with $\eta = 2^{-L_0} \le (12\beta - 1)/5120$, there exists an explicit finite grid witness set $F \subset D\mathbb{Z}^2$ ($D = \eta/384$) whose translates along $U_\eta = \{(p,q) : 0 \le q \le p \le \eta/1024\}$ lie inside $R_\beta$, have pairwise disjoint footprints, and force $K \ge (2^{n(\beta,\eta)} - 1)/36$ on any subset $S \subseteq R_\beta$ containing $F + u$.
4. **Theorem 4 (`PlanarNotch.Palomar.all_beta_arbitrary_measurable_deletion_exponential`):** For every $\beta \in (\tfrac{1}{12}, \tfrac{1}{8}]$, $L_0 \in \mathbb{N}$ with $\eta = 2^{-L_0} \le (12\beta - 1)/5120$, and **any** subset $S \subseteq R_\beta$ (not assumed measurable) with $\mu_2(R_\beta \setminus S) < \eta^2 / (2 \cdot 1024^2)$, any midpoint potential $f$ on $S$ obeys $K \ge (2^{n(\beta,\eta)} - 1)/36$ (hence $K \ge \exp(\Omega_\beta(\delta^{-1/2}))$ as $\delta \downarrow 0$).

## Repository Layout

- `PalomarChallenge.lean` — Isolated statement surface (deliberate `by sorry` only in the 4 challenge theorem bodies; zero `sorry` in definitions).
- `PalomarSolution.lean` — Disjoint proof surface discharging all 4 theorems without importing `PalomarChallenge.lean` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- `PlanarNotch/{Defs,Core,MeasureBridge,UniformGap,FiniteGrid}.lean` — Modular Lean 4 + Mathlib formalization.
- `NonVacuity.lean` — Concrete instantiations at $\beta = 1/10$ and $\beta = 1/8$, including `chainLen (1/8) (2^(-14)) ≥ 10`.
- `VerifyAxioms.lean` & `AXIOMS.txt` — Axiom audit confirming strictly `[propext, Classical.choice, Quot.sound]`.
- `Falsify/{BadBetaAtTwelfth,BadBetaAboveEighth,BadBound}.lean` — Three negative controls verified to fail Lean 4 elaboration.
- `scripts/verify_suite2.py` — Independent zero-float exact-rational (`fractions.Fraction`) witness & invariant verifier.
- `paper/Donahue_2026_planar_notch_obstruction.{tex,pdf}` — Publication-ready AMS-LaTeX white paper.
- `comparator.json`, `formalization.yaml`, `STATEMENT_FIDELITY.md`, `MATHLIB_PIN.txt`, `CITATION.cff`, `SHA256SUMS.txt`.

## Verification Commands

```bash
lake build
lake env lean VerifyAxioms.lean
lake env lean PalomarChallenge.lean
lake env leanchecker PalomarSolution
lake env leanchecker NonVacuity
python3 scripts/verify_suite2.py --check-lean
```
