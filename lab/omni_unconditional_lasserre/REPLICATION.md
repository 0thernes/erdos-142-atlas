# Replication Guide

## 1. Environment Requirements
- **Lean 4:** `leanprover/lean4:v4.34.1` (pinned in `lean-toolchain`)
- **Mathlib 4:** commit `d13f23b7` (pinned in `lake-manifest.json`, with `autoImplicit = false` in `lakefile.toml`)
- **Python:** Python 3.10+ (standard library only, `fractions`, `math`, `itertools`)
- **LaTeX:** Tectonic (or TeX Live with `amsart`, `booktabs`, `microtype`, `hyperref`)

## 2. Reproducing the Lean 4 Formalization and Axiom Audit
```bash
lake exe cache get
lake build UnconditionalLasserre UnconditionalLasserre.VerifyAxioms
```
Confirm that:
- The build exits with code `0`.
- All 16 `#print axioms` declarations in `UnconditionalLasserre/VerifyAxioms.lean` list strictly `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool`).

## 3. Reproducing the Independent Python Oracle
```bash
python3 verify_lasserre_small.py
```
This independently verifies:
- Exact rational constants $B_r, U_r, A_r, L_r, D_r, C_r, p_r, c_r, \varepsilon_r$, the identity $C_r \sqrt{p_r} = 1/2$, and $\log(1/c_r) \le 84 r \log(2r)$ for $r = 1,\dots,25$.
- Exhaustive verification of Lemma 3.3 (`lemma_short_ie` earliest-dependent-index toggle) over $\mathbb{F}_3^4$ (81/81 points, 39 surviving subsets out of 63 nonempty subsets).
- Exact $\mathbb{Q}$-valued verification of `gram_overlap_identity` and the 3-AP Möbius localizing identity.

## 4. Reproducing the LaTeX Paper and Checksums
```bash
tectonic paper/main.tex
sha256sum -c CHECKSUMS.sha256
```
