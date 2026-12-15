# Limitations

Honest verification boundaries of `NilpotentAndHardySpec` (Build Standard B41).

## Mathematical & Verification Scope

- **Non-reduction vs. upper bounds:** The class-3 Lazard quadratic-drift theorem and $Q_{16}$ separation prove that class-2 Baer linear reduction fails at nilpotency class 3; they do **not** establish a new general upper bound for $r_k(G)$ in arbitrary class-3 nilpotent groups beyond `class3_2sqrtm_bound`.
- **Specification separation vs. solving Erdős #142:** The exp-log diagonalization and multiplicative-log chasm theorems formalize exact structural properties of specification languages for asymptotic formulas like Erdős #142; they do **not** determine an explicit asymptotic formula for $r_k(N)$.
- **Zero-Mathlib formalization:** All algebraic structures (`AbstractGroup`, mod-$p$ Heisenberg, class-3 model, $Q_{16}$) and discrete expression encodings are built from scratch in Lean `v4.35.0` core without Mathlib.

## Platforms

| OS | Status |
|---|---|
| Windows (x86_64) | Verified (`lake build` 6/6 jobs, Lean `v4.35.0`, 0 errors, 0 warnings; Tectonic PDF) |
| Linux | Expected identical (zero external dependencies); untested in CI |
| macOS | Untested |

## Literal versus Metaphor

| Term used | Literal meaning | Metaphor or marketing? |
|---|---|---|
| Zero-Mathlib | `lakefile.toml` has zero external package dependencies; builds offline on bare Lean `v4.35.0` | Literal |
| Phase transition | Exact disappearance of linear Baer AP reduction between nilpotency class 2 (`heisenberg_right_kAPFree_iff`) and class 3 (`class3_quadratic_drift_nonzero`, `q16_strict_class3_separation`) | Literal |
