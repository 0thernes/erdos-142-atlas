# Limitations

Honest verification boundaries of `SharpDoublingBarrier` (Build Standard B41).

## Mathematical & Verification Scope

- **Barrier result vs. solving Erdős #142:** Proving the uniform doubling-glue barrier $104/89$ demonstrates an exact structural obstruction for periodic piecewise-linear doubling-glue envelopes; it does **not** prove new upper bounds on $r_k(N)$ or solve Erdős Problem #142.
- **Mesh-barrier $r_3$ dichotomy:** `meshBarrier_lift_false_for_r3` rules out the specific uniform mesh-barrier lift hypothesis for $r_3$ (via the exact finite tree proving `free3_count_18_le_8`), showing that any lifting proof for $r_3$ must use non-uniform or higher-order structure beyond pure doubling-glue subadditivity.
- **Zero-Mathlib scope:** The formalization uses pure Lean 4 core (`v4.35.0`) and exact natural-number integer simplex arithmetic. Real-valued ratio interpretations ($104/89 \approx 1.16854$) are encoded as cross-multiplied integer inequalities (`89 * F d x ≤ 104 * A * M * x` and exact tightness witnesses) to avoid floating-point or classical-real axioms.

## Platforms

| OS | Status |
|---|---|
| Windows (x86_64) | Verified (`lake build` 7/7 jobs, Lean `v4.35.0`; Python 3.12 oracles; Tectonic PDF) |
| Linux | Expected identical (zero OS-specific code or dependencies); untested in CI |
| macOS | Untested |

## Literal versus Metaphor

| Term used | Literal meaning | Metaphor or marketing? |
|---|---|---|
| Strictly constructive | `#print axioms` reports only `[propext, Quot.sound]` — zero `Classical.choice`, zero `sorryAx`, zero `native_decide` | Literal |
| Sharp barrier | Exact rational optimum $104/89$ with proved upper bound AND explicit tightness witness | Literal |
