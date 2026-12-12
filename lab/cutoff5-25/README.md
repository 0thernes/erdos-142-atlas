# Tightened Five-Term Cutoff Bracket at `D = 25, 26` (`5/9 ≤ β₅(D) ≤ 3/5`, Sharp Intercept `38`)

**Result (`computer-assisted` zero-checkpoint tree proof + `proof-checked` Lean 4.35 soundness, lower witness, and sharpness).**
Tightens the open five-term cutoff target `CutoffDensity.Five25` (`P5 Q4b`) from `[5/9, 5/8]` (width $5/72 \approx 0.06944$) to `[5/9, 3/5]` (width $2/45 \approx 0.04444$, a **36% reduction**):

$$5\,f_{5,D}(n) \le 3n + 38 \qquad (\forall n \ge 0,\ \forall D \ge 25),$$

$$\frac{5}{9} \le \beta_5(26) \le \beta_5(25) \le \frac{3}{5},$$

improving the previous $5/8$ upper bound by $5/8 - 3/5 = 1/40$, with sharp additive intercept `38` attained on the existing 94-site 5-AP-free witness ($r_5(94) = 64$, $5 \cdot 64 - 3 \cdot 94 = 38$).

**Correction · 12 December 2026.** The original display reversed the cutoffs. Adding step 26 can only shrink the feasible set, as verified in [Cutoffs.lean](../dyadic_regularity/Cutoffs.lean). The individual endpoint proofs are unchanged. The [later bracket](../dflow17/k5/README.md) improves the upper bound to 11/19.

## Dual Independent Verification (Zero Checkpoints!)

No external checkpoint file is required: the strict positive-prefix gap tree at $D = 25, p/q = 3/5$ terminates completely at **64 occupied sites** (`survivors = 0` at depth limit `110`) with peak surplus **38**.

| Verifier | Language & Representation | Result |
|---|---|---|
| [`verify_cutoff5_25.rs`](verify_cutoff5_25.rs) | Rust (`(3D-recent, D-blocked)` `u128`) | `VERIFIED k=5 D=25 p=3 q=5 depth_limit=110 max_depth=64 survivors=0 max_surplus=38 visits=179812211 time=5.09s` |
| [`verify_cutoff5_25.go`](verify_cutoff5_25.go) | Go (raw `4D = 100`-bit coordinate limbs) | `VERIFIED k=5 D=25 p=3 q=5 depth_limit=110 max_depth=64 survivors=0 max_surplus=38 visits=179812211 time=9.10s` |
| [`verify_cutoff5_25.cpp`](verify_cutoff5_25.cpp) | ISO C++20 mirror (Linux/CI) | Raw `unsigned __int128` 100-bit coordinate verifier |
| [`lean/Cutoff5_25.lean`](../../lean/Cutoff5_25.lean) | Zero-Mathlib Lean 4.35.0 | Kernel-proves `all_words5_of_tree`, `upper_of_tree`, `bracket_25_26`, `modular27`, `sharp94_props`, `intercept_sharp` |

Both independent implementations agree to the **exact visit count (`179,812,211`)**, exact max depth (`64`), zero survivors (`0`), and exact sharp peak surplus (`38`).
