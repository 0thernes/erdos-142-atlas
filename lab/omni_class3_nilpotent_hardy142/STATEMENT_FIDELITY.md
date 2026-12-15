# Statement Fidelity Audit

Comparison of informal mathematical claims in `paper/main.pdf` against exact machine-checked Lean 4 declarations in `NilpotentAndHardySpec` (`autoImplicit = false`).

| Paper Theorem | Lean Declaration | Exact Formal Content & Anti-Vacuity Check | Axioms |
|---|---|---|---|
| Thm. 2.1 (Class-2 Baer linearity) | `hmul_assoc`, `heisenberg_baer_ap_formula`, `heisenberg_right_kAPFree_iff` | Exact equivalence between right $k$-AP-freeness in the odd-prime Heisenberg group and linear $k$-AP-freeness under the Baer coordinate bijection. | `[propext, Classical.choice, Quot.sound]` |
| Thm. 2.2 (Class-3 quadratic BCH drift) | `m3mul_assoc`, `lazardLog_pow`, `class3_lazard_quadratic_formula`, `class3_quadratic_drift_nonzero` | Exact closed-form quadratic drift term in the Lazard logarithm of right progressions in the free class-3 model, with explicit non-vanishing witness for odd $p \ge 5$. | `[propext, Classical.choice, Quot.sound]` |
| Thm. 2.3 ($Q_{16}$ strict separation) | `q16_group_and_class3`, `q16_r4_le_8`, `q16_strict_class3_separation` | Complete verification that $Q_{16}$ is a group of nilpotency class 3 with $r_4(Q_{16}) \le 8$, strictly separating it from abelian / class-2 reductions. | `[propext, Quot.sound]` |
| Prop. 2.4 (Hall–Witt & class-3 structure) | `AbstractGroup.hall_witt_identity`, `class3_commutators_commute`, `class3_centralizer_of_derived_is_class2`, `class3_2sqrtm_bound` | Universal abstract group-theoretic identities proved directly from group axioms without Mathlib. | `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.1–3.2 (Exp-log & frontier chasm) | `encodeExpr_injective`, `cantor_diagonal_outside_expLog`, `frontier_shapes_distinct`, `superconstant_exponent_chasm`, `multiplicative_log_asymptotic_never_bounds_ratio` | Explicit Gödel-style injection of exp-log ASTs, Cantor diagonal outside the language, axiom-free distinctness of frontier shapes, and formal non-separation of multiplicative log-asymptotics. | `[]` (`frontier_shapes_distinct`); `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |

All 19 audited declarations compile under Lean `v4.35.0` with zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool`.
