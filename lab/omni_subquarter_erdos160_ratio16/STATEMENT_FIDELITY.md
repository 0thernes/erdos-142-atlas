# Statement Fidelity Audit

Comparison of informal mathematical claims in `paper/main.pdf` against exact machine-checked Lean 4 declarations in `SubquarterConsequences` (`autoImplicit = false`).

| Paper Theorem | Lean Declaration | Exact Formal Content & Anti-Vacuity Check | Axioms |
|---|---|---|---|
| Prop. 3.1 (Coloring identity) | `SubquarterConsequences.fourAPAtLeastThreeColors_id` | Every rainbow-4-AP coloring (every 4-AP gets $\ge 3$ distinct colors) has monochromatic color classes that are 3-AP-free; non-vacuous for all $N \ge 1$. | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.2 (Erdős #160 lower bound) | `SubquarterConsequences.erdos160_lower_subquarter`, `erdos160_lower_subquarter_fintype` | For any coloring of `{1, ..., N}` where every non-trivial 4-AP meets $\ge 3$ colors, the number of colors exceeds $c_1 \exp(c_2 (\log N)^{1/12})$ for explicit asymptotic constants derived from `R3.CheckedQuarter.sets_subquarter`. | `[propext, Classical.choice, Quot.sound]` |
| Lem. 4.1 (Rankin 17-AP lower bound) | `SubquarterConsequences.rankin_17_lower` | Explicit Rankin construction proves $r_{17}(N) \ge N \exp(-C (\log N)^{1/5})$ for sufficiently large $N$, using base-17 digit / sphere-packing construction with exponent $1/5$ matching the paper abstract and §4 verbatim. | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 (Universal $[3,16]$ ratio window) | `SubquarterConsequences.ratio_r3_r17_subquarter`, `adjacent_ratio_window_16`, `adjacent_ratio_window_16_liminf_zero` | Telescoping $r_3(N)/r_{17}(N) = \prod_{k=3}^{16} r_k(N)/r_{k+1}(N) \to 0$ yields $\liminf_{N \to \infty} \min_{3 \le k \le 16} r_k(N)/r_{k+1}(N) = 0$. No vacuous denominator (`r_{k+1}(N) > 0` proved for all $N \ge 1$). | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (Finite-group transfer) | `SubquarterConsequences.zmod_subquarter`, `subgroup_coset_transfer`, `group_element_order_subquarter` | Transfers the integer subquarter 3-AP-free density bound to $\mathbb{Z}/N\mathbb{Z}$, finite-group cosets, and elements of large finite order. | `[propext, Classical.choice, Quot.sound]` |

All 11 declarations were compiled with Lean `v4.34.1` and audited via `SubquarterConsequences/VerifyAxioms.lean` with zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool`.
