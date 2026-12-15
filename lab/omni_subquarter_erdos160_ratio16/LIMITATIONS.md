# Limitations

Honest verification boundaries of `SubquarterConsequences` (Build Standard B41).

## Mathematical & Verification Scope

- **Dependency on local `R3` checkout:** `lakefile.toml` references the independently replayed local `R3` subquarter package (`c0ldzy17_independent_replay_receipt.json`). Replicating from scratch requires checking out `R3` at the pinned commit whose `proof_inputs_sha256` equals `b995c774e93a7810a64ee0b0bcc2ee7c108e0ec034bd6485fd88eb0d8b30bc89`.
- **Erdős #142 vs Erdős #160:** This repository does **not** solve Erdős Problem #142 ($k \ge 3$ general divergence) or prove $r_k(N)/r_{k+1}(N) \to 0$ for an individual specified $k \in \{3, \dots, 16\}$. It proves the universal window statement $\liminf_{N \to \infty} \min_{3 \le k \le 16} r_k(N)/r_{k+1}(N) = 0$ and the super-polylogarithmic coloring lower bound for Erdős Problem #160.
- **Classical axioms:** Because the upstream `R3` formalization and Mathlib real analysis rely on classical choice, all 11 theorems depend on `[propext, Classical.choice, Quot.sound]` (standard Lean 4 mathematical axioms; zero `sorryAx`, zero custom axioms, zero `native_decide`).

## Platforms

| OS | Status |
|---|---|
| Linux (WSL Ubuntu x86_64) | Verified (`lake build` 4,071/4,071 jobs, Lean `v4.34.1`) |
| Windows | LaTeX compiled via Tectonic; Lean verified in WSL |
| macOS | Untested |

## Literal versus Metaphor

| Term used | Literal meaning | Metaphor or marketing? |
|---|---|---|
| Machine-checked / verified | Checked by Lean 4.34.1 kernel with `#print axioms` audit | Literal |
| Subquarter | Density bound $o(N / \exp(c (\log N)^{\beta}))$ with $\beta = 1/12 > 0$, surpassing Behrend-style $1/4$ barrier comparisons | Literal |

## Corrections to Past Claims

- During visual audit of `paper/main.pdf`, the abstract wording was tightened to report the exact Lean exponent $1/5$ in `rankin_17_lower` and the universal statement of `adjacent_ratio_window_16`.
