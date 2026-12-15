# `lab/persistent_rank` — Retaining Rational Value Spaces Through Density Increments

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, `-DwarningAsError=true`)
- **Status:** Not peer reviewed. Improves an intermediate rank-cut accounting estimate; no new unconditional bound for $r_k(N)$ is claimed. The asymptotic formula sought in Erdős Problem #142 remains open.

## Summary

Packaged from `UpperBounds-2026-12-12/higher/PersistentRank.lean` (closing Paranoid Audit Attack `#8`), this standalone zero-Mathlib Lean 4.35.0 module formalizes the exact combinatorial accounting for retaining rational value spaces across rank cuts (`Run`, `conservation`, `horizon`: $\max(a, c) \le D \cdot T \cdot d_0$) together with the choice-free uniform majorant recursion (`degree`, `majorant`, `degree_strict`, `beats_reset`).

## Verification

- `lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o PersistentRank.olean PersistentRank.lean`: exit `0`.
- `leanchecker +leanprover/lean4:v4.35.0 --fresh PersistentRank`: exit `0`.
- `AXIOMS.txt`: `conservation`, `horizon` strictly `[propext, Classical.choice, Quot.sound]`; `majorant`, `beats_reset` strictly constructive `[propext, Quot.sound]`.
- `SHA256SUMS`: cryptographic manifest of all deliverable files.
