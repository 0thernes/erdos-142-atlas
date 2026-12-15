# `lab/persistent_rank` — Persistent Rank Conservation & Exponent Compression (`M03`/`M04`)

- **Author:** Alexander Stephen Donahue (ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0 (`PersistentRank.lean`) / CC-BY-4.0 (`README.md`)
- **Status:** Extracted standalone zero-Mathlib Lean 4 conservation module from `UpperBounds-2026-12-12/higher/PersistentRank.lean` (while keeping the superseded `Expansion.tex` `3/17` manuscript strictly quarantined per audit policy).

## Verified Theorems

1. `UpperBounds.PersistentRank.conservation`: For any rank-cut run `Run D l f w a c`, `a + excess l = w`, `c + l.sum = w`, and `w ≤ D * f`.
2. `UpperBounds.PersistentRank.horizon`: Under `f ≤ T * d₀`, `max a c ≤ D * T * d₀`.
3. `UpperBounds.PersistentRank.majorant`: Uniform recursive degree majorant `v n ≤ P ^ degree b x n`.
4. `UpperBounds.PersistentRank.beats_reset`: Strictly compresses the width-level exponent from reset depth `a + D` down to persistent depth `a + 1` (`degree b (a + 1) (D + 1) < degree b (a + D) (D + 1)` for `b > 0`, `D ≥ 2`).

## Scope & Axioms

- This file verifies the exact combinatorial rank-conservation and exponent-compression inequality only; it does not assume or assert an analytic density increment or a full $r_4(N)$ / $r_k(N)$ upper bound. Erdős Problem #142 remains open.
- Reproduces cleanly with `lean -DwarningAsError=true PersistentRank.lean` (`EXIT 0`; verbatim axioms recorded in [`AXIOMS.txt`](AXIOMS.txt), strictly within `[propext, Classical.choice, Quot.sound]`, with `majorant` and `beats_reset` choice-free `[propext, Quot.sound]`).
