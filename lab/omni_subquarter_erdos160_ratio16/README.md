# Subquarter Consequences for Erdős Problem #160 and Adjacent Ratio Windows

Machine-checked Lean 4 theorems transferring the verified Kelley–Meka/Bloom–Sisask subquarter $r_3(N)$ bound to Erdős Problem #160 rainbow 4-AP colorings, universal $[3,16]$ adjacent-ratio windows, and finite-group coset transfer.

- **Author:** Alexander Stephen Donahue (`0thernes`), Independent Researcher, Spokane, WA, USA
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** `1.0.0` (2026-12-15)
- **License:** Apache-2.0 (`LICENSE`)
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (compiled from [`paper/main.tex`](paper/main.tex))

## What Is Proved

Building on an independent local kernel replay (`LeanChecker.replayFromImports`, 221 modules, 3,139 declarations, `proof_inputs_sha256: b995c774e93a7810a64ee0b0bcc2ee7c108e0ec034bd6485fd88eb0d8b30bc89`) of the `c0ldzy17` / `R3` subquarter formalization, this repository proves 11 public Lean 4 theorems with zero `sorry`, zero custom axioms, and zero `native_decide`:

1. **Erdős #160 Rainbow 4-AP Coloring Lower Bound** (`SubquarterConsequences/Erdos160Subquarter.lean`): `fourAPAtLeastThreeColors_id`, `erdos160_lower_subquarter_fintype`, `erdos160_lower_subquarter` — any coloring of $\{1, \dots, N\}$ in which every 4-AP receives at least 3 colors uses $\Omega(\exp(c (\log N)^{1/12}))$ colors (exceeding any $(\log N)^A$).
2. **Rankin 17-AP Lower Bound & Universal $[3,16]$ Ratio Window** (`SubquarterConsequences/Rankin17AndRatioWindow16.lean`): `maxAPFreeCard_three_eq`, `rankin_17_lower` (exponent $1/5$), `ratio_r3_r17_subquarter`, `adjacent_ratio_window_16`, `adjacent_ratio_window_16_liminf_zero` — universal proof that $\liminf_{N \to \infty} \min_{3 \le k \le 16} r_k(N) / r_{k+1}(N) = 0$.
3. **Finite-Group & Coset Subquarter Transfer** (`SubquarterConsequences/SabatiniSubquarterGroups.lean`): `zmod_subquarter`, `subgroup_coset_transfer`, `group_element_order_subquarter`.

## Quickstart

Prerequisites: Lean `v4.34.1` (pinned in `lean-toolchain`), Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, and a local checkout of the audited `R3` package configured in `lakefile.toml`.

```bash
lake build SubquarterConsequences SubquarterConsequences.VerifyAxioms
```

Expected output: all 11 theorems in `SubquarterConsequences/VerifyAxioms.lean` print strictly within `[propext, Classical.choice, Quot.sound]`.

## Documentation & Verification Ledger

- [`CLAIMS.md`](CLAIMS.md) — Falsifiable claims ledger mapping every headline statement to its exact Lean theorem and verification command.
- [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) — Line-by-line fidelity comparison between informal mathematical statements and Lean 4 type signatures.
- [`LIMITATIONS.md`](LIMITATIONS.md) — Honest verification boundaries and platform notes.
- [`REPLICATION.md`](REPLICATION.md) — Step-by-step clean-environment replication protocol.
- [`CHECKSUMS.sha256`](CHECKSUMS.sha256) — Cryptographic SHA-256 manifest of all source files, receipts, and the compiled white paper.
