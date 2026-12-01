# Implementation languages and what is verified

The following five languages support the finite computations and formal statements
used as evidence for Build Standard **B24**. The strength of the evidence depends
on the individual result and its replay.

| Language | Where | What it verifies |
|---|---|---|
| **Python 3.12** | `lab/analysis.py`, `lab/tests/`, `erdos142-codex-computation/finite_range.py`, `erdos142-codex-computation/constraint_cores.py`, `lab/astra_prefix_density/check.py` | exact rational arithmetic, finite-range certificates, constraint-core enumeration and strict-prefix closure |
| **C** | `erdos142-opus-computation/src/rk_exact.c`, `erdos142-opus-computation/verify_rerun/src/brute_indep.c` | branch-and-bound search for finite optima and a separate exhaustive small-instance checker |
| **C++17 and C++20** | `lab/astra_prefix_crosscheck/check.cpp`, `lab/astra_cyclic27/strict_prefix.cpp`, `lab/astra_heisenberg/check.cpp` | strict-prefix replay and finite Heisenberg-group checks |
| **Rust** | `neon4-dossier/rust/beta_exact.rs`, `verify_beta_independent.rs`, `entropy_sat.rs` | zero-float bounded-difference dual certificates; exact `I_3(N)` counts |
| **Lean 4.35.0** | `lean/Erdos142Patched.lean`, `lean/FiniteFrontier.lean`, `neon4-dossier/lean/Neon4Erdos142/` | the formula grammar and auxiliary declarations; the finite period-28/52 and small opposite-regime facts; the Neon receipt separately records 40 targets across five kernels |

## Reproduce

```powershell
python lab/analysis.py
python -m unittest discover -s lab/tests -v
python scripts/gen_tables.py
python -B lab/dedupe.py
python -B erdos142-codex-computation/finite_range.py verify
python -B erdos142-codex-computation/constraint_cores.py verify
python -B lab/astra_prefix_density/check.py --verify
python -B lab/astra_cyclic27/strict_prefix.py
python -B lab/astra_cyclic27/orbits.py
& "$env:USERPROFILE\.elan\bin\lake.exe" build
```

The finite module `lean/FiniteFrontier.lean` builds with `lake build`; its
`#print axioms` receipt is `lean/VerifyFiniteAxioms.lean` (`propext` only, no `sorryAx`).
The numerical lab has executable checks. In the separate patched statement,
`erdos_142_patched` and `erdos_142_patched_three` each end in `sorry`.
The asymptotic formula remains open. The [Neon kernel receipt](../neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt)
records 3,307 declarations accepted by nanoda and one pretty-printer error while displaying axioms.
