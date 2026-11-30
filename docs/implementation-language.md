# Implementation languages and what is verified

**Claim:** the atlas uses four implementation languages, and each claim carries the
strongest check available for that language. This is the evidence for Build Standard
**B24** (verified implementation language).

| Language | Where | What it verifies |
|---|---|---|
| **Python 3.12** | `lab/analysis.py`, `lab/tests/` (50 tests), `lab/dedupe.py`, the register generators | exact rational arithmetic, output-based regression tests, dedupe fixed point, register determinism |
| **C** | `erdos142-codex-computation/finite_range.py` and `constraint_cores.py` (C certificates), `lab/astra_prefix_density/check.py` (Python closure) | the 24 finite-range certificates and the 54/202 constraint-core lattice |
| **C++17** | `lab/astra_prefix_crosscheck/check.cpp`, `lab/astra_cyclic27/`, `lab/astra_complement/`, MCode probes | independent strict-prefix replay, orbit closure, complement census, Heisenberg quotient |
| **Rust** | `neon4-dossier/rust/beta_exact.rs`, `verify_beta_independent.rs`, `entropy_sat.rs` | zero-float bounded-difference dual certificates; exact `I_3(N)` counts |
| **Lean 4.35.0** | `lean/Erdos142Patched.lean`, `neon4-dossier/lean/Neon4Erdos142/` | the patched #142 statement, the zero-Mathlib saturation/product/SA/SoS theorems; 40/40 theorems across five kernels (`neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt`) |

## Reproduce

```powershell
python lab/analysis.py
python -m unittest discover -s lab/tests -v
python scripts/gen_tables.py
python -B lab/dedupe.py
cd erdos142-codex-computation; python -B finite_range.py verify; python -B constraint_cores.py verify
python -B lab/astra_prefix_density/check.py --verify
python -B lab/astra_cyclic27/strict_prefix.py
python -B lab/astra_cyclic27/orbits.py
```

The Lean core is rebuilt by the Neon4 lane (`lake build --wfail`, `leanchecker --fresh`,
`leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda`);
the audit receipt is in `neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt`.

**What is not claimed:** the numeric lab is machine-checked, not formally verified in
Lean; the Lean patch proves the statement interface and the auxiliary theorems, not an
asymptotic formula for `r_k(N)`.
