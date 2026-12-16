# Replication Guide

## Prerequisites
- Python `>= 3.12` (standard library only — zero third-party packages needed for verification!)
- Lean `4.35.0` via `elan` (`leanprover/lean4:v4.35.0`, zero Mathlib downloads!)
- Optional: `tectonic` (to recompile `paper/main.tex`) and `matplotlib` + `numpy` (to regenerate figures)

## Step-by-Step Replay

```bash
# 1. Primary exact rational certifier (generates witness_n49152.json & runs 6 negative controls)
python3 -I -B verify.py --dump-witness witness_n49152.json --controls

# 2. Independent zero-shared-code, zero-`math` blind replay (verifies witness_n49152.json & 6 controls)
python3 -I -B verify_independent.py witness_n49152.json --controls

# 3. Lean 4.35.0 build, strict axiom audit, and independent kernel check
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh PalomarSolution

# 4. Full 6-kernel audit + live sorry tamper test (requires leanchecker-paranoid, leanexport, con-leche, con-ron, nanoda_bin)
python3 run_multi_kernel_audit.py
```

Expected deterministic witness SHA-256:
```text
5759f1453123bee3ad97d8fb853ca32e5cff41d6d4b552c27006222d0c277448
```
Expected exact 12-digit mark value: `floor(10^12 G_hat(T)) = 580518420292`.
