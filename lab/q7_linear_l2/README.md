# Q7 Linear Order-2 Lasserre Barrier (`L_2^+(H_3(N)) ≥ N / 16` and `N / 10`)

Independent Python/NumPy exact-integer and spectral verifier accompanying the zero-Mathlib Lean 4.35.0 proof in [`lean/Lasserre2LinearBarrier.lean`](../../lean/Lasserre2LinearBarrier.lean) and [`lean/VerifyLinearL2Axioms.lean`](../../lean/VerifyLinearL2Axioms.lean).

## Reproducible Verification

```powershell
python -B lab/q7_linear_l2/verify_q7_linear.py
cd lean
lake build Lasserre2LinearBarrier
lake env lean VerifyLinearL2Axioms.lean
lake env leanchecker Lasserre2LinearBarrier
```

## Summary of Certified Parameterizations

| Parameterization | Density $\alpha$ | Denominator $D$ | Diagonal $R_{ee}$ | Universal Max $\sum_{f\neq e}\|R_{ef}\|$ | Margin | Status |
|---|---|---|---|---|---|---|
| Lean 4.35.0 (`Lasserre2LinearBarrier.lean`) | $1/16$ | $655{,}360$ | $2242$ | $1040$ (Lean bound $\le 1928$) | $+1202$ (Lean $+314$) | `proof-checked` |
| Intermediate rational | $1/13$ | $228{,}488$ | $1144$ | $692$ | $+452$ | `computer-assisted` |
| Sharp rational (`verify_q7_linear.py`) | $1/10$ | $60{,}000$ | $478$ | $416$ ($52$ rational pts) | $+62$ | `computer-assisted` |
| Negative tamper control | $1/7$ | $9{,}604$ | $136$ | $212$ | $-76$ (rejected) | Tamper PASS |
