# Palomar Zero-Import Package — `AG27` Spectral & Super-Critical SoS Chain

- **Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0
- **Toolchain:** `leanprover/lean4:v4.35.0`
- **External Imports:** None (`Challenge.lean` uses Lean 4.35.0 Core prelude only)

## Modules

1. `Challenge.lean`: Self-contained definitions and 4 target propositions covering the `AG27` / Paper 19 chain:
   - `Target_Walsh_Hoffman_Folded_Cube` (all-`n, r ≥ 1` Walsh–Hoffman odd-cycle spectral bound, folded 7-cube `22 ≤ α(□_7) ≤ 26`, macroscopic collapse numbers `1958, 7488, 477332`)
   - `Target_Z4Pow5_428_Witness_And_Projective` (exact 32-fiber affine-subspace `428`-element 4-AP-free witness in `(ℤ/4ℤ)^5`, projective hyperplane double-counting `15 h ≤ 31 · 11 ⇒ h ≤ 22`)
   - `Target_SuperCritical_CeilRoot_And_Twin3` (constructive exact integer `⌈N^{1/k}⌉` + complete `k = 3` twin-completion list `kapTwin3`, including the sharp `v = 4u` boundary `[0, 2]` at `(1, 4)`)
   - `Target_Localizing_ZeroRow_And_Phase_Regimes` (exact `(k - 1)`-subset zero-row localizing identity + 3-regime super-critical exponent clearance)
2. `Solution.lean`: Machine-checked proofs of all 4 targets with `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`.
3. `NonVacuity.lean`: Concrete non-vacuity checks.
4. `AdversarialTests.lean`: Sharp boundary & falsifiability checks (`n = 5` vs `n = 6`, `386 < 428 < 488 < 492`, `v = 4u` twin boundary).

## Build & Verify

```powershell
Set-Location -LiteralPath "lean/palomar_ag27_spectral_sos"
lake build
```
