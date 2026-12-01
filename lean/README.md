# Lean lane

**Lean 4.35.0, zero Mathlib.** Build from this directory:

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" build
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean VerifyFiniteAxioms.lean
```

## Files

| File | What it does | Status |
|---|---|---|
| `Erdos142Patched.lean` | the patched #142 statement: `3 ≤ k`, an explicit `Formula` grammar instead of `answer := sorry`, and the eventual-nonvanishing condition | builds; **two `sorry`s** are the open problem |
| `FiniteFrontier.lean` | decidable finite facts: the period-28 word is 3-AP-free through step 27 and fails at 28; the period-52 word is free through 51 and fails at 52; densities 2/7 and 3/13; selected small opposite-regime values | builds; `decide`, `propext` only |
| `VerifyFiniteAxioms.lean` | `#print axioms` for every finite theorem | prints `[propext]` or no axioms |

The finite checks are deliberately finite. `period52_free_51` says the *witness word* is free; it does not prove the upper inequality `13 f_39(n) ≤ 3n + 85`, and it says nothing asymptotic about `r_k(N)`.

## Scope and labels

- `Erdos142Patched.lean`: **formal statement only**. It does not solve #142.
- `FiniteFrontier.lean`: **proof-checked finite facts**. `decide` proofs depend on `propext`; the two count theorems depend on no axiom.
- The asymptotic formula, order of magnitude, exponent limit and D=52 exact value remain open.
