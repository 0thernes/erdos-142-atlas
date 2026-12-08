# Lean lane

**Lean 4.35.0, zero Mathlib.** Build from this directory:

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" build
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean VerifyFiniteAxioms.lean
```

## Files

| File | What it does | Status |
|---|---|---|
| `Erdos142Core.lean` | The definitions of the patched statement (`APFreeList`, `r`, `RelOne`, `Formula`) and every proved lemma about them. | **proof-checked.** No `sorry`; modules that need `r` import this file, so their exports carry no `sorryAx`. |
| `Erdos142Patched.lean` | The open formula conjecture for fixed `k ≥ 3`, stated over the grammar in `Erdos142Core.lean`. | One `sorry` marks the open conjecture; the three-term case specializes it. Only `VerifyAxioms.lean` imports this file. |
| `Szekeres.lean` | The base-3 set with digits 0 and 1 is free of three-term progressions for every `n`, so $r_3((3^n+1)/2)\ge 2^n$. | **proof-checked**, general `n` (Erdős and Turán 1936, attributed to Szekeres). |
| `IntervalMaximum.lean` | The recurrence computes exactly the largest size of a progression-free subset of $[0,N)$ for every $k\ge1$. | Lean proves attainment and the upper bound over all admissible subsets, independently of the formula conjecture. |
| `IntervalLaws.lean` | Enlarging the interval can add at most its increase in length. The maximum is monotone in interval length and in the forbidden progression length for $k\ge1$, and equals $N$ when $N<k$. | **proof-checked.** All five statements have axiom reports in `VerifyFiniteAxioms.lean`. |
| `G2SequentialCounter.lean` | The ordered G2 cardinality clauses project to at least $t$ selected sites for $1\le t\le n$. Paired with the AP clauses they characterize progression-free inputs meeting that threshold. | Kernel-checked. The finite replay compares the auxiliary numbering, signed rows and 312 archived CNF hashes. |
| `ProgressionClauses.lean` | Every finite interval and $k\ge 2$: the negative progression clauses are satisfied by a subset precisely when it is AP-free. A counterexample shows why the domain restriction matters. | Kernel-checked. Run `python -B lab/astra_audit/check_lean_clauses.py` from the repository root to match the signed rows against the archived formulas. |
| `FiniteFrontier.lean` | decidable finite facts: the period-28 word is 3-AP-free through step 27 and fails at 28; the period-52 word is free through 51 and fails at 52; densities 2/7 and 3/13; selected small opposite-regime values | builds; `decide`, `propext` only |
| `SatPrefixCounter.lean` | Exact semantics of the clipped prefix counters, interval bounds and endpoint units of the three-term SAT experiment. | **proof-checked** for every table and threshold. [Generator and replay](../grok-dossier/lab/r3_212/README.md) |
| `SaturationCensusCriterion.lean` | A free set is inclusion-maximal if and only if every outside point completes a forbidden edge after insertion. | Kernel-checked for any forbidden-edge relation. |
| `SaturationIncidence.lean` | For a maximal progression-free set of size $s$ in an interval of length $N$, $(k-2)(N-s)\le k\binom{s}{2}$ for $k\ge3$. | Kernel-checked witness selection, injection and finite counting. The interval starts at zero. |
| `VerifyFiniteAxioms.lean` | Prints the axiom dependencies of the listed finite and general theorems. | The classical results can use `propext`, `Classical.choice` and `Quot.sound`. |

The finite checks are deliberately finite. `period52_free_51` says the *witness word* is free; it does not prove the upper inequality `13 f_39(n) ≤ 3n + 85`, and it says nothing asymptotic about `r_k(N)`.

## Scope and labels

- In `Erdos142Core.lean`, the positivity and zero-candidate lemmas are proved independently of the open formula conjecture. Run `lake env lean VerifyAxioms.lean` to inspect each dependency.
- `FiniteFrontier.lean`: **proof-checked finite facts**. `decide` proofs depend on `propext`; the two count theorems depend on no axiom.
- The asymptotic formula, order of magnitude, exponent limit and D=52 exact value remain open.
