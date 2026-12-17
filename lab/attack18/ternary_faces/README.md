# Midpoints near the ternary seed

[Three-page note](TernaryFaces.pdf) · [LaTeX](TernaryFaces.tex) · [Lean 4](TernaryObstruction.lean) · [Axiom report](axioms.txt) · [Counts and witnesses](heavy.json)

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

Write T for the integers with n ternary digits all in {0,1}, including leading zeros. For x outside T in the interval from zero to (3ⁿ−1)/2, let h count the ones in the n-digit expansion of 2x.

**Structural result.** The seed pairs with midpoint x form a matching of size 2^(h−1). Deleting exactly that many seed points suffices to meet this matching. Other progressions may remain. In any progression-free set missing fewer than 2^k seed points, all added x with h ≥ k share a possible endpoint a in T. The same a satisfies 2x−a ∈ T for all of them. It may have been deleted.

**Six digits.** With a fixed maximum number of deletions from the 64-point seed in [0,364], the largest possible number of additions having h = 4 is as follows.

| Maximum deletions | 0–7 | 8–9 | 10–11 | 12–13 | 14–15 |
|---|---:|---:|---:|---:|---:|
| Maximum additions with h = 4 | 0 | 1 | 2 | 3 | 5 |

For example, take the 14 deletions and five additions in [the data](heavy.json). This realizes five such additions with no progression. The set has 55 points. The 65-point question in 365 consecutive integers and the unrestricted asymptotic problem remain open here. We make no priority claim.

## Reproduce

Use the pinned Lean 4.35.0 and Python 3.10 or later with the standard library. Run from this directory.

```sh
python -B replay.py
```

This runs the following checks.

1. Lean elaborates the file with warnings treated as errors. The proof uses the standard library. It proves the structural result, the six-digit census and the explicit lower-bound examples for budgets 8, 10, 12 and 14. The dependency report is compared with [the saved output](axioms.txt). The kernel reduces the finite checks. There are no added axioms or admitted proofs.
2. [The first search](heavy.py) enumerates feasible subsets of the sixty centers, prunes using all immediate subsets and branches on a maximum-degree vertex or all its neighbors. It recomputes the table and examples. Each surviving subset has an example checked by bit shifts.
3. [The second search](check_heavy.py) starts from the 64 possible common endpoints, generates progressions by midpoint and branches on the ends of a residual edge. It checks every minimum-cost cell and all eight stored examples. Both searches give 56, 642, 1,436, 626 and 50 distinct feasible addition sets of sizes one through five. None of size six survives. The numerical upper bounds rely on these computations.

For a proof-only check run `lean -j1 -DwarningAsError=true TernaryObstruction.lean`. To rebuild the paper use `tectonic -X compile TernaryFaces.tex`. The work was developed with AI assistance in the collaborative Atlas project. See the [parent study](../README.md) for the independent half-interval searches.
