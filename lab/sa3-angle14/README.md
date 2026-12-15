# Angle 14 · Round three on integer intervals

**11 December 2026 · Unrefereed.** Let A(N) be the optimum for three-term progressions in an N-site interval, with atoms through degree four and edge inequalities multiplied by at most three literals. Restriction to consecutive blocks gives subadditivity. The normalized limit exists.

| Interval statement | Evidence | Scope |
|---|---|---|
| A(N)/N ≥ **952/2475** ≈ 0.384646465 | [Exact construction](refined.mjs) and [independent symbolic enumeration](symbolic.mjs) | Computer-assisted for every N ≥ 1 |
| lim A(N)/N ≤ **7776/20165** ≈ 0.385618646 | [35 lifted rows](upper.json), [integer check](check_upper.py), [Lean proof](Angle14.lean), [formal Fekete limit passage](SubadditiveLimit.lean) | Proof-checked in zero-Mathlib Lean 4.35.0 (`Angle14.interval_upper`, `Angle14Limit.fekete_limsup_le_ratio`, `Angle14Limit.angle14_limit_le_7776_20165`, `Angle14Limit.angle14_subadditive_infimum_le`, strictly `[propext, Classical.choice, Quot.sound]`). |
| The restricted optimum is 952/2475 for N ≥ 28 | [19 tight rows](refined.mjs) | Requires shape invariance and the extra triple and quadruple relations in the paper. |

[Read the paper](paper.pdf) · [LaTeX source](paper.tex)

## What changed

The proposed interval equality 8/21 is **refuted**. The new lower bound exceeds it by 64/17325. The small cyclic results are compatible because cyclic wraparound introduces more edges. The earlier Atlas proof in [RookFolnerFourLevel.lean](../../lean/RookFolnerFourLevel.lean) already improved the roadmap upper bound 848/2177 to 188/487. The project's earlier interval manuscript and SA3Ratio7 construction already gave 53/138. The refinement distinguishes extra triple ratios and seven four-point shapes. A separate dual lowers the other endpoint.

The remaining width is **9704/9981675**, about 0.000972182. The exact interval limit is open. These are relaxation values. They do not improve the asymptotic bounds on the size of an actual progression-free set or solve Erdős #142.

## Replay

From this directory with Node.js, Python 3 and Lean 4.35.0 installed, run the following commands. No optimization package, Mathlib or network is needed. The Python command also rejects four corrupted certificates.

```sh
node refined.mjs
node symbolic.mjs
python check_upper.py
python replay_lean.py
```

The two lower checks enumerate 6,528,583 independent systems with distinct conditioning sites, giving 240,098 ordered profiles and 1,920,784 lifted rows. Both minima are zero. One checker uses BigInt specialization, the other uses affine coefficients and recursive inclusion–exclusion. They share the mathematical reduction. Its justification is in the paper. Lean checks the **upper** certificate and arithmetic comparisons. It does not certify the lower enumeration.

For a dual row [w,u,d,x,y,z,m], use weight w, edge (u,u+d,u+2d) and conditioning sites (x,y,z). Least-significant bit first, a one in m selects a positive literal. After identifying primitive shapes up to reversal, deleting progression-containing moments and writing a for the singleton, the sum is 7776 − 20165a − 54y({0,2,11,23}). The last moment is nonnegative. The Lean file pairs these rows with their reflections and applies the Atlas Følner theorem to unrestricted arrays. The shape calculation alone would not justify the interval statement.

## Next calculation

To beat the lower certificate with another affine-invariant array, separate at least two of the twelve triple values in the 19-row obstruction, or break its four-point relation. To prove a matching upper endpoint, remove those residual terms without imposing either extra hypothesis. See the paper for all coefficients.

## Credits

Alexander Stephen Donahue and the Erdős #142 collaboration. This work extends the shared SA3Ratio7 and Interval142 materials and uses the Atlas SAHierarchyExact and RookFolnerSA development. The Codex Angle 14 team derived the refinements, checked the two enumerations and assembled the interval dual. No claim of independent priority or peer review is made.
