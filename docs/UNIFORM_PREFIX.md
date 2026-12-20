# Uniform prefixes and the interval maximum

**Research guide · 12 December 2026 · Triple case updated 20 December 2026**

Erdős [problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula at fixed progression length. This edition investigates a different quantifier in the same extremal problem. Each prefix of one infinite set must preserve every earlier membership decision.

| Question | Current evidence | Remaining work |
|---|---|---|
| Can one set retain a positive fraction even when the prime estimate is vacuous? | [Complete blocks](../lab/short_blocks/README.md) guarantee 1/3 for $k\ge5$, 2/5 for $k\ge6$, 1/2 for $k\ge7$ and 2/3 for $k\ge11$. | Improve the unrestricted fraction without imposing the same gaps. |
| What would convergence at the ends of those gaps imply? | [Convergence criterion](../lab/short_blocks/ShortLimit.lean) identifies it with dyadic doubling for the chosen set and parameter. | Determine whether the doubling limit holds at every sufficiently large scale. |
| Can one set approximate every prefix as the forbidden length grows? | [Uniform prefix theorem](../lab/uniform_prefix/UniformPrefix.lean) gives an explicit finite error for every prime below the forbidden length, starting at five. | Improve the leading constant four without the prescribed gaps. |
| Can the loss always be smaller than order 1/k? | [Two-prefix obstruction](../lab/uniform_prefix/Obstruction.lean) and [matching witness](../lab/uniform_prefix/Attain.lean) give the exact minimum worst loss on that pair for k congruent to 3 modulo 6, starting at 9. | Find the optimal unrestricted coefficient or show how it varies with k. |
| What changes if the first finitely many lengths are ignored? | [The paper](../lab/uniform_prefix/Paper.pdf) proves that the specified gaps force a late loss of at least 4/(k+1). | The two-prefix obstruction alone gives no conclusion for the unrestricted limiting problem. |
| How regular is the finite maximum itself? | [Oscillation and all shorter lengths](../lab/dyadic_regularity/README.md) control all but a sparse set of scales. | Eliminate sparse exceptions for the true maximum and determine a main term. |
| How does this relate to earlier infinite constructions? | The [strict quarter theorem](../lab/strict_quarter/README.md) beats $1/4$ at every positive length. [The earlier study](../lab/prefix_profiles/README.md) gives optimal limsup one for a different set. | The best liminf for triples remains open here. |
| How strong is the external Behrend evidence? | [Independent finite verification](../lab/issue6_review/README.md) records the scope of the numerical check of the latest comparator in [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6). | Check the geometric deduction and transfer separately. |

## Verification

From the repository root, run the following command with Python and Lean 4.35.0 available. It rechecks the finite enumeration and all nine modules in a fresh directory. The two prime comparison modules come from the [scale growth study](../lab/scale_growth/README.md). This replay is separate from the historical core suites.

~~~sh
python -B lab/uniform_prefix/replay.py
~~~

The separate [complete-block study](../lab/short_blocks/ShortBlocks.pdf) has a seven-module core. Four further modules use the [Mathlib sphere bound and real lower limit](../lab/short_blocks/ExactLimit.lean) to prove the exact fraction for the prescribed gaps. For any requested accuracy, one can choose arbitrarily large common lengths where no competitor respecting the gaps exceeds the target by more than that accuracy. See the [setup and pinned dependency](../lab/short_blocks/README.md) before running the second command.

~~~sh
python -B lab/short_blocks/replay.py
python -B lab/short_blocks/replay.py --mathlib /path/to/mathlib4
~~~

The [21-target audit](../lab/dyadic_regularity/ROADMAP.md) distinguishes the exact finite answers, refutations and conditional or open cases. The preprints are AI-assisted and unrefereed. The [Atlas](https://github.com/0thernes/erdos-142-atlas) and [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier) share these study files.

## Comparing the checks of issue 6

The [inward rounding replay](../lab/issue6_review/README.md) regenerates the published witness and verifies the integer margins after rounding. The [exact endpoint replay](../lab/behrend_issue6_exact/README.md) integrates without this rounding. The minima occur at different nodes because the margins differ. The [analytic review](../lab/reflection_transfer/README.md) describes the height and transfer arguments. These studies concern the same construction by 555tery drawing on Deldor14’s geometry.
