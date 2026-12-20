# A strict improvement on the quarter bound

**SP-46 · problem · proof-checked · Study 1.0.0 · 20 December 2026**

[Paper](StrictQuarter.pdf) · [TeX](StrictQuarter.tex) · [Main theorem](StrictQuarter.lean) · [Expanded statement](Audit.lean) · [Clean replay](replay.txt) · [Question](https://github.com/0thernes/erdos-142-atlas/issues/8)

**Yes.** There are a single infinite set $A$ of nonnegative integers containing no nonconstant three-term arithmetic progression and a single positive integer $q$ such that

$$
(q+1)r_3(n)\le4q\,|A\cap[0,n)|\qquad\text{for every }n\ge0.
$$

Here $r_3(n)$ is the true finite maximum. For $n>0$ the ratio is at least $1/4+1/(4q)$. The same $A$ and the same $q$ work at **every length**. The gain proved here is extremely small. The result does not give the optimal constant, an efficient algorithm, a prescribed adjacent index with all-length divergence, or an asymptotic equivalent for Erdős #142.

## Check the statement first

The theorem `Strict.strict_quarter` uses the attained optimum in [Uniform.lean](Uniform.lean). The companion statement `all_finite_competitors` in [Audit.lean](Audit.lean) expands the conclusion. It compares the count in one infinite set with the length of **every** duplicate-free list of integers below the same cutoff satisfying the progression condition. It has no density, regularity, growth, or doubling hypothesis.

The [earlier paired study](https://github.com/0thernes/erdos-142-atlas/tree/f9b941ce66ac05a41e738d866e401f4ecfd8adb7/lab/paired_prefix) gave $203/800$ under an extra assumption. That larger numerical guarantee remains conditional. This proof gives a smaller unconditional gain. It uses only the Lean standard library.

The [parallel Dossier manuscript](https://github.com/0thernes/erdos-142-frontier-dossier/tree/54e099d54937672a48f5182a0155ae4ecd59f7d8/lab/adaptive_prefix) also uses seventeen windows. This end-to-end Lean proof establishes the qualitative answer with a different constant. The numerical gain in the Dossier manuscript is a separate claim.

## How the proof works

1. Keep a finite set in $[0,m)$ and track its surplus $g=4|S|-2r_3(m)$. A single ternary step always preserves a split inequality. Prefer a longer extension to $11m$ if it protects the surplus at every intermediate cut and leaves enough for the following stage.
2. Take an optimizer on $18m$ sites. A covering argument finds an offset with enough points near the beginning of each candidate interval, in both orientations. Select the heaviest of seventeen windows and orient it so that the second interval fits. The two selected groups come from a common optimizer. This permits interactions that an independently separated schedule would exclude.
3. If the surplus became too small, the recent steps would all be single steps. Their history supplies the local density estimates used in the offset argument. Repeated failure of the longer extension would force a weighted sum to grow by at least $121/40$ per step.
4. At the first violation of a uniform bound, this conflicts with $121^{298}>40^{298}3^{300}$. A uniform positive gain now follows for the nested union.

| Verification task | Lean modules |
|---|---|
| Earlier finite maxima and paired estimates | [Uniform](Uniform.lean), [Burst](Burst.lean), [Cuts](Cuts.lean) |
| Invariant and nested walk | [State](State.lean), [Walk](Walk.lean) |
| Covering and common offset | [Guard](Guard.lean), [Smooth](Smooth.lean) |
| Reflections, selection and intermediate counts | [Shift](Shift.lean), [Select](Select.lean), [Pair](Pair.lean) |
| Backward estimates and growth contradiction | [History](History.lean), [Record](Record.lean), [Barrier](Barrier.lean) |
| Final theorem and direct competitor formulation | [StrictQuarter](StrictQuarter.lean), [Audit](Audit.lean) |

## Replay

Use Lean 4.35.0 and Python 3.9 or later. From this directory run

    python -B replay.py

Set LEAN_EXE if the specific Lean executable is outside PATH. The script rebuilds 15 modules in a fresh directory, promotes warnings to errors and checks 24 dependency reports. The two final theorems depend only on propositional extensionality, classical choice and quotient soundness. Run the following separately to typeset the paper.

    tectonic StrictQuarter.tex

The first three modules are included from the earlier paired study for a portable replay. The paper provides a concrete witness for the scale of the gain. The final Lean statement quantifies existentially over the positive integer.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted and unrefereed. No priority claim.
