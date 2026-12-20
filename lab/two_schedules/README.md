# Two independently timed pure-gap schedules

**SP46F4 · gap · proof-checked · 17 December 2026**

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](TwoSchedules.pdf) · [LaTeX](TwoSchedules.tex) · [Lean](TwoSchedules.lean) · [Dependency output](axioms.txt) · [Finite checks](finite.txt) · [Resolved question](https://github.com/0thernes/erdos-142-atlas/issues/8)

**SP-46 · issue · proof-checked.** The [strict quarter theorem](../strict_quarter/README.md) resolves the unrestricted question. Here the two schedules are constrained by separate gap inequalities. For example, the [paired construction](../paired_prefix/README.md) uses a second interval with $M=3m$, $G=6m$ and next horizon $11m$. For $m>0$ it violates $3m+11m\le 2(6m)$. Both pieces come from the same progression-free optimizer.

Can the second schedule always fill the gaps left by the first? Give each schedule its own sequences of natural numbers with $M_0>0$, $2M_i\le G_i\le M_{i+1}$ and $M_i+M_{i+1}\le 2G_i$. Count the sites below $x$ in its intervals $[G_i,M_{i+1})$ and call the resulting count $F(x)$. Neither schedule needs fixed ratios or a prescribed phase.

For every positive integer $N$ there is an integer $x$ satisfying

$$
N\le x\le 4374 N,\qquad 60(F_A(x)+F_B(x))\le41x.
$$

Thus if the schedules occupy separate residues modulo three, at some such cut the available sites form at most $41/180$ of the $3x$ positions. This is a **support length** bound. The ratio in issue 8 has denominator $r_3(3x)$. A transfer to that quantity requires additional arguments. Neither optimality of these constants nor historical priority is asserted.

## Proof idea

At a cut $x$, take the most recent block start $y$, or zero before the first block. Twice the earlier filled length fits in the previous horizon. This gives $4F(y)\le y$ and $F(x)+F(y)\le y$. If combined fill stayed above $41/60$, the other schedule would have to supply more than $13/30$ of each low cut. Alternating the two schedules gives seven positive integers satisfying incompatible linear inequalities. See Theorem 2 in the paper.

## Reproduction

With Lean 4.35.0 and Python 3.9 or newer, run from this directory.

```sh
lean +leanprover/lean4:v4.35.0 -j1 -DwarningAsError=true TwoSchedules.lean
python -B check.py
```

Lean uses only `Std`. Compare the final dependency line with [axioms.txt](axioms.txt). The independent Python check evaluates the exact rational recurrence, samples 1,000 pairs of schedules, and checks a counterexample to the stronger claim at every point. The theorem uses no sampled data. To rebuild the paper run `tectonic TwoSchedules.tex`.

This study extends the [one-schedule support calculation](../uniform_prefix_k3_wall/README.md). The [prefix profile construction](../prefix_profiles/README.md) concerns the ratios to finite optima. AI assisted with mathematical exploration, formalization, exposition and verification. The note has not undergone external peer review.
