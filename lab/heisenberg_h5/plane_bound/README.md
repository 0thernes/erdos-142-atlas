# Why line clauses force the eleven-point plane bound

**Verification note · 17 December 2026 · v1.0.0**  
Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Paper](PlaneCeiling.pdf) · [Source](PlaneCeiling.tex) · [Proof](PlaneCeiling.lean) · [Coordinate check](plane_check.py) · [Output](verification.txt) · [Checksums](SHA256SUMS)

Inside an affine plane over the field of five elements, excluding every four-point subset on each line already limits a selection to eleven points. This is a known bound. See [Edel and Landjev](https://biblio.ugent.be/publication/939465) for the multiple-cap setting and the [related three-dimensional study](https://github.com/0thernes/erdos-142-atlas/tree/91af88b7e1074b83db12ff07df701ec752567bcc/lab/heisenberg_h5). This supplement explains what the bound means for a Boolean encoding.

**Proof-checked.** The Lean theorem `PlaneCeiling.noTwelve` rules out twelve selected points under explicit incidence hypotheses. Six lines through a selected point have total occupancy 17. This excludes singleton lines. Two moment identities force four empty lines. These lines would need at least fourteen unselected points, yet only thirteen remain.

**Verified.** The Python script checks those incidence parameters for all 155 planes in three dimensions. It checks a sharp eleven-point example, all fourteen one-point extensions within its plane and a duplicate-line control.

**Derived.** A sound and complete at-most-eleven counter with fresh auxiliary variables leaves the same feasible assignments on point variables. This requires all four-point exclusions on the plane, possibly simplified after fixing variables. Other constraints and unit propagation can still differ. The five-point line problem in [issue 15](https://github.com/0thernes/erdos-142-atlas/issues/15) has different hypotheses. No SAT refutation, three-dimensional optimum or integer asymptotic follows from this supplement alone.

## Replay

Use Lean 4.35.0 with its standard library and Python 3.10 or later. Run from the extracted folder.

~~~sh
lean -j1 -DwarningAsError=true PlaneCeiling.lean
python -I -B plane_check.py
~~~

Compare both outputs with the transcript. The Lean proof assumes the incidence counts. The coordinate check is an independent finite computation. The argument passing to a twelve-element subset and the fixed-variable interpretation appear in the paper.
