# A limitation of mesh comparisons for progression-free intervals

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Note](Barrier.pdf) · [LaTeX](Barrier.tex) · [Lean](MeshBarrier.lean) · [Dependency reports](lean.log) · [Kernel replay](kernel.txt) · [Ten-site check](finite.py) · [Atlas issue 7](https://github.com/0thernes/erdos-142-atlas/issues/7)

An increasing comparison profile has P(1) = 1 and P(2) = 6/5. It satisfies subadditivity, ordered gluing P(x)+P(y) ≤ P(2x+y) when x ≥ y and every cyclic lift from digit sets which forbid all nonzero steps, including those of order two. The proposed ratio 5/4 therefore requires more information. The actual integer extremum for triples remains open.

The expanded paper proves the real inequalities directly using the slope bounds and a split into intervals. The original [v1.0.0 release](https://github.com/0thernes/erdos-142-atlas/releases/tag/mesh-barrier-v1.0.0) and the rational Lean proof remain available.

Run the following with Lean 4.35.0 and Python 3.10 or later from this folder. On Windows PowerShell set the LEAN_PATH environment variable to the current directory before running leanchecker.

~~~sh
lean -j1 -DwarningAsError=true -o MeshBarrier.olean MeshBarrier.lean
LEAN_PATH=. leanchecker MeshBarrier
python finite.py
~~~

Lean checks scaled rational comparisons, the half-density implication and the modulus-three inequality. The proof on paper supplies the direct real inequalities and the averaging argument for cyclic digits. The finite script checks all 252 five-point and 210 six-point subsets of ten positions. This AI-assisted note is unrefereed. Priority has not been established.
