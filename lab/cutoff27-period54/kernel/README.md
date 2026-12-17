# The two jumps on the 54-cycle

[Article](Cycle54.pdf) · [LaTeX](Cycle54.tex) · [Combined theorem](Cycle54Boundary.lean) · [Earlier independent searches](../README.md)

Let $M(P,D)$ count the maximum number of occupied sites on a $P$-cycle avoiding every four-term progression of integer step $1$ through $D$. The [definition of CyclicAt](../../../lean/Cutoff27Period35.lean) permits repeated sites in the progression. In particular, a pair of sites separated by 27 violates the test at step 27.

| Cutoff $D$ | $M(54,D)$ | Reason |
|---|---:|---|
| 26 | 22 | Each parity class projects to a 27-cycle of capacity 11. Repeating the 11-site witness attains 22. |
| 27 through 53 | 18 | Reversal reduces to steps through 27. Every 19-site set would yield one of three impossible rooted instances. |
| 54 or larger | 0 | Step 54 revisits any occupied site four times. |

The numerical middle value was already known from the Atlas search. This proof connects the finite exclusion to the Lean statement, including the two adjacent boundaries. The maximum at fixed period is separate from the maximum over all periods and from Erdős problem 142 on intervals. No priority claim is made.

## Replay

Run these commands at the root of the Atlas.

~~~sh
python -B lab/cutoff27-period54/kernel/check_boundary.py
python -B lab/cutoff27-period54/kernel/check_trace.py
python -B -m unittest discover -s lab/tests -p test_period54_kernel.py -v
python -B lab/cutoff27-period54/kernel/replay.py
~~~

The first three checks use Python's standard library. They exhaust 531,441 short-cycle triples, replay the clauses, test concatenation order and reject fifteen malformed proofs. The last command also requires Lean from the [pinned toolchain](../../../lean/lean-toolchain). It builds the 14 imported Atlas modules and 11 local modules from source, one process at a time in a fresh temporary directory. Use a machine with several GiB available for kernel reduction and set the temporary directory to a volume with room for the generated object files. No solver, network query or cached Atlas object is required once the toolchain is installed. The full Lean run is separate from the fast lab tests.

## Proof dependencies

| Module | Role |
|---|---|
| [Cap27](Cap27.lean) and [Cap27Witness](Cap27Witness.lean) | Classify nine-site masks, exclude two rooted cases and prove $M(27,D)=11$ for $13\le D\le26$. |
| [Cycle54Parity](Cycle54Parity.lean) | Prove the general parity restriction and repetition lemmas, the exact value at 26 and emptiness once the cutoff reaches the period. |
| [Cutoff27Period54](../../../lean/Cutoff27Period54.lean) | Supply the 18-cycle classification, the 18-site witness on the 54-cycle and reversal. |
| [Cycle54Bridge](Cycle54Bridge.lean) and [Cycle54Formula](Cycle54Formula.lean) | Pull back each hypothetical counterexample and extend it to a model of the sequential counter. |
| [Cycle54Blocks](Cycle54Blocks.lean) | Join smaller kernel reductions. Only the terminal block can derive the empty clause. |
| [Tail 8](Cycle54Tail8.lean), [tail 12](Cycle54Tail12.lean) and [tail 15](Cycle54Tail15.lean) | Apply the [proved checker](../../../lean/LeanLRAT.lean) to the three explicit formulas. |
| [Cycle54Exact](Cycle54Exact.lean) and [Cycle54Boundary](Cycle54Boundary.lean) | Combine the lower and upper bounds, then join all three cutoff ranges. |

The five refutations contain **8,231 clause additions** with **502,473 ordered hints**. The terminal axiom query for `Cycle54.boundaries` is checked in [replay.py](replay.py). It expects `propext`, `Classical.choice` and `Quot.sound`.

## Optional trace generation

The Lean files contain all the proof data needed for verification. To search again, run [generate.py](generate.py) from an empty scratch directory named `build`, passing the absolute path to a drat-trim executable as its argument. The original solver was Glucose 4 through python-sat 1.9.dev25. [export.py](export.py) runs from the parent of that scratch directory and renders the three period-54 files there. The two smaller traces are embedded in Cap27. Solver output may vary. Check regenerated data and rebuild the proof before using alternate traces.
