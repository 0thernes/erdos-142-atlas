# How large can a residue class be on 212 sites?

[Working paper](Residues.pdf) · [LaTeX](Residues.tex) · [Lean reduction](Residues.lean) · [Computed counts and remaining profiles](summary.json)

**Computer-assisted finding · open problem 18.** Every 44-point subset of the 212 consecutive integers avoiding three-term arithmetic progressions would have between 6 and 19 points in each residue class modulo three. A 43-point set has at most 20 in a class. If a class has size 21, the largest attainable total is **42**.

The 43-point example from [Ergezer](https://arxiv.org/abs/2606.04016) has sorted counts (6,18,19). Hence tightening the upper bound 19 for total 44 would require using the extra point. The 21 triples in the JSON file are candidates after this test. Some may fail other tests.

| Target | Fixed class size | Cores of width 71 | Cores of width 70 | Completions found |
|---:|---:|---:|---:|---:|
| 43 | 21 | 4 | 0 | 0 |
| 44 | 21 | 4 | 0 | 0 |
| 44 | 20 | 3,122 | 1,046 | 0 |

Reflection exchanges the two width-71 classes. Each core is checked in both orders of the other classes. In the 20-point run each job enumerates every core of its width and expands only its assigned inclusive range. The 34 logs therefore record **8,336 search roots**. Summing the logs' visited fields would double-count cores.

## Replay from this directory

Use a 64-bit C++20 compiler supporting unsigned 128-bit integers, Python 3.12, Lean 4.35.0 and Tectonic. Keep assertions enabled. Use a fresh directory for the full run. Timings vary with the machine.

~~~sh
g++ -O3 -std=c++20 fast.cpp -o fast
g++ -O3 -std=c++20 enumerate.cpp -o enumerate
python -I -B verify.py --controls
python -I -B run.py 1
python -I -B verify.py --aggregate
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true Residues.lean
tectonic Residues.tex
~~~

The number after run.py selects parallel jobs. A new proof20 directory receives the raw logs. A restart reuses matching completed logs, so repeat in a fresh directory after changing the build. Compare summary.json with the distributed copy. A saved log and a source digest alone cannot establish that the executable was built from the stated source.

The controls compare **282** decisions, including 93 positive cases, with direct enumeration of every subset for seven interval lengths. They also validate a 42-set with a full row and the known 43-set, test both 21-row exclusions and use a second row traversal to reproduce the core counts. The two C++ programs share the small-mask rank recurrence. All witness coordinates in the JSON file start at zero.

**Proof boundary.** Lean proves the decomposition and pruning lemmas and the implications from explicit rank and exclusion hypotheses. Neither C++ program is formally verified. The result leaves the unrestricted 44-point question open. No priority or peer review is claimed.

The release ZIP includes the original shard output under receipts. The [controls](controls.txt) and the [Lean log](../verification.txt) summarize the replay. To audit saved logs, copy proof20 and controls.json from receipts here and run the aggregate command. For an independent search, use a fresh directory.

[Examples.lean](Examples.lean) directly checks the 42-point and 43-point witnesses and their class sizes. Run lean -DwarningAsError=true Examples.lean from this directory.
