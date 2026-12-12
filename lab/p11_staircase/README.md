# P11 · Can a digit construction explain the staircase?

**11 December 2026 · Research draft · Erdős #142 is open**

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Lean sources](lean/) · [Axiom reports](axioms.txt) · [Construction data](bounds.csv) · [Finite witnesses](finite.csv) · [Fits](fits.csv)

For five-term progressions we obtain the following explicit construction bound. All logarithms here are binary.

$$
r_5(N) \ge N\,2^{-(6(\log_2(12/7))^{1/3}+o(1))(\log_2 N)^{1/3}}.
$$

The leading coefficient **5.51744584** improves the explicit coefficient **6** in [O’Bryant’s Corollary 1](https://arxiv.org/abs/0811.3057). This is a saving of 8.04% in the coefficient. The exponent stays at 1/3. [Zach Hunter, §5.2](https://arxiv.org/pdf/2401.16106v3#page=11) had already announced a saving using a final block, with an unspecified constant there. We make no priority or world-record claim. The paper gives the argument for all sufficiently large N. It has not undergone external peer review.

## How the construction works

Start with the two intervals [0, 1/3) and [1/2, 3/4). At radix q = 12s+1, retain an integer x if x/q is in these intervals and store **2x modulo q** as the digit. This leaves 7s+1 choices. Five digits in a modular progression must form an ordinary progression. Applying this statement to the low digit and then dividing off that digit eliminates carries.

Squared digit lengths along a progression are quadratic. Select a translate of a set of allowable lengths with no nonconstant quadratic progression of length five. Such a set comes from a second digit expansion on one sphere. Every surviving five-term progression then has constant squared length, which forces its step to vanish. With base 13, three outer digits, base 9 and three inner digits, radius squared 5 and shift 6, the small example in [controls.py](controls.py) retains 36 distinct integers below 2197. It is a mechanism check.

For four terms the same lift fails. In radix 7 the modular progression (5, 0, 2, 4) maps to (3, 0, 4, 1). In fact, for the family q = 12s+1 with positive s, a strict endpoint-sum score on this window exists only for s = 1. The obstruction applies even to real-valued scores by the telescoping argument in the paper. It does not rule out other constructions for four terms.

| Evidence | Scope |
| --- | --- |
| **proof-checked** | Lean 4.35.0 verifies the five-term digit lift, encoding bounds and injection, energy identities, exclusion for every radius and translate, and the integer-score threshold for four terms. |
| **derived** | Pigeonhole counts, averaging over translates, leading-order optimization and the real-score obstruction are in the paper. |
| **computer-assisted** | The continuous two-interval problem for the doubling map has optimal measures 1/2 at k=4 and 7/12 at k=5. [optimal.py](optimal.py) uses exact determinants and covers all interval offsets. [windows.py](windows.py) also checks 7,200 grid choices per length and exact path certificates through k=16. |
| **computer-assisted** | For k=8, 12 and 16 the quadratic layer uses extra digit labels. [controls.py](controls.py) proves the finite label bounds 2, 4 and 6 by enumeration. The polynomial argument using these bounds is in the paper. |
| **conjecture** | O-C1 predicts the defect of the true extremum. The stronger claim of one common coefficient on a whole step is separate. |

## The P11 experiment

For each k from 3 to 16 set n = ceil(log₂ k). Fit y = c x^(1/n) through the origin by least squares, with x = log₂ N and y = log₂(N/size). The score is the root mean square of (prediction − observation)/observation on the held-out points. Each point has equal weight. A second fit pools all k with the same n. The other powers each receive their own coefficient for every k, fitted on the same training rows. This is a descriptive test with chosen windows, without a preregistration or a statistical independence assumption.

| Held-out relative error | Per-k staircase | Shared per step | Power 1/2 | Power 1/3 | Power 1/4 | Power 1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Constructed lower bounds | 1.19% | 2.52% | 81.65% | 25.64% | 22.34% | 483.17% |
| Finite optima | 17.58% | 27.84% | 15.78% | 17.46% | 18.37% | 12.41% |

**Construction sample.** There are 182 rows at log₂ N = 2^j. Train on j = 8 through 16 and test on 17 through 20. [collapse.py](collapse.py) minimizes the loss over the ordinary and improved digit constructions implemented here. Each level searches seven nearby dimensions around its asymptotic choice, clipped to positive integers. A base with q^d ≥ N permits restriction to the best interval of length N at cost at most one bit. Translation against energy range [0,E] and an inner interval of size 2^ell costs log₂(1+E/2^ell) additional bits. At the final level the sphere costs at most log₂(E+1) bits. The CSV reports numerical evaluations of these conservative bounds. Its first two lengths use the ordinary sphere as a common control. The large-scale staircase fit is expected because the construction already uses that recursion.

**Finite sample.** There are 686 interval instances at N = 16 through 64. Train on 16 through 48 and test on 49 through 64. The SAT encoding forbids each positive-step k-AP and bounds the number of holes. Adding one site raises the optimum by at most one. Starting with k−1 occupied sites, one feasibility query per N gives the next optimum. Bit zero in each stored hexadecimal mask denotes site zero. CaDiCaL 1.9.5 generated the data. Glucose 4.2 replayed the same encoding, and a separate bit-shift test validated every witness. Both runs agreed. Proof traces for UNSAT were not archived. The finite linear fit wins this comparison, which is far too short to distinguish asymptotic behavior.

**Reading the two samples.** Neither sample establishes or refutes O-C1. Construction bounds can overestimate the extremal defect. The coefficients within a step may differ. The earlier Frontier Dossier experiment in `lab/probe_wave2_flows.py` tabulated the proposed powers and a few bounded-difference densities. Those densities are not interval optima. The polynomial degree used here differs from a cutoff on the allowed common difference, even at one.

## Current comparison for four terms

Every three-term-free set is four-term-free. Hence r₄ ≥ r₃. The [parallel five-stage certificate](../behrend_depth5/README.md) reports a conditional binary coefficient below 2.585685086402. Its operator verification and its geometric assumptions carry over unchanged. See also [Elsholtz–Roth](https://arxiv.org/abs/2611.40206) and the [4c tracker](https://teorth.github.io/optimizationproblems/constants/4c.html). These asymptotic claims supply no directly evaluable sizes at every sampled N. The experiment compares the explicit families above and makes no claim to optimize over all published methods. We found no improvement to the inherited four-term coefficient.

## Reproduction

Use Python 3.9 or later, python-sat (tested with 1.9.dev21) for the finite replay, and Lean 4.35.0 through elan. Run from this directory.

```sh
python -B replay_lean.py
python -B windows.py
python -B optimal.py
python -B controls.py
python -B finite.py
python -B collapse.py
tectonic paper.tex
```

The default checks read the committed tables. For regeneration, `finite.py --write` uses CaDiCaL and `collapse.py --write` writes both numerical tables. Different solvers may select different attaining sets. The Lean replay uses a fresh temporary folder, compiles all five modules and checks the axiom reports. The files are separate from the release-level Lean counts.

## Sources and credit

The supplied Joint Fixed Point v0.24.3, §§5.1–5.3 and program P11, motivated this test. Roadmap item 11 and the shared six-source audit distinguish it from the other research tracks. The lesson plan, interactive lab and forensic audit provide historical context. Prompt text is not mathematical evidence. No attachment is redistributed.

Alexander Stephen Donahue’s collaborative Erdős #142 project with OpenAI Codex agents. The work builds on Rankin, O’Bryant, Hunter and the contributors to the Atlas and Frontier Dossier. The separate five-stage work retains its own credit and verification limits.
