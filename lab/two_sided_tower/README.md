# How much can the fixed two-state tower improve?

**Alexander Stephen Donahue** · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington · 12 December 2026 · Study 1.0.0

[Paper](Enclosure.pdf) · [LaTeX source](Enclosure.tex) · [Arithmetic](enclose.py) · [Output](run.txt) · [Lean interpolation](Comparison.lean) · [Lean norm growth](NormGrowth.lean) · [Axiom reports](axioms.txt) · [Checksums](SHA256SUMS)

For the displacement in [Danil Pokulevskii’s follow-up](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305), the **computer-assisted** enclosure is

$$0.580509649939320 \le \rho(T_v) \le 0.580509661883028.$$

The interval has width **0.000000011943708**. A better positive witness for this same operator can improve the displayed lower rate by at most this much. A different displacement or a different operator requires its own analysis. This upper endpoint places no upper bound on the size of a progression-free set.

## What changed

The [published operator and witness](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) build on [Deldor14’s geometry](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md). The original lower test uses 0.58050963. The [exact endpoint replay](https://github.com/0thernes/erdos-142-atlas/tree/42197c9810867b63c80c914a7501a896bb32db00/lab/behrend_issue6_exact) checked that rate independently. A [parallel project calculation with stripwise bounds](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ed7a997/lab/strip6) gave a lower test of 0.580509644353653. Neither comparison is an independent proof of the integer application.

Here separate upper and lower curvature estimates on **258 blocks** replace a global absolute interpolation allowance. Exact endpoint integration and a two-sided comparison use all **4,227,201** nodes. The limiting lower and upper tests occur at zero-based nodes (17,104) and (6915,4). The [witness generator](witness.cpp) is the [Dossier reconstruction](https://github.com/0thernes/erdos-142-frontier-dossier/blob/379cbb9d051998a75d13d43a886dcb0fc5dbc791/lab/issue6_review/witness.cpp), reproduced under Apache-2.0. Its output must match the upstream SHA-256. The verifier computes its own rational endpoints and uses arbitrary-precision integer arithmetic for the comparison.

| Part | Evidence |
|---|---|
| Interpolation from node inequalities and two error bounds | Lean 4, TwoSided.interpolate |
| Finite powers, existence of the norm growth limit and robustness under witness error on continuous functions | Lean 4, TwoSided.norm_growth, rate_bounds and perturbed_rate |
| Four endpoint formulas, curvature intervals, finite node inequalities and logarithm enclosures | Python exact arithmetic plus the derivation in the paper |
| Application to integers | Conditional on the [height and fixed-depth transfer](https://github.com/0thernes/erdos-142-atlas/blob/c94c01b/lab/reflection_transfer/README.md) |

Under that transfer, the lower endpoint gives a base-two coefficient below **2.505367111401**. The exponent remains a square root. [Erdős problem 142](https://www.erdosproblems.com/142) remains open. The study is AI-assisted and makes no priority claim.

## Replay

Use a little-endian machine with a C++17 compiler supporting signed 128-bit integers and Python 3.9 or later. From a fresh copy of this folder run

~~~sh
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 witness.cpp -o witness
./witness
python -I -B enclose.py witness.bin > actual.txt
diff -u run.txt actual.txt
~~~

The 33,817,608-byte witness is generated locally. The generator carries no proof obligation beyond producing the pinned bytes. A different hash stops the verifier. Neither a parameter file nor an external binary is needed.

For the separate formal replay, run from a project with Lean 4.35.0 and built [Mathlib 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). Set STUDY to this folder's absolute path.

~~~sh
lake env lean -DwarningAsError=true "$STUDY/Comparison.lean" > reports.txt
lake env lean -DwarningAsError=true "$STUDY/NormGrowth.lean" >> reports.txt
diff -u "$STUDY/axioms.txt" reports.txt
~~~

Build the manuscript with `tectonic Enclosure.tex`. The seven Lean reports cover the abstract theorems. Instantiating their hypotheses with the specific integral operator, validating the computed interval bounds and applying the geometric transfer require the remaining arguments detailed in the paper.
