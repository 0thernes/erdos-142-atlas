# D2 and antipodal progressions

Alexander Stephen Donahue, Independent Researcher, Spokane, WA. ORCID 0009-0006-8168-9648. OpenAI Codex agents developed the arguments, code and draft. Working note, 17 December 2026. No claim of priority.

[Paper](Interlace.pdf) · [Source](Interlace.tex) · [Parity proof](Interlace.lean) · [Cyclic equivalence](Cyclic.lean) · [Matching proof](Matching.lean) · [Finite verification](checks.json)

For every odd q > 4D, let M_s be the largest weight of a q-periodic word avoiding k-term progressions of steps 1 through s. Among words A feasible at D minimize the deficit M_D − |A| plus the maximum number of disjoint progressions with steps (q+1)/2−D through (q−1)/2. Denote this minimum by R. Then R ≤ M_D − M_{2D} ≤ kR. For any prescribed odd q(D) with q(D)/D → ∞, D2 is equivalent to R/M_D → 0. We do not establish this convergence.

## Replay

Run in this directory with Lean 4.35.0, Python 3.9 or later (assertions enabled), and Tectonic.

~~~powershell
lean -DwarningAsError=true Interlace.lean
lean -DwarningAsError=true Cyclic.lean
lean -DwarningAsError=true Matching.lean
python -B verify.py
tectonic Interlace.tex
~~~

The Lean files use only Std. Interlace checks two-way parity and decimation lemmas on one-sided words. Cyclic proves the exact odd-period criterion for decimation of any periodic word, using the equivalent reversed steps. Matching checks the deletion lemma on finite lists of distinct vertices, permitting repeated vertices inside edges, and the two bounds given the extremal characterizations. The written proof supplies the identification of finite lists with periodic words, existence of extrema, boundary estimates and limits. No Lean file proves D2.

The independent Python check enumerates 512,640 word/parameter combinations in 48 cases. For every odd q from 5 to 15, 3 ≤ k ≤ 6 and 1 ≤ D < q/4, it tests doubling of every subset, computes matching numbers recursively in admissible sets, and checks the resulting exact finite inequalities. Output should agree with checks.json. No extrapolation is used.
