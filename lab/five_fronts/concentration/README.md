# Concentration for the five-term interval construction

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](paper.pdf) · [TeX source](paper.tex) · [Real theorem](SharpReal.lean) · [Integer theorem](SharpShell.lean) · [Replay script](replay.py)

For every integer $N\ge 2^{4096}$ let $L=\log_2 N$ and $\alpha=\log_2(5/3)$. The maximum size of a subset of the integers in $[0,N)$ avoiding five-term arithmetic progressions of positive step satisfies

$$
r_5(N) \ \ge\ \frac{N\,2^{-6\alpha^{1/3}L^{1/3}}}{10307921510400\,L^{1/3}}.
$$

The decimal denominator is the integer $128K$ with $K=2\cdot4\cdot3\cdot100\cdot32\cdot2^{20}$. The proof uses the exact binary logarithm and a real cube root. It establishes a lower bound for five terms. The full asymptotic in Erdős problem 142 remains open.

## Scope and source history

The [December 12 preprint](https://github.com/0thernes/erdos-142-atlas/blob/2bcc10e0a9e22b9271f0f2130667742e32c84a20/lab/scale_stability/FiveTerms.tex) already derives the concentration improvement on paper. The [uniform proof](https://github.com/0thernes/erdos-142-atlas/tree/3d84b66a678c2cabe984d8d3dd3ed3d53c7589d5/lab/five_uniform) formalized the same exponential coefficient with $L^{-2/3}$. The present proof formalizes the stronger $L^{-1/3}$ factor with an explicit constant. This AI-assisted research draft is unrefereed. No priority claim is made.

The nine inherited local modules consist of Extremal, Packing, Five, Outer, FiveTransfer, Inner, Bound, FiveAsymptotic and FiveUniform. They define the interval extremum, prove the two-band exclusion lemma, and provide the shell choices. The six further modules are as follows.

| Source | Formal contribution |
| --- | --- |
| [Spread.lean](Spread.lean) | Propagate an integer second moment as each digit is appended. |
| [Fibre.lean](Fibre.lean) | Select one exact value carrying at least $1/(10HB)$ of the words when $n\le H^2$ and digit weights lie in $[0,B]$. |
| [DigitsWide.lean](DigitsWide.lean) | Construct the outer and inner populations and prove their encodings injective. |
| [Concentrated.lean](Concentrated.lean) | Count by shift and rank after both exact values have been selected. |
| [SharpShell.lean](SharpShell.lean) | Prove $N\le K(u+1)2^{6t}r_5(N)$ with the least integer cube witness. |
| [SharpReal.lean](SharpReal.lean) | Deduce the real bound and quantify a positive constant and threshold. The lifting argument adapts the Atlas uniform proof. |

## Clean replay

Use Python 3.9 or later, Git, elan with Lean 4.35.0, and a built [Mathlib checkout at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its dependencies. Set MATHLIB_DIR to that checkout. For example, in a clean parent directory with a POSIX shell, run

~~~sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib35
cd mathlib35
git checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
lake exe cache get
export MATHLIB_DIR="$PWD"
~~~

Change to the directory containing this README and run

~~~sh
LEAN_NUM_THREADS=1 python -B replay.py
~~~

On Windows, from the study directory with a built Mathlib checkout, the equivalent PowerShell commands are

~~~powershell
$env:MATHLIB_DIR = (Resolve-Path -LiteralPath 'path\to\mathlib35').Path
$env:LEAN_NUM_THREADS = '1'
python -B replay.py
~~~

The script checks the toolchain and Mathlib commit, copies the 15 listed Lean sources into a fresh temporary directory, and checks their elaboration with warnings treated as errors. It prints SHA-256 source hashes, inspects theorem dependency reports, and runs leanchecker for each local module separately. Only propext, Classical.choice and Quot.sound are accepted in those reports. Check the final PASS line and zero exit status. Imported libraries and the Lean kernel are trusted. The checker replays local declarations using their imports and does not rebuild all of Mathlib.

Run `tectonic paper.tex` with Tectonic and its resource bundle to regenerate the PDF.
