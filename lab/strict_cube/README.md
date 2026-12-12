# Strict growth for non-midpoint reducible sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Four-page paper](Cube.pdf) · [TeX](Cube.tex) · [Kernel replay](replay.py) · [Verification record](verification.txt) · [Small-group tests](check_cube.py)

This preprint gives an affirmative answer to the strictness question in [Elsholtz and Roth, Remark 7.4, p. 26](https://arxiv.org/pdf/2611.40206v1#page=26). Independent external review and priority assessment are pending. [Hametner and Tyrrell](https://arxiv.org/abs/2606.12194) treated progression-free inputs. Reducible inputs can contain progressions, as in $\{0,1,2\}$ modulo five.

## Result

Suppose $H$ is a nontrivial finite abelian group with injective doubling, $d>0$, and $S\subset H^d$ is non-midpoint reducible. This means that every nonempty subset has an element that is no midpoint of two distinct elements of the subset. Write $m=|S|$. Let $\rho(H)$ be the supremum over $n\ge1$ of $r_3(H^n)^{1/n}$.

* In dimension $3d$ there is a reducible set of size exactly $m^3+1$.
* Some positive $n$ satisfies $r_3(H^{3dn})>m^{3n}$, using a progression-free set.
* Thus $m^{1/d}<\rho(H)$. Even the largest reducible set in any one dimension fails to attain capacity. The case of $\mathbb F_3$ already prevents a universal dimension multiplier of two.

For the construction, move a removable letter to zero. Shear two copies of the square in opposite coordinate directions so that their sum avoids zero. Over each reflected pair of base letters use one copy of each kind. The missing centre can now be inserted and removed first. A constant-cost layer converts the enlarged alphabet to progression-free sets with a linear loss in the power.

This is a finite-group result. The asymptotic equivalent for integer intervals in [Erdős #142](https://www.erdosproblems.com/142) remains open.

## Evidence

| File | Checked content |
|---|---|
| [StrictProduct.lean](StrictProduct.lean) | Translation, shears, fibre selection, the removable centre, and exact cardinality. |
| [Capacity.lean](Capacity.lean) | Integer costs, layer counting, the finite comparison with linear loss, and a strict progression-free witness. |
| [Rate.lean](Rate.lean) | Reindexing, boundedness and strict inequality for the real supremum of actual free-set rates. |
| [SharpPlane.lean](SharpPlane.lean) | The obstruction in dimension two over the field of three elements. |
| [Census](cube_results.jsonl) | All 3,234 nonempty subsets across six groups. All 1,891 reducible inputs passed, of which 1,300 contained a progression. |

The identification of the supremum with the limit via Fekete's lemma and the limiting estimate $\rho(H)\ge(m^3+1)^{1/(3d)}$ are in the paper. The formal strict inequality uses a finite witness directly. There is no dependency on a proposed numerical cap-set bound.

## Reproduction

Use Lean and Mathlib v4.35.0. The replay uses a fresh temporary directory and the compiled library at the specified revision. It checks warnings, dependency reports, the Lean kernel replay for each module, and equality to the committed census. Run from this directory with Python 3.10 or newer and elan on PATH.

~~~sh
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.ZMod.Basic Mathlib.Data.Set.Card Mathlib.Data.Fintype.Pi Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Data.Fintype.EquivFin Mathlib.Algebra.Group.Prod Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset)
python -B replay.py ../mathlib4
tectonic Cube.tex
~~~

OpenAI Codex agents assisted in discovery, formalization, testing and writing. The program enumerates finite cases independently of the Lean proof. It provides an internal cross-check.
