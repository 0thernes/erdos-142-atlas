# Adjacent coefficients of progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](Bulk.pdf) · [Single-file LaTeX](Bulk.tex) · [Findings](FINDINGS.tsv) · [Proof replay](verification.json) · [Finite tests](tests.txt)

Research contribution to angle 22 of the Erdős #142 roadmap. This is an unrefereed manuscript. OpenAI Codex assisted with discovery, formalization, independent checks and drafting.

## What changes

For fixed progression length $h\ge3$, let $t_k$ count the progression-free $k$-sets on $n$ sites, and put $r=r_h(n)$. A legal one-site extension of a uniformly chosen $k$-set has mean count $a_k=(k+1)t_{k+1}/t_k$. A maximum set contributes a binomial row to the counts. The point here is to recover its *successive ratios* even though combinations of many other sets can contribute.

The [earlier three-term study](https://github.com/0thernes/erdos-142-atlas/tree/025b304a331b9536d5853cf80869acffe5d1a222/lab/interval_shape) supplies upper-tail descent and a mode window of order $r\sqrt\eta$ with $\eta=(\log n)^{-1/4}\sqrt{\log\log n}$. The present paper supplies a matching lower estimate in the interior from blocked extensions, a direct upper argument, and a quantitative result for every fixed $h$.

Outside an exceptional set of logarithmic density zero in the interval lengths and also in the ranks at which new maxima are first attained, put $e_n=(\log\log n)^2/\sqrt{\log n}$. For all sufficiently large remaining lengths the written proof gives

* $|a_k-(r-k)|=O_h(e_n r)$ uniformly for $r/\log n\le k\le r$.
* Every mode is within $O_h(e_n r)$ of $r/2$. There is strict ascent from $C_h r/(\log n)^2$ through $r/2-C_h e_n r$, and strict descent above $r/2+C_h e_n r$.
* For every integer stride $d>C_h e_n r$ and $d\le k\le r-d$, one has $t_k^2>t_{k-d}t_{k+d}$. This includes comparisons with $t_0$. See the last theorem for the sharper window and the first theorem for the explicit alternative exceptional-set estimate.

An exceptional set of logarithmic density zero can contain infinitely many lengths. The stride threshold does not reach 1. The infinitude of ordinary log-concavity failures, universal unimodality, and the asymptotic formula for $r_h(n)$ remain open here.

## Formal scope

| Source | Kernel-checked statement |
|---|---|
| [Extension](Extension.lean) | Double counting legal additions, the positive-step triple definition and a blocking pair |
| [Survival](Survival.lean) | Survival of a pair under deletion and the fraction of marked smaller subsets |
| [Steps](Steps.lean) | Integer bound on sets with few legal extensions, specialized to actual three-term progression avoidance |
| [Cancel](Cancel.lean) | Exponential loss from removing blocked sites, including the full harmonic sum |
| [Moment](Moment.lean) | Averaging by a tangent inequality and the exponential score after deletion |
| [Averaged](Averaged.lean) | The full harmonic lower comparison for triples, given an equal-size cover, positive level size and the specified integer ranges |
| [ShadowBound](ShadowBound.lean) | Real product inequality by selecting a link in an arbitrary downward-closed family |
| [Upper](Upper.lean) | Integer threshold version via Mathlib's Kruskal–Katona theorem |
| [Stride](Stride.lean) | Strict separated minors given a two-sided band and positive coefficients |

These files provide separate finite results. The general-rank coding argument, analytic construction of the cover, exceptional-set estimates and the treatment of the smallest endpoints in the full-row stride theorem are written proofs. No named result is added to the older Atlas or Dossier Lean theorem totals.

## Reproduce

Use Lean 4.35.0, Python 3.10+ and a [Mathlib checkout at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with compiled imports. In that checkout use `lake exe cache get` or build the required imports, including `Mathlib.Combinatorics.SetFamily.KruskalKatona`. From this directory run

~~~sh
python tests.py
python verify.py --mathlib /path/to/mathlib4
tectonic Bulk.tex
~~~

The verifier builds project objects in a fresh temporary directory, runs Lean and leanchecker separately, checks all printed dependencies against the standard foundational list, and compares the exact finite transcript. A supplemental cache path is optional for an incomplete Mathlib installation. In the recorded run missing Mathlib modules were compiled from the pinned tree for the independent colex proof. No local build artifacts are required in the source bundle.

The independent [enumerator](tests.py) checks the integer and averaged estimates, includes examples with overlapping covers and checks for deliberately corrupted inputs. The 330-site example uses a symmetry count. The small runs and corruption tests are reproducibility checks. The paper and the formal statements give the scope of each general claim.

## Attribution and terms

See the paper for the relationship to the earlier Atlas work, the results of Morris, Ortega and Rué, Pollard and OpenAI Codex, Yang, the Lovász shadow inequality, and the Paturi–Pudlák–Zane coding method. No worldwide priority or peer review is asserted. Original code is available under MIT or Apache-2.0, original prose under CC BY 4.0. Third-party results and code retain their own terms.
