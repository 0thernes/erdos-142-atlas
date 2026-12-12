# A power residual for progression-free sets

[Paper](Residual.pdf) · [LaTeX](Residual.tex) · [Pointwise](Main.lean) · [Signed means](MeanCriterion.lean) · [Geometric means](Geometric.lean) · [Lean dependency reports](axioms.txt) · [Roadmap 8–28 audit](https://github.com/0thernes/erdos-142-frontier-dossier/blob/440b12c23cb8aeb93ee07ea99c29fa315d6edfac/lab/roadmap_review/ROADMAP-08-28.md)

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

**Gap · proof-checked criterion.** [Erdős #142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the largest size $r_k(n)$ of a subset of an interval of length $n$ containing no nonconstant arithmetic progression of length $k$. The formula remains open.

## The test

For fixed $k\ge3$ and $d\ge0$, define

$$
F(n)=\log(n/r_k(n))+d\log\log n,\qquad
R(n)=12F(n)-3F(n^4)-2F(n^9).
$$

For each real $L$, the theorem gives the following equivalence.

$$
R(n)\to L\quad\Longleftrightarrow\quad
\exists C\ge0,\quad r_k(n)\sim n(\log n)^d\exp(-C\sqrt{\log n}-L/7).
$$

The coefficient $C$ is unique. When the limit holds, every bound $|R(n)-L|\le e$ on a tail $n\ge N\ge2$ implies
$|F(n)-C\sqrt{\log n}-L/7|\le e/7$ throughout that same tail. For $d=0$, the observable $\exp(R(n))$ is exactly

$$
\frac{r_k(n^4)^3 r_k(n^9)^2}{n^{18} r_k(n)^{12}}.
$$

## A weaker hypothesis with the same conclusion

**Gap · proof-checked.** It suffices that the signed arithmetic means of $R$ converge to $L$. For $d=0$ the equivalent test asks whether the geometric mean of the positive rational expressions above from $n=2$ through $n=N+1$ converges to $\exp L$. The proof uses an interval construction. Two separated translated copies give $r_k(3h)\ge 2r_k(h)$, so on a short relative interval subadditivity bounds the oscillation of $R$. Taking differences of two prefix sums then recovers pointwise convergence. This is an application of a [classical Tauberian principle](https://doi.org/10.4064/cm99-2-6).

**Problem · unverified.** Does the residual have a finite limit for any fixed $d\ge0$ at $k=3$ or $4$? The argument gives no such limit. Testing a finite list of lengths cannot establish it. A failure for every $d$ would rule out this family of formulas and leave other asymptotic forms possible.

**Gap · derived.** For $k\ge5$, [Szemerédi](https://doi.org/10.4064/aa-27-1-199-245) and [O’Bryant](https://arxiv.org/abs/0811.3057) imply that $F$ tends to infinity and grows more slowly than $\sqrt{\log n}$. The residual then has arbitrarily large positive values even on each set $\{n^{4^i9^j}:i,j\ge0\}$ with $n\ge2$. The paper gives a stronger relative lower bound. These applications use the cited external theorems.

## How the proof fits together

| File | Checked statement |
| --- | --- |
| [Interval](Interval.lean) | Finite maximum on $[0,n)$, positive step, positivity and block bound |
| [Envelope](Envelope.lean) | Iterated averaging produces a monotone fixed point and preserves a quantitative error bound |
| [Harmonic](Harmonic.lean) and [Scaling](Scaling.lean) | Boundedness after normalization and invariance under both powers |
| [Rigidity](Rigidity.lean) | Density of the two generated scales forces one global coefficient |
| [Criterion](Criterion.lean) and [Main](Main.lean) | Relative asymptotic, both directions, and uniform tail bound for the actual interval maximum |
| [Exact](Exact.lean) | Uniqueness and the unshifted rational identity |
| [Forward](Forward.lean) and [Weighted](Weighted.lean) | Orbit implications under explicit growth hypotheses |
| [Oscillation](Oscillation.lean) and [Cesaro](Cesaro.lean) | Separated copies, local oscillation and the general averaging equivalence |
| [MeanCriterion](MeanCriterion.lean) and [Geometric](Geometric.lean) | Signed means and an exact product of positive rational ratios |

## Reproduce

Use Python 3.10 or later, Lean 4.35.0, and a clean, built Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with its Lake dependencies. In this directory run

```sh
python replay.py --mathlib /path/to/mathlib4
python stress.py
tectonic Residual.tex
```

The default replay uses elan. Add `--lean /path/to/toolchain/bin/lean` for a direct compiler executable. The script builds all fourteen modules into a temporary directory, treats warnings as errors and checks the dependency lists of 25 declarations against [the recorded output](axioms.txt). The allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. The replay relies on the supplied compiler and compiled Mathlib dependencies.

**Concern · computer-assisted.** The stress test exhausts subsets at lengths 1 through 17 for $3\le k\le8$, checks the exact ratio at $k=512,n=2$, and probes analytic models including one which passes the fourth-power relation alone. Those tests are separate from the Lean proofs.

## Record

This unrefereed note was prepared with AI assistance in proof search, formalization and typesetting. No worldwide priority is claimed. [CITATION.cff](CITATION.cff) records authorship. [SWHIDS.txt](SWHIDS.txt) lists intrinsic content identifiers computed on the distributed files under the [SWHID specification](https://www.swhid.org/specification/v1.2/5.Core_identifiers/). The identifiers alone do not establish an archive visit. No DOI is asserted for this note.
