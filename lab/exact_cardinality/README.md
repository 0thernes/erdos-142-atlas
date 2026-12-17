# Exact cardinality in Boolean moment relaxations for progression-free sets

**17 December 2026.** The PDF and source match the 12 December [deposit](https://zenodo.org/records/25120511). The [follow-up](../sharp_copies/README.md) proves the sharp coefficient $128/9$ for the quarter-size product inequality and gives a stronger same-domain bound under two Fourier estimates. The earlier paper retains its original constants.

**Alexander Stephen Donahue** · [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington · 12 December 2026

[Eight-page paper](ExactSize.pdf) · [LaTeX](ExactSize.tex) · [Lean transfer](Transfer.lean) · [Axiom reports](axioms.txt) · [Exact tests](stress.txt) · [Review of items 8–28](CAMPAIGN.md) · [File hashes](SHA256SUMS) · [Zenodo DOI `10.5281/zenodo.25120511`](https://doi.org/10.5281/zenodo.25120511) (Concept `10.5281/zenodo.25120509`)

A large expected size can coexist with positive variance. Requiring the exact size equation in every moment row rules that out. Here is a way to meet that stronger requirement. The result concerns feasibility of a semidefinite relaxation. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the size of actual sets and remains open.

## What the proof establishes

| Evidence | Statement | Where to check |
|---|---|---|
| proof-checked | For integers $r\ge1$, $m\ge2r$, start with normalized signed weights on allowed sets. Assume positivity on squares through order $2r$ and $\mathbb E[(X-m-2r)g^2]\ge0$ for $\deg g<2r$, with $X$ the cardinality. The transform gives nonnegative order-$r$ moments with all size equations, forbidden zeros and a positive semidefinite moment matrix. | Theorem 1 and ExactLayer.transfer in [Transfer.lean](Transfer.lean) |
| proof-checked | For intervals, avoiding length three suffices for every length at least three. | Corollary 2 and ExactLayer.interval_transfer |
| paper-only | At every fixed order, positive limiting lower density in the ordinary optimization problem is equivalent to the corresponding all-orders assertion with exact size and entrywise nonnegativity. The forward implication uses order $2r$ to obtain order $r$ in a longer interval. | Theorems 3–4. [BlockBound.lean](BlockBound.lean) and [Budget.lean](Budget.lean) check the numeric inequalities and energy count, given the component data. |
| paper-only, conditional | On the **same** vertex set $V$ in a vector space over an odd prime field, every size through $\max(1,\lfloor p_{2r}|V|/64\rfloor)$ is feasible, assuming the two Fourier estimates (7) and (8). The constant is explicit and very small. | Lemma 6 and Theorem 7. [FourierBound.lean](FourierBound.lean) checks scalar steps. The comparison, extraction, character calculation and their assembly are mathematical arguments outside Lean. |
| computer-assisted | Three signed test cases pass. Four changes are detected, including a corrupted off-diagonal entry. | [stress.py](stress.py) and [transcript](stress.txt) |

The two analytic inputs come from the [earlier Fourier manuscript](../lasserre_fourier/FourierLasserre.tex). The estimate comparing the integral and relaxed optima also uses [Raghavan's upper bound](https://arxiv.org/abs/2603.27045v3). These implications are conditional. The finite transfer theorem has no Fourier hypothesis.

## Reading the construction

For a support $S$ of size $s\le2r$, write $(a)_j$ for a falling factorial. The transform is

$$
 y_S=\frac{(m)_s\,\mathbb E[x_S(X-s)_{2r-s}]}{\mathbb E[(X)_{2r}]}.
$$

The denominator is at least one. The overlap identity in [Kernel.lean](Kernel.lean) and the positivity proof in [Shift.lean](Shift.lean) control signs. [Weights.lean](Weights.lean) proves the row recurrence. [Gram.lean](Gram.lean) proves positivity for rows of size exactly $r$. [Homogeneous.lean](Homogeneous.lean) recovers smaller rows by a change of basis. Page 8 of the paper works out a five-point example by hand.

## Independent replay

Use Python 3.9 or newer. The exact arithmetic tests need only the standard library. Run these commands from this directory.

```text
python -B replay.py --python-only
python -B replay.py --lean /path/to/lean --packages /path/to/project/.lake/packages
tectonic --keep-logs ExactSize.tex
```

The full replay needs Lean 4.35.0 and a built Mathlib checkout. The tested Mathlib revision is [56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). Supply the toolchain executable and the packages directory containing Mathlib and its dependencies. The replay compiles the nine modules in a fresh temporary directory with warnings as errors. It compares 35 named dependency reports against the saved transcript and rejects dependencies outside propext, Classical.choice and Quot.sound. These counts are for this package alone. A regenerated PDF may have different timestamps. Verify the supplied bytes before rebuilding with `sha256sum -c SHA256SUMS`.

OpenAI Codex agents assisted with research, implementation, checking and typesetting. The work awaits external review. No priority claim is made.
