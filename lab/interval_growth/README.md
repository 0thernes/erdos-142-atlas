# Uniform growth for progression-free intervals below the golden ratio

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes) · 12 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Standalone Lean 4](IntervalGrowth.lean) · [Kernel output](lean.log) · [Integer checks](check.py) · [Identifiers](IDENTIFIERS.md) · [Audit of roadmap angles 8–28](ROADMAP-08-28.md)

For the largest size $r_k(N)$ of a subset of $[N]$ with no nonconstant $k$-term arithmetic progression, the following bounds hold uniformly for every integer $k\ge3$. They apply to all positive interval lengths, including those between successive powers of two.

## Two bounds on the actual maximum

**IG1 · gap · proof-checked.** Doubling the interval yields at least a $160/137$ factor, an increase of at least $23/137$ (about 16.79%). The proof takes a weighted sum of inequalities on a mesh of 54 parts. Half-integers round up. One position saved at the junction of two blocks pays for the rounding. The Lean theorem is `IntervalGrowth.doubling`.

**IG2 · gap · proof-checked.** There are explicit absolute constants $1<\lambda<(1+\sqrt5)/2$ and $\eta>0$ such that

$$
m\ge\lambda n \quad\Longrightarrow\quad r_k(m)-r_k(n)\ge\eta r_k(m).
$$

The paper gives exact integer recurrences for both constants. A small increment would propagate to shorter intervals. After 158 steps it conflicts with a single, fixed digit-sphere construction. The gain here is qualitative. The difference between the golden ratio and $\lambda$ is about $1.51\times 10^{-134}$, and $\eta$ is about $1.87\times 10^{-31696}$. Use IG1 for the stronger numerical estimate at dilation two. See `IntervalGrowth.belowGolden` and `IntervalGrowth.proportional`.

**Remaining problem.** These results preclude arbitrarily small relative increments at the stated dilations. They allow substantial losses from the factor two. They do not establish $r_k(2N)/r_k(N)\to2$, a rate of convergence, or a ratio-one asymptotic formula for [Erdős #142](https://www.erdosproblems.com/142).

## Coordination with the other proofs

The [original SP-34 question](https://github.com/0thernes/erdos-142-atlas/blob/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md#L975) asks whether the lower limit of the doubling ratio exceeds one for triples. The [parallel residue construction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/a582a1f60e68e3a707a20347ad1dcc90c844e20e/lab/uniform_doubling) and IG1 both give an affirmative answer to E142-G-0601. The residue proof gives $15/14$ already at $777/391$ and stronger length-specific bounds for larger $k$. IG1 improves that general factor at doubling. IG2 reaches smaller dilations. The historical index terminology issue E142-G-0030 is separate.

## Reproduction

Run the commands from this directory using Lean 4.35.0 and Python 3.10 or newer.

```sh
lean -j1 IntervalGrowth.lean
python -B check.py
tectonic paper.tex
```

The proof imports only Lean's standard library. It defines the extremal function using a bounded maximum of counts of actual subsets, and proves the packing, subadditivity and sphere estimates internally. The printed dependencies use only propositional extensionality, classical choice and quotient soundness. The independent script checks the exact cancellation, the 54 rounding classes, the recurrence comparisons, and all subsets of an 18-point interval for lengths 3 through 9. Its [saved output](checks.txt) is supplementary.

This is an AI-assisted research preprint. AI agents developed the arguments, produced the formalization and drafted the text. External review, optimality and priority remain unestablished. The references to earlier publications identify the sources of the classical ingredients.
