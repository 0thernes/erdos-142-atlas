# Doubling losses in the Atlas countermodel

**Roadmap 28 · P8, Q2 and T5 · 11 December 2026**

Alexander Stephen Donahue and the Erdős #142 project team. Unrefereed research draft.

[Paper](Doubling.pdf) · [LaTeX](Doubling.tex) · [Lean replay](replay.py) · [Axiom reports](axioms.txt) · [Finite examples](examples.py)

The [earlier Atlas construction](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/RESEARCH_ROUTES.md) places unit-width ramps at powers of two in log length. We use its parameters $a=b=1/100$ and $\gamma=1/2$. Write

$$
T(t)=\sum_{i\ge1}\min(1,\max(0,t-2^i)),\qquad
U(n)=\left\lceil n\,e^{-(\sqrt{1+\log n}-1+T(\log n))/100}\right\rceil
$$

for positive integers $n$, with $U(0)=0$. Let $G_f(n)=\log(n/f(n))$ and $D_f(n)=G_f(2n)-G_f(n)$.

## What the proofs establish

| Result | Evidence | Scope |
|---|---|---|
| The rounded sequence is monotone and subadditive with increments in $\{0,1\}$. It satisfies $U(m)U(n)\le4e^{1/50}U(mn)$ and the explicit error bound below. | [Train](Train.lean), [Ceiling](Ceiling.lean), [Profile](Profile.lean) | proof-checked |
| The cluster set of $D_U$ is exactly $[0,\log(2)/100]$. No eventually positive $A$ with $D_A\to0$ satisfies $U/A\to1$. | [Dips](Dips.lean), P8.cluster_iff and P8.no_relative | proof-checked |
| Under positivity, $f(2n)\le2f(n)$ and uniform block growth, $D_f\to0$ is equivalent to $\limsup f(n)f(4n)/f(2n)^2\le1$. | [RampCriterion](RampCriterion.lean), criterion, criterion_of_product, scaling_iff | proof-checked in integer arithmetic with rational thresholds |
| Every fixed threshold above one fails for a suitable ramp amplitude. A widening ramp shows why a uniform condition matters. A separate concave example has regular variation without a leading constant. | [Sections 3 and 4](Doubling.pdf) | paper-only |

For $n\ge1$, P8.leading bounds $G_U(n)-\sqrt{1+\log n}/100$ below by $-101/100$ and above by $\log(1+\log n)/50$. Thus the leading constant exists even though the normalized doubling ratios have all subsequential limits from $2^{-1/100}$ to $1$. To see an intermediate value, pick $0\le w\le\log 2$ and sample $n_i=\lceil\exp(2^i+1-w)\rceil$. The window covers $w+o(1)$ units of a ramp.

The published Atlas source and the supplied Joint Fixed Point PDF, page 19, already use ceiling. The floor variant flagged by the accompanying audit and lab fails at $2+2$. Even at the formal parameters, $1<F(2)<2$ and $3<F(4)<4$ for the unrounded function. For instance $\Phi(\log 4)<1/100$ and $e^{-x}\ge1-x$. The finite script retains this negative control.

## Exactly what is still missing

For each rational $0<r<2$, uniform block growth asks for some $h\ge1$ with $\inf_{n\ge1} f(2^h n)/f(n)>r^h$. A fixed-loss padded product and $f(2^j)=2^{j-o(j)}$ are sufficient. Subadditivity gives the upper doubling bound. In this class, the three-scale test is necessary and sufficient, sharp within this family of thresholds. It does not purport to be a unique weakest axiom over unrestricted classes.

For $r_k$ the paper explains the elementary padded product and the use of Behrend's construction. **The three-scale upper bound for $r_k$ remains open here.** The examples concern abstract sequences. No inference about failure of regular variation for $r_k$ follows. Even regular variation would leave [Erdős #142](https://www.erdosproblems.com/142) open.

For T5, Section 5 sets out a restricted benchmark using finite rational combinations of powers of log length and the iterated logarithm. Every such candidate has vanishing doubling loss. The grammar is a proposal. A broader language containing the ramp sum already expresses a relative formula for $U$ by dropping the ceiling.

## Reproduce the checks

Run in this directory with Python 3.10 or newer and Lean 4.35.0 installed through elan. The first two commands need no Mathlib.

```sh
python examples.py
python replay.py --core
```

For the complete replay, supply a clean Mathlib v4.35.0 checkout at commit 56a005855ea17e0b0958f73ec801ae140b0a1679 with its compiled dependencies. The following commands place the dependency outside the research package. Adjust the checkout path if it already exists.

```sh
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp)
python replay.py --mathlib ../mathlib4
tectonic Doubling.tex
```

The runner compiles sequentially in a fresh temporary directory, promotes warnings to errors and compares all 18 named reports to the saved output. The only allowed axioms are propext, Classical.choice and Quot.sound. This is a Lean elaboration and kernel check under the indicated dependencies. It does not independently certify the compiler, the external library or the paper-only arguments. The Decimal examples are finite illustrations. This package is separate from the main Lean library and its release theorem counts.
