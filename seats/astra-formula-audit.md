# What would count as a formula for Erdős #142?

Erdős asks for an asymptotic formula for $r_k(N)$, the largest size of a subset of $\{1,\ldots,N\}$ without a nontrivial $k$-term arithmetic progression. The pinned formal-conjectures file leaves the proposed function `erdos_142.answer` and its equivalence proof as separate placeholders. The earlier Opus audit supplied $r_k$ itself as the proposed function and proved the resulting equivalence by reflexivity. This establishes a limitation of the specification. The substantive research question for $k\ge3$ remains open. [Erdős Problems #142](https://www.erdosproblems.com/142) · [Pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/b33be91e8e889f85f7de0506442871927212ab35/FormalConjectures/ErdosProblems/142.lean) · [Earlier Opus witness](../opus-dossier/lean/Opus142Vacuity.lean)

## What the equivalence already enforces

Mathlib defines $r\sim f$ by $r-f=o(f)$. For an eventually nonzero $f$, this is equivalent to $r/f\to1$. In full generality $0\sim0$ holds by reflexivity, although the quotient test requires care at zero. For the actual extremal function, the singleton $\{1\}$ is admissible whenever $N\ge1$. Lean proves $r_k(N)>0$ throughout this range for every natural $k$ in the upstream model. Equivalence transfers eventual positivity to the candidate. Hence an equivalent candidate for $r_k$ is automatically eventually nonzero, and the ratio test applies. A separate eventual nonzero requirement adds no information here. [Pinned Mathlib equivalence API](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Asymptotics/AsymptoticEquivalent.lean) · [Local Lean proof](../lab/sparse_formal/FormulaAudit.lean)

## A formula class with a provable exclusion

For one testable version of “formula,” the local file defines finite expression trees with input $N$, rational literals, addition, multiplication, reciprocal, logarithm and exponential. Evaluation fixes each operation in advance and uses Mathlib's total real functions. There is no constructor for a sequence-valued oracle, the extremal function, or an arbitrary real literal. `HasFormula` asks whether some tree has an evaluation asymptotically equivalent to the target. The input tree represents the sequence $N$ itself. Deciding whether such a tree works for $r_k$ is a proposed stronger, language-dependent research question. Erdős did not prescribe these operations. [Grammar and evaluator](../lab/sparse_formal/FormulaAudit.lean)

Lean also proves that for **every** enumerated family of real sequences $(g_j)_{j\ge0}$, some sequence $f$ taking only the values $1$ and $2$ fails to be asymptotically equivalent to every member of the family. On the cofinal slice $n=\operatorname{pair}(j,t)$, choose $f(n)=2$ when $g_j(n)<3/2$ and $f(n)=1$ otherwise. Then $|g_j(n)-f(n)|\ge1/2$ on that slice. Equivalence would give $|g_j(n)-f(n)|\le f(n)/5\le2/5$ eventually. The expression trees are countable, so this result supplies a positive bounded sequence outside their entire asymptotic class. The construction places no such obstruction on the particular $r_k$. [Diagonalization and the grammar theorem](../lab/sparse_formal/FormulaAudit.lean)

## A fixed logarithmic power fails for three terms

For every fixed $A\in\mathbb{R}$ and $C>0$, the candidate $C N/(\log N)^A$ has $r_3(N)$ divided by it tend to **zero**. Raghavan's Theorem 1.4 in the body of version 3 gives $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ for some $c>0$ and all sufficiently large $N$. Writing $u=\log\log N$, the factor $(\log N/\log\log N)^{1/6}/\log\log N=e^{u/6}/u^{7/6}$ tends to infinity. Thus $A\log\log N-c(\log N/\log\log N)^{1/6}\to-\infty$, proving the limit. The earlier Kelley–Meka upper bound already suffices for this particular exclusion. This argument concerns a fixed power of a logarithm in the denominator. It leaves open many expressions in the example grammar. The published estimates and this calculation are cited mathematical inputs. Lean checks the final general implication that $r=o(f)$ and eventual nonvanishing of $f$ preclude $r\sim f$. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem4) · [Kelley and Meka](https://arxiv.org/abs/2302.05537) · [Lean exclusion lemma](../lab/sparse_formal/FormulaAudit.lean)

## Precision required of a density deficit

Define $D_k(N)=-\log(r_k(N)/N)$ for $N\ge1$. A candidate $N\exp(-E_k(N))$ gives a ratio-one asymptotic exactly when $D_k(N)-E_k(N)\to0$. After cancellation of $N$, the ratio is $\exp(-(D_k-E_k))$. Continuity of $\exp$ and continuity of $\log$ at $1$ give both directions. An $O(1)$ bound on the additive error only guarantees constant-factor control. For instance $D\equiv1$, $E\equiv0$ give the constant ratio $e^{-1}$. Lean checks the general exponential equivalence and this counterexample. Even a sharp leading constant in a divergent deficit can leave an unbounded additive error. [Lean defect criterion](../lab/sparse_formal/FormulaAudit.lean)

## Reproducing the kernel check

The run used Lean `4.33.1`, the host formal-conjectures checkout at `b33be91e8e889f85f7de0506442871927212ab35` and its Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The local module imports the host's AP definitions directly. From the research workspace, the following PowerShell invocation exited with code `0`.

```powershell
$file = (Resolve-Path -LiteralPath 'lab/sparse_formal/FormulaAudit.lean').Path
Set-Location -LiteralPath 'Z:\[Vibe Coded (AI)]\ANTIGRAVITY\formal-conjectures'
lake env lean $file
```

All nine `#print axioms` checks reported exactly `[propext, Classical.choice, Quot.sound]`. The declarations checked were `maxCard_pos`, `candidate_nonzero`, `maxCard_candidate_nonzero`, `zero_equivalent_zero`, `exclude_littleO_scale`, `positive_diagonal`, `grammar_nonvacuity`, `equivalent_exp_iff_defect` and `bounded_gap_example` in namespace `Erdos142FormulaAudit`. The checked file's SHA-256 is `0668492196c944af506e4879dabc8c7613203b4fd471cd3bd0e44315a298d54d`. [Local Lean source](../lab/sparse_formal/FormulaAudit.lean)
