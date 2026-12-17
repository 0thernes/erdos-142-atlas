# From integer prefix tests to real extremal densities

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Paper](Limsup.pdf) · [LaTeX](Limsup.tex) · [Lean proof](Limsup.lean) · [Replay](replay.py) · [Verification record](verification.txt) · [Dossier issue 8](https://github.com/0thernes/erdos-142-frontier-dossier/issues/8)

Fix $k\ge3$ and $D\ge1$. Write $a_D(n)$ for the maximum size of a subset of $n$ consecutive integers avoiding every $k$-term arithmetic progression with step between $1$ and $D$. Let $\beta_D=\limsup_{n\to\infty}a_D(n)/n$. The [finite prefix theorem](../finite_windows/README.md) uses an integer predicate called `Approaches`. This supplement proves its exact real interpretation in Lean and Mathlib.

## The result

The finite maximum agrees with the maximum over prefixes of infinite admissible words because finite inputs extend by zeros. Summing windows gives $t a_D(n)\le n a_D(t)+t^2$. Every positive-length density therefore dominates $\beta_D$, and these densities converge to $\beta_D$.

For every integer $t\ge1$ and $r\ge0$, the predicate below is equivalent to $r/t\le\beta_D$.

$$
\forall H,K\ge1\quad\exists B,n\qquad Hnr+K<Ht\sum_{i<n}B(i)+n.
$$

Here $H,K$ are integers and $B$ is a binary word avoiding the forbidden steps. Each pair may use a different word. Given $r/t\le\beta_D$, a maximizing prefix of length $K+1$ always suffices. Conversely choosing $K$ large forces long prefixes. No optimal periodic input or convergence rate is assumed.

If $1\le t\le2D+1$ and $r$ bounds the unrestricted interval maximum $r_k(t)$ from above, the equivalence becomes $\beta_D=r/t$. For $t=2D+1$ this gives three consequences.

* Equality forces $\beta_E=\beta_D$ for $D\le E\le2D$.
* Distinct cutoffs $D<E$ attaining their respective window bounds satisfy $E>2D$.
* If equality fails, then $r/t-\beta_D\ge1/(Lt)$ for $L=\lfloor k/2\rfloor t+1$.

The paper and Lean proof concern bounded steps. The unrestricted asymptotic formula in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Lean coverage

| Theorem in `PeriodTransfer` | Scope |
|---|---|
| `maxCount_spec` | The extremum is attained and bounds every finite admissible word. |
| `boundary_error` | The local window bound has an explicit endpoint error. |
| `beta_le_density`, `density_tendsto` | Each positive length bounds the real limsup from above, and the densities converge. |
| `approaches_iff_le_beta`, `approaches_iff_limsup` | The integer test is equivalent to a weak inequality in general, and to equality at a valid upper bound. |
| `limsup_plateau`, `limsup_spacing`, `deficit_gap` | Plateau, strict spacing and a quantitative deficit bound at the critical window. |

## Reproduction

Use Python 3.10 or later, Git, elan, Lean 4.35.0 and a clean Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the [window](../period_transfer/README.md), [exact cutoff](../fibre_growth/README.md) and [finite prefix](../finite_windows/README.md) studies beside this folder under `lab`. An existing checkout with the compiled modules is sufficient. For a fresh setup run these commands from this folder, substituting a suitable path for the cache.

~~~sh
elan toolchain install leanprover/lean4:v4.35.0
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git /path/to/mathlib4
(cd /path/to/mathlib4 && lake exe cache get Mathlib.Topology.Order.LiminfLimsup Mathlib.Topology.Instances.Real.Lemmas Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity)
python -B replay.py /path/to/mathlib4
tectonic Limsup.tex
~~~

The script checks the toolchain pin and tracked Mathlib files, then compiles all six modules from source in a fresh directory. It treats warnings as errors, compares each printed dependency report with its declaration, and runs Lean's kernel checker on each module. The recorded replay has 31 dependency reports including nine from this supplement. Their only dependencies on axioms are `propext`, `Classical.choice` and `Quot.sound`. For a separate working directory pass `--lab /path/to/lab` to locate the five prerequisites.

OpenAI Codex agents developed and checked the arguments, wrote the proofs and drafted the paper. The quantitative gap was already observed in the [earlier paper](../finite_windows/Finite.pdf). Independent review and priority assessment remain pending.
