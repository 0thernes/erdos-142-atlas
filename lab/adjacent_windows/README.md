# Adjacent ratios on intervals of lengths

**Roadmap 27 · Appendix L · derived · 11 December 2026.** [Paper](paper.pdf) · [LaTeX](paper.tex) · [Interval proof](Windows.lean) · [Finite label lemma](Switch.lean)

Write $r_k(n)$ for the largest size of a subset of $[1,n]$ containing no nonconstant $k$-term progression, and write $q_j(n)=r_j(n)/r_{j+1}(n)$. With published inputs alone, there are **one fixed** $3\le j\le4096$ and **one constant** $d>0$ such that

$$
q_j(n)\le \exp(-d(\log n)^{1/12})
\quad\text{throughout }[Y^{1/H},Y]\cap\mathbb N
$$

for **every** fixed integer $H\ge2$ and **arbitrarily large** integers $Y$ depending on $H$. For example, at $H=100$ this interval includes almost all the integers up to $Y$ and at least 99% of the harmonic weight up to a vanishing error. Letting $H$ grow gives a single set with upper natural and upper logarithmic densities both equal to **1**. This strengthens the earlier $1/4094$ counting bound. The index and coefficient need not be the ones in the previous argument.

| Input for the three-term bound | Range for one fixed $j$ | Scale $\Phi$ in $q_j\le e^{-d\Phi}$ | Earlier upper natural density guarantee |
|---|---|---|---|
| [Kelley–Meka](https://arxiv.org/abs/2302.05537), [published exposition](https://msp.org/ent/2023/2-1/p02.xhtml) | 3–4096 | $(\log n)^{1/12}$ | 1/4094 |
| [Bloom–Sisask preprint](https://arxiv.org/abs/2309.02353) | 3–512 | $(\log n)^{1/9}$ | 1/510 |
| [Raghavan preprint, v3, Theorem 1.4](https://arxiv.org/pdf/2603.27045v3#page=2) | 3–64 | $(\log n/\log\log n)^{1/6}$ | 1/62 |

Each row uses [O’Bryant, Corollary 1](https://arxiv.org/pdf/0811.3057#page=2) at the next length $K=4097,513,65$ respectively. The two shorter ranges rely on the indicated preprints. The published-only route already existed at the wider range. No step here removes the preprint dependency for 3–64.

## Proof in brief

Let $G_k(n)=\log(n/r_k(n))$. Choose the first $j+1$ where $\liminf G_{j+1}/\Phi=0$. The endpoints guarantee that this happens and that $G_j\ge\eta\Phi$ eventually for some $\eta>0$. Partitioning $[1,Y]$ into blocks of length at most $n$ gives $G_{j+1}(n)\le G_{j+1}(Y)+\log 2$. For any fixed $H$, choose arbitrarily large $Y$ where this upper bound is at most $\eta\Phi(Y)/(2H^a)$, with $a$ the power of $\log n$ in the chosen row. On the entire interval $\Phi(n)\ge \Phi(Y)/H^a$. Subtract the two defects to obtain $d=\eta/2$.

The paper also gives intervals growing faster than any fixed power of the left endpoint at a weaker rate. If the index from the main proof fails to converge to zero, a **second distinct fixed index** must get small simultaneously on a common set of both upper densities one at every smaller positive exponent. The two-index proof uses the stronger endpoint $G_K=o(\Phi)$ available in all three rows.

## What remains open

- The proof gives no numerical $j$. For $j=3$ one sufficient next target is $\liminf G_4/\Phi=0$. The cited construction does not give it.
- Upper density one allows arbitrary exceptions between the good intervals. The full limit for a fixed index and the asymptotic formula in [Erdős #142](https://www.erdosproblems.com/142) remain open.
- Section 5 constructs integer sequences with the same endpoint powers, nesting, subadditivity, monotonicity and a product bound where every adjacent ratio returns to one. These sequences model size constraints only. They do not refute any statement about actual progression-free sets.
- [Erdős, 1980, p. 92](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=4) attributes the adjacent-ratio observation to Szemerédi. Prior Atlas and dossier contributions include Codex L03, Opus FO09, Grok R52, GLM, Neon 4 and Astra. The [earlier fixed-index argument](https://github.com/0thernes/erdos-142-atlas/tree/354577d/lab/fixed_index_density) and [three-tier note](https://github.com/0thernes/erdos-142-frontier-dossier/blob/2e4b4ce/notes/RATIO_SEPARATION_NOTE.md) are the baseline. This AI-assisted working note has no peer review or priority claim.

## Replay and exact scope

Run from this directory with Lean 4.35.0 and Python 3.9 or newer.

```text
python -B replay.py
tectonic paper.tex
```

`AdjacentWindows.power_windows` proves the discrete power-interval conclusion for the actual extremum on $[0,n)$ with an integer scale and explicit growth, scaling and endpoint hypotheses. `window` and `fixed_window` prove the separate staggered interval argument. `AdjacentSwitch.tail_or_recurring_switch` concerns a general finite cover of a tail. It does not establish the stronger simultaneous density statement by itself.

The external estimates, real-scale substitutions, density limits, simultaneous refinement and obstruction are paper arguments. The replay checks the two standalone modules, the axiom reports and the kernel replay independently of the main dossier theorem count. It also checks the exponent arithmetic and small interval examples. No finite example verifies an asymptotic limit.
