# Window deficits and cyclic progression-free sets

[Paper](PeriodTransfer.pdf) · [LaTeX](PeriodTransfer.tex) · [Lean](PeriodTransfer.lean) · [Axiom reports](proof.log) · [Finite controls](checks.py)

For fixed $k\ge3$ let $r_k(t)$ be the unrestricted interval maximum, $\beta_k(D)$ the limiting density for forbidden steps $1,\ldots,D$, and $C_k(t)$ the cyclic maximum modulo $t$. The cyclic condition excludes every nonzero step, including those of order less than $k$. For a periodic admissible word of density $\rho$, put $s_t=r_k(t)-t\rho$ and $q=\lfloor k/2\rfloor$.

| Lean theorem | Finite result |
|---|---|
| `PeriodTransfer.core_cyclic` | Every block of length $t\le2D+1$ in the intersection of the word with the translates by $t,\ldots,qt$ defines a cyclic support. |
| `PeriodTransfer.transfer` | $C_k(t)/t\ge\rho-q s_t$ for $1\le t\le2D+1$. |
| `PeriodTransfer.rigid` | Zero deficit forces period $t$ whenever all windows obey the given upper bound. |
| `PeriodTransfer.separation` | $s_t+s_u\ge\rho/(k-1)$ whenever $1\le t<u\le(k-1)D+1$ and $u-t\le D$. |
| `PeriodTransfer.promote` | A cyclic support of length $t$ repeats to a word admissible at cutoff $t-1$. |
| `PeriodTransfer.two_scale` | For $D<E\le2D$, $(1+q(2D+1))s_D^*+s_E^*\ge\beta_k(E)/(k-1)$, with $s_D^*=r_k(2D+1)-(2D+1)\beta_k(D)$. |

Consequently exact saturation $s_D^*=0$ forces the same density through cutoff $2D$ and cannot recur at $E$ in this range. For triples $2D+1$ is the full comparison window. For larger $k$ it is shorter.

## Verification

Run from this directory with the pinned compiler and a standard Python 3 interpreter.

~~~sh
lean +leanprover/lean4:v4.35.0 -j1 PeriodTransfer.lean
python -B checks.py
tectonic PeriodTransfer.tex
~~~

The Lean file uses the initial environment and finite words represented by periodic binary functions. Its six dependency reports contain only `propext` and `Quot.sound`. The finite theorem uses arbitrary valid interval and cyclic upper bounds. Its two-scale form assumes a common period and optimality of the second word. The passage to optimal periodic words and the limiting density uses the maximum-cycle-mean argument in the paper. The integral gap and strict spacing of exact cutoffs are mathematical consequences of the finite theorems. The finite Python checks serve as small-instance controls.

This work concerns necessary conditions for saturation. Slow variation and the relative asymptotic in [Erdős problem 142](https://www.erdosproblems.com/142) remain open. Related work includes [Raff and Zeilberger](https://arxiv.org/abs/0907.2831) and the [earlier cutoff study](https://github.com/0thernes/erdos-142-atlas/tree/f98236e350718cff00b2bec4a57876bb8aaa877a/lab/exceptional_cutoffs). Independent review and priority assessment remain pending.
