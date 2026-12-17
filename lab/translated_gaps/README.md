# Adjacent progression-free maxima in translated intervals

**SP-35 · gap · Study 1.0.0 · 17 December 2026**

[Paper](Adjacent.pdf) · [LaTeX](Adjacent.tex) · [Finite estimates](Window.lean) · [Growing thresholds](Threshold.lean) · [Replay log](replay.txt)

Choose any fixed $k\ge3$, including $k=3$. For $b\ge0$ let $B(x,h)$ count integers $n$ in $[x,x+h)$ satisfying $r_{k+1}(n)-r_k(n)\le b$. For each integer $m\ge1$, put $w=2m-1$.

$$
(B(x,h)-w)_+\,(r_{k+1}(m)-b)_+\le w r_k(h).
$$

**Proof-checked.** The finite estimate is uniform in the starting position. [Window.lean](Window.lean) also proves the fixed-threshold conclusion given the explicit zero-density hypothesis for $r_k$.

**Derived.** By [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245), for every fixed $b$ the supremum of $B(x,h)/h$ over $x$ tends to zero. The paper uses [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331) to let $b$ grow as fast as $\lfloor\exp(c(\log(h/r_k(h)))^2)\rfloor$ for a suitable absolute $c>0$.

**Open.** The [earlier persistence theorem](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/adjacent_persistence) gives full divergence at an unidentified fixed index. Here the index can be specified, but even infinitely many bounded gaps at that index remain compatible with this estimate.

## Reproduction

Run in this directory with Python 3.9 or later, Lean 4.35.0 and Tectonic on PATH.

```text
python -B replay.py
tectonic Adjacent.tex
```

The script rebuilds three standard-library modules with warnings as errors. It checks nine printed dependency lists. The original [Gap.lean](https://github.com/0thernes/erdos-142-atlas/blob/0193512c37fcec488dbc039f4a2a2f20c35797b9/lab/adjacent_persistence/Gap.lean) is included unchanged for portability.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted and unrefereed. No priority claim.
