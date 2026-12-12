# A uniform gain at dilation five thirds for progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Paper](Envelope.pdf) · [LaTeX](Envelope.tex) · [Standalone Lean proof](Envelope.lean) · [Integer checker](check_mesh.py) · [Replay](checks53.txt)

## The comparison

**SP-34 · gap · proof-checked.** Write $r_k(n)$ for the maximum size of a subset of $n$ consecutive integers containing no nonconstant $k$-term arithmetic progression. For every integer $k\ge3$ and nonnegative integers $n,m$,

$$5n\le3m\quad\Longrightarrow\quad 133r_k(n)\le132r_k(m).$$

Thus the maximum grows by at least $1/132$ of its original size by the time the interval reaches $\lceil5n/3\rceil$. The proof covers every residue class and every positive scale.

The [parallel interval proof](https://github.com/0thernes/erdos-142-atlas/tree/1e074cc720567a8f6304b9e83bd6b4cb2272246d/lab/interval_growth) reaches a smaller dilation with a very small gain and proves the better general factor 160/137 at doubling. The [residue proof](../uniform_doubling/README.md) gives stronger factors at other scales for longer progressions. This companion gives an intermediate comparison and a general interpolation lemma. The best constants, convergence of the doubling ratio and [Erdős #142](https://www.erdosproblems.com/142) remain open here.

## How to check it

The linear interpolation $R$ of the integer maximum obeys

$$R(x+y)\le R(x)+R(y)\le R(x+y+\max(x,y)).$$

At an integer jump, the two neighboring values differ by one. At a plateau they coincide. Choosing the appropriate endpoint in each case gives both interpolated inequalities. The one site saved by the integer separation construction pays for the rounding in the upper comparison. The table in Section 4 is a list of 29 integer-weighted inequalities. Summation cancels every coefficient except 133 at position 180 and −132 at position 300.

Run these commands here using Lean 4.35.0, Python 3.9 or newer and Tectonic.

```sh
lean -j1 -DwarningAsError=true Envelope.lean
python -B check_mesh.py
tectonic Envelope.tex
```

The core definitions and separation lemma adapt the first section of [IntervalGrowth.lean](https://github.com/0thernes/erdos-142-atlas/blob/1e074cc720567a8f6304b9e83bd6b4cb2272246d/lab/interval_growth/IntervalGrowth.lean) under Apache-2.0. The new proof checks both rational inequalities for every positive denominator, an abstract cancellation theorem and its application to the actual interval maximum. The linear program suggested the weights. Neither floating-point arithmetic nor the Python test enters the Lean proof. The independent checker tests the identity, 327,680 subsets for k = 3 through 7 and 460 integer comparisons.

The Lean source has intrinsic content identifier `swh:1:cnt:5bf234131270b1ebfe88ade4c792e4bb359d5c17`. The identifier is computed from LF bytes. Archive visits are recorded separately. This AI-assisted preprint has no claim of external priority, independent peer review or optimality.
