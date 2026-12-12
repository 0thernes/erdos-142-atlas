# Item 26 · Overlapping progressions and the all-length counting question

[Working paper](crossing.pdf) · [TeX source](crossing.tex) · [Lean dependency reports](axioms.txt) · [Exact checks](checks.txt) · [Source and status note](../../seats/codex-e1-26.tsv)

**E1 remains open.** For fixed $k\ge3$, write $r_k(N)$ for the largest size of a subset of an interval of length $N$ containing no nonconstant $k$-term progression. E1 asks whether the base-two logarithm of the number of such subsets is $(1+o(1))r_k(N)$ at every sufficiently large length. This working paper gives a finite stability bound and a consequence for an existing upper bound. Priority and independent mathematical review are outstanding.

## The sharp example

In $U=\{0,1,2,3,6\}$ the only three-term progressions are $012$, $123$ and $036$. At least two vertices must be removed to destroy them all. Yang's cover estimate permits $32(7/8)^2=24.5$ independent subsets. The overlap factor $46/49$ brings this down to **23**, exactly the count, including the empty set. The construction in Proposition 2 realizes equality at every $k\ge3$ and every number of disjoint copies.

For a hypergraph with $v$ vertices and edges of size $k$, let $t$ be the minimum vertex cover size and $m$ the number of pairs of intersecting edges one can pack with disjoint vertex supports. Edges between supports are allowed. Write $p=1-2^{-k}$. The new estimate in the manuscript is

$$
 I\le 2^v p^t\left(1-\frac{2^{-k}(1-2^{1-k})}{2p^2}\right)^m.
$$

The bound separates two possibilities. A linear number of packed pairs costs a linear number of bits. With few packed pairs one can delete at most $(2k-1)m$ points and leave only disjoint progressions and isolated points, provided the packing is maximum. Theorem 4 interpolates between Yang's prime-average estimate and the best count on these degree-one hosts. A separate argument in Proposition 5 restricts the differences in a hypothetical near-maximizing bounded-degree host under a stated density assumption.

## What is verified

| Component | Evidence and scope |
| --- | --- |
| [Cover](Cover.lean) | Formalizes the uniform cover bound in Yang's Lemma 5.1. |
| [Scalar](Scalar.lean) | Proves the rational inequality giving the worst overlap size. |
| [Stability](Stability.lean) | `E1.Stability.packed_independent_bound` takes a finite family, a lower bound on every cover and a certificate of pairs with disjoint supports. It bounds the actual independent-set count. |
| [Crossing](Crossing.lean) | Counts the loss from adding constraints under explicit local certificates, used in the separate partition test. |
| [Exact verifier](verify.py) | Checks all rank-at-most-three hypergraphs without empty edges on four labelled vertices, all interval hosts through length 16 for $k=3,4,5,6$, and the equality family through $k=64$ at three biases. |
| Written arguments | The general biased version, the all-$k$ arithmetic equality construction, the prime-average transfer and the asymptotic alternative are paper-only. |

To replay the Lean checks, use Lean 4.35.0 with the corresponding Mathlib release available on `LEAN_PATH`. From a matching Mathlib project one can also use `lake env python -B <path-to-replay.py>`. The files use no private imports. From this directory run

```text
python -B replay.py
python -B verify.py
tectonic crossing.tex
```

The verifier requires Python 3.10 or newer. It uses exact arithmetic for all inequalities. The final decimal repeats the [archived value](../out/entropy_57_60.jsonl) $\log_2(14052658778)/19$ at length 60. The verifier does not recount that length.

## Source clarification and next test

[Morris, Ortega and Rué](https://arxiv.org/abs/2607.17746) obtained the all-length order bound. [Pollard and OpenAI Codex](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) obtain sharpness on a logarithmic-density-one set. For the S58 reference, [Yang's Theorem 5.2](https://arxiv.org/pdf/2611.39808#page=21) states the common-set result. Its proof is in the [separate manuscript](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf), Theorem 1.1 and Corollary 1.2. Sections 2, 3 and 5 of that manuscript supply the inputs to the comparison. See also the Atlas [bounded-degree transfer](../entropy_transfer/README.md).

The remaining degree-one test has a concrete form. A host with exactly $m$ disjoint progressions and $b$ isolated vertices has $2^b(2^k-1)^m$ independent subsets. A sequence whose logarithm exceeds $(1+\varepsilon)r_k(N)$ for fixed positive $\varepsilon$ would refute E1. Even a sharp upper estimate on these hosts alone would leave a separate case with many overlapping progressions.

Developed in the Erdős #142 Atlas collaboration led by Alexander Stephen Donahue, with OpenAI Codex and collaborating agents. See the paper for attribution and dependencies.
