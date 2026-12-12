# Recovering a logarithmic exponent from two power comparisons

[Paper](Order.pdf) · [LaTeX](Order.tex) · [Pointwise criterion](Order.lean) · [Signed averages](Signed.lean) · [Two limits under a lower bound](Corollary.lean) · [Lean reports](axioms.txt)

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the largest size $r_k(n)$ of a subset of an interval of length $n$ without a nonconstant arithmetic progression of length $k$. **The asymptotic formula remains open.**

## The two tests

**Gap · proof-checked.** Fix $k\ge3$, $d\ge0$ and a real offset $B$. Set

$$
f(n)=\log(n/r_k(n))+d\log\log n-B,\qquad
E_p(n)= f(n^{p^2})-\frac{f(n^p)^2}{f(n)},\quad p=2,3 .
$$

The tests use the five lengths $n,n^2,n^3,n^4,n^9$. The following approximation for some $C,t>0$ is equivalent to the three conditions below.

$$
r_k(n)\sim n(\log n)^d\exp(-C(\log n)^t-B).
$$

1. The loss $f(n)$ tends to positive infinity.
2. For some fixed $c>1$, $f(n^2)\ge c f(n)$ at arbitrarily large $n$.
3. Both $E_2(n)$ and $E_3(n)$ tend to zero.

Condition 1 makes the denominators positive on a tail. Finite initial values have no effect. In condition 3 one may equivalently require that the two **signed arithmetic means** tend to zero. The parameters $d$ and $B$ are fixed. One recovers $t$ as the base-two logarithm of the limit of $f(n^2)/f(n)$, and $C$ as the limit of $f(n)/(\log n)^t$.

**Problem · derived.** For triples, the [Kelley–Meka bound](https://arxiv.org/abs/2302.05537v6) supplies a positive logarithmic power lower bound for $f$. Consequently the two signed limits alone characterize this family of asymptotics. [Lower.lean](Lower.lean) and [Corollary.lean](Corollary.lean) make the lower bound an explicit hypothesis. The application uses that external theorem. Neither signed limit is established here for the actual extremal function.

## Why the proof works

| Step | Argument | Source |
| --- | --- | --- |
| Growth | Two inequalities with additive margins propagate from one square to the next. A persistent low ratio cannot coexist with a high ratio on a smaller starting point. | [Sparse](Sparse.lean) |
| Common multipliers | Successive ratio differences telescope along each sequence of powers. Comparing two such sequences forces one multiplier per power. | [Slope](Slope.lean) |
| Exact laws | A normalized limit removes the bounded monotonicity error. Commutation turns the second approximate relation into an exact identity. | [Linear](Linear.lean) |
| Identification | Order compares powers of 2 and 3, fixing the exponent. Density of the generated scales determines a single coefficient. | [Calibrate](Calibrate.lean), [GeneralRigid](GeneralRigid.lean), [Identify](Identify.lean), [Converse](Converse.lean) |
| Signed means | The carry-free construction gives $r_k(n)^p\le 2^{p-1} r_k(n^p)$. It bounds the ratios needed for local continuity of the errors. Subtracting two prefix sums recovers the pointwise limits. | [Product](Product.lean), [Smooth](Smooth.lean), [Signed](Signed.lean) |

## Reproduce

Use Python 3.10 or later and a clean built Mathlib checkout at revision 56a005855ea17e0b0958f73ec801ae140b0a1679, with its Lake dependencies. The [earlier square-root study](../power_residual/README.md) supplies six source modules in the neighboring directory.

```sh
python replay.py --mathlib /path/to/mathlib4
python stress.py
tectonic Order.tex
```

The replay uses elan with Lean 4.35.0 by default. Pass `--lean /path/to/toolchain/bin/lean` for the direct compiler. The script builds 13 new and six supporting modules in a temporary directory with warnings treated as errors. It compares 34 dependency reports, including 22 from the new modules, with the recorded output. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

**Concern · computer-assisted.** The [stress test](stress.py) checks 120 digit constructions and 90 power models, with controls for an incorrect offset, a periodic variation invisible to the square test and slow growth. These finite experiments do not decide convergence.

This unrefereed study used AI assistance for mathematical exploration, proof engineering and typesetting. No worldwide priority is claimed. [SWHIDS.txt](SWHIDS.txt) gives intrinsic content identifiers for the files here. A content identifier by itself does not certify an archive visit.
