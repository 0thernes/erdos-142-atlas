# A triangular weight test for doubling of progression-free sets

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean entry point](Triangle.lean) · [Replay](verify.py) · [Verification report](replay.txt) · [Finite data](finite.tsv)

**Research status, 12 December 2026.** The finite inequalities and integer formulations of the equivalences below are proof-checked. The limits themselves remain open. This paper gives no asymptotic formula for [Erdős #142](https://www.erdosproblems.com/142). Independent review and worldwide priority are unverified.

## What a doubling failure would look like

Fix k ≥ 3. Write r(n) for the largest size of a k-term progression-free subset of {0,…,n−1}. Give site x the odd weight 2n−1−2x. Let W(n) be the greatest total weight of any admissible set, including smaller sets.

* **TRI142F1 · gap · proof-checked.** The ratio r(2n)/(2r(n)) tends to one exactly when W(n)/(n r(n)) does. [Triangle.lean](Triangle.lean) proves a finite inverse. For m ≥ 2 and n ≥ m² put q = ⌊n/m⌋. If (2r(n)−r(2n))/r(n) > 5m/(m²−1), at least one of the m pairs a = n+iq, b = a+q with 0 ≤ i < m satisfies (2b−a)r(a) > (1+1/m²)b r(b). One orientation of a largest set on the shorter interval then beats the triangular baseline on the longer one by that same factor. [Rectangle.lean](Rectangle.lean) checks the equivalent rectangle tests.
* **TRI142F2 · gap · proof-checked.** Write S(n) = 2∑ᵢ₌₁ⁿ r(i) − (n+1)r(n). The upper envelope gives 0 ≤ W(n)−n r(n) ≤ S(n). For every N ≥ 1, the sum of S(n)/(n³−n) from 2 through N is exactly r(1)/2 − ∑ᵢ₌₁ᴺ r(i)/(N(N+1)). [Budget.lean](Budget.lean) clears the denominators and proves that S(n) = o(n r(n)) is equivalent to doubling. The scalar averaging relation has a classical antecedent in [Karamata's theorem](https://www.cambridge.org/core/books/regular-variation/A71D6C4A65CFC1806E1DB7109128A358).
* **TRI142F3 · gap · proof-checked.** Let I(a) count all admissible subsets, including the empty set. Form boards with a columns and 2n−a rows for ⌈n/2⌉ ≤ a ≤ n, imposing only horizontal restrictions. The largest log₂ count among these shapes is asymptotic to n r(n) exactly when doubling and log₂ I(n) ∼ r(n) both hold. [Count.lean](Count.lean) enumerates binary words and proves the lower bound. [Board.lean](Board.lean) uses natural number powers for the joint criterion.
* **TRI142F4 · blindspot · proof-checked.** At k = 3 and n = 9 the set {0,1,3,4} has weight 52. The largest sets have five points and attain at most 47, with equality for {0,1,3,7,8}. [Nine.lean](Nine.lean) checks all 512 words and proves every weight maximizer has four points. This rules out restricting the finite optimization to largest sets. The corresponding asymptotic replacement remains an open question.

The paper explains the elementary translations to real limits, including the passage from dyadic to arbitrary fixed dilations. Earlier work includes the Atlas [scale comparison](https://github.com/0thernes/erdos-142-atlas/blob/45a8987c0596feee4385531c4fed1047c25d05c6/SCALE_COMPARISON.md), [exceptional cutoffs](https://github.com/0thernes/erdos-142-atlas/tree/45a8987c0596feee4385531c4fed1047c25d05c6/lab/exceptional_cutoffs), [counting](https://github.com/0thernes/erdos-142-atlas/tree/45a8987c0596feee4385531c4fed1047c25d05c6/lab/entropy_e1) and [three-scale tests](https://github.com/0thernes/erdos-142-atlas/tree/45a8987c0596feee4385531c4fed1047c25d05c6/lab/angle28).

## Replay

Use Python 3.10 or later and Lean 4.35.0. The Lean files use Std. In this directory run

```sh
python verify.py
```

The verifier uses a fresh build directory, compiles all six modules, inspects the dependencies of fourteen named declarations, then reproduces [finite.tsv](finite.tsv) byte for byte. You may set LEAN_EXE to the full path of a Lean 4.35.0 executable. With elan, install the pinned toolchain before running. Build the manuscript with `tectonic paper.tex` in a copy of the directory to preserve the distributed PDF hash.

**Computer-assisted.** [finite.py](finite.py) branches on whether to append an occupied site and checks the progressions completed by that site. The independent mask enumeration runs through n = 12. The table covers k = 3, 4, 5 and 1 ≤ n ≤ 22. Bit x represents position x. Ties use the smallest mask or width. The last column is the exact maximum of I(a)^(2n−a). Except for the length-nine theorem, these rows are diagnostics outside the Lean proof.

The package is distributed under the accompanying [Apache 2.0 license](LICENSE) and [notice](NOTICE). The manuscript describes AI assistance and bibliographic provenance. It is an unrefereed preprint.
