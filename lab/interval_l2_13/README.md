# Angle 13 · Order-two Lasserre on intervals

[Paper (PDF)](interval.pdf) · [LaTeX](interval.tex) · [Exact replay](replay.py) · [Lower construction](PROOF.md)

Alexander Stephen Donahue, Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · 11 December 2026

## Results

We use the Boolean moment matrix indexed by sets of size at most two. Its entries are moments of unions, the empty moment is one and any support containing an arithmetic triple has moment zero. The ordinary model allows signed third and fourth moments.

| Question | Result | Evidence |
|---|---|---|
| Exact value at 17 | **L₂(H₃(17)) = 8**. The same holds with nonnegative moments and edge localizers. | [Integer identity](cert.json), [fraction-free verification](verify.py), [independent evaluation and congruence](evaluate17.py) |
| Optimal face at 17 | The 43 eight-sets span a 42-simplex. Maximum primal and dual ranks are 43 and 109 in dimension 154 for the ordinary formulation. | [Signed functional](exposing.json), [exact rank checks](verify_faces.py) |
| Lower bound for all N | **L₂ ≥ L₂⁺ ≥ L₂ˡᵒᶜ⁺ ≥ 384N/2687 > N/7** for N positive. The localizers use 2 minus the sum on each edge. | [13 translated squares](verify_affine_seventh.py), [rational perturbation](verify_perturbation.py) |
| Upper bound on the limiting ordinary density | **lim L₂(H₃(N))/N ≤ 362819013103529526426425 / 1313407628163747048404524 < 0.27624251** | [59-site Gram factor](upper59.txt), [totals](upper.json), [integer checker](check_upper.py), [second checker](crosscheck.py) |

These results are **computer-assisted**. The exact limit, the asymptotic formula in Erdős #142 and external priority remain open or unverified. The lower bound is for a relaxation. The upper bound is for the limit and need not hold on an individual interval. Neither bound uses cyclic wraparound.

## Reproduce

Run from this directory with Python 3.9 or newer. The checks use only the standard library. Allow a few minutes for both 59-site expansions. The script exits on a failed check, including a failure to reject a corrupt input.

```sh
python -B replay.py
lean -j1 AffineSeventh.lean
lean -j1 AffineInterval.lean
lean -j1 Projection8.lean
lean -j1 Numerics.lean
lean -j1 --run Check17.lean cert.json
tectonic interval.tex
```

Lean 4.35.0 checks the eight-set witness, the finite affine line and square census, an abstract scaled residual bound, the eight-site pair projection, the refined denominator argument and numerical inequalities. The Lean executable also checks the full 17-site matrix. That executable and the Python arithmetic are external computations. The complete real-valued SDP proofs, the face calculation and the limiting argument have **not** been verified end to end in the Lean kernel.

## Reading the data

* The indices in `cert.json` start at zero. Rows are the empty set, singletons and lexicographically ordered pairs on sites 0 through 16. There are 154 rows. The polynomials encoded by R and the positive definite matrix Q give the scaled identity in Section 2. The separate file `exposing.json` uses subset bitmasks. Its signed entries expose two extra null directions after compression to the kernel of the 43 evaluations.
* The strict improvement over 1/7 uses rows 2 and 4 of the square table. The perturbed row differs by an absolute sum of 28302337/84934656, strictly below the available margin of 1/3.
* The first line of `upper59.txt` gives the window, column count and scale. The next 1771 lines are the integer rows of H. The checker aggregates H Hᵀ after removing unclean unions. It adds the squared scale to the singleton coefficient. Affine averaging and the eight-site inequality 125b ≤ 56a justify the last division in the paper. The coefficient totals include 13,038 nonempty affine classes.
* The optional search uses NumPy. In a separate scratch copy, `python -B fast.py 59 1000 0.05` followed by `python -B export_factor.py 59` gives a candidate for exact testing. The search keeps successive improvements. Iteration count, eigenbases and rounding can change the candidate. The distributed factor is the input for reproducing the theorem. It was retained before the longer search ran out of memory.

## Provenance

This work builds on the [collective Atlas baseline](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9), including the Astra block certificates, Neon spectral calculations, Q7 physical-space construction, localizing work and affine averaging for Sherali–Adams. The earlier 1/7 negative control correctly detected failure of diagonal dominance. The translated squares certify positivity by another argument. The baseline already contained Lean proofs at 1/10. Older 1/16 and 0.400 summaries understate the progress before this work.

OpenAI Codex agents assisted with the derivations, search, verification and exposition. The results have not been peer reviewed.
