# Bounds on the four-term maximum in H₅

The right four-term maximum on 125 sites is **between 42 and 49**, inclusive (`computer-assisted`). The original COMB-041 JSON returned `size: null` after 90.02 seconds and contains no H₅ witness or incumbent. The bracket here improves the information in that recorded run. The exact value and priority of the bracket in the finite-geometry literature are undetermined by this check. [Original result](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/bbf1178034658a79de2584756a5be4cbd0bf75c9/research/runs/COMB-041_tsotchke_attacks/results/comb041.json)

By the odd-coordinate bijection, this is the maximum size of a subset of affine three-space over `F₅` with at most three points on each line. A bounded random search, repeatedly removing and greedily replacing points under this line cap, found 42 affine points. The verifier contains the explicit indices, checks all 3,875 four-site supports there, pulls the witness back to group coordinates, and checks all 15,500 distinct-term group progressions directly. The group witness is listed in [the receipt](five-receipt.txt).

For the upper bound first consider an affine plane over `F₅`. It contains 25 points on 30 lines. An increasing-order search maximizes a subset under the constraint that each line holds at most three points. When adding a third point to a line, delete that line's remaining candidates. When the candidate pool cannot improve the best known set, discard the branch. Every feasible set surviving that cardinality criterion is generated in its unique increasing order. The enumeration took 88,936 recursive calls and certified an optimum of 11.

If a feasible three-dimensional set contained 50 points, write `Xₚ` for the number in its intersection with plane `P`. Every plane contains at most 11 selected points. Its four parallel companions form the complement and can hold at most 44 selected points, so `6≤Xₚ≤11`. There are 155 affine planes. Each point belongs to 31 planes, and two distinct points belong together to six planes. These incidences give

```text
Σ Xₚ = 31·50.
Σ Xₚ(Xₚ−1) = 6·50·49.
Σ (Xₚ−6)(Xₚ−11) = 6·50·49 − 16·31·50 + 66·155 = 130.
```

Every summand on the last line is nonpositive. The contradiction excludes size 50 and, by taking subsets, every larger size. A general dimension-to-dimension approach through affine slices appears in Elsholtz et al., Theorem 1.3. Their headline bound for five-term progressions in dimension three concerns a different forbidden configuration. [*Maximal line-free sets in* `Fₚⁿ`](https://api.repository.cam.ac.uk/server/api/core/bitstreams/5b07c479-3c3b-4899-b868-0459852682fa/content)

Run `python -B five.py` from this directory with assertions enabled. [Verifier and explicit affine witness](five.py) · [Proof of the coordinate change](README.md)
