# Bounds on the four-term maximum in H₅

The right four-term maximum on 125 sites lies between **42 and 44** inclusive. The projective cap theorem and plane spectra of Edel and Landjev (2010) imply this affine interval. Our local calculation produced an independent 42-site witness and the elementary upper bound 49. The original COMB-041 run stopped after 90.02 seconds with no incumbent. [Original run](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/bbf1178034658a79de2584756a5be4cbd0bf75c9/research/runs/COMB-041_tsotchke_attacks/results/comb041.json) · [Author's paper, §4.1, Theorems 7 and 8](https://www.yvesedel.de/Papers/multCap.pdf)

## From projective to affine space

Embed affine three-space as the complement of a plane in projective three-space over the field of five elements. Any four sites on an affine line occupy all but one point of that five-point line and form a four-term progression. The projective closure of an affine line adds a point at infinity. Consequently any feasible affine set gives a projective set with at most three points on a line. Theorem 7 bounds its size by 44. For the opposite inequality each of the authors' two 44-point examples has a plane containing exactly two selected sites. Take such a plane as the plane at infinity. Its complement retains 42 sites and preserves the line constraint. The odd-modulus coordinate change transfers both inequalities to the Heisenberg right-progression model.

Both examples have minimum plane intersection two. The paper explicitly leaves the classification of all 44-point examples open there. Inferring an affine maximum of 42 from just those two spectra would require an extra argument about all candidates of sizes 43 and 44. Theorem 8 gives a useful restriction for any such candidate: it must contain eleven coplanar points. Rousseva and Landjev's later conference text quotes 43 for the *projective* maximum; the original theorem and its examples establish 44. [Original journal publication](https://doi.org/10.1007/s10623-010-9398-4) · [Conference text, end of proof](https://www.lebesgue.fr/sites/default/files/proceedings_WCC/WCC_2019_paper_53.pdf)

## Two different kinds of 42-point example

All 14 two-point plane sections of the two published caps give inclusion-maximal sets inside their affine charts. In projective space they extend again by the deleted points. The atlas witness has a different property. Every one of the 114 projective sites outside it already lies on a line containing three selected points, including all 31 sites at infinity. This proves that the atlas witness is complete in projective space. Hence no projective transformation, and in particular no affine transformation of charts, takes it to any of those published sections. This distinguishes concrete constructions at size 42. It gives no universal upper bound of 42. [Atlas witness check](projective.py) · [Published spectra and chart check](published_spectra.py)

### Reduction for the 43- and 44-site cases

Any such candidate contains an affine plane section of size eleven by Theorem 8. Enumerating all feasible size-eleven plane sets gives 9,000 subsets. The affine group AGL(2,5) partitions them into two orbits of sizes 6,000 and 3,000. Using bit index 5x+y, the least representative masks are 106197 and 110485. An affine change of coordinates in a plane extends to affine three-space. Thus a search for either cardinality can begin with just two plane sections. The enumeration leaves the possible extensions unresolved. [Planar orbit checker](planar_orbits.py)

## Independent affine computation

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
