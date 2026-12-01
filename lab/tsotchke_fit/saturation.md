# Sizes of inclusion-maximal triple-free sets on intervals through 40

**ASPEC1 · blindspot · computer-assisted.** For each \(1\le n\le40\), the sizes attained by inclusion-maximal three-term-progression-free subsets of \(\{0,\ldots,n-1\}\) form an integer interval. The calculation counts distinct labelled subsets, including reflected sets separately when they differ. Maximality means that adding any one missing site completes a nonconstant arithmetic triple. The right endpoint of each spectrum is \(r_3(n)\). [All 169 positive counts](maximal_spectrum.tsv)

| Size on 40 sites | Number of maximal sets |
|---:|---:|
| 8 | 572 |
| 9 | 5,236 |
| 10 | 84,982 |
| 11 | 175,248 |
| 12 | 84,947 |
| 13 | 12,644 |
| 14 | 858 |
| 15 | 20 |

There are 364,507 maximal sets among 27,893,419 triple-free subsets at length 40. In particular, a search may return a valid maximal set of size eight when the optimum is fifteen. The spectrum counts sets. The frequency with which an annealer reaches each size also depends on its proposal rule and starting distribution. The seed experiment and the enumeration measure different quantities. [Recorded seeded trials](range_seed_control.json)

## Two enumerations

The first program visits increasing lists of occupied sites. Adding a site \(q\) to a set blocks \(q\) and any other site that would complete a triple with \(q\) and an old site. For each visited set, the first available site determines all interval lengths at which that set is maximal. Each increasing set has a unique parent obtained by removing its largest member. [Increasing-list search](maximal_spectrum.cpp)

The second program appends one binary digit at a time. At every prefix it recomputes the blocked sites directly from the occupied bit mask. For each positive \(d\), a pair at distance \(d\) blocks its two outside completions, and a pair at distance \(2d\) blocks its midpoint. A prefix is maximal exactly when every site is occupied or blocked. Appending zero is always legal, and appending one is legal precisely when the next site is free. The two traversals produced identical histograms at all 40 lengths and the same count of complete length-40 words. [Binary-prefix check](verify_maximal_spectrum.cpp)

The extreme columns have independent comparisons. OEIS A051013 counts all triple-free subsets and A262347 counts maximum-cardinality subsets. The length-40 values in those two series agree with the counts above. These sequences credit the prior enumerations. The atlas generated the interior columns by the two searches described here. Historical priority for the full interval spectra is unverified. The all-length interpolation question remains open in this investigation. [OEIS A051013](https://oeis.org/A051013) · [OEIS A262347](https://oeis.org/A262347) · [Csajbók and Nagy on saturation](https://arxiv.org/abs/2401.06283)

## Replay

Run from the repository root with a C++20 compiler. Both programs take no inputs. Their standard output is the same TSV and standard error reports the total at length 40. The SHA-256 of the LF-encoded TSV is `062392f750d1f225f84b7d1d5080a52036cfbdd779b77d73d545e8dcbeff9ca8`.

~~~sh
g++ -O3 -std=c++20 lab/tsotchke_fit/maximal_spectrum.cpp -o .git/maximal-spectrum
g++ -O3 -std=c++20 lab/tsotchke_fit/verify_maximal_spectrum.cpp -o .git/verify-maximal-spectrum
.git/maximal-spectrum > .git/increasing.tsv
.git/verify-maximal-spectrum > .git/prefix.tsv
diff -u lab/tsotchke_fit/maximal_spectrum.tsv .git/increasing.tsv
diff -u .git/increasing.tsv .git/prefix.tsv
~~~
