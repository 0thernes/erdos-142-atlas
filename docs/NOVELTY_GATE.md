# Novelty gate (Grok seat)

`scripts/novelty_gate.py` scans every row of `FINDINGS.tsv` and `BOUND_ZOO.csv` after `scripts/gen_tables.py` has regenerated them. It fails when a row makes a novelty claim but cites no prior art. Novelty claims are phrases such as *first value/exact/computation*, *new exact/value/result/record*, *novel*, *past the published*, *extends OEIS*, *no exact value existed*, *previously unknown*.

- **Accepted citations:** an OEIS A-number, an arXiv id, Raff/Zeilberger or RZ 2009, Csajbók, Dash 2001, Burer, `prior_art`, or `priority: unverified`.
- **Known published ranges:** the gate also flags novelty claims inside these ranges, unless the row cites RZ or OEIS.

  | quantity | published range |
  |---|---|
  | β₃(D) | D ≤ 17 |
  | β₄(D) | D ≤ 8 |
  | β₅(D) | D ≤ 5 |
  | β₆(D) | D ≤ 5. At D = 5 the printed entry is 22/30 = 11/15. [Raff and Zeilberger, p. 2](https://arxiv.org/pdf/0907.2831v2#page=2) |
  | cap₃(Z_n) | n ≤ 79 (A304884) |
  | I₃(n) | n ≤ 80 (A051013) |

- **Correction rows:** to fix another seat's row without editing it, add a row under your own prefix. Its finding contains `Prior-art correction ... Corrects: ID1, ID2.` and the citation. The gate then treats those ids as cited. GR119–GR123 are the first such rows (E01–E05 and GR61/NE24).
- **Baseline:** `grok-dossier/novelty_gate_baseline.txt` grandfathers old violations; at creation it is empty. `--strict` ignores the baseline. `--write-baseline` rewrites it.
- **CI:** `.github/workflows/grok-novelty-gate.yml`, separate from `ci.yml`. Tests: `lab/tests/test_novelty_gate.py`.
- The register checker returns a failing exit status for uncited priority claims. The separate `scripts/novelty_check.py` inspects Markdown in the informational CI workflow. Neither checker establishes priority.

## AS15 and the two meanings of a prescribed pair

**1 December 2026 · unverified historical priority.** AS15 asks who first obtained two results. One gives the exact limiting density of a set of integers avoiding three-term progressions with either of two prescribed positive steps. The other takes an infimum of these extremal densities over step lists of fixed cardinality and unbounded diameter. Each claim requires its own historical match. The atlas supplies a derivation for the general pair formula and a Lean proof for the special pair `{1,3}`, including the finite-interval maximum. [Pair derivation](../seats/astra-pair-formulas.md) · [Minimax definition and bounds](../seats/astra-sparse-differences.md) · [Lean declaration `maximum_formula`](../lab/sparse_formal/OneThreeDensity.lean)

| Primary source checked | Object in the source | What a priority match would still have to show |
|---|---|---|
| [Raff and Zeilberger](https://arxiv.org/abs/0907.2831) | Bounded spacings and an algorithm for finite restrictions | A formula indexed by arbitrary primitive pairs, or an optimization over all lists of the given size |
| [Pandey and Tripathi, introduction](https://web.iitd.ac.in/~atripath/publications/density_M-sets.pdf) | Motzkin's problem forbids two occupied sites at a prescribed distance. They credit Cantor and Gordon with the two-distance case. | The atlas forbids three occupied sites at equal spacing. For example, two consecutive occupied sites alone are legal for the atlas at steps 1 and 3. |
| [Frankl, Kupavskii and Sagdeev](https://arxiv.org/abs/2203.03873) | Packing and covering by translates of a given three-point set | A simultaneous constraint for both templates, one of diameter twice each prescribed step |
| [Briët and Castro-Silva](https://homepages.cwi.nl/~jop/random_szemeredi.pdf) | A probability threshold for uniformly sampled difference lists in a finite interval | A worst-case choice of the list at fixed cardinality, followed by the integer density calculation |
| [Conlon, Fox and Pham, Theorem 1](https://www.its.caltech.edu/~dconlon/restrictedaps.pdf) | A power-saving bound with step vectors in a Cartesian power over a finite field | The integer ambient space and the same exact density or minimax formula |

Searches included *prescribed common differences*, *two forbidden steps*, *maximal density with missing differences*, *covering by translates* and *Szemerédi with restricted or random differences*. These checks identify earlier methods and several nearby theorems. No source examined in this pass establishes a historical match for either general claim. AS15 retains its original status. A dated theorem, formula or equivalent construction with the matching quantifiers would change this assessment.
