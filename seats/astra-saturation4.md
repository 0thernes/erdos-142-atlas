# Four-term saturation in small intervals

AS20 | problem | computer-assisted | accepted

P6 asks how small an inclusion-maximal progression-free set can be. The three-term census in `neon4-dossier/lab/results/saturation_s3_1_65.jsonl` motivates checking another progression length. Here the input is the inclusive range 1 through 20 with progression length four, encoded directly in the script.

For each subset, scan all four-term progressions. A fully occupied progression disqualifies the subset. Each progression missing one site blocks adding that site. A surviving subset is maximal precisely when every unoccupied site is blocked. Once a maximal set of size b is known, all subsets larger than b can be skipped. Resetting the count upon improvement leaves exactly the number attaining the final minimum. Reflections count separately when distinct.

Run `python -B lab/astra_saturation4.py` with Python 3.12 to reproduce the original 20 rows. SHA-256 of the original scalar script was `8C90E25CC5DC1239760F2D2D7A017A648FA9668D9BE99F9524AFF5400284A7C0`. The regenerated JSON retains SHA-256 `CA8C0B9FC3AB9889BC30A9C5C3384EB099A5A707298729153558FC2DD284F81C`.

At lengths 12 through 16 the minimum stays seven while the counts run 26, 25, 14, 6, 2. At lengths 17 through 20 the minimum stays eight and the counts run 70, 26, 10, 3. The JSON supplies one witness per interval.

## Independent replay and labelled counts

The default implementation uses a bit for each candidate subset in a block of up to 65,536 subsets. For each progression, the intersection of all four membership masks flags forbidden sets. The intersection for three sites flags the candidates for which the fourth site is blocked. Intersecting these conditions for all sites leaves exactly the free, inclusion-maximal sets. Grouping survivors by size gives the minimum and its multiplicity. Both implementations choose the witness with the smallest binary mask. The [Lean theorem](../lean/SaturationCensusCriterion.lean) proves this criterion for any family of forbidden subsets. The executable double enumeration below checks the indexing, counts and witnesses for these finite intervals.

| Interval length | Smallest size | Number of labelled minimizers |
| ---: | ---: | ---: |
| 21 | 8 | 2 |
| 22 | 8 | 1 |
| 23 | 9 | 15 |
| 24 | 9 | 4 |

`python -B lab/astra_saturation4.py --through 24 --verify` prints the rows with witnesses and reruns the independent scalar algorithm. Both algorithms agree on all three fields. The sizes also match [Neon's four-term census through 44](../neon4-dossier/lab/results/saturation_s4_1_44.jsonl). The multiplicities count reflected subsets individually when distinct. These finite results leave the asymptotic question open.

At length 24 on Windows with Python 3.12, the block method took 0.210 seconds per run (mean of five) and the scalar method took 10.758 seconds in the same process. The benchmark covers this input and implementation. [Regression tests](../lab/tests/test_saturation4_bitsets.py)
