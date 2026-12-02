# The 65-site question at interval length 365

Let $r_3(365)$ be the maximum size of a subset of $\{1,\ldots,365\}$ containing
no three distinct terms in arithmetic progression. The six-digit ternary set
$T=\{1+\sum_{j=0}^5 b_j3^j : b_j\in\{0,1\}\}$ has 64 elements. In an
identity $x+z=2y$ between its unshifted elements, both sides have ternary digits
at most two. Equality forces $x_j=y_j=z_j$ at every digit. The construction
therefore gives $r_3(365)\ge64$. The inverse problem records the smallest
interval length admitting a prescribed number of sites.
[OEIS A065825](https://oeis.org/A065825/internal) · [Gasarch, Glenn and Kruskal](https://arxiv.org/abs/2501.01634)

**Computer-assisted.** Every 65-element progression-free set in this interval would share at most 56 elements with $T$. Two independent C++ searches enumerated the 704,494,193 deletion sets of size at most seven. They agreed in every bin of the [full histogram](outsider_census.tsv). All 4,893,284 candidate supports that passed the individual replacement test contained a progression. The existence of a 65-element progression-free set elsewhere in the interval remains open. [Enumeration and proof of coverage](outsider_census.md) · [Earlier investigations, E142-SP-10](../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/94_gaps_registry.md)

The [direct deletion search](deletions.cpp) visits deletion sets in increasing seed-index order. Adding or restoring a seed site updates the number of retained pairs that block each outsider. An outsider can join the retained sites exactly when that number is zero. For $d$ deletions, the program tests every choice of $d+1$ eligible outsiders, scanning all occupied midpoints for a progression. The [independent search](outsider_census.cpp) counts deletions by their intersection with an outsider’s blocking pairs and tests the final supports with shifted bit vectors. Both executables emit the archived TSV with the same columns and row order.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror lab/szekeres365-neighborhood/deletions.cpp -o deletions
./deletions 7 > direct.tsv
python -c "from pathlib import Path; assert Path('direct.tsv').read_text() == Path('lab/szekeres365-neighborhood/outsider_census.tsv').read_text()"
~~~

The [receipt](outsider_census.md) gives the seed and normalized output hashes and the second build command.

## Original Python verification through four deletions

Fix an outside site $x$. Draw an edge between two sites of $T$ when those two
sites and $x$ form a three-term progression in any order. A deletion set $R$
allows $x$ alongside $T\setminus R$ exactly when $R$ meets every edge.
The verifier branches on the two endpoints of an unmet edge. When no edges
remain it includes every extension of the current deletion set up to size
four. Bit masks deduplicate added sites and deletions.

For $|R|=k$ a 65-element set retaining exactly $T\setminus R$ must add $k+1$
outside sites. The table reports the largest count that survived the
individual-site test for each $k$. In each of the 136 four-deletion cases
with five candidates, the routine checked the entire resulting set for
progressions involving more than one added site. All 136 contained a progression.

| Deleted sites | Deletion choices | Maximum eligible outside sites | Complete 65-site candidates |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 64 | 0 | 0 |
| 2 | 2,016 | 1 | 0 |
| 3 | 41,664 | 3 | 0 |
| 4 | 635,376 | 5 | 136 |

## Archival check

Wróblewski's records table lists span 365 for 64 sites and span 383 for 65.
Both entries give upper bounds on the smallest feasible span. The executable
independently checked all 235 integer witnesses and all 71 modular witnesses in
the linked database. It scanned width-365 windows of every integer record and
8,318 unit dilations of modular records with $183\le p\le800$. At these
moduli every possible step in a 365-site interval is less than $p$, and three
copies cover every possible starting phase. The best checked window had 64
sites; one representative is included in the [receipt](results.json).
[Records table](https://www.math.uni.wroc.pl/~jwr/non-ave/BEST.TXT) · [Witness database](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT)

## Replay

Run the neighborhood search from the repository root with Python 3.10 or later.
The default command works offline with the standard library.

~~~sh
python -B lab/szekeres365-neighborhood/verify.py
~~~

To repeat the archive scan, supply a local copy of the original database. The
verifier checks its SHA-256 against
`639c2fd9d3fe015bb2952cabb45d00271269ab24ae8a820a06716e712db7ab0e`
before parsing the records. The [full output](results.json), serialized as
UTF-8 JSON with LF line endings and a terminal newline, has SHA-256
`39b332fa3979be3987b135552a16abef2f20787ab1f970d3b6cf068a87ecf920`.

~~~sh
python -B lab/szekeres365-neighborhood/verify.py --database /path/to/DATABASE.TXT
~~~

## Independent deletion census and unrestricted SAT retry

**Computer-assisted.** Run `python -B lab/szekeres365-neighborhood/crosscheck.py` to visit every deletion set directly. For each pair of seed sites the program marks its possible midpoint and two extensions. It intersects those pair masks with the pairs left by each deletion, then checks every candidate 65-site support for an integer progression. It compares the full histograms and final counts with the archived JSON. The input is the six-digit ternary seed specified above.

The unrestricted MiniSat retry had 19,865 variables and 71,889 clauses. Its 25-second CPU limit and 512 MB memory limit yielded `INDETERMINATE`. The log records 268,511 conflicts and 57 MB used. This run leaves the global 65-site decision open. [Solver output](minisat365.txt) · [Formula encoder](../astra_audit/verify_grok_encoding.py)

~~~sh
python -c "import sys; from pathlib import Path; sys.path.insert(0, 'lab/astra_audit'); from verify_grok_encoding import formula; Path('target65.cnf').write_bytes(formula(3,365,65)[0])"
minisat -cpu-lim=25 -mem-lim=512 target65.cnf result.txt
~~~

The formula SHA-256 is `36e3ee37021a132aaf329f5771625a6b893ee0f5c3d1c1f3ee741d1426dd4b25`. The archived log SHA-256 is `d212b3f1605acab2046975bc4b1fb013ffb0de4028e085fe80c812c51a5e777d`. Timings and search counts can vary between runs.
