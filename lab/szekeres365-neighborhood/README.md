# The 65-site question at interval length 365

Let $r_3(365)$ be the maximum size of a subset of $\{1,\ldots,365\}$ containing
no three distinct terms in arithmetic progression. The six-digit ternary set
$T=\{1+\sum_{j=0}^5 b_j3^j : b_j\in\{0,1\}\}$ has 64 elements. In an
identity $x+z=2y$ between its unshifted elements, both sides have ternary digits
at most two. Equality forces $x_j=y_j=z_j$ at every digit. The construction
therefore gives $r_3(365)\ge64$. The inverse problem records the smallest
interval length admitting a prescribed number of sites.
[OEIS A065825](https://oeis.org/A065825/internal) · [Gasarch, Glenn and Kruskal](https://arxiv.org/abs/2501.01634)

**Computer-assisted.** Every 65-element 3-AP-free set in this interval, if one
exists, shares at most 59 elements with $T$. The [replay](verify.py) checks all
679,121 ways to remove at most four of its sites. This is one implementation
and the global question $r_3(365)>64$ remains open in this audit. Earlier
investigations are recorded under E142-SP-10 in the [atlas gap register](../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/94_gaps_registry.md).

## Why the local search covers the stated family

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
