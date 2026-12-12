# Angle 17. Period-limited optima and rigidity of aligned blocks

**Computer-assisted finite result.** These are restricted optima. The unrestricted cutoff densities and Erdős #142 remain open for the ranges under discussion. The periodic lower witnesses W91 and W55 are from the Atlas, Alexander S. Donahue / Antigravity lane, AG21B8, `lean/CutoffFrontierV021.lean`. The present search tests the upper side independently of the previous strict-prefix estimates. The framework is the bounded-difference problem of Raff and Zeilberger.

Call a binary word admissible if its ones contain no progression of length $k$ with positive integer step at most $D$. For a periodic word, test its infinite repetition, including progressions whose terms have repeated residues. Let $B_{k,D}(M)$ be the largest density of admissible periodic words admitting a period at most $M$.

| $k$ | $D$ | $M$ | $B_{k,D}(M)$ | Only possible attaining period through $M$ | Number of labeled maximizing supports |
|---|---|---|---|---|---|
| 3 | 85 through 90 | 105 | 17/91 | 91 | 1,092 |
| 4 | 35 through 54 | 73 | 21/55 | 55 | 110 |

In each row every maximizer belongs to a single affine orbit $x\mapsto ux+v$ modulo its period, with $u$ a unit. These are the orbits of W91 and W55 respectively. The period limits are cutoffs of the computation. No larger improving period is excluded by the table alone.

## Finite proof

It suffices to search the smallest $D$ in each row and check the lower witness at the largest. A period $p\le D$ forces the empty support by taking step $p$. For each other period $p$ in range, write the claimed density as $m/n$. To beat it, a legal support must contain a legal subset of exactly $s=\lfloor pm/n\rfloor+1$ sites.

**Rotation lemma.** Rotate a size-$s$ word just after a minimum of $p$ times its prefix weight minus $s$ times its prefix length, including the empty prefix. The total surplus is zero, so the rotated word has nonnegative surplus at every prefix, including those that wrapped around. Immediately before the zero-based $t$-th occupied site $x_t$ there are $t$ occupied sites. Hence $x_t\le\lfloor pt/s\rfloor$. A rotation preserves legality.

The verifier enumerates increasing lists obeying this inequality. For each start and step it sorts the distinct sites of the cyclic progression. Once all but the largest have been selected, that largest site is forbidden. Since choices are increasing, this removes exactly the choices that would complete a forbidden progression. A branch is also impossible if fewer available sites remain than required. This search finds zero improving lists at every tested period. It uses integer bit masks, four 32-bit words, with positions from 0 through 127. The small subset test independently compares all normalized supports through period 11 at several step cutoffs.

At equality the reduced denominator divides the period, so the table leaves just $p=n$. Repeating the enumeration at $s=m$ gives 12 normalized lists for 91 and two for 55. The verifier expands their rotations and compares the resulting sets, in both directions, with the affine images of the cited witnesses. Reversal of a progression turns step $d$ into $p-d$, so the smallest tested cutoff already enforces all nonzero residue steps for the two attaining periods.

## All aligned concatenation lengths

An additional restriction gives a statement with no bound on the number of blocks. Let each block be an arbitrarily chosen labeled cyclic maximizer from the relevant row. Concatenate $r\ge1$ blocks with fixed boundaries and test the resulting **finite** word, without identifying the ends.

* For the 55-site row there are exactly 110 legal strings at every length $r$. Every adjacent pair must consist of identical blocks. The verifier checks this at $D=35$ and monotonicity covers the larger cutoffs. All repetitions are legal through 54.
* For the 91-site row the counts are 1,092 for one block and 1,160 for two blocks. For $r\ge3$ the count is $1092+h(D)(r-1)$ with $h=4$ at 85 and 86, $h=2$ at 87, and $h=0$ at 88 through 90.

Indeed, in the second row of this argument, all ordered pairs are checked for crossing progressions. There are 68 legal unequal pairs and 136 nonconstant candidate triples whose two pairs pass. Checking progressions from the first to the third block leaves only triples $AAB$ and $ABB$, both present for each of $h$ directed pairs $(A,B)$ with disjoint endpoints. No progression spans four blocks because $2D<2\cdot91$. Thus each legal nonconstant string of at least three blocks changes exactly once, in one of $r-1$ places, along an allowed directed pair. Conversely each such switch passes every local test. In particular, an admissible periodic concatenation of these maximizing blocks must repeat a single block.

A stronger version allows each aligned block to **contain** a maximizing support. In any admissible finite concatenation, choose one such support in each block and discard any extra ones. The resulting word is still admissible. For every legal triple of these chosen blocks, the verifier's middle-block test checks that adding any one missing site in the middle produces a forbidden progression entirely inside the triple. This test includes constant triples. For four terms only constant triples occur, so the test at 35 covers every larger cutoff. Thus no interior block could have had an extra one. In particular, in a bi-infinite periodic word with such a support in every aligned block, every block is itself a maximizer, and all blocks coincide by periodicity and the switch classification.

This restriction is substantive. Arbitrary admissible words may have blocks with different weights or blocks that would be illegal when periodically repeated.

## Replay

Run `node verify.mjs` with a current Node.js release. No package installation or external input is needed. The JSON output lists normalized supports, transition checks, and rows of the form `[period, threshold, nonterminal recursive calls]`. The algorithm is exhaustive and has no timeout or node limit. The arithmetic for the tested bounds is within exact integer range. This computation is separate from Lean's proof of the prior lower witnesses.
