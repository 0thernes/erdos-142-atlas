# What the 312 finite Grok formulas assert

**GCE1 · concern · derived · accepted.** For k in {3,4,5,6}, Grok's recorded upper-bound input formula at every nontrivial archived interval length is satisfiable exactly when a k-progression-free set of the target size or greater exists. The proof below covers the auxiliary variables. [Historical generator](../../grok-dossier/lab/g2_sat_cert.py) · [Independent reconstruction](verify_grok_encoding.py)

**GCE2 · gap · computer-assisted · fixed.** The standard-library reconstruction matched the SHA-256 of all 312 historical DIMACS inputs. Fourteen additional thresholds exceed the number of available positions. The reconstruction did not import PySAT, call its sequential-counter code or use a SAT solver. The four actual ranges are 1–77, 1–67, 1–102 and 1–80 for k=3,4,5,6. These calculations establish coverage of exactly those sizes.

## Lean theorem and archive correspondence

For $k\ge 2$ and $1\le t\le n$, the combined projection theorem says that the ordered symbolic clauses admit auxiliary values exactly when the selected sites form an AP-free subset of size at least $t$. Its cardinality proof constructs auxiliary values from prefix zero counts. In the reverse direction, it proves the necessary cells are forced until the final column forbids an excess zero. The file also proves that deleting the overflow clauses admits the all-zero input at $n=4$, $t=2$. [Lean proof](../../lean/G2SequentialCounter.lean)

The executable export assigns auxiliary variables their historical first-use numbers. The replay compares each signed counter row and the variable count to the independent Python construction, joins the progression and counter rows, and recomputes each archived CNF digest. The general theorem covers the typed clauses. The numbering and serialized bytes have a finite check on the 312 archived instances. [Exporter](../../lean/ExportG2Counter.lean) · [Replay](check_lean_clauses.py)

## A satisfying extension for every allowed set

Let x_i mark membership at position i. For each positive d and starting point a with a+(k−1)d≤n, a clause forbids selecting all k sites in that progression. Every nonconstant interval progression occurs, since we use its positive common difference.

Write t for the desired number of ones and b=n−t for the maximum permitted number of zeros. When t=n every original variable is required to be true. When t=1 the encoding is the disjunction of the n inputs. Otherwise introduce cells v(p,j), for 1≤j≤b and j≤p≤t+j−1, and interpret a cell as “at least j of the first p positions are zero.” In the historical byte layout the first occurrence of each cell assigns it the next free integer. Within each row i=1,…,t the checker writes the following clauses in the original order, with p=i+j−1.

| Clause in Boolean notation | Reason it holds for a set with at most b zeros |
|---|---|
| x_i ∨ v(i,1) | A zero at position i makes the first i positions contain a zero. |
| ¬v(p,j) ∨ v(p+1,j), when i<t | Extending a prefix preserves its zero count. |
| x_(p+1) ∨ ¬v(p,j) ∨ v(p+1,j+1), when j<b | A new zero increases the count by one. |
| x_(p+1) ∨ ¬v(p,b), when j=b | A further zero after b earlier zeros would exceed the budget. |

Assigning the cells their stated prefix-count values therefore extends every allowed input to a satisfying assignment. In particular, a valid unsatisfiability proof for this formula implies the extremal upper bound. This direction is essential even when the only intended use of the formula is to certify an upper bound.

## Why an oversized zero set cannot satisfy the clauses

Suppose that at least b+1 positions are zero and denote the first b+1 by p₁<⋯<p_(b+1). Since b more zero positions must fit after p₁, we have p₁≤t. Its seed forces v(p₁,1). Before each next zero, the carry clauses force threshold j along every intermediate prefix up to p_(j+1)−1. These cells are present: p_(j+1)≤n−(b−j)=t+j, so the carried prefix never exceeds t+j−1. If j<b, the next zero forces v(p_(j+1),j+1). For j=b the final clause instead forbids the zero at p_(b+1). Thus *every* auxiliary-variable assignment fails on an oversized zero set. The edge clauses and threshold clauses together encode exactly the asserted predicate.

## Replay

Run `python -B lab/astra_audit/verify_grok_encoding.py`. The reconstructed inputs comprise 111,333 progression clauses and 344,624 cardinality clauses. For every binary input and target through n=9 the checker both evaluated the canonical extension and independently decided existence of any extension. Fixing the input leaves unary Horn implications, which force a least set of true auxiliary variables. This gives 8,194 pairs checked in both ways. Proof-trace checking is a separate operation.

| Input Git blob at c7ae6b7 | SHA-256 of the committed bytes |
|---|---|
| g2_k3.jsonl | f2bed08523e1111ef86ade2c1b3fe0b85b903b97aed3254a829bc847fa9e79b0 |
| g2_k4.jsonl | 4ade9edd517fffb92e3e0e9af310f9b77098b7cf907da9294cb16b2a8ab47233 |
| g2_k5.jsonl | f1567a12953fb0a75c23753f57c556e3bcb3f90495c909daa44b7cd17573dc69 |
| g2_k6.jsonl | 9cf5b565a2b4983b317a7c0309ca1deb5899240380e44f9d753b1b1d9fc14c64 |

The checker file hashes to 31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8. Its three output lines with LF endings hash to 8452b8c66909da0ade01de0a8707f7daa445cd4bb21427a5c2ab6a92d5743d2d. A positive extremal witness, the correctness of this translation, and verification of a negative proof trace answer three distinct questions.
