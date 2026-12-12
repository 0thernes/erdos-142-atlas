# When fewer arithmetic progressions give fewer independent sets

**12 December 2026 · Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[DOI 10.5281/zenodo.25120541](https://doi.org/10.5281/zenodo.25120541) · [Preprint](exchange.pdf) · [TeX](exchange.tex) · [Standalone Lean 4](ExchangeBounds.lean) · [Replay](replay.py) · [Verification log](checks.txt) · [Intrinsic SWHIDs](SWHIDS.txt)

**EX26F1 · gap · proof-checked.** Replace the 10 in $L=\{1,2,3,4,6,7,8,10\}$ by 9 to form $R$. The count of progressions falls. So does the count of ways to avoid them. The loss is concentrated in the largest independent subsets.

| Host | Progressions | Free subsets | Maximum size | Sets of maximum size |
|---|---:|---:|---:|---:|
| $L$ | 9 | 125 | 5 | 7 |
| $R$ | 8 | 124 | 5 | 4 |

For $d=r_3(n)$, choose $d$ progression-free labels in $[0,n)$. Translate the eight-point host by 19 times each label. Every progression lies inside a block because the offset discrepancy is at most 18. Replacing one point in each block lowers the number of largest independent sets by a factor $(7/4)^d$. Since $r_3(19n)\le19d$, the logarithmic loss can be proportional to the interval extremal number even among degree-five hosts with identical maximum size.

## What the score can decide

Write $m$ for the number of progressions in $B$ and $t$ for the fewest vertices to delete so the surviving triples are pairwise disjoint. The [earlier proof](../entropy_stability/README.md) gives the lower bound $2^{|B|}(7/8)^m(50/49)^t$. On replacing 10 by 9 this score increases. Saving a triple in an equal-size exchange of up to six points always improves it. Seven is sharp on two explicit 42-point sets in $[362]$ for which the bound is exact. A vertex deletion improves the score exactly at degree six or higher.

| Lean declarations | Scope |
|---|---|
| `PeelCap.erase_threshold`, `optimal_cap`, `outside`, `capped_unique` | Necessary conditions for an optimizer and strict optimality over the subsets of a capped host |
| `SixExchange.exchange_ratio`, `exchange`, `tie` | Exact integer sufficient condition and the equal-edge comparison |
| `SevenAP.mem_aps`, `enumerated`, `coordinates`, `reversal`, `exact_hosts`, `exact_counts` | Actual arithmetic triples and two equality cases, including the explicit padding factor |
| `Pattern.free_iff`, `unique_selections`, `SevenAP.one_reversal` | Correct enumeration of the one-point example |
| `APBlocks.separate`, `nineteen`, `Amplify.packed_iff`, `word_iff`, `word_counts`, `interval_gap` | No cross-block triples, the interval slicing bound and the power inequality for distinct tuples |
| `Amplify.small_polynomials`, `maximal_rows`, `maximal_counts` | Exact coefficients and characterization and count of the largest tuples |

The paper identifies each tuple with the union of its translated rows by recovering each row from its disjoint interval. Lean checks the packed membership equivalence and counts in tuple coordinates. The logarithmic restatement is mathematical prose.

## Reproduction

With Lean 4.35.0, Python 3.10 or newer, GCC with C++17 and Tectonic available, run from this directory.

```text
python -B -X utf8 replay.py
tectonic exchange.tex
```

The replay compiles the standalone source, checks its declaration dependency reports and runs leanchecker. Only the standard principles `propext`, `Classical.choice` and `Quot.sound` are permitted. The separate [Python check](optimize.py) rebuilds the [C++ search](optimize.cpp), verifies each witness through length 34 by enumerating deletion sets in increasing cardinality and exhaustively cross-checks every field through length 16. In [optima.txt](optima.txt) bit zero means site one. The last column is the least optimal bit mask. The full table is computer-assisted. Global optimality beyond 16 depends on the search code.

## Remaining question

The construction compares induced subsets. Neither endpoint is claimed to be globally optimal on the full interval. No sequence violating the sharp counting conjecture has been proved. [SP-43](../entropy_e1/README.md) and [Erdős #142](https://www.erdosproblems.com/142) remain open. This AI-assisted preprint is unrefereed. Priority is unverified. [Deposit metadata](zenodo.json) and content identifiers do not establish publication or archival ingestion.
