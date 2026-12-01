# A period-78 extremizer at four-term cutoff 22

**proof-checked.** Repeating the following 78-bit word gives an integer set of density $32/78=16/39$ avoiding all four-term progressions with positive common difference at most 22.

```text
110010110100101011001000001101100101001101100000100110101001011010011000000000
```

Lean checks all 1,716 pairs of starting residue and permitted step, proves admissibility on every finite prefix, and excludes all 77 shorter periods of this word. At step 23 the progression starting at residue 16 occupies residues 16, 39, 62 and 7. The lower endpoint improves the previous $11/27$ construction by $1/351$. The method of optimizing periodic words for bounded differences has published antecedents. Worldwide priority for the specific extremizer is unverified. [Formal proof](Period78.lean) · [Earlier period-27 witness](../../neon4-dossier/tsotchke-bridge/results/beta4_D11_24_ladder.csv) · [Raff and Zeilberger](https://arxiv.org/abs/0907.2831)

## Exact density and all interval lengths

**proof-checked.** Every prefix of this particular rotation of the word contains at least $\lceil16n/39\rceil$ ones. Lean verifies the 78 possible remainders and counts 32 ones per whole period. Assuming the certificate inequality $39 f_{4,22}(n)\le16n+236$ for every admissible word, `Period78.exact_of_upper` proves `CutoffDensity.IsDensity 4 22 16 39`. This includes convergence to the exhibited value. The integral lower and upper caps differ by at most six sites for every $n$. The 20-site witness in a length-34 interval forces the additive constant since $39\cdot20-16\cdot34=236$. The per-word hypothesis is supplied by the external upper replays. The periodic lower construction and the necessity of the intercept are unconditional. [Theorems and printed axioms](Period78.lean) · [Upper certificate and replay code](../cutoff22-future) · [34-site witness](../../lean/CertificateGap.lean)

## Search coverage

**computer-assisted.** The search tested periods $1\le P\le96$ for configurations with $w=\lfloor 11P/27\rfloor+1$ occupied sites. Deleting sites preserves admissibility, so testing exactly $w$ suffices to detect any improvement over $11/27$. All 77 smaller periods were exhausted (399,501,329 search nodes in total). The first improving period was 78. Of all 96 cases, 92 were exhausted, one produced the displayed word, and three reached their 250,000,000-node budget ($P=88,93,95$). The limited runs leave the original threshold decision unresolved at those periods. The independent SAT results for periods 23 through 48 agree with the replay; the larger-period exclusions rely on the exhaustive implementation. [Per-period transcript](periods.tsv) · [Search](period_search.cpp) · [Earlier SAT sweep](../../grok-dossier/lab/prefix_cert/cyclic_lower_k4_D22.jsonl)

For a fixed-weight word let $A(j)$ be the number of ones in its first $j$ positions. The centered score $P A(j)-wj$ returns to zero after one full period. Rotating immediately after a minimum makes every prefix score nonnegative. The search explores include/exclude choices in that order of sites and prunes prefixes that violate the score or cannot reach the required weight. After including a site it removes each remaining site that would complete a forbidden modular support. Repeated residues in a support count as one required occupied site. A witness is rechecked by directly iterating $a,d,i$ modulo the period. The controls compare 218 small decisions with exhaustive subset enumeration and force a one-node limit to check the termination status. [Independent word checker and controls](verify.py)

### Reproduction

From the repository root, compile with GCC or Clang supporting 128-bit integers. The main sweep uses one solver process at a time.

```sh
g++ -O3 -std=c++20 lab/cutoff22-lower/period_search.cpp -o period_search
./period_search 78 22 32 250000000
python -B lab/cutoff22-lower/verify.py --solver ./period_search --replay
cd lean
lake build Cutoff22Induction
lake env lean -R ../lab/cutoff22-lower -DwarningAsError=true ../lab/cutoff22-lower/Period78.lean
```

The complete `periods.tsv` output (UTF-8, LF) has SHA-256 `cc0931073ce6755ca88ddaf8e5e439af9ef060821e3cbcbd3c5c85caef2fe443`. The C++ source used with MinGW GCC 16.1.0 has SHA-256 `328365bce17a7d7c12833fefb169d250676fe701d34939e5adb5575ec8556ab3`. The arguments are $P,22,\lfloor11P/27\rfloor+1,250000000$ in ascending period order. The kernel audit used Lean 4.35.0. The modular and all-prefix admissibility declarations depend on `propext` and `Quot.sound`. The exact-density theorem additionally uses `Classical.choice`.
