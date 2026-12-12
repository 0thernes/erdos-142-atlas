# The exact density at cutoffs 39 through 51

**APFX2 · problem · computer-assisted · fixed.** For every integer 39 ≤  D ≤ 51, the largest limiting density avoiding all arithmetic triples with differences in [1,D] equals 3/13. At D=39 the finite certificate gives 13 f₃₉(n) ≤ 3n+85 for every interval length. The proof also bounds f_D(n) throughout the plateau. The original calculation stopped at 51. The later [cutoff-52 proof](../cutoff52-64/README.md) gives 14/65 through 64. The result concerns fixed common differences. Priority beyond the checked literature is unverified. [Published finite model](https://arxiv.org/abs/0907.2831)

## Upper certificate

The positive-prefix verifier at cutoff 39 completed with 11,481,450 histories, 11,504,656 queue visits and 11,503,082 checked transition inequalities. Its greatest label was 85. Removing nonpositive prefixes reduces verification of the global bound to the strictly positive words. For each reachable history ending in one, the labels dominate the change in surplus along every legal jump to the next one. Every admissible word thus has surplus at most 85. Division by 13n gives the upper density 3/13. [Induction and transition rule](README.md) · [Integer verifier](check.cpp) · [Replay output](cutoff39.tsv)

## Independent upper proof by length

A second C++ implementation groups words by their exact length and final 78 bits. It appends a single bit, explicitly tests every possible prior pair at distances d,2d, and keeps the greatest positive surplus at each history. At a fixed length every continuation of a lower-scoring word is also possible from the higher-scoring representative if it keeps its score positive. Induction on length therefore preserves the maximum and the existence of every legal strictly positive continuation. The run attained surplus 85, and the entire frontier was empty at length 243. No later length can contain a positive-prefix word. At length 41 the word `11011000011011000000000000011011000011011` has 16 ones and attains surplus 85. This proves the same uniform bound by a different state enumeration and establishes sharpness of the additive constant. Both replays use the displayed mathematics and separate implementations. [All 243 levels](layers39.tsv) · [Bit-by-bit verifier](layers39.cpp)

~~~sh
g++ -O3 -std=c++17 layers39.cpp -o layers39
./layers39
~~~

## Periodic construction

Repeat the 12 residues 0,1,3,7,8,10,18,32,37,38,41,43 modulo 52. Checking every cyclic start and every step from 1 through 51 gives zero forbidden triples in all 2,652 comparisons. At step 52 every occupied start completes a triple. For 39 ≤  D ≤ 51 monotonicity now gives 3/13 ≤ β₃(D) ≤ β₃(39) ≤ 3/13. A different period-65 word attains the next plateau.

## Reproduction

From this directory, run the following two commands. A successful upper replay emits the data row in the receipt. A budget-limited run emits `LIMIT` and supplies no upper inequality.

~~~sh
g++ -O3 -std=c++17 check.cpp -o check
./check 39 3 13 16000000 35000000
~~~

This standard-library Python check independently verifies the lower endpoint across the entire plateau.

~~~python
A = {0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43}
hits = [sum(a in A and (a+d) % 52 in A and (a+2*d) % 52 in A
            for a in range(52)) for d in range(1, 53)]
assert hits == [0] * 51 + [12]
~~~

Neon's earlier input at 4/17 and its resource-limited 7/30 run are preserved as intermediate results. [Earlier receipts](../../neon4-dossier/tsotchke-bridge/results/beta3_D39_4_over_17_receipt.tsv)

At the original certificate revision `104dee4`, the LF SHA-256 of the C++ verifier was `92ffc8f2a23798d8b9fd979e93e8ac69e0e130a5dad3d67a0134e4b55c66b769`. The LF receipt digest is `f84c0af4d13b6ee38b1351bb6553b7be9a17cac30a5b5bc963166a2ca99bc3a9`.
