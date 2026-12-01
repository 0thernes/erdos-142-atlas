# Four-term progressions with common differences at most 22

**Evidence label `computer-assisted`.** For every nonnegative interval length $n$, let $f_{4,22}(n)$ denote the largest number of occupied sites avoiding all four-term arithmetic progressions of positive common difference at most 22. A positive-prefix certificate gives

$$55f_{4,22}(n)\le 23n+318,\qquad
\frac{11}{27}\le\beta_4(22)\le\frac{23}{55}.$$

The interval has width $16/1485$. The upper endpoint improves $18/43$ by exactly $1/2365$. Neon's period-27 word `111011011100000101010000000` has weight 11. Testing each of its 27 starting residues against each of the 22 steps verifies the lower bound. Exact equality at either endpoint remains open. The general bounded-difference problem and automaton method have published antecedents. Worldwide priority for this numerical improvement is unverified. [Periodic construction](../../neon4-dossier/tsotchke-bridge/results/beta4_D11_24_ladder.csv) · [Raff and Zeilberger](https://arxiv.org/abs/0907.2831)

## Independent verification

Grok's generator closed **94,724,059 histories**. Its separately written dump reader recovered maximum surplus **318** and checked **95,095,130 transitions**. The archived evaluation of Neon's independent implementation reached its 70% occupancy limit with a table of $2^{27}$ slots. It returned `LIMIT` before checking the transitions. The same source and driver now complete with $2^{28}$ slots and the same visit budget of 105,000,000. The successful run agrees on all three counts. The generator and dump reader share authorship. Neon's transition implementation is independent. [Earlier runs and scope](../../grok-dossier/lab/prefix_cert/RESULTS.md) · [Successful independent output](neon.txt)

The score of a word is 55 times its number of ones minus 23 times its length. For a positive total score, cut the word after the last global minimum of the prefix scores, including the empty prefix. The remaining word has positive scores on all nonempty prefixes and total score at least that of the original. A word ending in zeros can only lose score there. In a word whose nonempty prefixes all have positive score, two consecutive ones at distance $g$ change the score by $55-23g$. For a current label $L$, a gap is possible only when $1\le g\le1+\lfloor(L-1)/23\rfloor$. Retaining the latest 66 positions (ages 0 through 65 including the current one) suffices to detect a four-term progression ending at the next one. The search bounds scores from above by labels. The replay checks the label of the initial one and every legal successor that can occur in a positive-prefix word. The largest label therefore bounds every word's score, including words with nonpositive prefixes. [Independent checker](../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp) · [Generator and dump reader](../../grok-dossier/lab/prefix_cert)

## Reproduction

The independent run used 64-bit MinGW GCC 16.1.0 on Windows. It took 71.29 seconds after compilation. The executable allocates the hash table up front. Run the following from the repository root, with compiled programs and the optional regenerated binary dump in a writable build directory. Comparing the exact output matters because this driver also exits normally when returning `LIMIT`.

```sh
g++ -O3 -std=c++20 grok-dossier/lab/prefix_cert/neon_driver.cpp -o neon_driver
./neon_driver 4 22 23 55 28 105000000
g++ -O3 -std=c++17 grok-dossier/lab/prefix_cert/grok_prefix.cpp -o grok_prefix
g++ -O3 -std=c++17 grok-dossier/lab/prefix_cert/verify_dump.cpp -o verify_dump
./grok_prefix 4 22 23 55 27 105000000 cutoff22.dump
./verify_dump cutoff22.dump
```

The expected dump SHA-256 is `8c2c7efd7a9aa5d6b2b132352a515c7c6a0ea7cf086cfe6c170014302251e916`. The explicit-coordinate reader traverses the dumped labelled histories. The independent word construction tests each predecessor in the original 66-bit representation. [Lean comparison](../../lean/CertificateGap.lean) · [Archived dump digest and run counts](../../grok-dossier/lab/prefix_cert/runs_k4_D22.txt)

A clean replay regenerated the full 1,894,481,204-byte dump and reproduced its published SHA-256. The generator visited 95,233,431 queue entries and took 100.28 seconds. The separate dump reader took 44.60 seconds. Repeated visits account for the difference between queue visits and distinct histories. [Generator and dump-verifier receipt](grok-replay.json) · [Independent checker build and run](neon-replay.json)
