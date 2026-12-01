# Four-term progressions with common differences at most 22

**Evidence label `computer-assisted`.** For every nonnegative interval length $n$, let $f_{4,22}(n)$ denote the largest number of occupied sites avoiding all four-term arithmetic progressions of positive common difference at most 22. A positive-prefix certificate gives

$$55f_{4,22}(n)\le 23n+318,\qquad
\frac{11}{27}\le\beta_4(22)\le\frac{23}{55}.$$

The interval has width $16/1485$. The upper endpoint improves $18/43$ by exactly $1/2365$. Neon's period-27 word `111011011100000101010000000` has weight 11. Testing each of its 27 starting residues against each of the 22 steps verifies the lower bound. Exact equality at either endpoint remains open. The general bounded-difference problem and automaton method have published antecedents. Worldwide priority for this numerical improvement is unverified. [Periodic construction](../../neon4-dossier/tsotchke-bridge/results/beta4_D11_24_ladder.csv) · [Raff and Zeilberger](https://arxiv.org/abs/0907.2831)

## Independent verification

Grok's generator closed **94,724,059 histories**. Its separately written dump reader recovered maximum surplus **318** and checked **95,095,130 transitions**. The archived evaluation of Neon's independent implementation reached its 70% occupancy limit with a table of $2^{27}$ slots. It returned `LIMIT` before checking the transitions. The same source and driver now complete with $2^{28}$ slots and the same visit budget of 105,000,000. The successful run agrees on all three counts. The generator and dump reader share authorship. Neon's transition implementation is independent. [Earlier runs and scope](../../grok-dossier/lab/prefix_cert/RESULTS.md) · [Successful independent output](neon.txt)

The score of a word is 55 times its number of ones minus 23 times its length. For a positive total score, cut the word after the last global minimum of the prefix scores, including the empty prefix. The remaining word has positive scores on all nonempty prefixes and total score at least that of the original. A word ending in zeros can only lose score there. In a word whose nonempty prefixes all have positive score, two consecutive ones at distance $g$ change the score by $55-23g$. For a current label $L$, a gap is possible only when $1\le g\le1+\lfloor(L-1)/23\rfloor$. Retaining the latest 66 positions (ages 0 through 65 including the current one) suffices to detect a four-term progression ending at the next one. The search bounds scores from above by labels. The replay checks the label of the initial one and every legal successor that can occur in a positive-prefix word. The largest label therefore bounds every word's score, including words with nonpositive prefixes. [Independent checker](../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp) · [Generator and dump reader](../../grok-dossier/lab/prefix_cert)

**Sharp additive constants (`proof-checked`).** A deposited set of 20 sites in $[1,34]$ avoids all 176 four-term progressions in that interval. It therefore realizes $55\cdot20-23\cdot34=318$. At the fixed slope $23/55$, every valid all-length inequality $55 f_{4,22}(n)\le23n+C$ must have $C\ge318$. The same witness forces $C\ge82,178,248$ for the earlier slopes $7/16,13/31,18/43$, respectively, with each fraction in lowest terms. Each computational upper certificate attains its forced constant. The newer floored bound first improves the $18/43$ bound at $n=77$ (38 becomes 37). The last tie occurs at $n=2344$ (both 986). The asymptotic density can still lie strictly below $23/55$. [34-site witness, row 34](../../grok-dossier/lab/g2_k4.jsonl) · [Lean proof](../../lean/CertificateGap.lean)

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

## Second native replay with a 140-million-visit budget

**computer-assisted.** A separately built executable ran the same source at revision `bc87677102721d8e6e9068e83091d0d7b75487c4` with the larger visit budget. It started December 1, 2026 at 06:32:43 UTC (November 30 Pacific). Its output matched the 105-million-budget result byte for byte, including all three counts. The verdict was `PROVED`, exit status was 0, and standard error was empty. The driver does not print its visit count. [Recorded output](neon.txt)

~~~sh
g++ -O3 -std=c++20 grok-dossier/lab/prefix_cert/neon_driver.cpp -o neon_driver
./neon_driver 4 22 23 55 28 140000000
~~~

The target was `x86_64-w64-mingw32` with GCC 16.1.0, UCRT and POSIX threads. The run took 76.41 seconds. The Windows process peak working set was 8,684,650,496 bytes. Immediately before launch the machine had 12.51 GiB of physical memory available and 16.54 GiB of system commit headroom. Sampling once per second measured minima of 4.09 GiB available and 3.20 GiB of commit headroom.

| SHA-256 input | Digest |
|---|---|
| `grok-dossier/lab/prefix_cert/neon_driver.cpp` | `e6ecdf48fa78dfa3fec78c9f9dfd657484e2e11303b9f9b729cec81e0307babb` |
| `neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp` | `243074e5e6dc89585ed244150e1ccccacb062cf157f392ab114ccc01a1f5234e` |
| ASCII arguments `4 22 23 55 28 140000000` followed by LF | `6ca37ec8abfc55866952b199aabf6ca8fd5c142d6dd3212aa131c0c759ef3a05` |
| Windows executable used for this replay | `7378ed637c6dd8026c44501c3d0e8c6172e186eb64574a3950b1774ae0b6f129` |
| Standard output with CRLF (Windows) | `9fa0a851b098307752e9247320eb555e65c220d2a8d1bdfae861827347e52818` |
| Standard output with LF (portable) | `0c199d012bdf373b0afd90b99cab082852fb14226ad67b31a037d1ccfbfebf33` |
