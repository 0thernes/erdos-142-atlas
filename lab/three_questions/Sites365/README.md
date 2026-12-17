# A full residue class in the 365-site problem

Alexander Stephen Donahue, Independent Researcher, Spokane, WA, USA
[ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

**Restricted result.** For free sets in 0 through 364 that contain 32 points in one class modulo three, the sharp maximum is 64. Every free set of size 65 would have 3 to 31 members in *each* class. The argument does not decide whether such a set exists. Translate by one for the usual interval from 1 through 365.

[Paper](TernarySplit.pdf) · [TeX](TernarySplit.tex) · [Lean](TernarySplit.lean) · [Lean report](check.log) · [Rank computation](rankproof.cpp) · [Rank log](census.log) · [Two ordered searches](row.cpp) · [Search log](row.log)

## What was verified

* Lean checks the row sum, freeness within and across rows, reversal and the count bounds under three explicit hypotheses. It also proves the 64-point ternary construction and its row counts directly. The theorem `profile` uses the interval bounds at lengths 121 and 122 and exclusion of the two residual cases. Its proof does not run the C++ programs. The axiom report should list only propext, Classical.choice and Quot.sound.
* J. Dybizbański, [Sequences containing no 3-term arithmetic progressions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p15/pdf/), Electronic Journal of Combinatorics 19(2), P15 (2012), Tables 1–3, gives the interval ranks used by `row.cpp` and the uniqueness of the 32-point optimum. The separate program `rankproof.cpp` reproduces these inputs from scratch through 122. Its first 101 lines report length, rank, call count, whether the rank increased, a witness mask and elapsed time. The first two zero masks precede the first recorded increase. The final census lists all size-32 masks and totals. Bit zero denotes site zero.
* In each order `row.cpp` fixes the unique size-32 row as residue 0, selects the smaller of the other two rows and checks the larger row on the compatible sites. For each prefix depth the log gives depth, outer calls, states passing the final branching filter and inner searches started. The line `lastNodes` counts all inner recursive visits. A witness would terminate the program with exit code 42. Successful exhaustion requires exit zero **and** the final line `EXHAUSTED`.
* These are exhaustive computations without a proof-assistant certificate for their execution. They are independent of the separate bound on overlap with the 64-point seed. No publication or priority claim is made.

## Reproduce

From this directory use Python 3.9 or later, Lean 4.35.0 with Std, a C++17 compiler with unsigned 128-bit integers and GNU bit intrinsics, and Tectonic. The recorded build used GCC 16.1.0 on x86-64. Rebuild from source. No saved executable is needed. Both C++ checks are single-threaded and can take several minutes each.

```sh
python -B verify.py
lean -DwarningAsError=true TernarySplit.lean
g++ -O3 -march=native -std=c++17 rankproof.cpp -o rank-replay.exe
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror row.cpp -o row-replay.exe
./rank-replay.exe > rank-replay.log
./row-replay.exe > row-replay.log
python -B verify.py row-replay.log rank-replay.log
tectonic TernarySplit.tex
```

Use a POSIX shell or PowerShell 7 with UTF-8 redirection and check that each command succeeds. The first Python command performs consistency checks on saved data including all recorded jump witnesses, the shape of the sole optimum and the 64-set. It cannot certify exhaustive traversal. The second invocation compares new logs with the saved deterministic fields, ignoring timings. For a portable binary on another CPU, omit `-march=native`.

OpenAI Codex agents assisted with analysis, software, formalization, verification and writing.
