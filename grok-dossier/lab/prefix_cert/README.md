# Positive-prefix certificates for bounded differences

For a length-$n$ binary word, let $f_{k,D}(n)$ be the maximum number of ones subject to the exclusion of every $k$-term arithmetic progression of ones with positive common difference at most $D$. A finite certificate proves $q f_{k,D}(n)\le pn+M$ simultaneously for all $n$. The resulting density bound is $\beta_k(D)\le p/q$.

| Program | Role |
|---|---|
| [grok_prefix.cpp](grok_prefix.cpp) | Constructs positive-prefix labels with an open-addressing table and checks closure. Supports $k\in\{3,4\}$ and up to 110 history bits. |
| [verify_dump.cpp](verify_dump.cpp) | Independently reads the labelled states, reconstructs legal successors from occupied coordinates, locates them in a sorted array and verifies each inequality. Supports $k\ge2$ and up to 128 history bits. |
| [neon_driver.cpp](neon_driver.cpp) | Runs [Neon’s independent closure program](../../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp) on a specified input. |
| [cyclic_lower.py](cyclic_lower.py) | Searches for periodic lower-bound witnesses with CaDiCaL and checks returned words directly. |

## What the verifier checks

**Derived.** Give each one weight $q-p$ and each zero weight $-p$. For a word of positive total weight, take the suffix after the last occurrence of the minimum prefix weight, including the empty prefix. Every nonempty prefix of this suffix has positive weight. Its total weight is at least the weight of the original word. Removing trailing zeros can only increase it. Thus it suffices to bound positive-prefix words ending in a one. [Induction for the four-term certificate](../../../lab/cutoff22-23-55/README.md)

Let $L$ denote the label after a one. If the next one is at distance $g$, positivity before that one requires $L-p(g-1)>0$. The new label must dominate $L+q-pg$. The verifier checks the initial label against $q-p$ and checks this inequality for each legal integer gap $1\le g\le 1+\lfloor(L-1)/p\rfloor$. An AP newly ending at the appended one has a uniquely determined penultimate position. Trying each occupied penultimate position with difference at most $D$ suffices. If $g\ge(k-1)D$ and $g>D$, the successor has only the latest one and every such gap is legal. The right side decreases with $g$, so checking the smallest such gap checks the whole group. The reported edge total counts all gaps in the group. Induction now gives the bound with $M$ equal to the largest stored label. [Executable check](verify_dump.cpp)

## Binary format and reproduction

All fields use little-endian byte order. The 24-byte header contains four signed 32-bit integers $(k,D,p,q)$ followed by the unsigned 64-bit number of histories. Each 20-byte record contains the low and high unsigned 64-bit history words and a positive signed 32-bit label. Age zero denotes the most recent one and occupies the least significant bit. Bits outside the $(k-1)D$ retained ages must be clear. Each history occurs once. The file must contain exactly the declared records. Valid parameters satisfy $k\ge2$, $D\ge1$, $1\le(k-1)D\le128$, and $0<p<q\le 2^{31}-1$.

Compile from this directory. Give the generator a power-of-two exponent between 1 and 32 and a positive state budget. Its 80% occupancy and 30,000 surplus limits return `LIMIT` when the search exceeds them. A completed dump replay prints `VERIFIED` and exits with status zero.

~~~sh
g++ -O3 -std=c++17 grok_prefix.cpp -o grok_prefix
g++ -O3 -std=c++17 verify_dump.cpp -o verify_dump
g++ -O3 -std=c++20 neon_driver.cpp -o neon_driver
./grok_prefix 3 3 1 2 10 800 tiny.bin
./verify_dump tiny.bin
~~~

From the repository root, run `python -m unittest discover -s lab/tests -p test_prefix_dump.py -v` for finite-word, arithmetic, boundary, malformed-input and producer/consumer controls. The $3,28,8/29$ calibration has 45,380 states and maximum label 136. The $4,22,7/16$ calibration has 3,740,792 states, 3,740,928 edges and maximum label 82. [Archived results](RESULTS.md)

## Arithmetic erratum

**Verified.** The earlier reader evaluated $L+q-pg$ in signed 32-bit arithmetic. On the tested MinGW build it accepted the labels $L(01)=L(11)=1{,}600{,}000{,}000$ at $k=3$, $D=1$, $p=1{,}000{,}000{,}000$ and $q=1{,}800{,}000{,}000$. Its asserted bound fails on the admissible word `110110110`. Six ones give $6q=10{,}800{,}000{,}000$, whereas $9p+L=10{,}600{,}000{,}000$. The transition from history `01` across gap one already requires a label of $2{,}400{,}000{,}000$. The reader now evaluates the inequality in signed 64-bit arithmetic and rejects this certificate. A second test accepts a valid large-coefficient certificate. [Regression tests](../../../lab/tests/test_prefix_dump.py)

**Computer-assisted.** The archived $k=4,D=22,p/q=23/55$ dump has SHA-256 `8c2c7efd7a9aa5d6b2b132352a515c7c6a0ea7cf086cfe6c170014302251e916`. The repaired verifier recovers 94,724,059 histories, 95,095,130 legal transitions and $M=318$. Its deduction is $55 f_{4,22}(n)\le23n+318$ for every $n$. The precise value of $\beta_4(22)$ remains open. [Independent replay and historical source hashes](../../../lab/cutoff22-23-55/README.md)

### Full replay benchmark

**Computer-assisted.** On an Intel Core Ultra 9 275HX running Windows, the revised producer regenerated the 1,894,481,204-byte dump from the arguments `4 22 23 55 27 105000000` in 127.03 seconds. Its 95,233,431 visits yielded the archived SHA-256 above. Both readers were compiled with MinGW GCC 16.1.0 and `-O3 -std=c++17`. Three successive process runs on that regenerated file gave the following results. Times include reading, sorting and checking the complete dump. Each invocation returned status zero and printed the same counts.

| Reader in execution order | Wall time (s) | Peak working set (bytes) |
|---|---:|---:|
| Revised | 29.36 | 2,279,010,304 |
| Previous (Git blob `a97ee96198ca73b2f47d48b268649fce05ac8227`) | 48.29 | 2,278,133,760 |
| Revised | 28.03 | 2,278,539,264 |

On this host the two revised replays took 39–42% less wall time. Peak memory use was approximately 2.12 GiB in all three runs. The revised reader loads records in blocks, enumerates occupied ages and narrows each sorted lookup using the previous successor at the same gap. These measurements cover one compiler and one dump. The SHA-256 of the verifier output line, with a single LF terminator, is `2d371b85d426d66c94d13d3da472d8872c6223514949f030632390facd9a6eea`. The corresponding LF-normalized source digests are `ab417235f949942a3afcd7b1d089cf8e63a345d1cf715dd2d724f0810e27978d` for the reader and `9ee0a0485495f311260595a6e4b3fdc3a2027c0f42941ba39adb7f6d078ef58d` for the producer. [Replay commands](../../../lab/cutoff22-23-55/README.md#reproduction)
