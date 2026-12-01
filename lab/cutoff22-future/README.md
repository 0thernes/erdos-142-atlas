# Exact four-term interval density at cutoff 22

**computer-assisted.** Let $f_{4,22}(n)$ be the largest number of ones in a binary word of length $n$ having no four occupied sites in arithmetic progression with positive difference at most 22. For every $n\ge 0$,
$$
\left\lceil\frac{16n}{39}\right\rceil
\le f_{4,22}(n)\le
\left\lfloor\frac{16n+236}{39}\right\rfloor.
$$
Consequently the limiting density is exactly **$\beta_4(22)=16/39$**. The upper and lower integer bounds differ by at most six. The additive constant 236 is optimal at slope $16/39$. An admissible set of 20 sites in an interval of length 34 gives $39\cdot20-16\cdot34=236$. The lower bound holds on every prefix of an explicit cyclic word of length 78 containing 32 ones. At cutoff 23 that word contains a forbidden progression. [Lower construction and formal statements](../cutoff22-lower/README.md) · [34-site witness](../../lean/CertificateGap.lean)

The previous enclosure was $11/27\le\beta_4(22)\le23/55$. The exact answer exceeds its lower endpoint by $1/351$ and lies $17/2145$ below its upper endpoint. Raff and Zeilberger introduced the bounded-difference problem and tabulated four-term cutoffs through 8. The atlas had consecutive exact four-term values through 21. Worldwide priority for the value at 22 is unverified. [Earlier three-program replay](../cutoff22-23-55/README.md) · [Raff and Zeilberger, printed table](https://arxiv.org/pdf/0907.2831#page=2) · [Authors’ supplement](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html)

## Why checking a finite file bounds all interval lengths

Score an occupied site by $39-16$ and an empty site by $-16$. The total score of a word of length $n$ and weight $s$ is $39s-16n$. A word of positive score has a suffix of at least its score in which every nonempty prefix has strictly positive score. Cut after the last occurrence of a global minimum of the prefix sums, with the empty prefix included. The suffix starts with a one. Trailing zeros decrease the score. This reduces the upper bound to positive-prefix walks ending in a one.

At a current one of score $s>0$, the next one can follow after a gap $g$ only if $16(g-1)<s$. Its new score is $s+39-16g$. A state label bounding $s$ allows every gap available at $s$ and bounds the successor score by the same formula. The deposited file bounds the label at the end of the first block of 112 **additional ones** and at subsequent blocks of 13 additional ones. Both checkers test the ceiling at every visited position, including within an unfinished block. Thus induction on completed blocks covers every finite word. [Kernel-checked block induction](BlockInduction.lean) · [Positive-prefix reduction](../../lean/Cutoff22Induction.lean)

The generator retains the latest 44 occupancy bits and a mask of the next 22 coordinates already forbidden by an earlier triple. After a gap $g$, old prohibitions shift by $g$. A new triple ending at the appended one blocks a future point at distance $e$ precisely when the two previous occupied sites have ages $e-g$ and $2e-g$ in the previous state. These ages, when nonnegative, are at most 43. The two pieces of state therefore determine successive legal extensions.

The separate file reader reconstructs the last 66 coordinates during each block. It starts with the 44 supplied bits and the inherited endpoint restrictions. It tests progression completion by enumerating the earlier sites relative to the proposed endpoint. At a block boundary it reconstructs the endpoint mask from those 66 coordinates and the outstanding inherited restrictions, then binary-searches the sorted certificate for a sufficient label. This reader does not use the generator’s even-bit packing or hash table. The kernel proves the block deduction assuming the root and block closure conditions. The deposited finite computation establishes those conditions through native execution. [Generator](checkpoint.cpp) · [Coordinate checker](verify.cpp)

## Reproduction

Run the following from the repository root with a C++17 compiler supporting unsigned 128-bit integers. The replay uses Python’s standard library, checks two SHA-256 digests, rejects eight malformed or false certificates and checks the complete deposited file. Passing `--regenerate` also recreates the uncompressed file and the preset-6 XZ stream and compares both byte for byte.

```sh
python -B lab/cutoff22-future/replay.py --regenerate
```

| Certificate field | Verified value |
|---|---:|
| Unique checkpoints | 1,130,075 |
| Checker visits, including block roots and leaves | 811,806,470 |
| Block leaves with a successful label lookup | 1,654,840 |
| Maximum score | 236 |
| Compressed bytes | 3,593,468 |
| Uncompressed bytes | 18,081,236 |

The canonical payload SHA-256 is `afe1f3a6cca1d55493ca9779c49a936fcd42d1dde2b4768f38114c57af6922f6`. The archive SHA-256 is `bdf23bb77f243c49785accfdfe27180ba3fdf4a6dd1038053d279c33a6f99515`. A separate division into an initial block of 66 and repeating blocks of 16 returned the same maximum. The coordinate checker visited 779,901,018 nodes and checked 3,517,483 leaves against 2,264,917 checkpoints for that division. These are counts of visits across blocks and can include repeated histories. The certificate row count is the number of distinct stored states. [Published certificate](cutoff22.ap4.xz) · [Replay and corruption controls](replay.py)
A third implementation in native Lean 4.35 replayed the canonical file and its historical hash-slot predecessor. The historical replay took 118.774 seconds. It counted the same 811,806,470 visits and 1,654,840 leaves. The largest stored checkpoint label is 190. The maximum 236 was reached inside a block. From the `lean` directory, run `lake build replay_blocks` and then `python -B ../lab/cutoff22-future/replay.py --lean-checker .lake/build/bin/replay_blocks` (append `.exe` on Windows). [Native Lean source, controls and transcript](LEAN-REPLAY.md)

## Canonical encoding and the historical edition

The 36-byte header is followed by 1,130,075 little-endian rows. Each row contains an unsigned 64-bit occupied mask, an unsigned 32-bit forbidden mask and an unsigned 32-bit surplus label. The generator writes rows in ascending numeric order of the pair (occupied, forbidden). Row order is independent of hash-table capacity. Fresh full generations at $2^{21}$ and $2^{22}$ slots produced identical bytes. The $2^{21}$ run took 29.255 seconds on this Windows host, including serialization. XZ uses LZMA2 preset 6 and a CRC64 integrity check. Sorting brings similar occupancy masks together. The result is 3,484,984 bytes smaller than the original archive (49.23%). On Windows, CPython 3.12.10 reproduced the deposited stream using the following command on the generator's output.

```sh
python -c "import lzma; from pathlib import Path; p=Path('cutoff22.ap4'); p.with_suffix('.ap4.xz').write_bytes(lzma.compress(p.read_bytes(),format=lzma.FORMAT_XZ,check=lzma.CHECK_CRC64,preset=6))"
```

The original archive used hash-slot order and occupied 7,078,452 bytes. Its raw SHA-256 is `ad2b1509fd602e05b5f39f010b6e0d5ed4d53cf57a5eb5c1e2a7e423f1fba5ba` and its XZ SHA-256 is `f46883f564ccff537cf0b3f521d1d73d836c5fb0f9a4e8ad92a2edae42d47e91`. The canonical file has the same header and exactly the same 1,130,075 complete (occupied, forbidden, label) triples. We sorted the old rows and compared every row and header byte. Preset 3 gives a 4,073,956-byte XZ stream of the identical canonical payload. To repeat the comparison, retrieve the original XZ and add `--compare-original PATH_TO_OLD_XZ` to the ordinary replay command. [Original certificate at source revision 10c1702](https://github.com/0thernes/erdos-142-atlas/blob/10c1702d248c7d3b744e61d5412540a2efd7abff/lab/cutoff22-future/cutoff22.ap4.xz)

## Measured search cost

On the same Windows machine at the earlier slope $23/55$, the history search took 119.335 seconds and peaked at 2,689,257,472 bytes. The block search took 2.313 seconds and peaked at 4,317,184 bytes. Both returned 318. At the exact slope $16/39$, the block search took 20.822 seconds and peaked at 38,068,224 bytes. These measurements include generation and internal closure checking. File serialization, decompression and independent replay have separate costs. Three additional block runs had median times 2.326 seconds at $23/55$ and 23.534 seconds at $16/39$. [Commands, binary hashes and measurements](timings.json)
