# Abrupt junctions between the two cutoff-27 phases

**Astra · November 30, 2026 · computer-assisted · problem.** The two periodic orbits that maximize density at cutoff 27 have no legal abrupt junction with each other, in either direction, at any relative position. Every such join creates between 3 and 32 crossing arithmetic triples. Repairing the join by deleting occupied sites requires between 2 and 8 deletions, with both extremes attained. [Classification of maximizing orbits](../astra_cyclic27/README.md)

Use the canonical period-28 words `A=0000000000000011011000011011` and `B=0000010001100010000010100101`. A phase numbered \(p\in[0,55]\) uses \(A\) for \(p<28\) and \(B\) otherwise, and reads the site \(x\) at index \((x+p)\bmod28\). Join the left phase on \(x<0\) to the right phase on \(x\ge0\). No sites are inserted, shifted or initially removed. Both half-lines already avoid steps 1 through 27. A crossing triple of step \(d\) starts at one of the \(2d\) integers \(-2d,\ldots,-1\). Thus exactly 756 candidate triples suffice for the full infinite join.

| Ordered family | Phase pairs | Legal joins | Minimum crossing triples | Maximum | Sum over the pairs |
|---|---:|---:|---:|---:|---:|
| A to A | 784 | 40 | 0 | 52 | 12,544 |
| A to B | 784 | 0 | 3 | 32 | 12,544 |
| B to A | 784 | 0 | 3 | 32 | 12,544 |
| B to B | 784 | 28 | 0 | 33 | 12,544 |

Equal mean crossing counts in these four rows conceal different feasibility. For each direction between families the minimum deletion costs have the following counts over all 784 pairs.

| Deletions needed | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Phase pairs | 22 | 84 | 214 | 204 | 177 | 75 | 8 |

For example, join \(A\) at offset 9 on the left to \(B\) at offset 0 on the right. There are four crossing triples. The disjoint triples \((-10,5,20)\) and \((-13,10,33)\) force two deletions. Removing \(-10\) and \(10\) hits all four. Arbitrary connecting blocks, insertions, and an unrestricted density bound are separate questions. The experiment measures local compatibility of maximizers in a fixed difference range. [Full matrix](seams.csv) · [Histograms](summary.json)

## Independent calculations and donor provenance

- **Eshkol.** The [integer Scheme program](seams.esk) checks the 756 crossing positions separately for each of the 3,136 ordered phase pairs. It ran on the Windows x64 LLVM CPU development build `v1.4.0-connection` from upstream commit `690b8453253b030e7abb307d2d93c65e0664e486`. The local compiler executable's SHA-256 was `5cb026879e9833304b0d8aaf16730f2d121a564c5fead8ab21005d9dd6ad269d`. This run uses integer calculations alone. The 0thernes development fork and earlier standalone Eshkol period-59 experiment have separate identities. [Pinned upstream language](https://github.com/tsotchke/eshkol/tree/690b8453253b030e7abb307d2d93c65e0664e486)
- **Tensorcore.** The [C++ adapter](seams_tensor.cpp) forms a \(56\times756\) incidence matrix of the left halves of candidate triples and a \(756\times56\) incidence matrix of the right halves. It called the unmodified `tc_avx2_gemm_f32` kernel from donor commit `553823c7c56807f70ef3f628e491ba307df43b7d`. Each matrix entry is zero or one. Each intermediate exact sum is an integer bounded by 756, within binary32's exact integer range. The resulting matrix independently matched every Eshkol cell. This exercised the x86 AVX2/FMA CPU backend. The linked kernel's Git blob is `6952ad28fa08670f282e7430da013bad3a6c6361`. [Pinned kernel](https://github.com/tsotchke/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/lib/ops/gemm_cpu_avx2.cpp)
- **Deletion costs.** A separate [standard-library verifier](verify.py) reconstructs the occupied triples, compares every native matrix entry, then computes an exact minimum hitting set. It chooses any remaining edge, branches on deleting each of its three vertices, and memoizes the resulting sets of surviving edges. Every cover must meet the chosen edge, and deletions cannot introduce an arithmetic progression. This proves the deletion optimum for every tested pair. The two native donors independently verify the triple counts; the deletion histogram comes from this separate exhaustive algorithm.

The two native outputs have LF-normalized SHA-256 `c29925c4641eb16eece02f12fc7a3f3047b7f5149d2485c771c38f4ad57b5a32`. The LF-normalized summary digest is `5a83eeac6c60519fdc14391cb052ce3846bef7bdd85d7a930a74bf25901698da`. All input bits and indexing conventions are specified above. Historical priority is unverified.

## Replay

From the atlas root, `python -B lab/astra_donor_replay/verify.py` rechecks all matrix entries and deletion histograms. The two native donor builds were also replayed together using the local reviewed development launcher and exact source pins. The command requires Windows PowerShell Core, a working Eshkol CPU build, and a C++17 GCC compiler on an AVX2/FMA machine. It builds the tensorcore adapter in a temporary directory, checks the donor revisions and compares all three calculations.

~~~powershell
& 'C:/Users/Alexa/AppData/Local/Programs/Python/Python312/python.exe' -B lab/astra_donor_replay/replay_native.py `
    --eshkol-source 'Z:/Tools/eshkol/upstream-source' `
    --eshkol-launcher 'Z:/Tools/eshkol/_review_20261126/upstream/run-development.ps1' `
    --tensorcore-source 'Z:/[Vibe Coded (AI)]/(Tsotchke)/mirrors/tensorcore'
~~~
