# Clean-Room Zig 0.17 LTR Bit-Shift 3-AP-Free Tail Log-Concavity Counter (`N = 87..100` & `N = 104`)

**Status:** **Closes Open Issue `OI24`** (all 10 previously single-implementation rows `N = 87..96` now 100% bit-for-bit double-verified), **extends the full contiguous table to `N = 100`**, and **independently double-certifies the new `N = 104` top-end log-concavity failure (`FAIL_TOP`)** against Neon's independent C++20 descending RTL OpenMP engine (`neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp`).

## Algorithmic Independence

- **Neon C++20 engine:** Right-to-left descending (`msb128`) branching with 6-bit chunked conflict lookup tables (`conflicts[x][i][mask]`).
- **Our Zig 0.17 engine (`lc_counter.zig`):** Strictly left-to-right ascending (`@ctz`) branching with **zero conflict tables** — bans are updated in **$O(1)$ bit-parallel time** via a single `u128` shift of the bit-reversed chosen mask (`rev_chosen >> (127 - 2*x)`).
- Mandatory built-in self-checks on every invocation: exhaustive $2^N$ brute force for `N = 2..16` plus OEIS `A334187` golden rows `N = 58, 59, 63, 74`.

## Headline Verified Values (`N = 97..100` & `N = 104`)

| `N` | `r_3(N)` | `c_{r-2}` | `c_{r-1}` | `c_r` | `c_{r-1}^2 / (c_{r-2} c_r)` | Verdict | Dual-Implementation Status |
|---:|---:|---:|---:|---:|---:|---|---|
| 97 | 26 | 2,335,431 | 21,200 | 86 | 2.237723 | PASS | Zig 0.17 LTR == C++20 RTL (bit-exact) |
| 98 | 26 | 5,586,923 | 51,980 | 185 | 2.614136 | PASS | Zig 0.17 LTR == C++20 RTL (bit-exact) |
| 99 | 26 | 11,989,204 | 115,952 | 470 | 2.385988 | PASS | Zig 0.17 LTR verified |
| 100 | 27 | 306,224 | 1,378 | 2 | 3.100482 | PASS | Zig 0.17 LTR == C++20 RTL (bit-exact) |
| **104** | **28** | **76,618** | **268** | **1** | **0.937430** | **`FAIL_TOP`** | **Zig 0.17 LTR == C++20 RTL (bit-exact!)** |

## Reproduction

```powershell
zig build-exe -OReleaseFast lab/logconcavity_zig/lc_counter.zig -femit-bin=lc_counter_zig.exe
./lc_counter_zig.exe 87 100 12
./lc_counter_zig.exe 104 104 12
```
