# Bounded-Difference $D$-Flow Frontier (`lab/zig_dflow_frontier/`)

Native multi-language verification suite for the bounded-difference $D$-flow frontier,
paired directly with zero-Mathlib Lean 4.35.0 formalizations
[`lean/GeneralCompression.lean`](../../lean/GeneralCompression.lean) and
[`lean/HigherCutoffsFrontier.lean`](../../lean/HigherCutoffsFrontier.lean).

## Architecture & Independent Dual-Language Cross-Verification

| Component | Language / Toolchain | Role |
|---|---|---|
| [`dflow_packed16.zig`](dflow_packed16.zig) | Zig 0.17.1 + x86_64 inline `tzcntq` | 16-byte single-`u128` open-addressed hash table implementing exact `(recent_{(k-2)D}, blocked_D)` compressed potential closure |
| [`verify_dflow.rs`](verify_dflow.rs) | Safe Rust 1.94.1 (`#![forbid(unsafe_code)]`, zero crates) | Completely independent verifier (SplitMix64 hashing, safe bitops) cross-checking all witnesses, Roth escapes, tamper controls, and 127,664,576 compressed potential edges |
| [`rust_cross_verify_receipt.txt`](rust_cross_verify_receipt.txt) | Verbatim log | Bit-for-bit match receipt (`states`, `visits`, `max_surplus`, `verified_edges`) |
| [`verify_six_kernels_chain.py`](verify_six_kernels_chain.py) | Python 3.12 + Lean 4.35.0 6-kernel suite | Runs `lean`, `leanchecker`, `leanchecker-paranoid`, `leanexport` → `con-leche`, `con-ron`, `nanoda_bin`, plus live `NegativeTamperTest` |

## Verified Frontier Results (Bit-for-Bit Zig + Safe Rust Match)

| Target | Status | Certified Bound / Exact Density | Compressed States | Verified Edges | Max Surplus | Lean Witness & Escape |
|---|---|---|---|---|---|---|
| $\beta_6(7)$ | **Exact (NEW)** | **$28/41 \approx 0.6829268$** ($41 f_{6,7}(n) \le 28n + 174$) | 100,139 | 110,887 | 174 | `word123` ($84/123$, `first_ap = 8`, beats Wave 10's $17/25$ by $3/1025$) |
| $\beta_6(8)$ | **Exact (NEW)** | **$277/412 \approx 0.6723301$** ($412 f_{6,8}(n) \le 277n + 1862$) | 691,626 | 785,693 | 1,862 | `word412` ($277/412$, `first_ap = 9`, beats $121/180$ by $1/9270$) |
| $\beta_6(9)$ | **Exact (NEW)** | **$75/112 \approx 0.6696429$** ($112 f_{6,9}(n) \le 75n + 514$) | 708,137 | 774,971 | 514 | `word112` ($75/112$, `first_ap = 10`, beats $2/3$ by $1/336$) |
| $\beta_6(10)$ | **Exact (NEW)** | **$17/26 \approx 0.6538462$** ($26 f_{6,10}(n) \le 17n + 131$) | 25,877,634 | 29,620,165 | 131 | `word26` ($17/26$, `first_ap = 11`) |
| $\beta_6(11)$ | **Sharp Bracket (NEW)** | **$[13/20, 15/23]$** ($23 f_{6,11}(n) \le 15n + 119$, width $1/460$) | 14,417,469 | 15,433,246 | 119 | `word60` ($39/60 = 13/20$, `first_ap = 12`, beats $9/14$ by $1/140$) |
| `Five25` ($\beta_5(25)$) | Independent cross-check | $23 f_{5,25}(n) \le 14n + 156$ ($\le 14/23$) | 36,960,473 | 37,293,872 | 156 | Independent DP check alongside sharper Lean `Cutoff5_25` ($\le 3/5$) |
| `Triple52` ($\beta_3(52)$) | Independent cross-check | $9 f_{3,52}(n) \le 2n + 62$ ($\le 2/9$) | 42,843,103 | 43,646,342 | 62 | Independent DP check alongside sharper Lean `Cutoff52Plateau` ($= 14/65$) |

**Total independently cross-verified potential transitions**: `127,664,576` edges (exact match across Zig and Safe Rust).

### Honest Verification Boundary

- **Kernel-checked in Lean 4.35.0** (`lean/GeneralCompression.lean`, `lean/HigherCutoffsFrontier.lean`):
  1. Uniform lossless compression soundness `step_compress_all_k`, `legal_iff_not_blocked_all_k`, `compressed_potential_sound_all_k` for ALL $k \ge 3, D \ge 1$.
  2. All five periodic lower-bound witnesses (`word123`, `word412`, `word112`, `word26`, `word60`), their `CutoffFree` admissibility, explicit step-$(D+1)$ Roth-escape progressions, and `CutoffDensity.IsDensity` transfer theorems.
- **Computer-assisted (dual independent Zig + Safe Rust verification)**:
  The finite compressed potential graphs ($10^5$ to $4.3 \times 10^7$ states) verifying the upper potential closure inequalities; negative tamper controls (`27/40` at $D=7$, `121/180` at $D=8$, `2/3` at $D=9$, and single-bit witness corruption) are verified rejected by both engines.

## Reproduction

```powershell
# 1. Zig fast self-check (witnesses + k=6 D=7..9 exact + negative controls)
C:/tools/zig/zig.exe build-exe dflow_packed16.zig -O ReleaseFast "-mcpu=native" "-femit-bin=dflow_packed16.exe"
.\dflow_packed16.exe --fast

# 2. Safe Rust independent cross-verifier (0 warnings, #![forbid(unsafe_code)])
& "$env:USERPROFILE\.cargo\bin\rustc.exe" -O -D warnings -C target-cpu=native verify_dflow.rs -o verify_dflow.exe
.\verify_dflow.exe --fast   # seconds (witnesses + k=6 D=7..9 + tamper controls)
.\verify_dflow.exe          # full 127,664,576-edge bit-for-bit cross-verification (~3 min, ~2 GB RAM)
```
