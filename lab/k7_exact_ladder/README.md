# World-First `k = 7` Bounded-Difference Density Ladder (`lab/k7_exact_ladder/`)

Dual-language independent verification suite for the previously unexplored $k = 7$ bounded-difference ladder $\beta_7(1..48)$, paired with zero-Mathlib Lean 4.35.0 formalization [`lean/CutoffK7ExactLadder.lean`](../../lean/CutoffK7ExactLadder.lean).

## Verified Results (Bit-for-Bit Zig 0.17.1 + Safe Rust 1.94.1 Match)

| Target | Status | Certified Bound / Exact Density | Compressed States | Visits | Max Surplus | Verified Edges | Lean Witness & Escape |
|---|---|---|---|---|---|---|---|
| $\beta_7(1..6)$ | **Exact (NEW)** | **$6/7 \approx 0.8571429$** ($7 f_{7,D}(n) \le 6n + 6$) | 6 | 6 | 6 | 5 | Universal prime theorem `beta_p_exact_all_primes` (`first_ap = 7`) |
| $\beta_7(7)$ | **Exact (NEW)** | **$37/49 \approx 0.7551020$** ($49 f_{7,7}(n) \le 37n + 247$) | 120,875 | 127,080 | 247 | 125,631 | `mask49_k7` (`37/49`, `first_ap = 8` Roth escape, beats Cantor `36/49` by `+1/49`) |
| $\beta_7(8)$ | **Sharp Bracket (NEW)** | **$[36/49, 31/42]$** ($42 f_{7,8}(n) \le 31n + 241$, width $1/294$) | 21,382,876 | 34,182,867 | 241 | 25,168,805 | `cantor2Word 7` (`36/49`, `first_ap = 49`) |
| $\beta_7(9..48)$ | **Exact 40-Cutoff Plateau (NEW)** | **$36/49 \approx 0.7346939$** ($49 f_{7,9}(n) \le 36n + 288$) | 5,243,761 | 7,215,653 | 288 | 5,689,173 | `prime_sq_cantor_lower_all_primes` + `k7_D9_to_D48_exact_36_49_transfer` |

- **Total bit-for-bit cross-verified compressed transitions**: `30,983,614` edges (`k7_dual_verify_receipt.txt`, `ZIG_EXIT=0`, `RUST_EXIT=0`).
- **3 Negative Tamper Controls (ALL rejected by both engines)**:
  1. $D = 7$ at $36/49$ fails closure (`STATE_CAP`, confirming $\beta_7(7) > 36/49$).
  2. $D = 9$ at $5/7$ fails closure (`STATE_CAP`, confirming $\beta_7(9) > 5/7$).
  3. Flipping bit 5 of `mask49_k7` creates an immediate step-1 7-AP (`valid=false`, `first_ap=1`; also kernel-checked in `k7_D7_tamper_rejected`).

## Reproduction

```powershell
# 1. Zig 0.17.1 (x86_64 inline tzcntq, -OReleaseFast, output binary to temp dir)
C:/tools/zig/zig.exe build-exe k7_ladder_zig.zig -O ReleaseFast "-mcpu=native" "-femit-bin=$env:TEMP\k7_ladder_zig.exe"
& "$env:TEMP\k7_ladder_zig.exe"

# 2. Safe Rust 1.94.1 (#![forbid(unsafe_code)], zero crates, -O -D warnings)
& "$env:USERPROFILE\.cargo\bin\rustc.exe" -O -D warnings -C target-cpu=native verify_k7_rust.rs -o "$env:TEMP\verify_k7_rust.exe"
& "$env:TEMP\verify_k7_rust.exe"
```
