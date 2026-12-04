# Affine–Følner Chain: Multi-Language Verification & Certificate Suite

Independent multi-language verification suite accompanying the Lean 4.35.0 formalizations and Edition 2.0 AMS-LaTeX monograph (`papers/affine-folner-chain/`) for the **Affine–Følner Chain** in the Erdős #142 Atlas (`v0.19.6+`, Edition 7.6+). Every tracked artifact complies strictly with Build Standard v1.2.0 **A24** (`< 5 MiB` per file); the `71,304`-step `z32_anti_ge12` LRAT certificate is stored as `z32_anti_ge12.lrat.xz` (`1.95 MiB`).

## Verified Components

| Language / Tool | Entry Point | What It Verifies | Status |
|---|---|---|---|
| **Lean 4.35.0** (zero Mathlib, zero `sorry`, zero `native_decide`) | `lean/SA2ExactLimit.lean`, `SAHierarchyExact.lean`, `ErdosSelfridgeKAP.lean`, `MakerBreakerKAPMaster.lean`, `RookFolnerSA.lean`, `NonAbelianInfiniteAP4.lean`, `Order64_Z8xZ8_LRAT.lean` | 15 kernel-checked modules (`leanchecker` EXIT 0, standard axioms only, 3/3 live kernel tamper controls rejected) | `proof-checked` |
| **Safe Rust 1.94.1** (`#![forbid(unsafe_code)]`, zero crates) | `rust_verifier/src/main.rs` | Q6 `6/13`, `W=19`/`W=37`, Rook Law + Transpose Duality (`72` pairs), `SA_2(H_4)=21/34`, `SA_2(H_5)=52/73`, `SA_3(H_3)≤8/19`, all 4 `k=4` MB DAGs (`12,268` nodes), all 12 LRAT proofs (`76,090` steps via portable `.lrat.xz` decompression), `D_64=26`, `Q_64=24`, `Z_8^2=28`, + **5 negative tamper controls** | `verified` (`0.474s`) |
| **Zig 0.17.0** (`-OReleaseSafe`, zero heap alloc) | `zig_verifier/verify.zig` | Rook Law + Transpose Duality (`72` pairs), `SA_2(H_4)=21/34` (`cost=134`), `SA_2(H_5)=52/73` (`cost=4230`), `SA_3(H_3)≤8/19` (`cost=124`), exhaustive `D_8, Q_8, D_16, Q_16`, witnesses `D_64=26, Q_64=24, Z_8^2=28`, + **2 negative tamper controls** | `verified` |
| **C++20 / OpenMP / BMI2 / POPCNT** | `mb_kap_solver.cpp`, `mb_k5_omp.cpp` | Exact `M_MF(5) = 28` and tightened **`M_BF(5) ≤ 36`** (`N=36` BF Maker win across all 18 symmetry openings, `1,431,820,887` nodes, `116.32s`) | `computer-assisted` |
| **Compiled Eshkol v1.3.6-evolve** (LLVM native) | `verify_rook_folner.esk` → `eshkol_rook_folner_receipt.txt` | Exact recursive Rook-board combinatorics + higher-order AD (`peak_gain_m_star = 1.575284`, confirming `k=3` unique integer maximum of Round-2 gain) | `verified` |
| **WSL `lrat-check`** | `certs/order64/{z8x8,q64_z32_anti}/*.cnf` + `.lrat` / `.lrat.xz` | Independent C LRAT checker on all 12 certificates (`76,090` steps) | `verified` |
| **Python 3.12** | `test_suite.py` → `verification_manifest.json` | Schema, word-boundary `sorry`-free audit, and SHA-256 cryptographic digest manifest across all 60 tracked artifacts | `verified` |

## Reproduction

```powershell
# Python regression & SHA-256 manifest
& "C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe" test_suite.py

# Safe Rust verifier (using scratch target dir to keep repo clean)
cd rust_verifier
$env:CARGO_TARGET_DIR = "$env:TEMP\affine_folner_rust_target"
cargo run --release -- ..\certs

# Zig 0.17.0 ReleaseSafe verifier
zig build-exe -OReleaseSafe "-femit-bin=$env:TEMP\zig_verify.exe" zig_verifier\verify.zig
& "$env:TEMP\zig_verify.exe"

# C++20 / OpenMP / BMI2 solver (build to temp dir to keep repo binary-free)
g++ -O3 -std=c++20 -fopenmp -mbmi2 -mpopcnt -static mb_k5_omp.cpp -o "$env:TEMP\mb_k5_omp.exe"
& "$env:TEMP\mb_k5_omp.exe" 36 bf
```
