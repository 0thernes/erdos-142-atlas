# Affine–Følner Chain: Multi-Language Verification & Certificate Suite

Independent multi-language verification suite accompanying the Lean 4.35.0 formalizations and AMS-LaTeX monograph (`papers/affine-folner-chain/`) for the **Affine–Følner Chain** in the Erdős #142 Atlas.

## Verified Components

| Language / Tool | Entry Point | What It Verifies | Status |
|---|---|---|---|
| **Lean 4.35.0** (zero Mathlib, zero `sorry`, zero `native_decide`) | `lean/SA2ExactLimit.lean`, `SAHierarchyExact.lean`, `ErdosSelfridgeKAP.lean`, `MakerBreakerKAPMaster.lean`, `RookFolnerSA.lean`, `NonAbelianInfiniteAP4.lean`, `Order64_Z8xZ8_LRAT.lean` | 15 kernel-checked modules (`leanchecker` EXIT=0, standard axioms only) | `proof-checked` |
| **Safe Rust 1.94.1** (`#![forbid(unsafe_code)]`, zero crates) | `rust_verifier/src/main.rs` | Q6 `6/13`, `W=19`/`W=37`, Rook Law + Transpose Duality (`72` pairs), `SA_2(H_4)=21/34`, `SA_2(H_5)=52/73`, `SA_3(H_3)≤8/19`, all 4 `k=4` MB DAGs (`12,268` nodes), all 12 LRAT proofs (`76,090` steps), `D_64=26`, `Q_64=24`, `Z_8^2=28`, + **5 negative tamper controls** | `verified` (`0.167s`) |
| **Zig 0.17.0** (`-OReleaseSafe`, zero heap alloc) | `zig_verifier/verify.zig` | Rook Law + Transpose Duality (`72` pairs), `SA_2(H_4)=21/34` (`cost=134`), `SA_2(H_5)=52/73` (`cost=4230`), `SA_3(H_3)≤8/19` (`cost=124`), exhaustive `D_8, Q_8, D_16, Q_16`, witnesses `D_64=26, Q_64=24, Z_8^2=28`, + **2 negative tamper controls** | `verified` |
| **C++20 / OpenMP / BMI2 / POPCNT** | `mb_kap_solver.cpp`, `mb_k5_omp.cpp` | Exact `M_MF(5) = 28` and tightened **`M_BF(5) ≤ 36`** (`N=36` BF => Maker, `1,431,820,887` nodes, `116.32s`) | `computer-assisted` |
| **Compiled Eshkol v1.3.6-evolve** (LLVM native) | `verify_rook_folner.esk` → `eshkol_rook_folner_receipt.txt` | Exact recursive Rook-board combinatorics + higher-order AD (`peak_gain_m_star = 1.575284`, confirming `k=3` unique integer maximum of Round-2 gain) | `verified` |
| **WSL `lrat-check`** | `certs/order64/{z8x8,q64_z32_anti}/*.{cnf,lrat}` | Independent C LRAT checker on all 12 certificates (`76,090` steps) | `verified` |
| **Python 3.12** | `test_suite.py` → `verification_manifest.json` | Schema, sorry-free audit, and SHA-256 cryptographic digest manifest across all 55 artifacts | `verified` |

## Reproduction

```powershell
# Python regression + SHA-256 manifest
& "C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe" test_suite.py

# Safe Rust verifier (using scratch target dir to keep repo clean)
cd rust_verifier
$env:CARGO_TARGET_DIR = "$env:TEMP\affine_folner_rust_target"
cargo run --release -- ..\certs

# Zig 0.17.0 ReleaseSafe verifier
zig build-exe -OReleaseSafe "-femit-bin=$env:TEMP\zig_verify.exe" zig_verifier\verify.zig
& "$env:TEMP\zig_verify.exe"
```

- **A24 archive note:** `certs/order64/q64_z32_anti/z32_anti_ge12.lrat` (`8.67 MB`) is stored losslessly compressed as `z32_anti_ge12.lrat.xz` (`≤ 5 MiB` Build Standard A24); decompress via `xz -dk certs/order64/q64_z32_anti/z32_anti_ge12.lrat.xz` before running the Rust verifier.
