# Order-64 Abelian 4-AP-Free Closure (`11 / 11` Complete — Dual Lean 4 + CaDiCaL LRAT Suite)

This lab independently cross-validates the final three abelian groups of order 64 (`P1 Proposition 5.21`):

- $\alpha_4(\mathbb{Z}_{64}) = 24$ (`78` canonical $\mathbb{Z}_{32}$ even-coset orbits)
- $\alpha_4(\mathbb{Z}_8 \times \mathbb{Z}_8) = 28$ (`88` canonical $\mathbb{Z}_4 \times \mathbb{Z}_8$ even-coset orbits)
- $\alpha_4(\mathbb{Z}_4 \times \mathbb{Z}_{16}) = 26$ (`176` canonical $\mathbb{Z}_4 \times \mathbb{Z}_8$ even-coset orbits + `z2x16_no_7_7` structural parity obstruction)

Together with the 8 previously closed order-64 abelian groups (`Z_2^6 = 64`, `Z_2^4 × Z_4 = 48`, `Z_2^3 × Z_8 = 40`, `Z_2^2 × Z_4^2 = 40`, `Z_2^2 × Z_16 = 32`, `Z_4^3 = 36`, `Z_2 × Z_4 × Z_8 = 32`, `Z_2 × Z_32 = 26`), this completes **all 11 / 11** finite abelian groups of order 64 (all 11 partitions of 6).

## Dual Independent Verification Architecture

1. **Track A — Pure-Kernel Zero-Mathlib Lean 4.35.0 (`lean/Order64AbelianComplete.lean`):**
   - `gen_order64_lean.rs` generates compact dynamic clique-cover refutation trees (`24,319` total branches across `342` canonical orbits) into `lean/Order64Data{Z64, Z8xZ8, Z4xZ16}.lean`.
   - `lean/Order64Verify{Z64, Z8xZ8, Z4xZ16A, Z4xZ16B}.lean` check every single orbit and tree via pure-kernel `by decide` (zero `sorry`, zero `native_decide`, zero custom axioms).
   - `lean/Order64AbelianComplete.lean` proves `exact_Z64`, `exact_Z8xZ8`, `z2x16_no_7_7`, `exact_Z4xZ16`, `all_eleven_order64_abelian_exact`, and 4 negative controls (`[propext, Classical.choice, Quot.sound]` only).

2. **Track B — Independent CaDiCaL 2.1.2 SAT + Standalone Rust LRAT Verifier (`verify_order64_suite.py` + `lrat_verify.rs`):**
   - Generates independent DIMACS CNF formulas directly from group arithmetic and Sinz (2005) sequential cardinality counters (sharing zero code with the clique-cover engine).
   - Solves and independently checks **345 / 345 UNSAT ASCII LRAT proofs** (`464,086` total LRAT clause additions, `0` RAT steps — 100% pure RUP!) via `CaDiCaL 2.1.2 --lrat --no-binary` and our zero-dependency Rust strict RUP+complete-RAT verifier (`lrat_verify.rs`):
     - 3 zero-symmetry-breaking monolithic base proofs: `z2x16_no_7_7` (`2,214` adds), `z32_gt13` (`116,113` adds), `z4x8_gt16` (`25,302` adds).
     - All `78` `Z_64` orbit cubes (`71,219` adds), `88` `Z_8 × Z_8` orbit cubes (`84,733` adds), and `176` `Z_4 × Z_16` orbit cubes (`164,505` adds).
   - Independently verifies all three optimal lower-bound witnesses (`0x400268ed401728ed`, `0xecec44b3cea80019`, `0xd8d48cc51c1084cd`).
   - Runs **3 live negative tamper controls** against `lrat_verify.rs` (truncated empty clause, dropped RUP hint, nonexistent clause ID) — all 3 rejected with nonzero exit code.

## Reproduction

```powershell
$py = "C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe"
& $py -u lab\order64_lrat\verify_order64_suite.py
```

Compiles `lrat_verify.rs` in an ephemeral temp directory (leaving no stray `.exe`/`.pdb` artifacts), regenerates and verifies all 345 LRAT proofs + 3 witnesses + 3 tamper controls in ~10 seconds, and writes cryptographic SHA-256 digests to `lab/order64_lrat/results.json`.
