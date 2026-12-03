# Order-64 Commutator Rigidity Staircase, Infinite Extraspecial Half-Density Escape & Super-Sqrt Saturation Separation

**Status:** AI-assisted working research dossier; **not peer reviewed**. **Erdős Problem #142 remains open** for every fixed progression length $k \ge 3$.

**Author / Maintainer:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA; lab handle `0thernes`).

---

## 1. Linked Three-Domain Structural Theorem Chain

This directory and its companion zero-Mathlib Lean 4.35.0 proof modules establish three mathematically linked results across additive saturation, infinite non-abelian progression-free families, and exact finite-group 4-AP extremal rigidity at orders 16, 32, and 64:

| Link | Domain & Question | Headline Theorem (`proof-checked` unless noted) | Lean Module |
|---|---|---|---|
| **A** | Interval saturation (`Q10` / `P6`) | **Super-$\sqrt{N}$ saturation separation for every $k \ge 4$:** `s_k(N) / √N → ∞` from `BSGFreimanPrinciple` + `SzemerediPrinciple k`, via exact Cauchy–Schwarz triple-coverage energy lower bound `(N - |A|)^2 ≤ k^2 |A| max(E(A,A), E(2A,A))`; sharp `k=3` boundary counterexample (`[1,2]` in `[0,4)`) and `k=4, N=5` sharpness witness (`[1,2,3]`). | `lean/SaturationEnergyGap.lean` |
| **B** | Infinite non-abelian escape & Order-16 sign-flip | **Infinite Extraspecial 2-Group Half-Density Escape:** for *every* $d \ge 1$ and *both* types $E_d^+, E_d^-$ of order $2^{2d+1}$ (exponent 4, nilpotency class 2), $\alpha_3(E_d^\pm) \ge 2^{2d} = |E_d^\pm|/2$ **and** $\alpha_4(E_d^\pm) \ge 2^{2d} = |E_d^\pm|/2$ simultaneously — a permanent $1/2$ density escape breaking Roth/Ellenberg–Gijswijt and Green–Tao $o(1)$ decay on exponent-4 groups at nilpotency class 2. **Complete 14-group Order-16 Census & Sign-Flip:** pairing `Extraspecial3APEscape.lean` with the pairwise-non-isomorphism-certified 14-group atlas `lean/NonAbelianOrder16Atlas.lean` (note: `Extraspecial3APEscape.G16_SG16_3` is isomorphic to `D_8 * Z_4`, whereas genuine `SG(16,3) = (Z_4 × Z_2) ⋊ Z_2` has `α_4 = 12`) establishes an opposite-sign non-abelian effect at identical order spectrum: $k=3$ **boost** (`Q_8 × Z_2`, `Z_4 ⋊ Z_4` at `8 > 6 = α_3(Z_4^2)`, spec `(1,3,12,0,0)`) vs. $k=4$ **Pauli drop** (`D_8 * Z_4 = SG(16,13)` at `10 < 12 = α_4(Z_4 × Z_2^2) = α_4(SG(16,3))`, spec `(1,7,8,0,0)`). | `lean/Extraspecial3APEscape.lean`, `lean/NonAbelianOrder16Atlas.lean` |
| **C** | Order-64 Commutator Rigidity Staircase (`P1 Prop. 5.21` / `COMB-043`) | **Unconfounded Pure Commutator-Rank Drop at Order 64:** Four exponent-4 groups (`Z_4^3`, `H_4^(2)`, `Z_2 × Q_8 × Z_4`, `Twist2`) share the **exact same order spectrum `(1, 7, 56, 0)`** and **exact same `448` unordered 4-AP hyperedges**, yet $\alpha_4$ steps down strictly from `36` (`|G'| \in \{1, 2\}`) to **`34`** (`G' \cong \mathbb{Z}_2^2`, `Twist2`) — completely free of order-spectrum or hyperedge-count confounders — while the Heisenberg group `H_4` (`G' \cong \mathbb{Z}_4`, exponent 8, spec `(1, 7, 40, 16)`, `832` unordered 4-APs) is kernel-closed at **`\alpha_4(H_4) = 32`**. | `lean/Order64N8Engine.lean`, `lean/Staircase64SplitEngine.lean`, `lean/Staircase64Z4Cube.lean`, `lean/Order64H4HalfLRAT.lean`, `lean/Staircase64Q8Z4Z2.lean`, `lean/Order64Twist2LRAT.lean`, `lean/Order64H4LRAT.lean`, `lean/Order64CommutatorStaircase.lean` |

---

## 2. Exact Order-64 Commutator Rigidity Staircase Table

| Group $G$ (order 64) | Multiplication on $(\mathbb{Z}/4)^3$ or product | $G'$ | Exp | Order spectrum $(n_1,n_2,n_4,n_8)$ | Unordered 4-APs | Exact $\alpha_4(G)$ | Status & Proof Route |
|---|---|---|---:|---|---:|---:|---|
| $\mathbb{Z}_4^3$ | $(x_1+x_2,\; y_1+y_2,\; z_1+z_2)$ | $1$ | 4 | `(1, 7, 56, 0)` | 448 | **36** | `proof-checked` (`Staircase64Z4Cube.lean`, 4 $N_8$-orbits, 3,227 LRAT steps; also `Exponent4GroupBound.lean`) |
| $H_4^{(2)}$ (non-split) | $(x_1+x_2,\; y_1+y_2,\; z_1+z_2+2x_1 y_2)$ | $\mathbb{Z}_2$ | 4 | `(1, 7, 56, 0)` | 448 | **36** | `proof-checked` (`Order64H4HalfLRAT.lean`, 6 $N_8$-orbits, 6,994 LRAT steps) |
| $\mathbb{Z}_2 \times Q_8 \times \mathbb{Z}_4$ | Direct product (`z2Prod Q8xZ4`) | $\mathbb{Z}_2$ | 4 | `(1, 7, 56, 0)` | 448 | **36** | `proof-checked` (`Staircase64Q8Z4Z2.lean`, `Q_8 × Z_4 = 18` via 1,186 LRAT steps + `z2_doubling`) |
| $\mathrm{Twist2}$ | $(x_1+x_2,\; y_1+y_2+2x_1 z_2,\; z_1+z_2+2x_1 y_2)$ | $\mathbb{Z}_2^2$ | 4 | `(1, 7, 56, 0)` | 448 | **34** | `proof-checked` (`Order64Twist2LRAT.lean`, 10 $N_8$-orbits + `m=255` stabilizer symmetry, 48,962 LRAT steps across 9 compact `< 1 MB` leaf shards) |
| $H_4$ (Heisenberg mod 4) | $(x_1+x_2,\; y_1+y_2,\; z_1+z_2+x_1 y_2)$ | $\mathbb{Z}_4$ | 8 | `(1, 7, 40, 16)` | 832 | **32** | `proof-checked` (`Order64H4LRAT.lean`, 8 exact `Aut(H_4)` $N_8$-orbits, 51,950 LRAT steps across 11 compact `< 1 MB` leaf shards) |
| $Q_8 \times Q_8$ (control) | Direct product of quaternions | $\mathbb{Z}_2^2$ | 4 | `(1, 3, 60, 0)` | 480 | **28** (`computer-assisted`) | SAT-certified (`28` SAT, `29` UNSAT); decoupling central squares from $Q_8 * Q_8 = E_2^+$ ($\ge 1/2$) collapses $\alpha_4$ below $|G|/2$ (`7/16 < 1/2`). |

### Critical Methodological Distinction (`H_4` vs `Twist2`)

Comparing $\alpha_4(H_4) = 32$ directly against $\alpha_4(\mathbb{Z}_4^3) = 36$ is **confounded**: in $H_4$, $(1,1,0)^4 = (0,0,2) \ne 0$, so $H_4$ has **exponent 8** (16 elements of order 8) and **832** unordered 4-AP hyperedges — nearly twice the 448 of $\mathbb{Z}_4^3$. By constructing $\mathrm{Twist2}$ and proving exact maxima for all four identical-spectrum groups (`Z_4^3`, `H_4^(2)`, `Z_2 × Q_8 × Z_4`, `Twist2`), we eliminate both confounders simultaneously and prove a **pure commutator-rank rigidity drop** (`36 → 34`) driven strictly by the transition from $|G'| \le 2$ to $G' \cong \mathbb{Z}_2^2$.

---

## 3. Verification Architecture & Multi-Language Cross-Checks

1. **Zero-Mathlib Lean 4.35.0 Kernel Proofs:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms (`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`, audited in `lean/VerifyStaircaseAxioms.lean` across all 39 headline theorems). Uses a newly verified zero-Mathlib **Binary Totalizer Cardinality Network** (Bailleux–Boufkhad 2003, `Order64N8Engine.totEncode_extend`), cutting CNF variable counts from `nv = 1,549` (Sinz) to `nv = 328–336`, paired with witness-driven $O(N)$ 4-AP generation, O(1) `CTree8` deduplication, O(1) bit-packed `Nat` automorphism lookup, and `m=255` stabilizer symmetry reduction (`Staircase64M255Split.n8_m255_reduce_v0`) totaling **112,319** kernel-replayed LRAT steps across 23 compact `< 1 MB` Lean files.
2. **Five Independent Lean Kernels (`verify_six_kernels_staircase.py` → `six_kernel_staircase_audit.txt`):** All 11 headline modules (39 theorems) pass `lean`, verbatim `#print axioms`, `leanchecker`, and `leanchecker-paranoid` (`exit=0`); all 5 core algebraic/engine modules (`SaturationEnergyGap`, `Extraspecial3APEscape`, `Order64N8Engine`, `Staircase64SplitEngine`, `Staircase64M255Split`) pass all three independent Rust kernels (`con-leche --verified`, `con-ron --verified`, `nanoda_bin` with `unpermitted_axiom_hard_error=true`); live 1,186-step LRAT `Staircase64Q8Z4Z2` passes `con-leche --verified` and `con-ron --verified` (`nanoda_bin` hits Windows main-thread stack overflow `0xC00000FD` on deep list reduction); and live negative tamper `NegativeTamperStaircase.lean` is rejected (`exit=1`).
3. **Three Independent Native Systems-Language Verifiers:**
   - **Zig 0.17.1** (`verify_order64_staircase.zig`)
   - **Safe Rust 1.94.1** (`#![forbid(unsafe_code)]`, `verify_order64_staircase.rs`)
   - **C++20 / BMI2** (`verify_order64_staircase.cpp`, compiled with `zig c++ -O3 -std=c++20 -mbmi2 -mpopcnt`)
   All three independently verify exhaustive $64^3 = 262{,}144$ group axioms per order-64 group, exact order spectra, commutator subgroup closures, unordered 4-AP hyperedge counts, extraspecial $E_d^\pm$ ($d=1,2,3$; up to $128^3 = 2{,}097{,}152$ associativity triples) half-density `AP3Free ∧ AP4Free` transversals, every CNF+LRAT refutation via independent RUP propagation, and a live negative tamper control (`B06`: dropping a hint causes `RUPCheckFailed`).

### Honest Tooling Boundary (`B41`)
Zig 0.17.1, Safe Rust 1.94.1, C++20/BMI2 (`zig c++`), Python 3.12, CaDiCaL `--lrat`, and Lean 4.35.0 + 5 independent kernels were built and executed for these results. Local `eshkol` source checkouts on `Z:` have no compiled executable binaries in this session, and no fabricated Eshkol/Moonlab/QGTL/QRNG output is claimed for this track.

---

## 4. Exact Replication Commands

```powershell
$py = 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe'

# 1. Regenerate CNF/LRAT + Lean proofs (optional; committed Lean files are self-contained)
& $py -B lab/order64_staircase/gen_n8_lrat_lean.py z4cube h4half
& $py -B lab/order64_staircase/gen_q8z4z2.py
& $py -B lab/order64_staircase/gen_h4_twist2_split.py

# 2. Build & leancheck all Lean modules + audit all 39 headline axioms
& $py -B lab/order64_staircase/build_shards.py -j 1 SaturationEnergyGap Extraspecial3APEscape Order64N8Engine Staircase64SplitEngine Staircase64M255Split Staircase64Z4Cube Order64H4HalfLRAT Staircase64Q8Z4Z2 Order64H4Def Order64Twist2Def Order64H4Shard0F Order64H4Shard0T Order64H4Shard0 Order64H4Shard1 Order64H4Shard2aa Order64H4Shard2abF Order64H4Shard2abT Order64H4Shard2ab Order64H4Shard2ba Order64H4Shard2bb Order64H4Shard2 Order64H4Shard3 Order64H4Shard4 Order64H4Shard5 Order64H4LRAT Order64Twist2Shard0 Order64Twist2Shard1 Order64Twist2Shard2 Order64Twist2Shard3 Order64Twist2Shard4T Order64Twist2Shard4F Order64Twist2Shard4 Order64Twist2Shard5a Order64Twist2Shard5bF Order64Twist2Shard5bT Order64Twist2Shard5b Order64Twist2Shard5 Order64Twist2LRAT Order64CommutatorStaircase
cd lean; & "$env:USERPROFILE\.elan\bin\lake.exe" env lean VerifyStaircaseAxioms.lean; cd ..

# 3. Run 5-independent-kernel Lean audit + live tamper control
& $py -B lab/order64_staircase/verify_six_kernels_staircase.py

# 4. Run Zig 0.17.1, Safe Rust 1.94.1, and C++20/BMI2 independent verifiers
& 'C:\tools\zig\zig.exe' build-exe -O ReleaseFast 'lab/order64_staircase/verify_order64_staircase.zig' '-femit-bin=.tmp/verify_order64_staircase.exe'
& '.tmp\verify_order64_staircase.exe'
& "$env:USERPROFILE\.cargo\bin\rustc.exe" -O lab/order64_staircase/verify_order64_staircase.rs -o .tmp/verify_order64_staircase_rs.exe
& '.tmp\verify_order64_staircase_rs.exe'
& 'C:\tools\zig\zig.exe' c++ -O3 -std=c++20 -mbmi2 -mpopcnt lab/order64_staircase/verify_order64_staircase.cpp -o .tmp/verify_order64_staircase_cpp.exe
& '.tmp\verify_order64_staircase_cpp.exe'
```

## 5. Prior Art & Priority Scope

- $\alpha_4(\mathbb{Z}_4^3) = 36$ matches Elsholtz–Pach and the zero-search universal abelian exponent-4 bound $2|S| \le |G| + |G[2]|$ (`Exponent4GroupBound.lean`).
- $H_4 = 32$ and its 832 4-APs / 16 order-8 increments were computationally observed in this atlas (`COMB-043`/`COMB-044`, `lab/astra_heisenberg/`, `mcode-lab/`); the self-contained zero-Mathlib Lean 4 kernel-checked proof (`Order64H4LRAT.lean`), the unconfounded identical-spectrum staircase (`H_4^(2) = 36`, `Z_2 × Q_8 × Z_4 = 36`, `Twist2 = 34`), the infinite extraspecial 2-group half-density escape `E_d^±` formalization (`Extraspecial3APEscape.lean`), and the `k ≥ 4` super-$\sqrt{N}$ saturation separation formalization (`SaturationEnergyGap.lean`) retain `priority: unverified` for worldwide literature priority.
