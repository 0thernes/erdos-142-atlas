# Frontier-Chain Open Subproblem Closures (`lab/neon_frontier_chain/`)

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA (`0thernes` research lab).  
**License:** Apache-2.0 (OEIS data inputs `A003002`, `A334187` retain CC BY-SA 4.0).  
**Status:** Erdős Problem #142 remains **OPEN**. Every result below is a finite, positional-game, bounded-difference, affine-geometry, or LP-hierarchy theorem with explicit epistemic labels (`proof-checked`, `computer-assisted`) and dual-implementation verification. Not human peer-reviewed; AI-assisted.

## Linked Frontier Breakthroughs

| Link | Open Problem | Headline Result | Label | Independent Verification Chain |
|---|---|---|---|---|
| **1** | **Q14 (`k=5` Maker–Breaker)** | **Exact Maker-First threshold $M_{\mathrm{MF}}(5) = 28$** (Breaker wins on $[27]$, Maker wins on $[28]$) + **Breaker-First bracket $31 \le M_{\mathrm{BF}}(5) \le 37$** | `proof-checked` ($M_{\mathrm{MF}}(5) \le 28$) / `computer-assisted` (exact $28$, BF $[31,37]$) | Zero-Mathlib Lean 4.35.0 (`lean/MakerBreaker5AP*.lean`: 10,202 internal canonical DAG nodes + 52,285 inline 2-move fork certificates proving $\forall N \ge 28,\,\mathrm{MakerWins5}\,N\,\mathrm{true}\,0\,0$ + 2 tamper controls) + C++20 (`mb_es_solver_v2.cpp`, `mb_k5_dag_and_bf.cpp`) + independent Rust 1.94.1 (`mb_verify_rust.rs`) + standalone Python DAG verifier (`verify_mb5_dag.py`) |
| **2** | **Q9 & OI24 (Log-Concavity)** | **First new top-coefficient log-concavity failure above $N=74$:** at **$N = 104$** ($r_3(104)=28$), $c_{26}=76{,}618$, $c_{27}=268$, $c_{28}=1$, $268^2 = 71{,}824 < 76{,}618 \cdot 1$ (ratio $0.937430$, `FAIL_TOP`); plus exact 3-way match across $N=87\dots 100$ | `computer-assisted` | Independent Rust 1.94.1 `u128` bit-reversal counter (`logconcavity_rust.rs`: `54.972s`) + independent Zig 0.17.1 LTR bitshift counter (`lab/logconcavity_zig/lc_counter.zig`: `57.518s`), exact digit-for-digit match on all rows $87\dots 100$ and $104$ |
| **3** | **6-Term Roth-Escape Cascade** | **3-consecutive-cutoff hidden Roth-escape cascade** for $k=6$: $\beta_6(7) = 28/41$ ($P=123$), **$\beta_6(8) = 277/412$ (record $P=412$, $2.33\times$ Raff–Zeilberger $P=177$)**, $\beta_6(9) = 75/112$ ($P=112$), plus $\sup_{P \ge 8} \operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$ via $3 f_{6,10}(n) \le 2n + 14$ | `proof-checked` (lower bounds + $P\in\{8,9,10\}$ + all-$P\ge 8$ bridge) / `computer-assisted` (upper bounds) | Constructive Lean 4.35.0 (`lean/RothEscapeCascade.lean`, `[propext, Quot.sound]` only!) + C++20 gap-jump Bellman-Ford (`beta_k6_and_d52.cpp`, `beta_k6_d10_d11.cpp`) + orthogonal Zig 0.17.1 1-bit fixed-point DP (`verify_cutoffs.zig`, 4 exact proofs + 4 tamper rejections) |
| **4** | **P1 Thm 5.13 & E34 (`SA_2`)** | Independent binary-trie Lean 4.35.0 closure of **P1 Theorem 5.13** (`SA2FullCerts.thm_5_13_unconditional`, all 12 dual certificates $N \in \{10,12,17\dots 26\}$ + 3 live tamper controls) & universal fixed-level barrier $\mathrm{SA}_t(H_k(N)) \ge \frac{k-1}{t+k}N$ | `proof-checked` | Zero-Mathlib Lean 4.35.0 (`lean/SheraliAdamsUniversal.lean`, `lean/SA2FullCertEngine.lean`, `lean/SA2CertDataA..D.lean`, `lean/SA2FullCerts.lean`) — 6-kernel verified |
| **5** | **Q13 (`H_5` Affine 3-Cap)** | Independent self-contained closure of $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ (resolving Edel–Landjev 2010 $[42, 44]$) with sharper 155-plane bound $+660 > 186$ for all $|C| \ge 42$ | `proof-checked` (bijection, 42-cap, 155-plane bound, bridge) / `computer-assisted` (pencil exhaustion) | Zero-Mathlib Lean 4.35.0 (`lean/H5AffineCap.lean`) + C++20 $\{0,1,2\}$ pencil solver (`h5_pencil_solver_v2.cpp`) + independent Rust 1.94.1 `u128` $\{0,2,4\}$ 775-line verifier (`h5_verify_rust.rs`) |

## Reproduction Commands

All compiled `.exe`/`.pdb` binaries are excluded from version control (Build Standard A24). Rebuild from source as follows:

```powershell
# 1. Six-kernel Lean 4.35.0 verification (lean, leanchecker, leanexport -> con-leche, con-ron, nanoda_bin)
python lab/neon_frontier_chain/run_6kernel_audit.py

# 2. Standalone Python verification + tamper checks for k=5, N=28 Maker strategy DAG
python lab/neon_frontier_chain/verify_mb5_dag.py

# 3. Independent Rust Q14 verifier (k=4 baseline, k=5 MF exact threshold 28, k=5 BF bracket [31,37])
rustc -O lab/neon_frontier_chain/mb_verify_rust.rs -o mb_verify_rust.exe
.\mb_verify_rust.exe
.\mb_verify_rust.exe 5 30 BF 1 300000000
.\mb_verify_rust.exe 5 37 BF 1 300000000

# 4. Independent Zig 0.17.1 1-bit fixed-point DP for k=6 D=7,8,9,10 + 4 tamper controls
zig build-exe lab/neon_frontier_chain/verify_cutoffs.zig -O ReleaseFast
.\verify_cutoffs.exe

# 5. Independent Rust u128 bit-reversal log-concavity counter (N=87..100 and new failure N=104)
rustc -O -C target-cpu=native lab/neon_frontier_chain/logconcavity_rust.rs -o logconcavity_rust.exe
.\logconcavity_rust.exe 104
```
