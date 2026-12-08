# Erdős #142 Frontier Dossier (`0thernes/erdos-142-frontier-dossier`)

[![CI](https://img.shields.io/github/actions/workflow/status/0thernes/erdos-142-frontier-dossier/ci.yml?branch=main&label=CI%20%28Lean%2BRust%2BPython%2BWin%29)](https://github.com/0thernes/erdos-142-frontier-dossier/actions)
[![Lean 4.35.0](https://img.shields.io/badge/Lean%204.35.0-132%2F132%20theorems%20%28zero%20Mathlib%29-2a9d8f)](lean/VerifyAxioms.lean)
[![License](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-1b4965)](LICENSE)
[![Status](https://img.shields.io/badge/Project%20Status-Active%20%28Erd%C5%91s%20%23142%20OPEN%29-e9c46a)](LIMITATIONS.md)
[![SWH](https://img.shields.io/badge/Software%20Heritage-Archived-blue)](https://archive.softwareheritage.org/api/1/origin/save/2719852/)

Zero-Mathlib Lean 4.35.0 formalizations (**`132` audited theorems** across `24` modules, `lake build --wfail` + `leanchecker`-verified, **`51/132` completely free of `Classical.choice`**, `0` forbidden axioms, with Waves 1–8 `67/67` and Waves 10–11 chained modules additionally 5-independent-kernel certified), **6-family Verified-LRAT SAT proof suite** (`110/110` CaDiCaL proofs + zero-dependency pure-Python RUP/RAT checker + `6/6` `SB38` negative-control tamper rejections), tri-verified `#![forbid(unsafe_code)]` Rust 1.94.1, GCC 16 C++20/OpenMP/BMI2 ASM & Zig 0.17 `ReleaseSafe` bounded-difference density certificates ($k=3..6$ through **$D=84$**), **14/14 zero-float $\mathrm{SA}_{R2}$ certificates** ($N=16..19$ & $N=26..40$ down to `94,340,413/200,000,000 = 0.471702065`), gap-free double-verified $N=1..100$ top-tail log-concavity map + **bit-for-bit double-verified 4th failure at $N=104$** (C++20/OpenMP RTL vs. Zig `ReleaseSafe` LTR), Tsotchke 27-repository bridge (compiled `eshkol` Elsholtz–Roth 2026 AD, native 16-qubit `libquantumsim.dll`, QGTL/MBL, pre-registered 480-trial Intel `RDSEED` + Moonlab vs. PRNG null study, SpinNN RBM), multi-format White Paper **`v2.1.0`** (`.md`, Tectonic-clean AMS-LaTeX `.tex`, `.html`, `.pdf`), and exhaustive forensic audits for **Erdős Problem #142** (\$10,000 open prize: prove an asymptotic formula for $r_k(N)$).

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub handle `0thernes`)  
**Maintenance Status:** Active (`repostatus.org/badges/latest/active`) · Standalone research repository (`v2.1.0`) · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand conjectures retired)  
**Standards:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

## Standalone Multi-Format White Paper (`paper/`)

- **[`paper/NEON4_ERDOS142_WHITE_PAPER.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER.pdf)** — Multi-format publication PDF (`v2.1.0`, Waves 1–11 + Tsotchke 27-Repo Bridge + **132-theorem Zero-Mathlib Lean** + **110-proof Verified-LRAT SAT** + tri-verified D-flow certificates + 14 zero-float `SA_R2` certificates + full errata closure) with all **6** embedded figures, `raw LaTeX leaks=0`, `0` base64 hits, and **132 verbatim `#print axioms` lines**.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER.md`](paper/NEON4_ERDOS142_WHITE_PAPER.md)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.html`](paper/NEON4_ERDOS142_WHITE_PAPER.html)** — Canonical Markdown and offline self-contained HTML.
- **[`paper/NEON4_ERDOS142_WHITE_PAPER_AMS.pdf`](paper/NEON4_ERDOS142_WHITE_PAPER_AMS.pdf)** & **[`paper/NEON4_ERDOS142_WHITE_PAPER.tex`](paper/NEON4_ERDOS142_WHITE_PAPER.tex)** — Compiled Tectonic AMS-LaTeX (`amsart`) journal preprint PDF (`0` errors, `0` overfull hboxes, MSC 2020, proof mechanisms, Statement-Fidelity table & 19-entry bibliography).

---

## Headline Verified Results (`v2.1.0`, Waves 1–11)

- **Wave 11 Unified Seal (`v2.1.0`): `132`-Theorem Zero-Mathlib Lean Closure (`24` Modules, `51/132` Zero `Classical.choice`), Tri-Verified D-Flow Certificates Through `D = 84`, `14/14` `SA_R2` Certificates Through `N = 40`, & Exotic-Toolchain Null Study (`C50`–`C64`):**
  - **`K6RothEscape.lean` (`9` newly audited theorems, `C62`):** Self-contained zero-Mathlib Lean 4.35.0 closure of the complete exact 6-term bounded-difference ladder $\beta_6(1)=5/6$, $\beta_6(2..4)=4/5$, **$\beta_6(5)=11/15$** (`1,343`-state closed BST + period-30 Roth escape `22/30`), **$\beta_6(6)=5/7$** (`3,424`-state closed BST + cyclic period-7), unconditional all-period globally 6-AP-free cyclic ceiling $\max_{P \ge 6} |A|/P = 5/7$, exact higher-$k$ Roth-escape margin **`11/15 - 5/7 = 2/105`** (`k6_d5_roth_escape`), plus kernel verification of the CaDiCaL-discovered `k=6, D=7` period-50 escape `34/50 = 17/25 > 2/3` (`resK6D7_has_step8_ap` strictly `[propext, Quot.sound]`).
  - **Tri-Verified Compressed Binary D-Flow Certificates Through `D = 84` (`C57`, `C63`):** `#![forbid(unsafe_code)]` Rust verifier (`rust/verify_dflow_cert.rs`, live in CI), Zig 0.17 `ReleaseSafe` verifier (`tsotchke-bridge/verify_dflow_cert.zig`), and C++20/OpenMP/BMI2 ASM solver (`dflow_checkpoint_omp_asm.cpp`) independently verify all four compressed binary certificates archived right in `tsotchke-bridge/results/`: `cutoff52_k3_14_65.ap3` ($\beta_3(52..64)=14/65$, `+466`, `208.6M` transitions), `cutoff65_k3_14_69.ap3w` ($\beta_3(65..68)=14/69$, `+530`, `3.788B` transitions), `cutoff69_k3_1_5.ap3w` ($\beta_3(69..84)=1/5$, `+39`, `5.878B` transitions), and `cutoff27_k4_2_5.ap4` ($\beta_4(27..34)=2/5$, `+32`, `2.365B` transitions), paired with `5/9 <= beta_5(25..26) <= 3/5` and exact $\beta_6(7..10)$ + $13/20 \le \beta_6(11) \le 15/23$ (`C58`).
  - **`14/14` Zero-Float `SA_R2` Dual Certificates Through `N = 40` + Asymptotic `Q6`/`Q7` Closure (`C59`, `C63`):** `lab/verify_sa_round2_certs.py --require-below-half` verifies all 14 zero-float integer certificates (`N=16..19` and `N=26..40`, tightening finite-$N$ rational duals to **`SA_R2(40)/40 <= 94,340,413/200,000,000 = 0.471702065`**), complementing the companion atlas's zero-gap 2D Følner closure of `Q6` ($\lim_{N\to\infty} U_{\mathrm{full}}(N)/N = 6/13$ in `SA2ExactLimit.lean`) and all-round linear Sherali–Adams barrier $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$ (`Q7` linear half + Erratum `E34`; Lasserre/SDP `Q7` remains open).
  - **`HeisenbergH5.lean` (`6` theorems, Closes `Q13`, `C50`):** Self-contained zero-Mathlib Lean 4.35.0 closure of **$\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$** (`h5_iff_ag35`, `witnessAG42_is_3cap`, `witnessH5_42_valid`, 155-plane `+606 > 0` `ag35_max_le_42`, `h5_exact_42`).
  - **`Order64Abelian.lean`, `Exponent4GroupBound.lean`, `Z4RankObstruction.lean`, `Extraspecial3APEscape.lean`, & `ErdosSelfridgeKAP.lean` (`18` theorems, `C51`–`C56`):** Exact $\mathbb{Z}_2$-doubling law (`[propext, Quot.sound]`) + 5 exact order-64 abelian capacities (`64, 48, 40, 40, 32`); universal exponent-4 abelian bound **$2|S| \le |G| + |G[2]|$** closing $\alpha_4(\mathbb{Z}_4^3)=36$ in zero search; **infinite-dimensional sharp $\mathbb{Z}_4^n$ dichotomy** $\alpha_4(\mathbb{Z}_4^n) \le 2^{n-1}(2^n+1)$ with equality **iff** $n \in \{1,2,3\}$ and strict drop $\forall n \ge 4$ (`120 <= alpha_4(Z_4^4) <= 135`); universal extraspecial 2-group half-density escape ($\alpha_3(E_d^{\pm}) \ge |G|/2$, $\forall d \ge 1$) + order-16 non-abelian $k=3$/$k=4$ sign-flip; and general $k$-AP Erdős–Selfridge potential theorem (`[propext, Quot.sound]`), underpinning complete 4-AP Maker–Breaker classification (`13`/`17`) and unconditional $M_{\mathrm{MF}}(5) \le 28$.
  - **Gap-Free Multi-Language Top-Tail Log-Concavity Through $N=100$ + Bit-for-Bit Double-Verified 4th Failure at $N=104$ (`C60`):** Clean-room Zig 0.17 `ReleaseSafe` (ascending LTR `u128`) matches GCC 16 OpenMP (descending RTL) bit-for-bit across `N=87..100` (`PASS`) AND at the unique-extremizer palindromic crystal **$N=104$** ($r_3(104)=28$, `(76618, 268, 1)`, $268^2 = 71{,}824 < 76{,}618$, ratio **`0.937430`**, `FAIL_TOP`).
  - **Compiled Eshkol Elsholtz–Roth 2026 AD, Native C11 Moonlab `k=3..6` QGTL, & 480-Trial Controlled Intel `RDSEED` + Moonlab Null Study (`C61`, `C64`):** Native LLVM-compiled Eshkol exact AD across 8 Behrend-family landmarks (residuals $\le 2.05\times 10^{-16}$); native 16-qubit `libquantumsim.dll` (`max_diag_err <= 2.22e-16`) mapping orthogonal $d_{\mathrm{FS}}=\pi/2$ phase jumps across $k=3..6$; and pre-registered 480-trial RCT (`7.68M` SA steps, `18.65M` hardware `RDSEED` retries) yielding **`NULL_HELD_NO_ENTROPY_ADVANTAGE`** on both `[0, 64)` 3-AP (`KW p = 0.1631`) and `AG(3,5)` 4-AP (`KW p = 0.3763`).
- **Wave 9 (`v1.6.0`): `SaturationAsymptotics.lean` (`T5.17`/`E21`), `LratSoundness.lean` (6 live CaDiCaL replays + zero-TCB $W(2;3)\le 9$), `RothEscape.lean` (`P5.7`, `cap_3(Z_13..Z_19)`, higher-$k$ escapes), & `110/110` 6-Family Verified-LRAT SAT Suite (`C46`–`C49`):**
  - `110/110` CaDiCaL 2.1.2 UNSAT + SAT proofs across all 6 families (`64` dual-encoder $r_3..r_6$ up to `r_3(47), r_4(32), r_5(36), r_6(34)`, `17` saturation, `14` cyclic `A304884`, `2` van der Waerden, `4` finite-field/Heisenberg, `9` bounded-diff $f_{k,D}(n)$) + `6/6` `SB38` tamper controls (`sat/test_sat_lrat.py` `10/10` PASS).
- **Waves 7–8 (`v1.5.0`): 5-Kernel Lean (`T5.11` exact PSD onset $N=15$, `T5.10` dual, `INF1` totalizer soundness, `HigherCutoffs`), Exact $\beta_5(7..24)=16/25$, $\beta_6(5)=11/15$ (hidden period-30 Roth escape), $\beta_6(6)=5/7$, & `G7` Blindspots (`C41`–`C46`).**
- **Waves 5–6 (`v1.3.0`–`v1.4.0`): Exact $\beta_4(1..21)$ + two hidden $k=4$ Roth escapes ($27/56$, $33/70$), pure-linear $\mathrm{SA}_{R2}$ half-barrier break ($N \ge 17$, `< 0.480613` at $N=19$), compiled Eshkol AD, native `libquantumsim.dll`, QGTL/MBL GOE chaos, & pure-C SpinNN RBM (`C31`–`C40`).**
- **Waves 1–4 (`v1.0.0`–`v1.2.0`): Dual-certified $\beta_3(19..26)=8/27$ (`14.27M` states), Universal State Identity $|V(k,D)|=I_k((k-1)D)$, Opposite Erdős #142 ($k=3$ $\Theta(\sqrt{N})$ & $k=4$ $[N^{1/2}, N^{\log_5 3}]$), Three-Tier Polytope/SDP Blindness (`SoSBarrier.lean`), Exact Positional Games (Avoider–Enforcer & Waiter–Client), Formalization Audits & `Erdos142Patched.lean` Refutation, and Wave 4 External Transcript Forensic Audit (`12` errors + `12` zero-`Classical.choice` theorems on 10 unstudied variants) (`C01`–`C30`).**

---

## Visual Frontier

![Wave 11 Unified Frontier Chain: D=84 Plateau, SA_R2 N=40 Corridor, Q9 N=104 Resurgence & 480-Trial RDSEED Null Study](lab/figures/neon4_wave10_frontier_chain.png)

Additional figures in `lab/figures/`:
- [`neon4_wave4_transcript_audit_25.png`](lab/figures/neon4_wave4_transcript_audit_25.png) — Wave 4 forensic audit & exact computation of 10 unstudied variants.
- [`neon4_wave3_sat4_games_sa2.png`](lab/figures/neon4_wave3_sat4_games_sa2.png) — Exact monotone $s_4(1..44)$, three-tier $\mathrm{SA}_2^{\mathrm{full}}/\mathrm{SoS}_2$ blindness, positional $k$-AP games, and 848-file audit.
- [`neon4_wave2_beta19_entropy_sat.png`](lab/figures/neon4_wave2_beta19_entropy_sat.png) — Extended $\beta_k(D)$ plateau to $D=26$, exact entropy $I_3(1..52)$, and exact $s_3(1..65)$ $\Theta(\sqrt{N})$ sandwich.
- [`neon4_opposite_and_spinglass.png`](lab/figures/neon4_opposite_and_spinglass.png) — Opposite saturation, spin-glass crystal/glass breathing & Overlap Gap Property, spatial inversion, and spectral inversion.
- [`neon4_leeyang_games_horizon.png`](lab/figures/neon4_leeyang_games_horizon.png) — Complex Lee-Yang zeros of $Z_N(z)$, Sprague-Grundy Nimbers $\mathcal{G}_3(1..21)$, exact integer Behrend Horizon, and certified Affine-$L$-Cut LP hierarchy.

---

## Repository Map

- `paper/` — Standalone multi-format White Paper **`v2.1.0`** (`NEON4_ERDOS142_WHITE_PAPER.md`, Tectonic-clean AMS-LaTeX `.tex`, `.html`, `.pdf`, `render_paper.py`, and errata notes).
- `lean/` — Zero-Mathlib Lean 4.35.0 library (`Neon4Erdos142`: **`132` audited theorems across `24` modules**, `0 sorry`, `0` custom axioms, **`51/132` zero-`Classical.choice`**, `lake build --wfail` + `leanchecker` verified, plus `NegativeTamperTest.lean`).
- `sat/` — **6-family Verified-LRAT SAT proof suite** (`110/110` CaDiCaL proofs, pure-Python `lrat_checker.py`, compact `.cnf`/`.lrat` certificates, SHA-256 receipts, and `test_sat_lrat.py` with `6/6` `SB38` negative-control tamper tests).
- `rust/` — Zero-`unsafe` Rust 1.94.1 engines (`beta_exact.rs`, `verify_beta_independent.rs`, `verify_dflow_cert.rs`, `entropy_sat.rs`, `wave3_sat4_games.rs`, `wave4_transcript_probes.rs`).
- `tsotchke-bridge/` — GCC 16 C++20/OpenMP/BMI2 ASM solvers & Zig 0.17 `ReleaseSafe` verifiers (`cutoff52`/`65`/`69`/`27` compressed binary certificates, `N=58..104` double-verified exact top-tail log-concavity, `G7` blindspots), 5-kernel Lean audit receipts, compiled Eshkol Elsholtz–Roth 2026 AD, native `libquantumsim.dll` (`k=3..6` QGTL), 480-trial Intel `RDSEED` + Moonlab RCT, and pure-C SpinNN RBM.
- `lab/` — Exact Python probes, `SA_R2` zero-float certificate verifier (`14/14` certificates `N=16..19` & `N=26..40`), differential verifier (`verify_all_probes.py`), Lean generators (`gen_k6_roth_escape_lean.py`, `gen_sa2_lean_certs.py`, `hunt_roth_escapes_sat.py`), JSON/JSONL certificates (`lab/results/`), and **6** visually verified figures (`lab/figures/`).
- `upstream-proposal/` — Targeted specification patch & audit proposal for `google-deepmind/formal-conjectures` (`142.lean`).
- `docs/NEON4_SEAT_REPORT.md` — Official Neon 4 seat report (`N01`–`N38`) for `0thernes/erdos-142-atlas`.
- `WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`, `WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`, `NEON4_MASTER_DOSSIER.md`, `AUDIT_LEDGER_R7.md`, `CLAIMS.md`, `CHECKSUMS.sha256`, `repo.yaml`.

---

## Usage & Examples

Run individual verification engines or reproduce the entire repository end-to-end with `just`:

```bash
# Full clean-clone reproduction (Lean 4.35.0 + Safe Rust + SAT/LRAT + Python + SHA-256)
just reproduce

# Run Build Standard v1.2.0 & Playbook v1.3 self-audit + Math Prose/LaTeX linter
python3 scripts/audit_build_standard.py
python3 scripts/lint_math_prose.py

# Verify all 14 exact rational SA_R2 certificates (N=16..19 & N=26..40) strictly below 1/2
python3 -B lab/verify_sa_round2_certs.py --require-below-half

# Run property-based, metamorphic & mutation-killing combinatorial checks
python3 -B -m unittest lab/test_property_metamorphic_mutation.py -v
```

See [REPLICATION.md](REPLICATION.md), [docs/glossary.md](docs/glossary.md), [LIMITATIONS.md](LIMITATIONS.md), [ERRATA.md](ERRATA.md), [PREREGISTRATION.md](PREREGISTRATION.md), [docs/reviews/red-team-10-pass-review.md](docs/reviews/red-team-10-pass-review.md), [docs/STATEMENT_FIDELITY.md](docs/STATEMENT_FIDELITY.md), [docs/LITERATURE_SEARCH_LOG.md](docs/LITERATURE_SEARCH_LOG.md), [docs/LEGAL_AND_EXPORT_SCREEN.md](docs/LEGAL_AND_EXPORT_SCREEN.md), and [docs/BUILD_STANDARD_AUDIT.md](docs/BUILD_STANDARD_AUDIT.md) for complete documentation.

## Clean-Clone Quickstart

```bash
# 1. Verify all 132 Lean 4.35.0 theorems (24 modules) + independent leanchecker + negative tamper test
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker Neon4Erdos142
! lake env lean NegativeTamperTest.lean   # MUST fail (exit 1)
cd ..

# 2. Replay all compact Verified-LRAT SAT certificates + 6 SB38 negative-control tamper tests (< 0.1s)
python3 -B -m unittest discover -s sat -p "test_*.py" -v

# 3. Compile & run independent zero-unsafe Rust verifiers (incl. D-flow cutoff52 208.6M transitions), tamper checks & Wave 3–4 engines
rustc -C opt-level=3 rust/verify_beta_independent.rs -o rust/verify_beta_independent
./rust/verify_beta_independent 4 7 6 11 00010110111
./rust/verify_beta_independent 4 7 1 2 NONE --expect-fail
rustc --edition=2021 -C opt-level=3 rust/verify_dflow_cert.rs -o rust/verify_dflow_cert
./rust/verify_dflow_cert tsotchke-bridge/results/cutoff52_k3_14_65.ap3
rustc -C opt-level=3 rust/entropy_sat.rs -o rust/entropy_sat
./rust/entropy_sat sat 1 16
rustc -C opt-level=3 rust/wave3_sat4_games.rs -o rust/wave3_sat4_games
./rust/wave3_sat4_games sat4 1 25
./rust/wave3_sat4_games mb 4 16 17
./rust/wave3_sat4_games ae 3 5 8
./rust/wave3_sat4_games wc 3 7 8
rustc -C opt-level=3 rust/wave4_transcript_probes.rs -o rust/wave4_transcript_probes
./rust/wave4_transcript_probes kb 1 25
./rust/wave4_transcript_probes xor 1 31
./rust/wave4_transcript_probes syndetic 1 25

# 4. Run Python differential & 14-cert SA_R2 (N=16..40) verifiers + SHA-256 manifest audit
python3 lab/verify_all_probes.py
python3 lab/verify_sa_round2_certs.py --require-below-half
sha256sum -c CHECKSUMS.sha256
```

---

## Honest Boundaries & AI-Use Disclosure

- Erdős Problem #142 remains **OPEN**. No claim of a proof or asymptotic formula for $r_k(N)$ is made.
- Exact integer/rational certificates and Lean 4.35.0 kernel theorems (`132/132`, `0` forbidden axioms) are deterministic and exact; float64 quantities (complex zeros of $Z_N(z)$, $C_V$, DFT bias, Gowers norms, AD/ED/DLL metrics, and `R^2` curve fits) are explicitly labeled `numerical_approximation`.
- Produced interactively with **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, handle `0thernes`) using live local Lean/Rust/Zig/C++/Eshkol/Python execution. Not peer reviewed.
