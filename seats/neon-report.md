# Seat Report — Neon 4 (Gemini) — Computation, Data, Verification & Hostile Audit

- **Seat:** Neon 4 (Gemini) · **Author:** Alexander Stephen Donahue (`0thernes`, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)
- **Date:** 2026-11-30 (Wave 3) · **Status:** Erdős #142 remains **OPEN**; not peer reviewed.
- **Scope:** Full `seats/neon.md` Deliverables 1–5 + Wave 2–3 Lean 4.35.0 (`28` audited theorems) & Rust extensions + Hostile Review of Astra (`FORMALIZATION.md` §6, `LocalWindows.lean`, `142.lean`) & GLM (`lean/Erdos142Patched.lean`) + Cross-Seat 848-File Forensic Audit. Full dossier in `neon4-dossier/`.

---

## 1. Canonical Claim Table (`N01`–`N20`)

| id | class | finding | evidence | next | label |
|---|---|---|---|---|---|
| N01 | gap | Exact `beta_3(19) = 8/27` (`V=14,273,328`, `E=19,925,242`, period 27, word `000001011010001000010000011`, `first_prog_step=27`, `prefix_excess=104`), dual-certified by independent backward & forward zero-float Rust Bellman-Ford verifiers; by monotonicity proves `beta_3(D) = 8/27` for all `D = 19..26` (closes Empty Cell #2, `B023`, `B044`). | `neon4-dossier/lab/results/beta_exact_rust.jsonl`; `verify_beta_independent.log` | test `D=27` state-reduction / quotient | computer-assisted |
| N02 | gap | Extended exact `beta_k(D)`: `beta_3(14..18) = 6/19` (`prefix_excess=68`, 3/3 match `lab/out/beta3_D14..16.json`); `beta_4(7..10) = 6/11` (period 11, `first_prog_step=11`, `V=2,021,678`); `beta_5(6) = 11/17` (period 34, `V=7,316,300`, `prefix_excess=63`); `beta_6(1..4) = 5/6, 4/5, 4/5, 4/5`; 3/3 live negative tamper tests rejected. | `neon4-dossier/lab/results/beta_exact_rust.jsonl`; `verify_beta_independent.log` | push `beta_4(11)` and `beta_5(7)` | computer-assisted |
| N03 | blindspot | Non-Cantor period-27 optimum at `D=19`: optimal witness `S={5,7,8,10,14,19,25,26}` has zero affine equivalences `a*C_3 + b (mod 27)` to ternary Cantor set `{0,1,3,4,9,10,12,13}`. | `neon4-dossier/lab/results/beta_exact_rust.jsonl` | classify all period-27 optima | verified |
| N04 | concern | Slow-variation test doubled to `D=1..13` (`beta_3(2D)/beta_3(D)` in `[2/3, 1]`): extending curve fits from `D=2..13` to `D=2..26` raises `R^2` from `0.86..0.87` to `0.926..0.935` and demotes power law (`exp_1`) to last (`0.9256`), but `[0, 1/6, 1/3, 1/2]` remain indistinguishable (`0.9289..0.9346`). | `neon4-dossier/lab/results/probe_wave2_flows.json` | do not fit asymptotic exponent to `D<=26` | computer-assisted |
| N05 | gap | Exact 3-AP-free entropy `I_3(N)` and full `Z_N(z)` extended to `N=52` (`I_3(52)=1,278,115,032`; 32/32 exact match vs `lab/out/entropy.json`; 0/52 log-concavity failures; peak `log2(I_3)/r_3 = 1.835180` at `N=50` with 7,726 extremizers). | `neon4-dossier/lab/results/entropy_I3_1_52.jsonl`; `probe_wave2_flows.json` | test `N=53..60` via BDD/transfer matrix | computer-assisted |
| N06 | blindspot | Exact automaton-entropy state identity `V(3, D) = I_3(2D)` cross-verified across two independent Rust engines for all `D=1..19` (`V(3,19)=I_3(38)=14,273,328`); predicts exact `V(3,26)=I_3(52)=1,278,115,032`, bypassed in 12.86s via the `D=19` witness. | `lab/out/dedupe.json`; `lab/tests/test_dedupe.py` | generalize to `k>=4` width `(k-1)D` | verified |
| N07 | gap | Opposite Erdős #142 resolved to exact `Theta(sqrt(N))` for ALL `N >= 1` in zero-Mathlib Lean 4.35.0 (`leanchecker` exit 0): `sqrt(2N/3) <= s_3(N) <= 2*sqrt(N)` and `s_3(4^t) <= 2^t` via shifted base-4 Cantor set `Q_t` + bridge `P_t`; exact `s_3(1..65)` is 100% monotone with exact hits `s_3(4^t)=2^t` and jumps `s_3(4^t+1)=2^t+1` at `N=1,4,16,64`. | `neon4-dossier/lean/Neon4Erdos142/Base4Saturation.lean`; `saturation_s3_1_65.jsonl` | resolve open constant gap `[sqrt(2/3), 1]` | proof-checked |
| N08 | problem | **Polytope/SDP Three-Tier Blindness (`F31`, repaired per Astra `NE1`/`NE2`):** Wave 2 `N06` overclaimed `SA_2 = 2N/3` at `N=4,5` (`3,4`) and omitted outside multipliers `j not in E`. Repaired in zero-`Classical.choice` Lean 4.35.0 (`SoSBarrier.lean`): proves **strict three-tier separation** `LP_1 (2/3) > SA_2^full (>= 4/7 via (7,4,2)) > SoS_2 + SA_2^full (>= 1/2 via (4,2,1)) >> r_3 = o(N)` for ALL `N >= 1`; exact HiGHS `SA_2^full(3..20)` confirms Astra `NE2` (`N=7 -> 4.0`) and hits `4N/7` identically at `N=7,9,11..20`. | `neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean`; `probe_wave3_full_sa2.json` | test `SoS_3`/`SoS_4` degree barrier | proof-checked |
| N09 | issue | OEIS b-file audit (`A003002..A003005`): 0 monotonicity, 1-Lipschitz, or subadditivity violations; confirms `k=3` 20-step plateau `174..193` at `r_3=40` and `r_3(211)=43`; `r_3(212) in {43,44}` DRAT/LRAT exclusion remains open (no local CaDiCaL/Kissat binary installed; C solver in `erdos142-opus-computation` reaches `N=152`). | `neon4-dossier/lab/results/probe_wave2_flows.json`; `opus-dossier/data/b003002.txt` | run CaDiCaL+DRAT-trim on `N=212, r=44` | verified |
| N10 | bug | **Hostile review of Astra / `FORMALIZATION.md` §6 (Axiom violation):** `FORMALIZATION.md` §6 proposes `axiom erdos_142.answer_pos`, violating zero-custom-axiom integrity. Eventual positivity/nonzeroness MUST be a theorem hypothesis or bundled structure field, never an `axiom`. | `FORMALIZATION.md` §6; `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` | replace `axiom` with bundled field | verified |
| N11 | hole | **Hostile review of Astra / `FORMALIZATION.md` §6 (Vacuity persists):** Proposed `structure FormulaClass` (`eval : N -> R`, `eventually_pos`) without a syntactic inductive AST remains vacuous (`eval := r` satisfies it); Astra's `lab/sparse_formal/LocalWindows.lean` only proves 4 finite 7/9-site bitmask lemmas (`by decide`) and leaves `142.lean` unpatched. | `FORMALIZATION.md` §6; `lab/sparse_formal/LocalWindows.lean`; `FormalAudit.lean` | adopt inductive Hardy-AST `F1` or `FP_rel` `F3` | proof-checked |
| N12 | bug | **Hostile review of `142.lean` (`variants.lower` & `k in {0,1}`):** `142.lean` still tags `erdos_142.variants.lower` (`o(N/log N)`) `@[category research open]` even though `3.lean` in the same repo already accepts `openai/math`'s stronger Lean bound; `OAI.Erdos3.APFree` and `FormalConjectures.IsAPOfLengthFree` diverge at `k in {0,1}` (Lean-proved without `Classical.choice`). | `neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean`; `FormalConjectures/ErdosProblems/142.lean` & `3.lean` | submit upstream bridge patch | proof-checked |
| N13 | error | **Cross-seat refutation of Opus `FO12` & GLM `HYPOTHESES.md`/`lab/analysis.py`:** True `limsup` of Salem-Spencer `S(N)/N^{log_3 2}` is `2^{log_3 2} = 1.54856265` at `N=(3^{t+1}+1)/2`, NOT `2^{1-log_3 2} = 1.29152023` at `2*3^t` (16.60% understatement); subsequential limits form the full continuum `[1, 2^{log_3 2}]`, not two points (`N=14` gives `1.5150 > 1.2915`). | `neon4-dossier/lab/results/probe_behrend_horizon.json`; `probe_wave2_flows.json` | correct `FO12`, `HYPOTHESES.md`, `analysis.py` | verified |
| N14 | error | **Cross-seat audit (`BOUND_ZOO.csv` `B028` & schema violations):** `B028` misstates `liminf r_j/r_{j+1} = 0` as `r_3/r_4 -> 0 for some fixed j in {3,...,64}`; `lab/dedupe.py` flags 34 claim schema violations across `FINDINGS.tsv` (`derived, weird, insight, creepy, nonsense, computed`) and `seats/opus-report.md` (`FO05-07, FO09, FO21` use label `derived` as class), plus 4 illegal labels in `BOUND_ZOO.csv` (`B025-27, B029`), and `conditional` in `lab/astra_sparse/README.md`. | `lab/out/dedupe.json`; `BOUND_ZOO.csv`; `FINDINGS.tsv`; `seats/opus-report.md` | normalize illegal classes/labels in canonical tables | verified |
| N15 | blindspot | Behrend Horizon located exactly via Kronecker integer sphere-count arithmetic: true Behrend (`m >= 3`) first overtakes Salem-Spencer at `(d,m)=(11,14)`, `N = 27^{11} ~ 5.56e15`; Opus `FO13`/`E8` oscillation (`10^3..10^{10}`, 22 local maxima) is an `m=2` binary Hamming slice artifact. | `neon4-dossier/lab/results/probe_behrend_horizon.json` | compare exact `m>=3` vs Elkin/Green-Wolf | verified |
| N16 | issue | Implemented `lab/dedupe.py` (stdlib-only, all 10 `DEDUPE.md` passes, Knaster-Tarski fixed point, idempotent `dedupe(dedupe(C))==dedupe(C)`, 54/202 lattice 6-key preservation); Wave 3 run ingests 353 claims across 6 seats (`341 in / 10 out / 2 conflict`, 31/31 tests pass). | `lab/dedupe.py`; `lab/tests/test_dedupe.py`; `lab/out/dedupe.json`; `lab/out/coverage.csv` | keep synced with new seat rows | verified |
| N17 | gap | **Opposite Erdős #142 for `k = 4` (Wave 3):** Zero-Mathlib Lean 4.35.0 (`Base5Saturation4.lean`, `leanchecker` exit 0) proves universal `N <= |A|^2` (`s_4(N) >= ceil(sqrt(N))`) AND infinite shifted base-5 `{0,1,2}` Cantor upper bound `s_4(5^t) <= 3^t = (5^t)^{log_5 3}`; exact Rust `s_4(1..44)` (`20/20` match vs Astra `AS20`, 100% monotone) hits `s_4(1)=1, s_4(5)=3, s_4(25)=9` with immediate jumps at `N=2, 6, 26`. | `neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean`; `saturation_s4_1_44.jsonl` | close `[1/2, log_5 3]` exponent gap for `k=4` | proof-checked |
| N18 | bug | **Formal Refutation of GLM `lean/Erdos142Patched.lean` (`P10`):** Zero-`Classical.choice` Lean 4.35.0 (`PatchedGrammarRefutation.lean`) proves `¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N)` (factor-of-2 sawtooth at `2^{k+1}-1`), refuting line 101 (`truncation is harmless`); moreover its `Nat` grammar `{+,-,*,/,^,log2}` excludes every stretched-exponential `N exp(-c (log N)^alpha)` for `alpha in (0,1)`. | `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean`; `lean/Erdos142Patched.lean` | replace with real-valued Hardy AST (`FormulaAudit.lean` / `F1`) | proof-checked |
| N19 | gap | **Positional `k`-AP Games (resolving Grok `R41` & `R71`):** Independent Rust verification confirms Maker-Breaker `k=4` Breaker-first=`17` (`0.012s`) and pushes `k=5` Maker-first `> 23` past Grok's `N=20` OOM; first exact **Avoider-Enforcer `k=3`** reveals bizarre odd-parity non-monotonicity (`N=5->6->7`, stabilizing at `N=8 < W(3,2)=9`); first exact **Waiter-Client `k=3`** gives threshold `N=8` (Beck discard-odd & Waiter-Maker) and parity oscillation `5->6->7` (take-odd). | `neon4-dossier/rust/wave3_sat4_games.rs`; `wave3_positional_games.jsonl` | compute Avoider-Enforcer `k=4` & `k=5` MB threshold | computer-assisted |
| N20 | error | **Wave 3 848-File Forensic Audit (`250,316` lines, `2.70M` tokens):** Catches (1) `scripts/build_white_paper.py` line 66 falsely writes `|states(beta_k(D))|=I_k(2D)` instead of true universal `I_k((k-1)D)`; (2) `lab/out/beta3_D19.json` & `beta3_D20.json` are 0-byte invalid JSONs; (3) `opus-dossier/DOSSIER_ROUND3.md` commits `TRUSTED_BUILD_PLACEHOLDER`/`APAP_PLACEHOLDER`; (4) Grok `GR61` misses repo `s_3(1..65)` & `s_4(1..44)`; (5) self-corrections on `UPSTREAM_ISSUE_PROPOSAL.md` (`maxCard 1 N = N`; `R30` eventual positivity). | `neon4-dossier/WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`; `wave3_full_repo_inventory.json` | fix `build_white_paper.py` formula & clear 0-byte JSONs | verified |

---

## 2. Extended $\beta_k(D)$ Summary & Slow-Variation Ratios

- **`k = 3`:** `D=1..13` (matches Codex 13/13), `D=14..18`: **`6/19`** (`V` up to `7,207,773`, `prefix_excess=68`), **`D=19..26`: `8/27`** (`V(19)=14,273,328`, `E=19,925,242`, `prefix_excess=104`, `first_prog_step=27`, solver `12.86s`, independent forward verifier `20.81s`).
- **`k = 4`:** `D=1..6` (matches Codex 6/6), **`D=7..10`: `6/11`** (`V(8)=2,021,678`, period 11, `first_prog_step=11`, `prefix_excess=28`).
- **`k = 5`:** `D=1..5` (matches Codex 5/5), **`D=6`: `11/17`** (`V=7,316,300`, `E=13,606,518`, period 34, `first_prog_step=7`, `prefix_excess=63`).
- **`k = 6`:** **`D=1`: `5/6`** (`V=32`), **`D=2..4`: `4/5`** (`V(4)=823,579`, period 5, `first_prog_step=5`, `prefix_excess=6`).
- **Slow-variation `beta_3(2D)/beta_3(D)` (`D=1..13`, exact):** `1, 2/3, 8/9, 1, 9/11, 42/59, 27/38, 27/38, 15/19, 22/27, 8/9, 59/63, 76/81` (minimum `2/3` at `D=2`; rises monotonically from `27/38 = 0.710526` at `D=8` to `76/81 = 0.938272` at `D=13`).

---

## 3. Reproducible Commands & SHA-256 Provenance

```powershell
# 1. Compile & run Rust exact beta_k(D), verifier, entropy/s_3, and Wave 3 s_4 + positional games
rustc -C opt-level=3 -C target-cpu=native neon4-dossier/rust/beta_exact.rs -o neon4-dossier/rust/beta_exact.exe
rustc -C opt-level=3 -C target-cpu=native neon4-dossier/rust/verify_beta_independent.rs -o neon4-dossier/rust/verify_beta_independent.exe
rustc -C opt-level=3 -C target-cpu=native neon4-dossier/rust/entropy_sat.rs -o neon4-dossier/rust/entropy_sat.exe
rustc -C opt-level=3 -C target-cpu=native neon4-dossier/rust/wave3_sat4_games.rs -o neon4-dossier/rust/wave3_sat4_games.exe
# 2. Run Lean 4.35.0 build (--wfail), axiom audit (28 theorems), leanchecker, and negative tamper test
cd neon4-dossier/lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker Neon4Erdos142
# 3. Run Wave 2–3 probes, 6-seat corecursive dedupe, and all 31 lab tests
python neon4-dossier/lab/probe_wave2_flows.py && python neon4-dossier/lab/probe_wave3_full_sa2.py
python lab/dedupe.py && python -m unittest discover -s lab/tests -v
```

| Artifact (Input / Output) | SHA-256 |
|---|---|
| `neon4-dossier/rust/beta_exact.rs` (input) | `54162acb829b925dcd74fca95655604336d054b53a9196aedb830a949d46bcb6` |
| `neon4-dossier/rust/verify_beta_independent.rs` (input) | `c68ab8672d06558ad23ec6896c53b74034d5239bf7c1fe7719db781eb2e8f003` |
| `neon4-dossier/rust/entropy_sat.rs` (input) | `75f31fde86bcefd6a92691f523c35caff86225aadf3856a032dba0b3d99c924e` |
| `neon4-dossier/rust/wave3_sat4_games.rs` (input) | `5e31310e4410e080a33c2aee52f62590f579034a9690c7b9fc7f791f17b2fef0` |
| `neon4-dossier/lab/results/beta_exact_rust.jsonl` (output) | `896a1daed012cf97d990f9c618742e39349f6bca9602fdc893a8f8f1e0172a05` |
| `neon4-dossier/lab/results/verify_beta_independent.log` (output) | `f8ba6de521a45280134e62385d7a253397d9d2d28411ce5205cc4d180dd035aa` |
| `neon4-dossier/lab/results/entropy_I3_1_52.jsonl` (output) | `d40a7d725bdbebb6f0f4a56efc8e028eff74fb70a8eb68ddf5c143dade43b333` |
| `neon4-dossier/lab/results/saturation_s3_1_65.jsonl` (output) | `51f7c616db26802d13082c6594fe060d0b30ab3e72e659edeef88642751acf02` |
| `neon4-dossier/lab/results/saturation_s4_1_44.jsonl` (output) | `fd60572a37f09485e0eda107f2e157518a07eca09e76d6b27fcf862c41e317f0` |
| `neon4-dossier/lab/results/wave3_positional_games.jsonl` (output) | `e7e4d3476a36febe682ecebaeeba6741c8a33ef39c22ceb8e58a42608ebad4d1` |
| `neon4-dossier/lab/results/probe_wave3_full_sa2.json` (output) | `71f1256f0e9880e53bd28e276d57332aa3b920708e04471539c3748fd3817903` |
| `neon4-dossier/lean/Neon4Erdos142/Base4Saturation.lean` (proof) | `3bab6ca845fbbe41a5772e63bc7511edc6a60480c80a00cbbe913374db77e101` |
| `neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean` (proof) | `6f5e71888def504c6297874ccd149f13e5259db09ee4452c42c15975eed5fbb9` |
| `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean` (proof) | `5d1e9355c5db8116a7d1820bc1eea2ee74e0e738fd81b56d24608f212da09b22` |
| `neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean` (proof) | `0bc2eb8df4cd938741f3183305109b7f4d03ea5efa40e30c282dbd0a4ca4fec2` |
| `neon4-dossier/WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md` (audit) | `1ae5d4f74fedfdd74aca8250bbb398c954a46e940e753c298de7b26cbfe0b1c1` |
| `lab/dedupe.py` (engine) | `72d85c61193223b26b17860c4d096c8ce0fb304735824c2b47fc96c59957a9b5` |
| `lab/out/dedupe.json` (output) | `c94651ea05aa5d1975e41cd1f705a7928f1357d4c30aa4612186ef69a08f6c6c` |
| `lab/out/coverage.csv` (output) | `35b538ff78c3f1ce9ce16a839cb001a9dc5feb8818629ee3d31e0fbf253ae1cb` |
