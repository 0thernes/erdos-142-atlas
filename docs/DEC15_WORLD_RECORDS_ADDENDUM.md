# Appendix V — December 14–15, 2026 dated candidates and frontier closures

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)  
**Date:** December 15, 2026  
**Scope:** Summary of December 14–15, 2026 candidate bounds integrated into `erdos-142-atlas`, including the dated Behrend `4c` candidate $C_{4c} < 2.505332615$ that then surpassed Alex Gu's PR `#840` (`2.505333822*`), and the universal infinite-family odd-cycle Shannon-capacity theorem with four 15-decimal machine-checked capacity candidates (`C_25, C_41, C_57, C_73`). The live teorth 4c table accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records. Erdős Problem #142 remains **OPEN**.

---

## V.1 Behrend Constant `4c` dated 15 December 2026 candidate: $C_{4c} < 2.505332615$ (`lab/behrend_4c_world_record/`)

Building on the one-row-memory torus tower framework of Gu (`teorth/optimizationproblems` PR `#840`, merged December 15, 2026, $\lambda = 14{,}512{,}951/25{,}000{,}000 = 0.58051804$, $C_{4c} < 2.505333822^*$ via unformalized Python), we certify the strictly sharper bound:
- **Growth rate:** $\lambda = 72{,}564{,}793 / 125{,}000{,}000 = 0.580518344$ ($\Delta\lambda = +3.04 \times 10^{-7}$ over `[Gu2026]`),
- **Tao Entry `4c`:** $C_{4c} \le \sqrt{8 \log_2(125{,}000{,}000 / 72{,}564{,}793)} < \mathbf{2.505332615}$ ($\Delta C_{4c} = -1.207 \times 10^{-6}$, crossing `2.505333`),
- **Natural-log constant:** $C_{\mathrm{nat}} < \mathbf{2.085826309}$.

Four analytic tightenings drive the improvement: (1) joint parameter optimization ($n = 49{,}152$, $j_0 = 18{,}116$, $j_1 = 20{,}702$, $q = 440$, $\kappa = 67/10{,}000$), (2) an exact grid-cell affine slope envelope $W'(s) \le \frac{13}{10} + \frac{43}{50}s$ on $[A_{\mathrm{lo}}, A_{\mathrm{hi}}]$ replacing the coarse global Lipschitz constant $1/2$ by $(\gamma_0 + \gamma_1 x)h^2$, (3) an exact continuum linear sensitivity proxy $S(s) \approx \frac{26764}{100000} - \frac{15179}{100000}s$ verified across all $1{,}340$ piecewise-linear breakpoints of $W(gs - 1/3)$ plus quadratic sag $< 10^{-11}$ (reducing $\varepsilon_m$ $25\times$ from $1/20$ to $1/500$), and (4) split one-sided $\chi$-triangle loss across $x \le 0$ and $x > 0$ with local bound $9/40$.

- **Zero-Mathlib Lean 4.35.0 (`lab/behrend_4c_world_record/lean/`):** All 7 Palomar contract theorems (`Solution.t1_lemma1_surplus` through `Solution.t7_geometry_and_concavity`) cover Lemmas 1–3, all 17 geometry/concavity/chord inequalities, and the exact 10-term `atanh` Taylor log conversion, using strictly constructive axioms `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `Classical.choice`, `leanchecker --fresh Solution` PASS).
- **Exact Zero-Float Python Certificate (`lab/behrend_4c_world_record/verify.py --controls`):** Certifies all $45{,}279$ ordinary fixed-point nodes, continuum slope/proxy bounds, and all $21$ mark knots ($\lfloor 10^{12}\widehat{G}(T)\rfloor = 580{,}518{,}346{,}587$) in 23.08s with 3/3 adversarial negative controls rejected.
- **Manuscript:** `lab/behrend_4c_world_record/dist/Donahue_2026_behrend_4c_world_record.pdf` (`SHA-256: 839e60fada4bc59c97182baded2ac97c08eb1bccb44a29d0cbf08397fae79e26`).

---

## V.1b End-to-End Lean 4 + Mathlib Behrend–Roth dated candidate (Superseded by V.1c): $r_3(N) \ge N \cdot 2^{-2.5053376\sqrt{\log_2 N}}$ (`lab/omni_end_to_end_behrend_25053376/`)

Closing the full end-to-end measure-theoretic formalization gap against verbatim Mathlib definitions (`rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, `ZMod`), `SignedTowerBehrend` (`5,694` lines across `14` Lean `v4.34.1` + Mathlib `d13f23b7` files, `autoImplicit = false`, `0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide/bv_decide`) proves unconditionally inside the Lean 4 kernel (`18/18` audited declarations strictly in `[propext, Classical.choice, Quot.sound]`):
- **Base-2 verbatim Mathlib `rothNumberNat` (`behrend_signed_tower_rothNumberNat`, `behrend_signed_tower_Icc_ThreeAPFree`):** $r_3(N) \ge N \cdot 2^{-2.5053376\sqrt{\log_2 N}}$ for all sufficiently large $N$, with a dated comparison against the earlier end-to-end Lean 4 formalization (`dhrstrijker`, $C_2 = 2.50735$) and the earlier Python-certified $M = 32{,}000$ signed-displacement bound (`ZachL111`, $C_2 = 2.5053379476$). The live teorth 4c table accessed 21 December 2026 UTC lists later starred smaller candidates;
- **Natural-log bound (`behrend_signed_tower_natLog`):** $r_3(N) \ge N \cdot \exp(-2.0858304\sqrt{\log N})$ for all sufficiently large $N$;
- **Odd-modulus $(\mathbb{Z}/m\mathbb{Z})^n$ bound (`behrend_signed_tower_odd_modulus`):** for every odd integer $m \ge 3$ and all sufficiently large $n$, $(\mathbb{Z}/m\mathbb{Z})^n$ admits a $3$-AP-free subset of size at least $(0.580517\,m)^n$ (improving Strijker's Lean base $0.58002\,m$).

Four proof-engineering advances enable pure-kernel certification on a compact $M = 8192 = 2^{13}$ balanced binary tree (`NTree`) with zero `Nat.gcd` and zero `native_decide`: (1) seam-free shifted torus coordinates ($X = Y + 1/10 \in (0,1)$), (2) compactness-free structural induction for the quadratic $3$-AP defect potential (`exists_trimTower_potential_family`), (3) explicit linear margin stability $\operatorname{vol}(S_{d+1} \setminus S_{d+1,\delta}) \le 7(d+1)\delta$ (bypassing Dominated Convergence), and (4) derivative-free integral chord-error (`prim_chord_error`) with sharp four-regime curvature $\max \kappa \approx 0.7824 < 4/5$ ($6.25\times$ tighter than prior factor $5$). Independently re-checked by zero-float `verify_signed_tower_8192.py` (`oracle_receipt.json`, `witness_sha256: 1b74e17a03b94ed9...`). Manuscript: `lab/omni_end_to_end_behrend_25053376/paper/main.pdf` (`SHA-256: 426d87ec3e5d5626a5a9547219c7ecc583c6cc90f4bb2c9359dee2283912fa83`).

---

## V.1c End-to-End 6-Kernel Lean 4.35 + Mathlib Four-Region Row-Memory dated 15 December 2026 candidate: $r_3(N) \ge N \cdot 2^{-2.505332611\sqrt{\log_2 N}}$ (`lab/omni_end_to_end_row_memory_behrend_2505332611/`)

Eliminating the distinction between four-region Python certificates and end-to-end Mathlib proofs, `RowMemoryBehrend` (`14,905` lines across `37` Lean `v4.35.0` + Mathlib files, `autoImplicit = false`, `0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide/bv_decide`, `23/23` audited declarations strictly in `[propext, Classical.choice, Quot.sound]`) proves unconditionally on **verbatim Mathlib `rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, and `ZMod`**:
- **Base-2 verbatim Mathlib `rothNumberNat` (`behrend_row_memory_rothNumberNat`, `behrend_row_memory_Icc_ThreeAPFree`):** $r_3(N) \ge N \cdot 2^{-2.505332611\sqrt{\log_2 N}}$ for all sufficiently large $N$, strictly surpassing `0TH-DISC-018` (`2.505332615*` Python), Alex Gu PR `#840` (`2.505333822*` Python), `0TH-DISC-019` (`2.5053376` Lean), `ZachL111` (`2.5053379476`), and `dhrstrijker` (`2.50735`);
- **Natural-log bound (`behrend_row_memory_natLog`):** $r_3(N) \ge N \cdot \exp(-2.085826218\sqrt{\log N})$ for all sufficiently large $N$;
- **Odd-modulus $(\mathbb{Z}/m\mathbb{Z})^n$ bound (`behrend_row_memory_odd_modulus`):** for every odd integer $m \ge 3$ and all sufficiently large $n$, $(\mathbb{Z}/m\mathbb{Z})^n$ admits a $3$-AP-free subset of size at least $(0.58051834\,m)^n$.

The formalization unifies the full four-region row-memory torus tower, compact closed $\delta$-trimmed `IsLatticeBlock (2^d)` construction, exact Haar-measure `rowOp` recursion with explicit $10(d+1)^2\delta$ trimming stability, Propositions 2A–2B, one-sided chord interpolation ($K_{\mathrm{curv}} = 5/2$), closed-form mark concavity ($\Psi'' \le -1/32$, $\Psi_\Delta'' \le 1/200$), and a 24-module zero-Mathlib pure-kernel `decide` certificate ($n = 24{,}576$, $32{,}768$-leaf depth-15 `NTree`, $58$-digit exact multipliers). During `BridgeCore.lean` formalization, the Lean kernel caught and forced the repair of a missing factor of $n = 24{,}576$ in `WitnessChecks.checkWRow` (re-verified across all `3,951/3,951` affine-slope cells). Audited **6/6 PASS** across all six operational Lean `v4.35.0` kernels (`MULTI_KERNEL_AUDIT.json`: `lean` `9.44s`, `leanchecker` `36/36` submodules `1,206.26s`, `leanchecker-paranoid` `36/36` submodules `1,506.38s`, `con-leche --verified` `44,107` decls `729.85s`, `con-ron --verified` `44,107` decls `367.17s`, Rust `nanoda_bin` `46,018` decls `1,259.46s`; honest Windows `lean4lean.exe` header probe recorded) and independently corroborated by zero-float `verify_row_memory_exact.py` (`oracle_receipt.json`, `witness_sha256: 5c4e67bbf13bf09d...`, `3/3` negative controls rejected). Manuscript: `lab/omni_end_to_end_row_memory_behrend_2505332611/paper/main.pdf` (`SHA-256: 479005cc61bf9a223f3d78e81c9ca8f4b1834f11928292b0307d1ca771da443e`). Note: the separate companion Python-assisted certificate `0TH-DISC-051` ($C_{4c} < 2.505332603^*$) reports a smaller numerical exponent without formalizing the Haar-measure transfer end-to-end in Lean 4. The live teorth 4c table accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records.

---

## V.2 Infinite-Family Odd-Cycle Shannon-Capacity Beat ($C_{16j+9}$, $j \ge 1$) & Four dated 15 December 2026 capacity candidates (`lab/odd_cycle_infinite_family/`)

Extending the Wolfram MathWorld–cited `zero-error-torus-frontier` lineage (`0TH-2026-016`), we prove five theorems end-to-end inside standalone zero-Mathlib Lean 4.35.0 (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, `leanchecker --fresh Solution` PASS):

1. **Universal All-$j \ge 1$ Infinite Family (`Solution.t1_infinite_family_cgr_beat`):** For every integer $j \ge 1$, with $k = 2j + 1$, $n = 8k + 1 = 16j + 9$, $M_k = 4k^2 + j = (n^2 - n - 8)/16$, and $m = M_k - 2$,
   $$\alpha\!\left(C_{16j+9}^{\boxtimes 16}\right) \ge \bigl(M_k^4 + 6m^2 + 8m + 6\bigr)\, n^8 = \bigl(M_k^4 + 6M_k^2 - 16M_k + 14\bigr)\, n^8 > (M_k n^2)^4,$$
   strictly improving Codenotti–Gerace–Resta (2003) Theorem 1 across infinitely many odd cycles $C_{25}, C_{41}, C_{57}, C_{73}, C_{89}, \dots$.
2. **$C_{25}$ dated capacity candidate (`Solution.t2_c25_new_world_record`, $p = 144$, `T3c -> T3c -> C4b`):** $\Theta(C_{25}) \ge \mathbf{12.344900235675682}$ (strictly improves our November 2026 MathWorld-cited bound `12.344196091426841` by `+0.000704`).
3. **$C_{41}$ dated capacity candidate (`Solution.t3_c41_world_record`, $p = 432$, `T3c^3 -> C4b`):** $\Theta(C_{41}) \ge \mathbf{20.356925009821411}$ (`+0.007977` over CGR 2003 Table 1).
4. **$C_{57}$ dated capacity candidate (`Solution.t4_c57_world_record`, $p = 1296$, `T3c -> T3e -> T3c^2 -> C4b`):** $\Theta(C_{57}) \ge \mathbf{28.362024696562072}$ (`+0.005651` over CGR 2003 Table 1).
5. **$C_{73}$ dated capacity candidate (`Solution.t5_c73_world_record`, $p = 1296$, `T3e^2 -> T3c^2 -> C4b`):** $\Theta(C_{73}) \ge \mathbf{36.364873243254030}$ (`+0.004370` over CGR 2003 Theorem 1).

Exact last-digit tightness and 2/2 negative controls pass in `lab/odd_cycle_infinite_family/verify.py --controls`. Manuscript: `lab/odd_cycle_infinite_family/dist/Donahue_2026_odd_cycle_infinite_family.pdf` (`SHA-256: 2d08d3ab13685e567deda09e085ac975a9b6502e1c01f2e546ea65f71ef7d41d`).

---

## V.3 Summary of Full December 14–15, 2026 Frontier Suite

In addition to Sections V.1–V.2 above, the December 14–15 expansion recorded in `FINDINGS.tsv` (`CAPSET27`, `AG3Q27F`, `B4CGU27`, `MBAND27F`, `DEC15EX`, `B4CW27`, `SHANN27`) and `BOUND_ZOO.csv` covered these studies.

**Scope correction, 20 December 2026.** The [previous wording of the December addendum](https://github.com/0thernes/erdos-142-atlas/blob/74603f472ce17aec46ce825c1aaa62d30609e37a/docs/DEC15_WORLD_RECORDS_ADDENDUM.md#L62-L67) overstated formal coverage and priority. The following qualifications apply to CAP27R, CAPSET27, AG3Q27 and AG3Q27F.

- **Ternary cap sets.** The [Lean implication](../lab/capset_world_record/CapSetTransfer.lean) gives $C_4 \ge 2.2297163214$ under `LuRecursiveCapSetStep` for three specified rounds. The matrix target 2.2297163382 additionally uses an [exact Python count](../lab/capset_world_record/verify_capset_record.py). The growth interpretation requires an analytic transfer. The [joint-score study](../lab/capset_packing/README.md) specifies two packing assumptions.
- **Line-free sets in affine three-space.** [Lean](../lab/ag3q_farkas_records/FiniteFieldBridge.lean) verifies three rational thresholds and nine finite upper bounds. At $q=19$ the formal bound is 6126. A [separate integer computation](../lab/ag3q_farkas_records/verify_ag3q_records.py) yields 6125. The asymptotic upper-bound coefficient $0.595901\ldots$ comes from the [paper](../lab/ag3q_farkas_records/AG3QFarkasRecords.pdf). At $q=5$ the [orbit cover](../lab/h5_five/OrbitCover5.lean) is one part of the computer-assisted value 70. The [remaining formal step](https://github.com/0thernes/erdos-142-atlas/issues/15) concerns the residual refutations.
- **All-order Lasserre, Sherali–Adams, Higher-$k$, Subquarter #160, Torus Reducibility, Non-Abelian & High-Strangeness Closures:** Unconditional all-order Lasserre barrier (`lab/omni_unconditional_lasserre/`), 11-integer $SA_3$ $50/131 > 8/21$ (`lab/sa3_refutes_8_over_21/`), $SA_4(H_3) \le 0.354668$ & $SA_3(H_4) \le 49{,}818{,}634/91{,}617{,}835$, $v_3 \le 74/243$ & $v_4 \le 20/81$ + zero-Mathlib Ellenberg–Gijswijt (`lab/slice_rank_torus_decay/`, `lab/torus_cap_bridge/`), end-to-end $k = 5..8$ Lean asymptotic bounds (`lab/multiband_lifts/`) and direct $k=4$ signed-circle (`lab/four_ap_signed_circle/`), Erdős #160 $s < 1/4$ & $[3,16]$ ghost collapse (`lab/subquarter_bridges/`), all-$\beta$ planar notch (`lab/planar_notch_obstruction/`, `lab/planar_notch_blowup/`), step-3 nilpotent $UT_4(\mathbb{F}_2) = 34$ (`lab/ut4_f2_nonabelian/`), Post-Szekeres echo $260+2$ (`lab/post_szekeres_echo/`), Klein-bottle immunity, Rényi-2 splitting, $1/3$ uniform prefix, and a periodic comparison obstruction at $104/89$ with optimality open, all under zero unauthorized `sorry`/`partial_def` (`SORRY_ALLOWLIST.json`).

---

## V.4 Multi-Kernel & Global Literature Audit Closures (`lab/omni_end_to_end_behrend_25053376/audits/`)

- **6-Independent-Kernel Lean 4.35.0 Audits (`MULTI_KERNEL_AUDIT.json`):** Full **6/6 PASS** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, Rust `nanoda_bin` with strict axioms; honest Windows `lean4lean.exe` header probe recorded) on:
  - `lab/omni_end_to_end_row_memory_behrend_2505332611/` (`RowMemoryBehrend.VerifyAxioms`: `36/36` submodules in `leanchecker` + `leanchecker-paranoid`, `44,107` decls in `con-leche` & `con-ron`, `46,018` decls in `nanoda_bin` across the full `403.8 MB` Mathlib + certificate proof closure);
  - `lab/behrend_4c_world_record/lean/` (`1,695` decls in `con-leche` & `con-ron`, `1,898` decls in `nanoda_bin`);
  - `lab/odd_cycle_infinite_family/lean/` (`2,948` decls in `con-leche` & `con-ron`, `3,206` decls in `nanoda_bin`).
- **5-Independent-Kernel Zero-Mathlib Audit (`five_kernel_audit_zero_mathlib.json`):** Breakthroughs II (`omni_ag35_concrete_drat_71`), IV (`omni_subquarter_erdos160_ratio16`), and V (`omni_class3_nilpotent_hardy142`) passed 5/5 independent Lean kernels (`lean`, `leanchecker --fresh`, `con-leche`, `con-ron`, `nanoda_bin` verifying 8,709 exported declarations with 0 errors), while Breakthroughs I & III passed `lake env leanchecker --fresh`.
- **`YaelDillies/apap` `DummyPositivity` Taint Audit:** Full local build of `APAP.FiniteField` (7,170/7,170 jobs GREEN) confirms `APAP.FiniteField.ff` depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx` taint in the compiled theorem, though 14 `sorry`-backed `@[positivity]` tactic extensions remain a latent tactic hazard in upstream source).
- **Live External Platform Audit (Dec 15, 2026):** Directly verified `CubeJerry/open-math-agents` (`261416a2`), `cairn-commons.com` (`C-58`), `prove2.me`, `theoremradar.com` (confirming `0thernes` `PALOMAR-2026-12-07-000031` LIVE VERIFIED across all 4 papers), `ulam.ai`, and `projectforty2.ai`; Software Heritage Save Code Now requests accepted 4/4 (`swh_save_receipts_dec15.json`).
