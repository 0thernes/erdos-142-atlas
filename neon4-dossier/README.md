# Erdős #142 — Gemini 4 Neon Conceptual-Blockbusting Dossier (`neon4-dossier`)

Independent, corecursively deduplicated mathematical, computational, and zero-Mathlib Lean 4.35.0 investigation of Erdős Problem #142 ($10,000 open problem: asymptotic formula for $r_k(N)$), exploring its opposite, distorted, meta-mathematical, spin-glass, spectral, game-theoretic, and 2026 forensic-epistemic frontiers.

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub brand handle `0thernes`)  
**Status:** Local research dossier · **Not peer reviewed** · Erdős #142 remains **OPEN** (`0` grand Mega-Atlas conjectures retired)  
**Compliance:** Build Standard for LLMs v1.2.0 (`R1`–`R8`, 10-class R7 taxonomy) & Defensible Independent AI Research Playbook v1.3

---

## Navigation

- **[`NEON4_MASTER_DOSSIER.md`](NEON4_MASTER_DOSSIER.md)** — Full 7-portal conceptual-blockbusting treatise, corecursive deduplication table (vs Codex/Astra 6.2, Claude Opus 5.5, MiniMax/OpenCode), 6-tier definability hierarchy, 10-domain indirect portal tunnel atlas, and exact derivations.
- **[`WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md`](WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md)** — Wave 3 exhaustive 848-file, 250,316-line, 2,703,374-token, 21,565,160-character 6-seat forensic audit (including full ownership of Astra `NE1`/`NE2` self-audit repairs, universal state identity correction $V(k,D)=I_k((k-1)D)$, GLM `Erdos142Patched.lean` refutation, and sibling bug register).
- **[`paper/`](paper/)** — Standalone Build-Standard-v1.2.0 / Playbook-v1.3 multi-format White Paper (`NEON4_ERDOS142_WHITE_PAPER.md`, `.tex`, `.html`, `.pdf`).
- **[`AUDIT_LEDGER_R7.md`](AUDIT_LEDGER_R7.md)** — Complete 41-finding forensic audit classified across all 10 R7 classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`), auditing `FormalConjectures/142.lean`, `openai/math`, 2026 preprints, `0thernes/unsolved-mathematics`, sibling dossiers, and Neon 4's own caught-and-fixed defects.
- **[`CLAIMS.md`](CLAIMS.md)** — Playbook v1.3 / `B04` epistemic claims ledger (`C01`–`C24`, Classes `A`–`F`, falsification criteria `B42`, verbatim `#print axioms` for all `28` audited Lean 4.35.0 theorems).
- **`lean/`** — Zero-Mathlib Lean 4.35.0 formalization library (`Neon4Erdos142`, **28 audited theorems**, `lake build --wfail`, `leanchecker` verified, `17/28` zero-`Classical.choice`): `Core.lean`, `Saturation.lean`, `Base4Saturation.lean` (all-$N$ $\Theta(\sqrt{N})$ $k=3$ Opposite Erdős #142), `Base5Saturation4.lean` (all-$N$ $N \le |A|^2$ + shifted base-5 $s_4(5^t) \le 3^t$ for $k=4$), `SoSBarrier.lean` (zero-`Classical.choice` three-tier separation $\mathrm{LP}_1\,(2/3) > \mathrm{SA}_2^{\mathrm{full}}\,(\ge 4/7) > \mathrm{SoS}_2+\mathrm{SA}_2^{\mathrm{full}}\,(\ge 1/2)$), `PatchedGrammarRefutation.lean` (zero-`Classical.choice` formal refutation of `lean/Erdos142Patched.lean` `log2` truncation), `FormalAudit.lean`, `Reductions.lean`, `ExactWitnesses.lean`, `VerifyAxioms.lean`, `NegativeTamperTest.lean`.
- **`rust/`** — Zero-`unsafe` Rust 1.94.1 exact engines: `beta_exact.rs` ($\beta_3(19..26)=8/27$, $\beta_4(7..10)=6/11$, $\beta_5(6)=11/17$, $\beta_6(1..4)$), `verify_beta_independent.rs` (opposite-bit-order independent forward Bellman-Ford verifier + `--expect-fail` tamper suite), `entropy_sat.rs` (exact $I_3(1..52)$ and $s_3(1..65)$), `wave3_sat4_games.rs` (exact monotone $s_4(1..44)$, Maker-Breaker $k=4$ Breaker-first=`17` & $k=5 > 23$, and first exact Avoider-Enforcer & Waiter-Client $k=3$ game thresholds).
- **`lab/`** — Independent exact computational probes (`probe_opposite_duals.py`, `probe_spinglass_fourier_games.py`, `probe_behrend_horizon.py`, `probe_wave2_flows.py`, `probe_wave3_full_sa2.py`), independent $2^N$ differential + negative verifier (`verify_all_probes.py`), JSON/JSONL certificates (`lab/results/`), and 4 visually audited publication figures (`lab/figures/`).
- **`upstream-proposal/`** — Ready-to-apply proposal package for `google-deepmind/formal-conjectures` (`UPSTREAM_ISSUE_PROPOSAL.md`, `FormalConjectures142Patch.lean`).

---

## Quickstart & Clean Reproduction (`A03`, `B43`)

Prerequisites: `uv` (Python 3.10+) and `elan` / Lean `v4.35.0`.

### 1. Run Computational Probes & Independent Differential Verifier
```powershell
uv run --no-project --with numpy --with scipy python neon4-dossier/lab/probe_opposite_duals.py
uv run --no-project --with numpy python neon4-dossier/lab/probe_spinglass_fourier_games.py
uv run --no-project python neon4-dossier/lab/probe_behrend_horizon.py
uv run --no-project python neon4-dossier/lab/verify_all_probes.py
uv run --no-project --with numpy --with matplotlib python neon4-dossier/lab/plot_neon4_visuals.py
```

Expected final verifier output:
```text
[PASS] Probe 1 differential + witness + negative checks passed.
[PASS] Probe 2 differential + Z_N(z) + SG + MB checks passed.
[PASS] Probe 3 independent dict-DP Behrend Horizon (d=11, m=14 -> 9,194,279,765 > 2^33) + Salem-Spencer checks passed.

ALL INDEPENDENT DIFFERENTIAL & NEGATIVE VERIFICATION CHECKS PASSED (0 failures).
```

### 2. Build & Kernel-Verify Zero-Mathlib Lean 4.35.0 Suite
```powershell
# Run from neon4-dossier/lean/ (use Python subprocess or Set-Location -LiteralPath on bracketed paths)
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker Neon4Erdos142
# Negative tamper test — MUST exit with non-zero code (1):
lake env lean NegativeTamperTest.lean
```

---

## Visual Evidence (`lab/figures/`)

1. **[`neon4_opposite_and_spinglass.png`](lab/figures/neon4_opposite_and_spinglass.png)** — (A) Opposite saturation $s_3(N)$ vs Lean lower bound vs cyclic sawtooth; (B) Spin-glass crystal/glass breathing, 2-swap shattering & Overlap Gap Property; (C) Spatial inversion duality at $N=36$; (D) Pre-asymptotic Fourier & additive-energy inversion paradox.
2. **[`neon4_leeyang_games_horizon.png`](lab/figures/neon4_leeyang_games_horizon.png)** — (A) Complex Lee-Yang zeros of $Z_N(z)$; (B) Impartial 3-AP-free Sprague-Grundy Nimbers $\mathcal{G}_3(1..21)$ & the $N=17$ illusion shatter; (C) Exact integer Behrend Horizon ($N = 27^{11} \approx 5.56 \times 10^{15}$); (D) Non-monotonic certified dual LP hierarchy at $N=40$.
3. **[`neon4_wave2_beta19_entropy_sat.png`](lab/figures/neon4_wave2_beta19_entropy_sat.png)** — (A) Dual-certified extended $\beta_3(1..26)$ (`8/27` at `D=19..26`), $\beta_4(1..10)$, $\beta_5(1..6)$, $\beta_6(1..4)$; (B) Exact entropy ratio $\log_2 I_3(N)/r_3(N)$ for $N=1..52$ (`0/52` log-concavity failures); (C) Exact monotone $s_3(1..65)$ & Lean $\Theta(\sqrt{N})$ sandwich with exact $4^t$ hits; (D) Wave 2 partial-multiplier $\mathrm{SA}_2$ vs $\mathrm{SoS}_2 \ge N/2$ comparison (refined in Wave 3 Figure 4 Panel B to full outside-multiplier $\mathrm{SA}_2^{\mathrm{full}} \ge 4N/7$).
4. **[`neon4_wave3_sat4_games_sa2.png`](lab/figures/neon4_wave3_sat4_games_sa2.png)** — (A) Exact monotone Opposite Erdős #142 $s_4(1..44)$ vs Lean $N \le |A|^2$ lower bound & shifted base-5 Cantor $3^t$ hits at $N=1,5,25$; (B) Repaired three-tier polytope/SDP blindness separation ($\mathrm{LP}_1\,2/3 > \mathrm{SA}_2^{\mathrm{full}} \ge 4/7 > \mathrm{SoS}_2+\mathrm{SA}_2^{\mathrm{full}} \ge 1/2 \gg r_3(N)$); (C) Exact positional $k$-AP game thresholds & odd-parity Avoider-Enforcer/Waiter-Client non-monotonicity; (D) 848-file, 250,316-line 6-seat forensic corpus footprint.

---

## Honest Boundaries & AI-Use Disclosure (`B41`)

- All exact integer/rational counts, Lean 4.35.0 kernel proofs, and brute-force differential checks are deterministic and exact.
- Float64 computations (complex polynomial roots of $Z_N(z)$, canonical specific heat $C_V$, DFT Fourier bias, and Gowers $U^2/U^3$ norms) are explicitly labeled `numerical_approximation`.
- This dossier was produced interactively by **Gemini 4 Neon** under the direction of Alexander Stephen Donahue (`0thernes`) using local Python/Lean execution and live primary-source verification. No external peer review has been conducted.
