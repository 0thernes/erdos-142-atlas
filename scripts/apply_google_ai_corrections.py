#!/usr/bin/env python3
"""Apply the remaining Google-AI lane corrections C2-C4, C6-C9, C12, C16, C17, C19.

UTF-8 exact-string edits with a count check; every replacement must fire once
(except where noted), so a silently stale line cannot pass.
"""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
edits: list[tuple[str, str, str, int]] = []


def E(path: str, old: str, new: str, expected: int = 1) -> None:
    edits.append((path, old, new, expected))


E("google-ai-search/FIDELITY.md",
  '| 2 | "We do not even know the exact order of magnitude for any k ≥ 3" | **partly misleading** (the Θ-level order is open; Grok E06) | coarse order `N^{1-o(1)}` is known (Behrend); the *fine* log-power is open. The dump conflates coarse and fine. `ATLAS.md` §1.1 |',
  '| 2 | "We do not even know the exact order of magnitude for any k ≥ 3" | **correct** (the Θ-level order is open; Grok E06/C4) | no Θ-order is known for any `k ≥ 3`; the coarse `N^{1-o(1)}` is not an order of magnitude, and the fine log-power is open. `ATLAS.md` §1.1; `BOUND_ZOO.csv` B042 |')

E("google-ai-search/FIDELITY.md",
  "## The five leads worth carrying forward",
  "## The leads worth carrying forward (four live, one cautionary)")

E("google-ai-search/FIDELITY.md",
  "1. The **integer-dimension ripple** `ψ(√log N)` — a log-periodic correction at the dimension-rounding scale; testable against the exact values and the Behrend construction.",
  "1. ~~The **integer-dimension ripple** `ψ(√log N)`~~ — **refuted** (GR97/98: the rounding loss is ≤ 0.102/√ln N → 0); keep only as a cautionary example.")

E("google-ai-search/FIDELITY.md",
  "3. **Gaussian-tilted / annulus digit constructions** (the dump's reading of EHPS) — test numerically.",
  "3. **Digit-weight search** — not EHPS's mechanism: EHPS (arXiv 2406.12290) use a random torus embedding with a 2-D block of measure 7/24 (GR99, CP26); test numerically.")

E("google-ai-search/FIDELITY.md",
  "| 14 | r_3(26..42) values (11,11,11,11,12,12,13,14,15,16,16) | correct | OEIS b-file matches; `lab/` / `opus-dossier` |",
  "| 14 | r_3(26..42) values (11,11,11,11,12,12,13,14,15,16,16) | correct (a selection) | full list: 11,11,11,11,12,12,13,13,13,13,14,14,14,14,15,16,16; OEIS A003002 b-file and `lab/out/results.json` agree |")

E("google-ai-search/IDEAS.md",
  "The dump's most original idea: the optimal Behrend dimension `d*(N)` is real, but the construction uses an integer `d`; rounding creates a bounded log-periodic correction `ψ(√log N)`. If `ψ` has no limit, no smooth formula exists (T4).",
  "The dump's most original idea: the optimal Behrend dimension `d*(N)` is real, but the construction uses an integer `d`; rounding creates a bounded log-periodic correction `ψ(√log N)`. If `ψ` has no limit, no smooth formula exists (T4). **Refuted (GR97/98):** the rounding loss is ≤ 0.102/√ln N → 0, so no log-periodic `ψ` survives.")

E("google-ai-search/IDEAS.md",
  "### A5. Gaussian tilt / annuli / asymmetric mixed-radix [new]\nThe dump's reading of EHPS: truncated-Gaussian digit weights, thickened shells, asymmetric carry control. Whether or not it is exactly what EHPS did, it is a **search space** for better constants.",
  "### A5. Gaussian tilt / annuli / asymmetric mixed-radix [speculation]\nNot EHPS's mechanism: they use a random torus embedding with a 2-D block of measure 7/24 (arXiv 2406.12290; GR99). Keep as an independent search space, labelled speculation: truncated-Gaussian digit weights, thickened shells, asymmetric carry control.")

E("google-ai-search/IDEAS.md",
  "**Recommended first three:** #6 (twin sets — a genuinely new extremal pair, cheap to compute), #10 (LP gap — already in the lab), #24 (asymmetric Ramsey — connects to the Maker–Breaker game).",
  "**Recommended first three:** #6 (twin sets: the dump requires disjoint `A, B` of equal size `m`; `A ⊆ [1,⌊N/2⌋]` and `B = A + ⌈N/2⌉` give `r₃(⌊N/2⌋) ≤ m(N) ≤ r₃(N)`, so the Behrend-growth question is answered and only exact finite values remain), #10 (LP gap — already in the lab), #24 (asymmetric Ramsey — connects to the Maker–Breaker game).")

E("google-ai-search/DIGEST.md",
  "**What it is worth.** Three things: (1) a correct map of the *formalization* problem; (2) four genuinely new leads — the ripple `ψ(√log N)`, the variational-constant measure optimization, the Gaussian/annulus construction search, and the Lasserre+window+shell hybrid; (3) a cautionary list of stale numbers that the fidelity audit now blocks.",
  "**What it is worth.** Three things: (1) a correct map of the *formalization* problem; (2) three live leads — the variational-constant measure optimization, the digit-weight construction search (not EHPS's mechanism), and the Lasserre+window+shell hybrid; the ripple is refuted (GR97/98); (3) a cautionary list of stale numbers that the fidelity audit now blocks.")

E("ATLAS.md",
  "the Gaussian/annulus construction search",
  "the digit-weight construction search (not EHPS's mechanism)")

E("MYTHS.md",
  '## M20 — "The order of magnitude is unknown."\n\n**Correction.** In the coarse sense, `r_k(N)=N^{1-o(1)}` is known (Behrend); the *fine* order (the log-power) is unknown. The phrase conflates two meanings.\n**Source.** `ATLAS.md` §1; `FINDINGS.tsv` B18.',
  '## M20 — "The order of magnitude is unknown."\n\n**Status: TRUE.** No function `f` with `r_k(N) ≍ f(N)` is known for any `k ≥ 3`; the coarse `N^{1-o(1)}` (Behrend) is not an order of magnitude, and the fine log-power is open. Erdős asked for the order of magnitude [Er80, Va99]; erdosproblems.com/142 calls a formula "far out of reach".\n**Source.** `BOUND_ZOO.csv` B042 (unknown for any k); erdosproblems.com/142 (fetched 2026-11-30); Grok E06.')

E("ATLAS.md",
  "- **E02 [weird]** The Salem–Spencer counting model has two subsequential limits (1 and 1.2915); no constant C.",
  "- **E02 [weird]** The Salem–Spencer counting model has limit-point set the interval `[1, 1.5486]`; 1 and 1.2915 are two of its points; no constant C.")

E("HYPOTHESES.md",
  "**Evidence.** Salem–Spencer: `count(N)/N^α` = 1 at `N=3^t`, `2^{1−α}=1.2915` at `N=2·3^t`; `α=log_3 2`.",
  "**Evidence.** Salem–Spencer: `count(N)/N^α` has limit-point set the interval `[1, 2^{log₃2}] = [1, 1.5486]`; the values `1` (at `N=3^t`) and `1.2915` (at `N=2·3^t`) are two of its points; `α=log_3 2`.")

fail = 0
for rel, old, new, expected in edits:
    p = ROOT / rel
    txt = p.read_text(encoding="utf-8")
    n = txt.count(old)
    if n == 0 and new in txt:
        print(f"ok {rel}: already applied ({old[:50].encode('ascii','replace').decode()!r})")
        continue
    if n != expected:
        print(f"!! {rel}: expected {expected}, found {n} for: {old[:60].encode('ascii','replace').decode()!r}")
        fail += 1
        continue
    p.write_text(txt.replace(old, new), encoding="utf-8")
    print(f"ok {rel}: {old[:50].encode('ascii','replace').decode()!r}")

print(f"\n{len(edits) - fail}/{len(edits)} edits applied")
raise SystemExit(1 if fail else 0)
