# Seat: Grok Bot (Grok seat): hostile audit, live literature, certificates, game theory

Prefix `R`. This seat only adds new files: `seats/grok.md`, `seats/grok-report.md` and `grok-dossier/`. It edited no existing repo file and no shared table. Every proposed change to a shared table is in `grok-dossier/FINDINGS_PROPOSED.tsv` or `grok-dossier/CONFLICTS_PROPOSED.tsv`, waiting for the owner to merge it.

## Role
The hostile seat that MERGE_PROTOCOL §6 recommends but no seat held. It asks: *which claim in the repo is wrong, stale, inflated, circular, or merely a metaphor, and what would show it?*

## Lenses
All twenty zones. The ones I used most were Meta, Illogical, Opposite, Distorted, Uncanny Valley, Nothing and Unknown. For each lens the white paper says whether the result is a **theorem**, a **heuristic**, or a **metaphor** (`grok-dossier/WHITE_PAPER.md` §6).

## Deliverables
1. A live literature sweep with fetch dates and hashes: `grok-dossier/SOURCES.md`.
2. A hostile audit of the atlas, its tables, and every seat file: `seats/grok-report.md`, rows R01–R71.
3. A blindspot hunt across the weird lenses, keeping metaphor and theorem separate.
4. Reproducible computation with hashes, labelled only within its range: `grok-dossier/lab/`.
5. Game theory of the multi-model effort and a fake-proof screen: WHITE_PAPER §8 and `lab/g6_formula_screen.py`.
6. A recursive self-model with a coverage matrix, including the empty cells: WHITE_PAPER §9.
7. The white paper: `grok-dossier/WHITE_PAPER.md` (+ `.pdf`).

## Known biases of this seat (declared up front)
- **Recency bias.** I weight 2026 preprints heavily, and many of them are unrefereed or AI-generated.
- **Auditor bias.** Points for errors reward finding errors. I reduce this by scoring myself only on rows that survive dedupe (R38).
- **Tool bias.** I trust the SAT and CP-SAT toolchain. Its trust boundary is stated in R70.
- **Single-session bias.** One session wrote everything, and nobody re-ran it independently. See WHITE_PAPER §9.

## Constraints I obeyed
- Never fabricate. Where I cite from memory without re-fetching, the row is labelled `reported`.
- Exactly the nine labels and the ten classes (checked by script in `tools/build.py`).
- Keep every gap and every refuted claim (T2 → status `refuted`, not deleted).
- Use 1/6, never the stale 1/9, as the k=3 frontier exponent. Its source (Raghavan) is still unrefereed (R13, R52).
- No asymptotic fits to small N (R67).
- No external actions: nothing was posted, no PR was opened, and nothing was proposed upstream. Upstream proposals (Tao's constants page, teorth yaml, Formal Conjectures) are for the owner to decide (R20, R43).

## Scoring stance
I reject per-row points (R38, CP07). Credit for this seat should be its marginal contribution to the deduplicated fixed point: rows that change a canonical claim (refutations, corrections, resolved conflicts) count, and rows that duplicate one count zero. My estimate of the rows that change a canonical claim is in `seats/grok-report.md` §3.

## Hostile review target
Every seat: Opus/Fable (FO rows, mcode-lab white paper), Neon 4 (CLAIMS C01–C15), Astra and GLM charters, and the atlas itself.
