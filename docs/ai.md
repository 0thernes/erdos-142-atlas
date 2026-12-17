# AI components: pinning, evaluation and budget

The standard asks (B40) for AI components to be pinned, evaluated and budgeted. This
repository's AI components are model seats, not a runtime dependency.

## Components

| Component | Pin | Where | Budget |
|---|---|---|---|
| Astra 6.2 (GPT) | seat charter | seats/astra.md | one report of at most 2,000 words per session |
| Fable 5.2 / Opus 5.5 (Claude) | seat charter | seats/fable.md | one report of at most 2,000 words per session |
| Neon 4 (Gemini) | seat charter | seats/neon.md | one report of at most 2,000 words per session |
| GLM 5.3 Abliterated Max (OpenCode Go) | seat charter | seats/glm.md | one report of at most 2,000 words per session |
| MCode (MiniMax Code) | seat charter | seats/mcode.md | one report of at most 2,000 words per session |

## Budget policy

- **No seat may spend unbounded compute.** The hard ceiling for a single seat is one
  report and one claim table per session; a seat that needs more files a problem finding
  and waits.
- **No seat may run an unbounded search.** Exact searches are capped by the state
  explosion forecast in ATLAS.md section 3.5: the per-cutoff graph grows about 1.44x per
  unit of D, so a cutoff is attempted only while it fits the declared budget (rough
  ceiling 10M states, about 6 GB resident).
- **Report the observed failure.** The Python runs at cutoffs 19 and 20 exhausted memory.
  See lab/out/beta3_D19.err and lab/out/beta3_D20.err. The independent result is B052.
- **Model-generated sources are labelled, not trusted.** A manuscript produced by a model
  is labelled paper-only or weaker until a human digests it; the tier is the lower label.

## Evaluation

- evals/ holds the regression evaluations that keep model-generated content honest:
  citation integrity (every cited identifier resolves and its title matches), register
  schema (class, label and status whitelists), and claim-to-evidence linkage.
- The auto-research harness (autoresearch/evaluate.py in the sibling mega-atlas
  repository) is the immutable scoring oracle for its own repo and is never modified.
