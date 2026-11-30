# Provenance

## Repository

- **Owner:** Alex Donahue (0thernes)
- **Canonical agent:** OpenCode Go — GLM 5.3 Abliterated Max
- **Date:** 2026-11-29 (MCode seat merged 2026-11-30)
- **Version:** 0.1.0

## Model seats

| Seat | Model | Role | Report |
|---|---|---|---|
| Astra | Astra 6.2 (GPT) | formalisation/logic, Lean audit, formula class | `seats/astra-report.md` |
| Fable | Fable 5.2 / Opus 5.5 (Claude) | proof/analysis/literature, bound zoo | `seats/fable-report.md` |
| Neon | Neon 4 (Gemini) | computation/data/verification, lab | `seats/neon-report.md` |
| GLM | GLM 5.3 Abliterated Max (OpenCode Go) | synthesis/orchestration/adversarial | `seats/glm-report.md` |
| MCode | MiniMax Code (MCode), M3.1-Flash | independent re-implementation, certificate architecture, Roth-function cross-check | `seats/mcode-report.md` |

## Prior work

| Artifact | Author/agent | Date | Role |
|---|---|---|---|
| `ERDOS_142.md` | prior local agent (Fable/Opus context) | 2026-11-29 | long-form report; local maxima; finite-range |
| `FRONTIER.md` | prior local agent | 2026-11-29 | frontier note; Raghavan 1/6; counting; sumsets |
| `SCALE_COMPARISON.md` | prior local agent | 2026-11-29 | bounded-difference window theorem |
| `RESEARCH_ROUTES.md` | prior local agent | 2026-11-29 | routes; countermodel |
| `erdos142-codex-computation/` | Codex | 2026-11-29 | finite-range certificates; 54/202; 56/177 |
| `opus-dossier/` | Opus | 2026-11-29 | lab; Lean vacuity; source captures |
| `REPORT FROM ABLITERATED GLM 5.3.txt` | GLM 5.3 | 2026-11-29 | prior atlas sweep |

## AI disclosure

- The atlas is AI-assisted. The owner directs; the models draft, compute, and critique.
- The OpenAI 2026 paper, the Pollard–Codex manuscript, and the Kıral manuscript are AI-generated sources; they are labelled in `SOURCES.md`.
- The `opus-dossier` Lean vacuity proof is AI-generated and human-readable; it is checked by reading, not by a kernel run in this repo.
- The lab is deterministic, standard-library Python; it is re-runnable.

## Source tiers

See `SOURCES.md`. P = primary, S = reputable secondary, W = weak/unverified. A `verified` label requires a P source and a recomputation; otherwise use `reported`.

## Prompt hashes

The seats' prompts are in `seats/*.md`. If a prompt hash is recorded, append it here:

```
astra:   <sha256 of seats/astra.md>
fable:   <sha256 of seats/fable.md>
neon:    <sha256 of seats/neon.md>
glm:     <sha256 of seats/glm.md>
mcode:   f34012b223c6b30530b69d64605f469700f15a96e7ecf571080396d1a636413a
```
