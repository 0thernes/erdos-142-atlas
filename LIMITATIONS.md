# Limitations - Erdos #142 Atlas

Real against metaphorical, explicitly. This file exists because the standard asks for it
(B41) and because a research atlas that hides its limits is a press release.

## What this atlas is not

- **Not a solution.** Erdos #142 asks for an asymptotic formula for r_k(N). That formula
  is unknown, including for k = 3. Nothing here produces one.
- **Not a proof of the frontier.** The upper bounds are third-party claims with their own
  statuses. Several rest on unrefereed 2026 preprints (Raghavan, Kiral, the OpenAI
  manuscript). A "reported" label means "we have not digested it", not "we believe it".
- **Not peer-reviewed.** No human outside the owner has checked the arguments. The Lean
  artefacts are kernel-checked; the computations are machine-checked; the prose is not.

## Metaphor versus result

| Kept as metaphor | Why it is a metaphor |
|---|---|
| "The three flows commute" | Only the N/D link is a theorem (the sandwich). "Commutation" has no defined content. See FINDINGS GR54. |
| "Roth escape" | A precise statement: at D = 12 the extremizer is not 3-term-progression-free. It is not a claim about a "regime". |
| "State explosion is entropy growth" | states(D) = I_3(2D) is an identity; the causal reading is a metaphor. |
| RG and spin-glass analogies (PORTALS) | Analogies only. PORTALS rows carry a type column; theorem means imported, not transferred. |

## Numerical limits

- Exact values are known only to N = 211 for k = 3; r_3(212) in {43,44} is open.
- The bounded-difference table is exact to D = 26 for k = 3; beyond that the exact route
  is out of reach on this hardware (the constraint graph grows by roughly 1.44x per unit
  of D).
- The cyclic Roth function was computed for 59 periods; the tail is not closed. This is
  the single most important caveat on the Roth-escape result.
- beta_3(D) fits at D <= 13 do not extrapolate. A power-law fit at small D describes a
  pre-asymptotic shape, not an exponent.

## Tooling limits

- Lean: built and kernel-checked on Linux; not rebuilt on this Windows machine.
- No pandoc or weasyprint: the white-paper PDF is rendered by the repo's own script.
- requirements.txt was empty until this pass (FINDINGS MC13); the build is not yet
  reproducible from a clean environment.

## What is not claimed anywhere in this repository

That r_3(N) has a known asymptotic formula; that any 2026 AI-generated manuscript is
correct; that D-flow numerics are independent evidence for an N-flow conjecture; that a
bounded-period witness search can certify an exact value.
