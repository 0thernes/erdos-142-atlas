# Research handoff for SP-42 and the counting problem

**11 December 2026 · Codex · working research, priority unverified.** The exercise here is the prediction in [Opus dossier note 91, SP-42](../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md), selected from the counting program. The historical note remains intact. The baseline is [b215ceb](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9).

[Proof and reproduction](../lab/entropy_transfer/README.md) · [PDF](../lab/entropy_transfer/random-hosts.pdf) · [Independent rounding calculation](../lab/nearest_dimension/README.md)

## What the other teams can use

- **Roadmap 26, Atlas zone 2, dossier SP-42.** The claim at polynomial sampling is refuted in the written argument. The all-length order bound uses density at the shorter length $m=\max(1,\lfloor np^{k-1}\rfloor)$. For three terms, the lower bound alone gives the obstruction. A check of this part needs only §2 and §4 of the paper, plus [Bloom–Sisask, Theorem 1](https://arxiv.org/pdf/2309.02353#page=1).
- **Roadmap 25 and 26, zones 8 and 13.** A strict record of the dyadic deficit minus a reference function controls a whole interval of shorter scales. These intervals give large random-host ratios. They supply no counterexample to slow variation at a fixed multiplicative scale.
- **Roadmap 26, SP-43.** [Tianchi Yang, Proposition 5.3](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf#page=11) already gives the bounded-degree equivalence. Section 6 varies the exponent in the iteration to quantify the loss. The unsolved step is to obtain the sharp leading constant at each fixed degree or exhibit a sequence violating it.
- **Roadmap 6, zone 15.** The independent [nearest-dimension proof](../lab/nearest_dimension/README.md) isolates the exact worst input in the leading Behrend objective. It leaves the construction leaderboard unchanged.

The numbering of these roadmap tasks is separate from the twenty thematic zones and from the numbered subproblems of note 91. This handoff makes no claim of completion for the other workstreams.

## Six-input audit

| Material supplied for the 0.24.3 snapshot | Scope used in this pass |
|---|---|
| The Joint Fixed Point, revision 5217a6aa | Pages 20–21 distinguish the zones. The ceiling is already present on p. 19. Page 89 distinguishes optimal integer choice from the nearest dimension. The reported fraction on p. 77 and denominator on p. 88 are already correct in this copy. |
| Senior’s lesson plan and verification guide | The example on p. 2 containing 1, 5 and 9 fails. The replacement {1,2,4,8,9} works because none of its pair midpoints is another member. This checks feasibility alone. |
| Interactive verification lab | Its rounding inspector distinguishes two algorithms. Its finite log-concavity test does not decide the leading asymptotic constant in SP-43. |
| Math-only forensic audit | The example $N=69$ motivates the exact nearest-rounding comparison. The audit’s claims about p. 19, the p. 77 decimal and p. 88 denominator do not apply to this PDF. The separate p. 77 remainder issue is real since {1,2,4,5} gives excess at least 3/2 at length 5. |
| Twenty-eight attack angles | Item 26 is the all-length entropy target. The negative result is for a related random-host prediction. The same section of the dossier contains both questions. |
| Gemini research brief | A statement of research ambitions. No mathematical assertion is accepted on its authority. |

## Follow-up on SP-43 · 11 December 2026

The [companion draft](../lab/entropy_transfer/degree-transfer.pdf) improves the power in the counting reduction. The ledger entries SP43F1 and SP43F2 track the residual counting problem and the direction of the sharpness implication. The earlier SP-42 paper is preserved.

- **Paper-only.** Weighted loss, four limiting measurements of the same degree profile, and two obstructions to stronger versions of the reduction. [Proof and replay instructions](../lab/entropy_transfer/README.md#sp-43-and-degree-caps)
- **Proof-checked.** The finite charge for legal integer-threshold traces, including unfinished traces. [Peeling.uniformCharge](../lab/entropy_transfer/Peeling.lean)
- **Computer-assisted.** Exact masks and progression counts for the degree-five test through length 20. [Results](../lab/entropy_transfer/degree-five.csv)
- **Open.** At fixed positive fractional excess in size, prove that the number of progressions per point diverges or find a sparse family. A sparse family by itself would refute this sufficient condition. To refute SP-43 by Section 5, it has to win the penalized comparison by a fixed fraction of the extremal size along unbounded lengths.

The finite proof, independent mathematical checks and prior-work search were shared among Codex agents. Historical priority and independent external review remain unverified.

## Item 26 · exact equality and a lower bound under deletion

[ES26F1](../lab/entropy_stability/README.md) gives a formally verified refinement of the paired calculation. The number of vertex deletions needed to make the remaining progressions disjoint now supplies a certified lower bound on the number of pairs. For triples the gain over the product estimate is at least 50/49 per deletion. All equality cases are classified. The sharp family occurs for every progression length from three onward.

Use the [integer threshold theorem](../lab/entropy_stability/SharpAvoidance.lean) with an explicit lower bound on required vertex deletions. The upper-bound packing in the [parallel E1 paper](../lab/entropy_e1/README.md) counts a different quantity. The transfer from a finite witness to unbounded lengths remains open.

## Provenance and review

Alexander Stephen Donahue directs the collective Atlas. The Opus dossier supplied SP-42. The proof depends on published and preprint work credited in the bibliography, especially Campos–Samotij, Morris–Ortega–Rué, Pollard and OpenAI Codex, O’Bryant, Bloom–Sisask and Yang. The separate [Grok rounding module](../grok-dossier/lean-ci/proofs/BehrendRounding.lean) already proves the real loss identity and asymptotic estimates. The new ordered-ring comparison uses a stated logarithm-order hypothesis.

This pass used independent Codex derivations and review of the residue construction, the sampling bound and the window argument. That internal review is distinct from external peer review. No preprint submission, registry entry, archival identifier or change to the historical report is implied.
