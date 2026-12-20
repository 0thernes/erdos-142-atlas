# Index — Erdős #142 Atlas

The [source version](VERSION), the [published tag](https://github.com/0thernes/erdos-142-atlas/releases/latest) and the [five-paper edition](papers/suite/README.md) have separate records. Cite a commit for results added after a tag.

[Strict quarter theorem](lab/strict_quarter/README.md) · [Unmatched triples](lab/entropy_sharp/README.md) · [Conditional cap-set transfer](lab/capset_world_record/README.md) · [Exact sizes and the Fourier comparison](https://github.com/0thernes/erdos-142-frontier-dossier/tree/42830d73ff6a233e67ae48fe2eaec8ca1171cc3e/lab/fourier_direct)

[Two-band density](lab/prefix_barrier/README.md) · [Five-term coefficient](lab/five_uniform/README.md)

[Two power comparisons](lab/order_criterion/README.md) · [Issue 6 operator check](lab/behrend_issue6_exact/SHIFT.md)

[Three-part interval bounds](lab/three_part_splits/README.md) · The least additive constant at coefficient 14 lies in [3/5, 9/5]. The upper bound also holds at coefficient 7. [Proof](lab/three_part_splits/Endpoint.lean) · [Finite search](lab/three_part_splits/check.py)

[Prime-length transversals](lab/prime_thresholds/Grid.pdf) · [Mixed thresholds](lab/prime_thresholds/Thresholds.pdf) · [Local curvature](lab/local_curvature/Curvature.pdf) · [Reproduction and proof boundaries](lab/prime_thresholds/README.md)

[Five-term construction](lab/scale_stability/FiveTerms.pdf) · [Density stability](lab/scale_stability/Stability.pdf) · [Lean proofs and replay](lab/scale_stability/README.md) · [Roadmap audit](lab/scale_stability/audit.md) · [Tower comparison](docs/TOWER_COMPARISON.md)

A map of every canonical file, its status, and its role. Prior work is listed separately; it is evidence, not canonical.

**[Uniform prefix approximation](docs/UNIFORM_PREFIX.md) · [Paper](lab/uniform_prefix/Paper.pdf) · [Lean verification](lab/uniform_prefix/README.md) · [Issue 6 arithmetic](lab/issue6_review/README.md).** One infinite set simultaneously retains at least $1-(4+o(1))/k$ of every finite optimum as $k$ grows. At $k=9$, keeping 16 sites out of 17 limits the count at 26 to 22 although the optimum there is 23. The fixed-$k$ asymptotic remains open.

## Front door

- [Two-state growth enclosure](lab/two_state_audit/README.md) · [Claim comparison](lab/two_state_audit/comparison.md) · [Paper](lab/two_state_audit/Enclosure.pdf) · [Lean statement](lab/two_state_audit/TwoState.lean)

- [Counting and external tower checks](https://github.com/0thernes/erdos-142-atlas/releases/tag/counting-v1.0.0) · [Proof, supplement and replay](lab/entropy_distance/README.md) · [Comparison for issue 6](docs/research/REFLECTION_DOUBLING.md)

- [Atlas v0.25.0 release notes](docs/RELEASE_v0.25.0.md) · Research highlights, evidence and replay instructions.

- [Affine tower ceiling](lab/affine_ceiling/README.md) · [Paper](lab/affine_ceiling/paper.pdf) · [45 axiom reports](lab/affine_ceiling/axioms.txt) · [21-topic audit](lab/partition_law/coverage.md)

- [Dyadic sampling and interval splits](lab/dyadic_splits/README.md) · Sharp finite estimate, uniform block inequality and equivalent doubling criteria. [Proofs](lab/dyadic_splits/Energy.lean) · [Roadmap audit](lab/dyadic_splits/STATUS.md)

- [Joint profiles and adjacent ratios](lab/power_profiles/README.md) · Countable selection, two simultaneous ratios or eventual decay, and the 7/26611 upper double logarithmic density bound. [Article](lab/power_profiles/Profiles.pdf) · [Research audit](lab/power_profiles/ROADMAP.md) · [Archived source](https://archive.softwareheritage.org/browse/directory/89ea1c9ef569423a1004ad287c924b82eae79126/) · [Least future gap and extended Lean verification](lab/profile_supplement/README.md)

| File | Status | Role |
|---|---|---|
| `README.md` | [source edition](VERSION) | one-line purpose, corrected frontier, quickstart, map |
| `AGENTS.md` | [source edition](VERSION) | canonical agent entry point; identity; rules; traps |
| [Adjacent gaps and infinite prefixes](lab/persistent_gap/README.md) | proof-checked | Infinite prefix bound, sharp buffers, delayed comparison and a Rankin lower estimate |
| [Repeated squaring](lab/dyadic_sampling/README.md) | proof-checked | Sharp subadditive sampling factor and a vanishing criterion for the three-term interval maximum |
| [Attack 18](lab/attack18/README.md) | computer-assisted | At most 19 pairs of a common sum for 44 points in [212] and at most 48 seed points for 65 in [365] after the [endpoint charge search](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365) |
| `ATLAS.md` | [source edition](VERSION) | master synthesis (the long read) |
| [Adjacent ratios, #27](lab/adjacent_windows/README.md) | derived, unrefereed | [Density-one power intervals](lab/adjacent_windows/paper.pdf), [Lean reduction](lab/adjacent_windows/Windows.lean) and size-model obstruction |
| [Five thirds](lab/five_thirds/README.md) | proof-checked, unrefereed | [Rational interpolation and a 29-row proof](lab/five_thirds/Envelope.pdf) |
| [SP-34](lab/uniform_doubling/README.md) | proof-checked, unrefereed | [Seven scale comparisons](lab/uniform_doubling/Doubling.pdf) and the [audit of targets 8–28](lab/uniform_doubling/coverage8-28.md) |
| [Attack 25](lab/exceptional_cutoffs/README.md) | derived, unrefereed | [Cutoff comparison paper](lab/exceptional_cutoffs/cutoffs.pdf), four finite Lean modules and [45 ratios](lab/exceptional_cutoffs/ratios.tsv) |
| [Item 26, deletion distance](lab/entropy_distance/README.md) | proof-checked finite bound and counterexample | [Paper](lab/entropy_distance/distance.pdf) and [items 8–28 review](lab/entropy_distance/ROADMAP.md) |
| [Item 26, sharp overlap penalty](lab/entropy_e1/README.md) | finite Lean proof, paper-only transfer | [Manuscript](lab/entropy_e1/crossing.pdf), exact equality examples and the degree-one test for E1 |
| [Counting exchanges](lab/entropy_exchange/README.md) | proof-checked | [Paper](lab/entropy_exchange/exchange.pdf), [Lean](lab/entropy_exchange/ExchangeBounds.lean) and [interval search](lab/entropy_exchange/optima.txt) |
| [Roadmap items 8–28](lab/partition_law/coverage.md) | derived | Crosswalk of the 21 targets, their evidence and unresolved claims |
| [Sharp avoidance and equality](lab/entropy_stability/README.md) | proof-checked | [Finite deletion theorem](lab/entropy_stability/sharp-avoidance.pdf), [standalone Lean 4](lab/entropy_stability/SharpAvoidance.lean) and [independent enumeration](lab/entropy_stability/verify_stability.py) |
| [SP-43 under a degree cap](lab/entropy_transfer/degree-transfer.pdf) | paper-only | [Finite charge proof](lab/entropy_transfer/Peeling.lean) and [exact triple search](lab/entropy_transfer/degree-five.csv) through length 20 |
| [Random hosts and SP-42](lab/entropy_transfer/README.md) | derived, unrefereed | [Working paper](lab/entropy_transfer/random-hosts.pdf), finite Lean proofs and [nearest-dimension comparison](lab/nearest_dimension/README.md) |
| [Fixed two-state tower](lab/two_sided_tower/README.md) | computer-assisted | Two-sided growth test for [issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6). [Paper](lab/two_sided_tower/Enclosure.pdf) and [operator norm proof](lab/two_sided_tower/NormGrowth.lean). |
| [Sharp copy threshold](lab/sharp_copies/README.md) | paper-only | Product inequality with sharp coefficient 128/9. [Block calculations](lab/sharp_copies/SharpCopies.lean) and [energy limit](lab/sharp_copies/Window.lean) are proof-checked. |
| [Exact cardinality](lab/exact_cardinality/README.md) | proof-checked | Finite transfer to exact size. The [paper](lab/exact_cardinality/ExactSize.pdf) includes separate written and conditional results. [Roadmap review](lab/exact_cardinality/CAMPAIGN.md) covers items 8–28. |
| [Item 12, Fourier mixtures](lab/lasserre_fourier/README.md) | paper-only | [All-order Lasserre lower bound draft](lab/lasserre_fourier/FourierLasserre.pdf), finite replay and partial Lean verification |
| [Dyadic regularity](lab/dyadic_regularity/README.md) | proof-checked | Relative oscillation, all shorter intervals on good shells and a sharp scalar modulus. [Evidence review for 8–28](lab/dyadic_regularity/ROADMAP.md) |
| [Interval Lasserre at 17](lab/interval_l2_13/README.md) | computer-assisted | Exact value 8, optimal 42-simplex, and [limits on the interval density](lab/interval_l2_13/interval.pdf) from 384/2687 to below 0.27624251 |
| [Shortest Lasserre interval](lab/angle16/README.md) | proof-checked interval, computer-assisted cyclic | At eight sites level three is 4 while positive level two reaches 4.00304. Cyclic checks at 23 and 29. |
| [Exact positivity order](lab/edge_moments/README.md) | general signed functional, seven Lean modules and exact threshold | [Supplement](lab/edge_moments/ExactOrder.pdf) |
| [Sharp localizing degrees](lab/edge_transfer/README.md) | proof-checked finite theorem, conditional limit in Lean | Exact SOS threshold and [audit of 21 roadmap items](lab/edge_transfer/Roadmap.md). |
| [Behrend 4c, six side stages](lab/behrend_4c/README.md) | computer-assisted | Exact lower witness at λ = 0.5603029834, fixed-cut upper witness at 0.560302961, [paper](lab/behrend_4c/paper.pdf) and continuous Green–Wolf transfer in Lean |
| [Five-term bound and stability criterion](lab/scale_stability/README.md) | proof-checked finite results | [Five-term paper](lab/scale_stability/FiveTerms.pdf), [stability paper](lab/scale_stability/Stability.pdf), [roadmap audit](lab/scale_stability/audit.md) |
| [P11 staircase and digit lifts](lab/p11_staircase/README.md) | computer-assisted | [Five-term bound](lab/p11_staircase/paper.pdf), four-term obstruction, exact window certificates and 686 finite cases |
| [Angle 22, exposed coefficients](lab/stride_centers/README.md) | proof-checked finite theorem, paper-only asymptotics | [All chords and tilted size limits](lab/stride_centers/Exposed.pdf), [Lean](lab/stride_centers/Center.lean), [exact tests](lab/stride_centers/evidence.json) and [audit of items 8–28](lab/stride_centers/CAMPAIGN.md) |
| [Angle 22, adjacent coefficients](lab/adjacent_coefficients/README.md) | proof-checked finite results, paper-only asymptotics | [Two-sided estimates and large strides](lab/adjacent_coefficients/Bulk.pdf), [verification](lab/adjacent_coefficients/verification.json) and [findings](lab/adjacent_coefficients/FINDINGS.tsv) |
| [Problem 22, coefficient shape](lab/interval_shape/README.md) | computer-assisted, paper-only | [Complete rows through 80](lab/interval_shape/summary.csv), [theory](lab/interval_shape/shape.pdf), four Lean files and [companion findings](lab/interval_shape/FINDINGS.tsv) |
| [Finite witnesses](lab/finite_windows/README.md) | proof-checked | [Finite prefix criterion and limiting equality](lab/finite_windows/Finite.pdf). |
| [Behrend tower comparisons](lab/tower_update/README.md) | reported | [Exact coefficient brackets](lab/tower_update/results.txt) and external transfer obligations for issue 6. |
| [Missing fibres and exact cutoffs](lab/fibre_growth/README.md) | proof-checked | [Projection theorem](lab/fibre_growth/Fibres.pdf) and the formal plateau, strict rate and spacing corollaries. |
| [Strict growth for reducible sets](lab/strict_cube/README.md) | proof-checked | [Cube theorem and strict rate](lab/strict_cube/Cube.pdf) answering Remark 7.4 for odd primes. |
| [Window deficits](lab/period_transfer/README.md) | proof-checked | [Cyclic transfer and two-scale separation](lab/period_transfer/PeriodTransfer.pdf) for finite periodic words. |
| [Roadmap review, 8–28](lab/roadmap_review/ROADMAP-08-28.md) | verified | 21 scope assessments with 46 pinned Git blobs. |
| [Cap-set constant 4a, 32 steps](lab/capacity32/README.md) | computer-assisted | [Conditional Λ > 2.22965686417](lab/capacity32/paper.pdf) using Lu’s filling result. Two exact checks and Lean synchronization. |
| [Two-state displacement replay](lab/behrend_issue6_exact/README.md) | computer-assisted | [Independent code](lab/behrend_issue6_exact/independent.py), [exact results](lab/behrend_issue6_exact/exact.txt), [open review](https://github.com/0thernes/erdos-142-atlas/issues/6) |
| [Signed Behrend kernels](lab/behrend_signed_radius/README.md) | proof-checked | [Signed weight and spectral radius](lab/behrend_signed_radius/SignedRadius.lean), [note](lab/behrend_signed_radius/radius.pdf), [proof log](lab/behrend_signed_radius/verification.txt) |
| [Five blocks and interval growth](lab/five_blocks/README.md) | proof-checked | [Sharp doubling for lengths at least four](lab/five_blocks/Lower.lean) and [growth above 55/34](lab/five_blocks/Five.pdf). The triple case of [issue 7](https://github.com/0thernes/erdos-142-atlas/issues/7) remains open. |
| [Sharp density variation](lab/scale_limits/README.md) | proof-checked | [Three real limits](lab/scale_limits/Sharp.lean), [prime input](lab/scale_limits/Deliver.lean) and [replay](lab/scale_limits/BUILD.md). |
| [Saturation and dyadic losses](lab/scale_windows/README.md) | proof-checked | [One-offset family](lab/scale_windows/One.lean), [finite inverse test](lab/scale_windows/Product.lean), [scope and audit](lab/scale_windows/AUDIT.md) |
| [Behrend depth limit](lab/behrend_depth_limit/README.md) | paper-only | [Sharp norm](lab/behrend_depth_limit/Sharp.lean), [finite search and scope](lab/behrend_depth_limit/joint.pdf), [roadmap items 8–28](lab/behrend_depth_limit/LANES.md) · [Zenodo 1.0.0](https://doi.org/10.5281/zenodo.25120437) · [All versions](https://doi.org/10.5281/zenodo.25120436) · [Software Heritage](https://archive.softwareheritage.org/swh:1:dir:5101d9a75e8ce2205771a68d7677f40cbfd284d8/) |
| [Behrend 4c, five side stages](lab/behrend_depth5/README.md) | computer-assisted | [Fixed-cut enclosure](lab/behrend_depth5/COMPARISON.md) from 0.560302983300 to 0.560302983399, [conditional application](lab/behrend_depth5/depth-five.pdf), two checkers and 16 Lean lemmas |
| `INDEX.md` | [source edition](VERSION) | this file |
| `VERSION` | [source edition](VERSION) | version used by the citation file |
| `CHANGELOG.md` | [source edition](VERSION) | history |
| `HARDENING_LOG.md` | [source edition](VERSION) | verification runs, issues |
| `LICENSE` | Apache-2.0 | whole repository (v0.4.0); OEIS data CC BY-SA 4.0; third-party terms in `NOTICE` |
| `NOTICE` | Apache-2.0 | copyright and third-party licenses |
| `CITATION.cff` | [source edition](VERSION) | citation metadata |
| `SECURITY.md` | [source edition](VERSION) | private reporting |
| `CONTRIBUTING.md` | [source edition](VERSION) | direct-to-main workflow |
| `CODE_OF_CONDUCT.md` | [source edition](VERSION) | Contributor Covenant |
| `SUPPORT.md` | [source edition](VERSION) | where to ask |
| `ROADMAP.md` | [source edition](VERSION) | now/next/later |

## Research registers

| File | Rows | Role |
|---|---:|---|
| [FINDINGS.tsv](FINDINGS.tsv) | live | findings, ten classes, evidence, next, status, label |
| [BOUND_ZOO.csv](BOUND_ZOO.csv) | live | bounds, 1953–2026, with source and proof status |
| `ZONES.csv` | 80 | 20 zones × 4 lenses |
| `PORTALS.csv` | 88 | adjacent domains, distance, risk |
| `CROSS_MODEL.md` | — | sibling dossiers, dedupe status, state-space identity |
| `HYPOTHESES.md` | — | T1–T5, O-C1, D1/D2, E1, S1, N1/N2 |
| `PROGRAMS.md` | 15 | programs, first experiments, VOI |
| `FORMALIZATION.md` | — | Lean audit, vacuity, bugs, #3 |
| `MYTHS.md` | 20 | misreadings |
| [SOURCES.md](SOURCES.md) | live | source spine, tiers, dates |
| `DEDUPE.md` | — | corecursive dedupe spec + 54/202 case |
| `SELF_MODEL.md` | — | three fixed points, self-audit |

## Lab, SAT, Lean and Site

| File | Role |
|---|---|
| `lab/analysis.py` | exact values, defect, D-flow, dedupe; writes `lab/out/` |
| `lab/sat/` | zero-dependency SAT starter kit, CDCL+RUP solver, dual independent DRAT/RUP verifiers, LRAT bridge, and receipts |
| `lab/z64_control/` | complete 11/11 order-64 abelian 4-AP-free census closing $\mathbb{Z}_{64} = 24$ (OI07) |
| `lean/` | zero-Mathlib Lean 4.35.0 Lake project (`273` default targets, `425` `lean_lib` modules, `634` proved-tier files, `13,960` proved theorems, `1,372` total audited axioms across 28 `Verify*Axioms.lean` files, `0` sorries), including `Lasserre3CapSetPoly/Aff/Barrier`, `SA2UniversalAndK11Exact`, `VerifyV023Axioms`, `MultiSpeciesReducibleTower`, `SubKrawtchoukUniversalLoc`, `Q8ExactThresholdCert`, `UniversalCriticalLasserre`, `UniversalRookDuality`, `CriticalLasserreLinearBarrier`, `Order64Exponent4Classification`, `RookFolnerExactExt`, `AvoiderEnforcerK4Unconditional`, `TiltedReducibleTower`, `LasserreLocalizingExact`, `KrawtchoukLocalizingHypergraphs`, `ZeHuaLuCapSetCert`, `FrontierV022Cert`, `FrontierV023Cert`, and standalone zero-import `lean/palomar_capset_l3/` + `lean/palomar_multispecies_chain/` + `lean/palomar_v023_critical_duality/` + `lean/palomar_critical_lasserre/` + `lean/palomar_tilted_unified/` |
| `papers/journal/` | 13 single-topic Playbook v1.3 Gold Standard AMS-LaTeX manuscripts (`papers/journal/INDEX.md`, including Paper 12 `paper12-tilted-towers-and-unified-frontiers/`), guarded by `lab/tests/test_journal_papers.py` |
| `lab/neon_spectral_sos/` | standalone 18-module 5-kernel Lean 4.35.0 Spectral/SoS project (`46` theorems) & 4-figure AMS-LaTeX preprint (`Donahue_2026_erdos142_spectral_sos_frontier.pdf`): $L_2(H_3(N)) \ge N^{2/3}/2$, cyclic $5\le p\le 37$/$p=41$ gap, interval $L_2 < 0.400$, and 0-axiom 3-AP Avoider–Enforcer parity paradox |
| `papers/four-pillar-frontier/` | standalone AMS-LaTeX flagship preprint (`four_pillar_frontier.pdf`): Four-Pillar unification (Lasserre/SoS, Avoider–Enforcer oscillations, order-16/32/64 groups, exact $s_4(1\text{--}46)$ & $s_5(43^t)$) |
| `papers/nonabelian_staircase/` | standalone AMS-LaTeX flagship preprint (`erdos142_commutator_staircase.pdf`): 5-group Order-64 Commutator Rigidity Staircase ($36 > 34 > 32$ + $Q_8 \times Q_8 = 28$, `112,319`-step Binary-Totalizer Lean LRAT) |
| `papers/affine-folner-chain/` | standalone AMS-LaTeX flagship preprint (`dist/Donahue_2026_erdos142_affine_folner_chain.pdf`): Affine Følner chains, exact Q6 $= 6/13$, and Rook-Placement Sherali–Adams hierarchy |
| `papers/exact-barriers-order64-saturation/` | standalone AMS-LaTeX flagship preprint (`erdos142_barriers_sat_order64.pdf`): Exact saturation barriers, order-64 complete abelian atlas, and prime-base sub-$N^{4/5}$ lifting |
| `papers/frontier_chain/` | standalone AMS-LaTeX specialist monograph (`erdos142_q14_q9_k6_frontier.pdf`): `Q14 M_MF(5) = 28`, `Q9 N = 104` break, `k = 6` cyclic ceiling `≤ 2/3`, dual `T5.13`, `H_5 = 42` |
| `papers/chained_frontier/` | standalone AMS-LaTeX technical monograph (`erdos142_chained_breakthroughs.pdf`): `E34`, `Z_4^n` rank dichotomy, `β_6(7..11)`, Eshkol/Moonlab/QRNG bridges |
| `site/` | generated GitHub Pages multi-AI research dossier (`https://0thernes.github.io/erdos-142-atlas/`) |
| `mcode-lab/` | MCode independent track: own solver, three-route cross-validation, Roth-function probe, focused white paper |
| `lab/out/results.json` | full results (exact, defect, dyadic, ratios, β, fits, dedupe) |
| `lab/out/beta3.csv` | β_3(D), D=1..18 (checked 2026-12-01) |
| `lab/out/summary.md` | human-readable summary |
| `lab/tests/` | output-based regression tests (`python -B -m unittest discover -s lab/tests`) |
| `scripts/gen_tables.py` | regenerates the four tables |

## Seats

| File | Role |
|---|---|
| `seats/astra.md` | Astra 6.2 charter: formalization/logic |
| `seats/fable.md` | Fable 5.2/Opus 5.5 charter: proof/analysis/literature |
| `seats/neon.md` | Neon 4 charter: computation/data/verification |
| `seats/glm.md` | GLM 5.3 Abliterated Max charter: synthesis/adversarial |
| `seats/mcode.md` | MCode (MiniMax Code) charter: independent re-implementation, certificate architecture, Roth-function cross-check |
| `seats/MERGE_PROTOCOL.md` | claim graph merge, conflicts, credit |

## Docs

| File | Role |
|---|---|
| `docs/architecture.md` | repo layout, data flow, provenance |
| `docs/SYSTEM_DESIGN.md` | Mermaid architecture, pipeline, Lean-coverage, entity and CI diagrams |
| `docs/TERMINOLOGY.md` | canonical symbols, log bases, colliding terms and typography register |
| `docs/CHECKLIST_AUDIT.md` | live dual audit: Build Standard v1.2.0 (`73/73`) and Defensible Playbook v1.3 (`43` items) |
| `docs/PLAYBOOK_V13_COMPLIANCE.md` | full item-by-item 43-row Playbook v1.3 Gold Standard Release Checklist and 10-pass review scorecard |
| `docs/LEAN_INDEX.md` | generated static Lean 4 source and sorry-fence index (`docs/LEAN_FENCE.tsv`) |
| `docs/REPO_MAP.md` | generated top-level taxonomy and tracked directory counts (`docs/DIRECTORY_COUNTS.md`) |
| `docs/PRINCIPLES.md` | engineering principles and verification standards (`docs/ERGONOMICS.md`) |
| `docs/methods.md` | method zoo, what each method can/cannot do |
| `docs/glossary.md` | notation and terms |
| `docs/research/laneE_consistency.py` | read-only checker: constants, log bases, stale frontier text, labels, identifiers, exact values, β ladder, quoted counts |
| `docs/research/AUDIT_20261201_laneE.md` | Lane E audit of the registers and syntheses (2026-12-01) |

## Prior work (evidence; do not overwrite)

| Path | What it is |
|---|---|
| `ERDOS_142.md` | prior long-form report (Raff–Zeilberger, local maxima, finite-range) |
| `FRONTIER.md` | prior frontier note (Raghavan 1/6, counting, sumsets) |
| `SCALE_COMPARISON.md` | bounded-difference vs unrestricted: the window theorem |
| `RESEARCH_ROUTES.md` | 6 route families and the countermodel |
| `half_extension.py`, `verify_halves.py`, `half_extension.json`, `half-extension.png` | local-maxima experiment |
| `erdos142-codex-computation/` | finite-range certificates, 54/202 lattice, 56/177 |
| `opus-dossier/` | Opus lab, Lean vacuity proof, source captures |
| `REPORT FROM ABLITERATED GLM 5.3.txt` | prior GLM atlas sweep |
| `Erdos-142-research.pdf`, `build_report.py`, `plot_halves.py` | prior PDF and figure |

## Status legend

- `v0.1.0` — the version in which the file became canonical. It is not the current edition; `VERSION` holds the current release number.
- `verified` / `proof-checked` / `computer-assisted` — see `AGENTS.md`.
- `open` — the finding is not resolved; it stays in `FINDINGS.tsv`.

## Pack and audit

- `white-paper/` — the multi-format pack: `ERDOS_142_ATLAS.{md,html,pdf,txt,csv,json,xml,xsd,yaml,xlsx}` + `INDEX.md` + `MANIFEST.sha256`. Built by `scripts/build_white_paper.py` from the live registers.
- `AUDIT_INVENTORY.csv` — every file: bytes, lines, chars, SHA-256, tracked flag, TODO/sorry counts.
- `AUDIT_DOC_MAP.md` — every Markdown/text document with its title line.
- `AUDIT_REVIEW.md` — folder statistics, duplicate-content groups, largest files, audit findings AU01–AU12.
- `AUDIT_FINDINGS.tsv` — the audit's own classified findings (separate from the research register).
