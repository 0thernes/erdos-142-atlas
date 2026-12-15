# One-sided thinning and adaptive cuts in the Elsholtz–Roth tower

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[One-sided paper](OneGap.pdf) · [Source](OneGap.tex) · [Two-state review](ISSUE6.md) · [Study version](VERSION)

**Scope of the one-sided paper.** This project addresses [Elsholtz and Roth, Section 8(6)](https://arxiv.org/html/2611.40206v1#S8) for the recursive tower in Definition 4.7. Erdős #142 remains open. No improvement of the leading integer constant is claimed.

| Object | Status | Result |
| --- | --- | --- |
| Recursive lift | proof-checked | Given a prepared parent and a free potential bounded by R, one low strip suffices. The next budget is 2R/g + 2. Lean declarations Ramp.lift and Ramp.reuse in Tower.lean. |
| Standard tower upper bound | proof-checked | Ramp.standard_bound gives the law and height at most (4/g)(3/g)^(d−2). Ramp.standard_levels covers the full interval [1/4, 3/8]. |
| Lower-bound arithmetic | proof-checked | RampLower.contract, RampLower.iterate and RampLower.telescope establish scalar implications under their listed inequalities. |
| Matching power and volume | paper-only | For fixed d the least oscillation has order g^(1−d). The relative volume retained is at least (1−8g)^d. |
| Adaptive upper construction | proof-checked | Adaptive.adaptive checks the midpoint inequality for the product cut. Adaptive.height bounds the shifted potential by 13 + 192(n+2)/P. Adaptive.inhabited gives a retained point. The cut-volume estimate is paper-only. |
| Arbitrary measurable deletions | paper-only | Deleting at most δ from the standard T₃ requires and suffices for oscillation of order log²(1/δ)/δ as δ tends to zero. The proposed lower bound in fixed dimensions d ≥ 3 is log^(d−1)(1/δ)/δ up to a dimension-dependent constant. |
| Integer consequence | derived | For L = ln N and A = ln(1/r∞) at the standard tower rate, ln(N/r₃(N)) ≤ 2√(2AL) + O(L^(1/4)√ln L). Uses the finite transfer in the proof of Proposition 6.2. |
| Finite checks | computer-assisted | 52,416 prescribed-strip comparisons, 3,548,635 ordered triples for each of two adaptive potentials on three grids, 328,101 adaptive lower-bound comparisons. These tests do not certify the measure argument. |

The midpoint inequality uses actual representatives in the unit cube and permits equal endpoints. The adaptive result allows any measurable deletion. The lower argument uses a common random translation in each prefix, two choices of center at each dyadic scale and a telescoping sum over scales. The upper construction uses a product cutoff and either a convex perspective of the logarithm or finitely many piecewise-linear terms.

**Review priorities.** Check that the earlier prefix translations are disjoint in all coordinate scales. Check the bounded multiplicity of the inner sites and the density estimates for every possible pair of neighboring centers. The joint survival argument is separate from the deterministic midpoint inequalities.

The recursive construction passed Lean Web 4.37.0-rc2 with Mathlib. All dependency reports in OneGap.lean, Frame.lean and Adaptive.lean list only propext, Classical.choice and Quot.sound. The geometric lower bound, deletion estimates, volume and integer transfer still lack complete Lean verification. The exact source of Adaptive.lean has intrinsic content identifier `swh:1:cnt:8477984ca726a375eb8ca161a29b5242f65b1868`. The exact source of Tower.lean has intrinsic content identifier `swh:1:cnt:6d035e1774d80c15120321fa7bd06fe7ef59216a`. This identifier is a content hash. Archive ingestion remains unconfirmed.

For d ≥ 4 the order for optimal arbitrary deletions remains unresolved by this argument. The gap between the logarithmic lower bound and the prescribed-strip upper bound is a concrete next target.

## Verification

Some standalone Mathlib files share declarations. Run them separately inside a compatible Mathlib checkout. The Atlas core has no Mathlib dependency. The workflow uses isolated checkouts at both toolchain tags and does not change the core.

| File | Evidence |
| --- | --- |
| [Tower.lean](Tower.lean) | Checked in Lean Web, 4.37.0-rc2, Mathlib revision not recorded. |
| [OneGap.lean](OneGap.lean) | Lean Web checked the first floor, lift, free rows and all-dimensions bound. |
| [Adaptive.lean](Adaptive.lean) | Lean Web checked both carry exclusions, the product-cut law with finite dyadic terms, the height bound and a witness. |
| [Frame.lean](Frame.lean) | Lean Web checked the scalar consequences of explicit hypotheses. Site membership and measure estimates require separate proofs. |
| [OneGap.tex](OneGap.tex) | Research manuscript. Compiled locally with Tectonic. See [PDF](OneGap.pdf). |

## Independent two-state review

The [review of issue #6](ISSUE6.md) evaluates a different construction. The [second paper](Reflection.pdf) gives a quantitative remainder. The [parallel interpolation study](../one_sided/README.md) gives a stronger numerical rate. [Allowance.lean](Allowance.lean) checks the numerical implications with Lean 4.35.0 and only Init. The full grid is checked by [review6.mjs](review6.mjs).

Run in this directory for the computational checks and papers.

    sha256sum -c SHA256SUMS
    node replay.mjs
    node adaptive.mjs
    node probe.mjs
    node review6.mjs
    lean +leanprover/lean4:v4.35.0 -DwarningAsError=true Allowance.lean
    pdflatex -no-shell-escape -halt-on-error Reflection.tex
    pdflatex -no-shell-escape -halt-on-error Reflection.tex
    pdflatex -no-shell-escape -halt-on-error OneGap.tex
    pdflatex -no-shell-escape -halt-on-error OneGap.tex

The JSONL files contain the expected outputs. The first program evaluates actual potentials by integer arithmetic at 91 dimension and strip choices. The adaptive program enumerates every ordered midpoint triple on three finite grids, bounding logarithms with a rational series and treating exact cancellations symbolically. It also tests the dyadic replacement and its height using integers. The probe tests dyadic coordinates on a deterministic set of 57 examples, including the main and reserve choices, and checks domain membership and midpoint congruences. It does not test the continuum probability estimate.

The workflow runs the following checks from a Mathlib checkout with the paths adjusted to the sources.

    lake env lean /path/to/Tower.lean
    lake env lean /path/to/OneGap.lean
    lake env lean /path/to/Frame.lean
    lake env lean /path/to/Adaptive.lean
    lake env lean /path/to/Allowance.lean

The workflow uses Mathlib revisions 56a005855ea17e0b0958f73ec801ae140b0a1679 (4.35.0) and 0c200c9b54fe785fbaeea52be8f47c60245788bc (4.37.0-rc2). These are reproduction targets. No CI run is claimed for either revision.

## Next independent checks

1. Formalize the cell decomposition, volume bound and Borel measurability in OneGap.tex.
2. Derive the inequalities of Frame.lean from site membership and the midpoint law, including repeated endpoints.
3. Verify the conditional density bound for all adjacent-center choices before extracting surviving scales.
4. Audit the priority of the results and compare the higher-dimensional bounds with new adaptive cuts.

## Lean Web reports

Lean Web used the temporary filename MathlibDemo.lean for each independent run. The following lines transcribe its final reports. In the smaller standalone Tower.lean, both Ramp.lift and Ramp.reuse also reported exactly [propext, Classical.choice, Quot.sound].

### OneGap.lean

    All Messages ( 9)
    MathlibDemo.lean:540:0
    'Ramp.standard_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:539:0
    'Ramp.standard_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:538:0
    'Ramp.all_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:537:0
    'Ramp.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:536:0
    'Ramp.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:535:0
    'Ramp.reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:534:0
    'Ramp.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:533:0
    'Ramp.start' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:532:0
    'Ramp.first' depends on axioms: [propext, Classical.choice, Quot.sound]

### Frame.lean

    All Messages ( 5)
    MathlibDemo.lean:86:0
    'RampLower.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:85:0
    'RampLower.iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:84:0
    'RampLower.radius_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:83:0
    'RampLower.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:82:0
    'RampLower.frame_cost' depends on axioms: [propext, Classical.choice, Quot.sound]

### Adaptive.lean

    All Messages ( 5)
    MathlibDemo.lean:470:0
    'Adaptive.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:469:0
    'Adaptive.gain' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:468:0
    'Adaptive.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:467:0
    'Adaptive.height' depends on axioms: [propext, Classical.choice, Quot.sound]
    MathlibDemo.lean:466:0
    'Adaptive.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]

## Intrinsic identifiers

The identifiers refer to exact UTF-8 content with LF endings. Their computation does not establish publication or archival dates.

| File | SWHID |
| --- | --- |
| adaptive.jsonl | `swh:1:cnt:93bd86566b85f96225fabe5e7116dc1a64e9b7af` |
| Adaptive.lean | `swh:1:cnt:8477984ca726a375eb8ca161a29b5242f65b1868` |
| adaptive.mjs | `swh:1:cnt:72ba7562214da07b23e2739a8251807917a6e8f2` |
| Allowance.lean | `swh:1:cnt:3466def339daf0f36b94c85f2d6e164b65ba63b5` |
| Frame.lean | `swh:1:cnt:5ffeb3630f19c4c07782f606f970f617292d22c2` |
| ISSUE6.md | `swh:1:cnt:3b6e977fbb440fb024c4b3503ce64acc81ff1223` |
| OneGap.lean | `swh:1:cnt:44ba9eef4be0b0d5bd93505da6d26ebea769bf7b` |
| OneGap.pdf | `swh:1:cnt:2364c92dab54a9b82c8815d44210b3cd920a0a22` |
| OneGap.tex | `swh:1:cnt:60c46d1195f6ee434c680ad3a9ae0ffff4f8f1df` |
| probe.jsonl | `swh:1:cnt:c9b3bd9642bcecf584c4ddc60627e3e287d70f3f` |
| probe.mjs | `swh:1:cnt:04856385a21e1eb863c8f873da901163d5d37b23` |
| Reflection.pdf | `swh:1:cnt:a702eb3afdd7cc2d70c32158581f94a2c93191ce` |
| Reflection.tex | `swh:1:cnt:82512752c64af14c753564d4b21fc87e94b1abdd` |
| replay.jsonl | `swh:1:cnt:3c898255d50a4bce7af04982fda29408325beb92` |
| replay.mjs | `swh:1:cnt:5b1fe54fdd6a8fe33cfa4fee2685c450c45de3d5` |
| review6.jsonl | `swh:1:cnt:eecbb3c98e43b394289707206c6b19f3dd35f2bd` |
| review6.mjs | `swh:1:cnt:8eb6b7dad5130704d0c124d667f800b0d2957ead` |
| Tower.lean | `swh:1:cnt:6d035e1774d80c15120321fa7bd06fe7ef59216a` |
| VERSION | `swh:1:cnt:3eefcb9dd5b38e2c1dc061052455dd97bcd51e6c` |
