# Behrend comparison for Atlas issue 6

**12 December 2026 · gap · AI-assisted review** · [Question and source history](https://github.com/0thernes/erdos-142-atlas/issues/6) · [Two-sided comparison](README.md) · [Affine ceiling](../affine_ceiling/README.md)

Write the lower estimate as r₃(N) ≥ N · 2^(−(C + o(1))√log₂N). A smaller C is stronger. To convert C to the coefficient in a natural exponential, multiply by √ln 2. The status applies to the precise claim in each row.

| Method and source | Reported coefficient or rate | What was checked |
|---|---|---|
| [dhrstrijker, cone tower](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) | C = 2.50735 for all sufficiently large N | Reported Lean result. We read the explicit statement, including its non-explicit threshold. No local rebuild of that project. |
| [dhrstrijker, shared transfer operator](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) | C < 2.50725 | Reported exact Python certificate. The summary table caption and the transfer discussion explicitly extend the k = 4 operator comparison to k = 3. This is separate from the Lean statement. |
| [Deldor14, two-state displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) | λ in [0.580509532383, 0.580509588166] | Reported enclosure for the specified displacement. The stated natural-log coefficient is 2.08585534, with an additional logarithmic prefactor. Deldor14 developed the geometry, reflected successor and height argument. |
| [555tery, step 57](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) | λ ≥ 0.58050957 | Reported in the original issue. This lower endpoint lies inside the earlier enclosure. The stronger public step 61 below supersedes this proposal. |
| [555tery, step 61](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) | λ ≥ 0.58050963, proposed C < 2.5053671906 | Computer-assisted finite replay. The [earlier Atlas calculation](https://github.com/0thernes/erdos-142-atlas/tree/9a46faa15031c4353f145ef0baf716ea701be582/lab/behrend_issue6_exact) and the [current calculation](checks.txt) agree on the minimum slack at the original target. |
| [Two-sided audit of the same witness](Enclosure.pdf) | λ in [0.580509634454, 0.580509669844], conditional C < 2.505367173 | Exact arithmetic for the nodes. Lean checks the abstract comparison and conversion. The written proof supplies interpolation. The integer application still uses 555tery’s geometric argument and transfer. |

The step 61 lower endpoint exceeds the older reported upper endpoint for Deldor14’s specific parameters. A comparison of these numbers is conditional on the respective enclosures. It does not compare all versions of either method. The [earlier affine certificate](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/behrend_4c) and the [conditional multi-species transfer](https://github.com/0thernes/erdos-142-atlas/blob/main/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) use different states.

## Remaining verification work

The [height review](https://github.com/0thernes/erdos-142-atlas/tree/9a46faa15031c4353f145ef0baf716ea701be582/lab/reflection_transfer) avoids needing measurability of the potential by counting close endpoints before binning. A kernel proof of the cellwise curvature argument, the height construction and the transfer for this two-state operator would close specific gaps. The current evidence establishes neither an optimal coefficient for all constructions nor the asymptotic equivalent requested by Erdős #142.
