# C07 refined residual chord enclosure (Group 34)

All 219 existing source residual charts and 2,000 proposed gain-chord subcells at the old rate lambda=.580518527690 are independently checked. The three exact endpoint patches all pass their source-geometry and primitive error receipts. The result is the piecewise affine gain chord, not a stronger continuous quadratic; full C07, all-state propagated bonuses, higher rate proof and end-to-end Lean remain open.

## Reproduction
Fetch the exact profile and coefficient JSON from 0thernes/erdos-142-battlespace-campaign-v65 at commit 67b940d126e6a5996c187634c2cc902e290dd00e, paths data/base_profile.json and scripts/cert_data_12288.json. Hashes are pinned in source-provenance.json. No copies of these external inputs are distributed here.

Run within the nested proof folder in a disposable copy (independent_final.py writes a receipt):

    python pre/independent_chart.py pre/Pre-15-0-1-000.json PROFILE
    python pre/independent_chart.py pre/Pre-15-0-1-001.json PROFILE
    python endpoint/independent_chart.py endpoint/Chart-23-0-000.json PROFILE
    python independent_final.py COEFFICIENT_JSON PRE_CHART_DIRECTORY MARKED_CHART_DIRECTORY

PRE_CHART_DIRECTORY is the original chart subfolder Dot-C07-PreMarked-EnclosureSweep-2026-12-25 of prior group 27; MARKED_CHART_DIRECTORY is Dot-C07-AllMarked-Baseline-Sealed-2026-12-25 of group 26. Those 219 authored chart members' exact hashes are pinned in input-chart-hashes.json. Compare generated independent-final.json with the supplied receipt. Optional patch regeneration requires Python 3.12, SymPy/FLINT, gh CLI and C07_PROFILE pointing to PROFILE; the generator retrieves source at the pinned upstream ref.
