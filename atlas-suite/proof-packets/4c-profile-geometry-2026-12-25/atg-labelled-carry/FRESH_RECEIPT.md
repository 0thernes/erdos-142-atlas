# Independent finite carry verification receipt

25 December 2026 UTC

Toolchain: Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Windows x86_64. No Mathlib dependencies; CarryATG imports Std.

Fresh source builds, with no preexisting local proof objects consumed:

    lean +leanprover/lean4:v4.36.0 -o CarryATG.olean CarryATG.lean
    lean +leanprover/lean4:v4.36.0 -o CarryInvariant.olean CarryInvariant.lean

Both exited 0. CarryATG has 22 named axiom reports, all within
[propext, Classical.choice, Quot.sound]; CarryInvariant has four
named axiom-free declarations. No sorry, custom axioms, or native_decide.

Both independently rechecked from the newly built proof objects,
with LEAN_PATH set to the build directory:

    elan run leanprover/lean4:v4.36.0 leanchecker --fresh CarryATG
    elan run leanprover/lean4:v4.36.0 leanchecker --fresh CarryInvariant

Both kernel commands exited 0. Successful kernel checks are silent.
The text logs contain the fresh build's named axiom reports.

Independent exact Python 3.12 replay:
    python -B carry_atg_replay.py
    python -B labelled_cut_profiles.py

All assertions passed; exact word enumeration n=1..6 independently
matches the carry matrices and six-state flag composition. 9000
local syndrome assignments were checked; joint mod5/mod7 matches
exact zero at all 9000. All labelled rank samples over Q and
F2/F3/F5/F7 replayed. The general all-field rank statement is
proved in prose from unique nonzero row per column, with exact
row support and uniqueness machine-checked.

No external preprint theorem is imported in Lean. The precise
source-edition links and fingerprints are in ATG_CARRY_NOTE.md.
The own-work manifest excludes downloaded third-party source
files and compiled proof objects. It also excludes private paths.

