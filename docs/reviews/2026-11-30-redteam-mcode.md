# Red-team review of the MCode seat's contributions

- **Reviewer:** MCode seat, reviewing its own work (self-review, declared as such)
- **Date:** 2026-11-30
- **Target:** FINDINGS MC01-MC13, BOUND_ZOO MCB01-MCB07, ATLAS.md 3.7, and the
  COMB-039 white paper in the sibling repository.
- **Standard:** Build Standard for LLMs v1.2.0, finding classes as defined there.

## Where the work is strongest

1. **The three routes are genuinely independent.** The tropical max-cycle-mean solver,
   the HiGHS integer program over the cyclic group and the LP relaxation share no code. A
   shared bug in the constraint-graph construction would not cancel across all three.
2. **The certificates are checked by other code.** The potential checker does not import
   the solver; the witness checker does not touch the graph.
3. **The claims are falsifiable in practice.** mcode_verify.py --all exits non-zero on
   disagreement, and the exact command is published.

## Where it is weakest

1. **The headline is a dichotomy on 16 cutoffs.** "D = 12 is the unique Roth-escaping
   cutoff" is computed for 1 \u2264 D \u2264 16. It says nothing about D \u2265 17, and the optimal
   period jumps to 177 at D = 12, so the next one may jump again. The claim is bounded
   and the paper says so, but the bound is easy to overlook.
2. **The cyclic Roth function is computed for 59 periods only.** The comparison against
   the best fully progression-free density at any period p \u2265 13 is therefore verified
   only over 13 \u2264 p \u2264 60 plus p = 177. For larger p the claim rests on Roth's theorem
   (density tends to zero) rather than on a computation, and that threshold is
   ineffective. This is the single most important caveat on the result.
3. **A self-caught bug sits inside the method (MC01).** Computing cap_3(Z_p) for even p
   without the degenerate difference p/2 over-counts and would have manufactured a
   spurious escape at every cutoff. It was caught only because the caps were compared
   against certified optima. A reviewer should assume there is a second, uncaptured
   error of the same kind.
4. **The witness-tightness defect (MC04) is in someone else's data.** The three
   non-tight witnesses are in erdos142-codex-computation/constraint_cores.json. They are
   valid lower bounds and the existing verifier is right to accept them; the problem is
   that a reader can mistake a witness for the density.
5. **"verified" is overloaded (MC12).** A density row can be right, certified and still
   carry a non-tight witness. The label does not currently separate the three.

## What would make this work stronger

1. Extend the Roth function to every period up to the point where cap_3(Z_p)/p is
   provably below 6/19, which would close the tail without a Roth-type bound.
2. Compute beta_3(D) for D = 17 and D = 18 to see whether the plateau at 6/19 continues
   and whether a second period jump occurs.
3. Add the tightness check to the constraint_cores.py verifier so the defect cannot recur
   silently.
4. Split the verified label into density, certificate and tightness, as MC12 asks.

## Verdict

The claims are reproducible, the failures are declared, and the caveats are stated where
the claims are made. The residual risk is concentrated in the unclosed tail of the Roth
comparison, not in the arithmetic. No claim here improves a bound on r_k(N).
