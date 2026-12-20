# December 1 challenge corrections and Lean architecture

17 December 2026, updated 20 December · Erdős #142 Research Dossier · AI-assisted review

[Original record](README.md) · [Proof](CountDoubling.lean) · [Correction note](Doubling.pdf) · [TeX](Doubling.tex) · [Lean log](Doubling.txt)

## Three corrections

**Raw counts.** The definition `Erdos142_regularly_varying` in
[GrokChallenges](../../../grok-dossier/lean-ci/proofs/GrokChallenges.lean)
is refuted as written. The original [Mathlib audit](<../../../research_notes/Erdős 142 Opus research dossier/31_lean_audit_mathlib.md>)
already flagged the scaling error in LM16. For triples, placing two
copies of an extremal set in residues 0 and 1 modulo three proves
r(4n) ≥ 2r(n). At least one of two consecutive doubling ratios is at
least √2. The [revised paper](RawCount.pdf) and [Lean proof](RawCount.lean)
give the real-limit deduction. The corresponding
question for r(n)/n remains open. These statements have different
denominators. The normalized doubling question alone would still fall
short of the unrestricted asymptotic formula.

**Relaxation.** The first conjunct of `Thm5_13` fails at 17 by
[`GrokU.grokU_not_below_half`](../../../grok-dossier/lean-ci/proofs/GrokThm513.lean).
The weaker relaxation U permits a feasible assignment of value at
least half. Certificate work on the full relaxation must target
`UFull`. The infimum of ratios should range over positive indices.
Including zero inserts the value zero by Lean's division convention.
The earlier declaration is retained as the object of this correction.

**Cutoff 27.** The historical question `beta4_27_eq` asks about 11/27.
The [plateau proof](../../../lean/Cutoff27Plateau.lean) gives 2/5
conditional on the [upper input](../../../lab/cutoff27-34/) at cutoff 27. The difference
is 1/135. Keep the upper certificate in the computer-assisted category
until its hypotheses have a kernel proof. A negative search through a
finite range of periods alone cannot establish the upper bound.

## Design decision

The interrupted design journal contains no accepted architecture. This
review adopts a **small proof core with explicit adapters and claim
records**. It is a new decision in this review.

| Approach | Keep | Failure mode addressed |
|---|---|---|
| Trust first | Separate Std targets and printed dependencies | A source scan can miss indirect assumptions. Compile the actual named theorem. |
| Mathlib first | Versioned adapters for limits, sets and source definitions | A universal import would mix pinned toolchains and overload small runners. |
| Claims first | Identify the parameters, object, proof name and external evidence for each claim | A matching name can conceal a changed denominator or feasible region. |

The [historical adapters](../HistoricalFindings.lean) connect the length-three
maximum to the Roth number. The A3 integration already has a Linux
receipt in the [reconciliation](README.md). Preserve it at its recorded
revision. The standalone proof of the doubling obstruction uses Lean 4.35.0
and Std. Its definition of a packing explicitly forces injectivity.
The [Mathlib adapter](RawCount.lean) proves the equivalence for all n
and m in `CountDoubling.pack_iff` and identifies the exact maximum in
`canonical`. Its real-limit argument excludes a zero denominator using
an eventually positive ratio. The [statement checks](AtlasStatements.lean)
expand the raw-count conjecture and separately check the full pair
relaxation. See the [pinned replay and hashes](RawCount.txt).

## Verification and remaining work

Run `lean -j1 -DwarningAsError=true CountDoubling.lean` here with Lean 4.35.0.
The five declarations include existence of an exact maximum, the lift,
the comparison at four times the size, the squared inequality and a
rational bound at arbitrarily large indices.

The [real full relaxation](FullLimit.pdf) now has a positive-index
limit and infimum [in Lean](FullLimit.lean). Its finite bound comes
from a weighted recursion on five lifted rows and needs no numerical
certificate. Specific finite optima remain separate questions. Preserve the 312
finite and 26 cyclic SAT outcomes at their original inputs. Require hashes
and an independent replay before extending either scope. A solver timeout
leaves the target undecided. The original 127 reader proposals retain
their individual dispositions and lineage in [the mapping](advances.tsv).
