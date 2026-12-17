# A periodic obstruction at 104/89 for interval doubling

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · [GitHub](https://github.com/0thernes)

[Revised paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Stand-alone Lean erratum](KnotErratum.lean) · [Proof dependencies](AXIOMS.txt) · [Reproduction](REPLICATION.md)

Let $r_3(n)$ denote the largest size of a subset of the first $n$ nonnegative integers that avoids nonconstant three-term arithmetic progressions. A proposed lower bound for the ratio $r_3(2n)/r_3(n)$ may exploit structure beyond a short list of elementary comparisons.

## Verified results

1. For every prescribed $d>0$ the model $F_d$ is monotone and subadditive, satisfies $F_d(x)+F_d(y)\le F_d(2x+y)$ for $y\le x$, and has $F_d(2d)/F_d(d)=104/89$. These comparisons and all Stanley product lifts together cannot imply a larger uniform ratio. The optimal ratio in that class remains undetermined. See [profile certificates](SharpDoublingBarrier/Barriers.lean) and [the interpolation proof](SharpDoublingBarrier/PeriodicPWL.lean).
2. The first model obeys $r_3(a)F_d(x)\le F_d((2a-1)x)$ for all $a\ge1$. The companion profiles at $48/41$ and $32/27$ have their own sufficient lift tests. See [finite certificates](SharpDoublingBarrier/RothFiniteCert.lean).
3. A proof tree gives $r_3(18)\le8$. Thus the implication $2b\le q\Rightarrow br_3(x)\le r_3(qx)$ fails at $(b,q,x)=(9,18,1)$. The earlier MeshBarrier.lift theorem applies to its specified profile and remains valid. There is no admissible nine-digit free set modulo 18.

The actual $r_3$ doubling question and [Erdős problem 142](https://www.erdosproblems.com/142) remain open in this work. See [limitations](LIMITATIONS.md).

## Correction of 17 December 2026

The first edition used $AM$ in place of $A$ in two tests on knot indices. Section 5 gives counterexamples to both printed statements. The original Lean profile tests already used the correct coefficient. A fresh dependency audit also found Classical.choice in four of the 19 original reports through List.nodup_range. A direct proof by induction removes this dependency without changing the theorem statements. The revised 19 reports and six additional reports use only propext and Quot.sound under Lean 4.35.0.

This is an AI-assisted research preprint. Priority and independent peer review remain unverified.
