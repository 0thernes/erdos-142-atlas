# Correction to Papers I and III · 20 December 2026

[One-page correction](Correction.pdf) · [LaTeX source](Correction.tex) · [Lean counterexample](PeriodEight.lean) · [Offline checks](check.py)

**The v0.24.0 edition adds 117 exact parameter pairs** beyond the printed table in [Raff and Zeilberger, *Finite Analogs of Szemerédi’s Theorem*, p. 2](https://arxiv.org/pdf/0907.2831v2#page=2). The [later addendum](https://github.com/0thernes/erdos-142-atlas/blob/3a25d2384a19d65ab5dbe3529eab4574aba89cd1/papers/suite/FRONTIER-ADDENDUM.md) reaches 118 by adding the [computer-assisted result](../../../lab/dflow17/README.md) $\beta_6(11)=58/89$. Each cutoff contributes one pair even when consecutive cutoffs give the same density. These counts describe table coverage. Worldwide priority is unverified.

## Where the count changes

Page numbers refer to the archived [Paper I](../../../papers/suite/E142-P1-Main-White-Paper.pdf) and [Paper III](../../../papers/suite/E142-P3-Navigator.pdf). The linked lines identify the original wording.

| Location in v0.24.0 | Correction |
|---|---|
| Paper I, [abstract, p. 2](https://github.com/0thernes/erdos-142-atlas/blob/2011171bf2f4a09557d31538500459999933569a/papers/suite/E142-P1-Main-White-Paper.md#L18) and [summary, p. 5](https://github.com/0thernes/erdos-142-atlas/blob/2011171bf2f4a09557d31538500459999933569a/papers/suite/E142-P1-Main-White-Paper.md#L43) | Replace 118 with 117. The printed cutoffs for $k=4,5,6$ are $8,5,5$. The six-term entry at $D=5$ already appears as $22/30=11/15$. |
| Paper I, [priority table, p. 28](https://github.com/0thernes/erdos-142-atlas/blob/2011171bf2f4a09557d31538500459999933569a/papers/suite/E142-P1-Main-White-Paper.md#L1704) | Keep 117. Subtracting the four printed cutoffs from the edition cutoffs gives $67+26+19+5$. |
| Paper I, [updates U-15 and U-20, p. 34](https://github.com/0thernes/erdos-142-atlas/blob/2011171bf2f4a09557d31538500459999933569a/papers/suite/E142-P1-Main-White-Paper.md#L1857-L1867) | Replace 98 with 97 in both rows. U-20 raises the three-term cutoff from 64 to 84, taking the count from 97 to 117. |
| Paper III, [summary, p. 2](https://github.com/0thernes/erdos-142-atlas/blob/2011171bf2f4a09557d31538500459999933569a/papers/suite/E142-P3-Navigator.md#L58) | Replace 118 with 117. This edition gives only an interval for $\beta_6(11)$. |

## Which cyclic ceiling is proved?

The [Lean theorem](https://github.com/0thernes/erdos-142-atlas/blob/3a25d2384a19d65ab5dbe3529eab4574aba89cd1/lean/RothEscapeCascade.lean#L461-L481) tests **every nonzero step** modulo $P$, allowing repetitions among the six terms. It assumes the cutoff-10 interval bound $3f_{6,10}(n)\le 2n+14$. Its proof uses that hypothesis for $P\ge 11$ and checks periods 8, 9 and 10 separately. The ceiling concerns cyclic avoidance. Any nonempty periodic set of integers contains a six-term progression of step $P$.

If six distinct residues are required, the ceiling fails already at period 8. The set $\{1,2,3,5,6,7\}$ has density $3/4$ and avoids six distinct terms. Step 4 still produces $(1,5,1,5,1,5)$. [PeriodEight.lean](PeriodEight.lean) proves these properties by finite decision. Its four declarations use no axioms.

| Period | Maximum with every nonzero step tested | Maximum with only six distinct terms tested |
|---:|---:|---:|
| 8 | 4 | 6 |
| 9 | 5 | 7 |
| 10 | 5 | 8 |

## Replay from the Atlas root

```sh
python -I -B docs/research/paper-corrections/check.py
lean +leanprover/lean4:v4.35.0 -j1 -DwarningAsError=true docs/research/paper-corrections/PeriodEight.lean
```

Python 3.10 or newer suffices. The checker validates eight archived SHA-256 digests, the affected Markdown lines, the four addendum rows, selected theorem hypotheses and conclusion, and the LaTeX count table. It enumerates every subset of the three small groups under both conventions. It uses the printed cutoffs transcribed above as input. It does not recertify the cutoff computations or the interval bound.

Use `check.py --history` in a full clone to read the original edition at `2011171b` and the reviewed addendum and theorem at `3a25d238` from Git. The default reads the checkout, so a change to the sealed papers will require review. To typeset the correction, run `tectonic Correction.tex` in a separate copy of this directory. The original papers remain intact.
