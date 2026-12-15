# End-to-End Machine-Checked $k = 4$ Signed-Circle Obstruction (`four_ap_signed_circle`)

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)
**Status:** Machine-checked in standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, zero `native_decide`, strictly standard axioms) + independent Python verification + Tectonic AMS-LaTeX preprint.

## Overview

This package formalizes a completely self-contained, genuinely $k = 4$-native signed-circle obstruction directly into the extremal 4-AP-free integer function `r4 N` (with zero external analytic transfer lemmas and zero Mathlib imports):

1. **Unconditional End-to-End Lower Bound on $r_4(N)$ (`four_ap_five_ninths_bound`):**
   Using the two-interval circle set $X_4 = [0, 1/3) \cup [5/9, 7/9)$ of measure $5/9$, we prove that for every odd $s \ge 1$ (base $q = 9s$), every $d \in \mathbb{N}$, and every $N \ge (9s)^d$,
   $$(5s)^d \le (d + 1)\bigl(d(9s - 1)^2 + 1\bigr)\, r_4(N).$$
   Out of all 128 local 4-AP label-and-carry patterns on $X_4$, only 8 are feasible: 6 are linear in doubled coordinates with $p_0 - p_1 - p_2 + p_3 = 0$, and the remaining 2 share $(1,0,0,1)$ with strict positive excess $+2$. Slicing once by the scalar weight $W(x) = \sum_{j<d} p_j(x) \in \{0, \dots, d\}$ and once by the doubled-digit $\ell^2$ sphere radius $R(x) = \sum_{j<d} v_j(x)^2$ unconditionally eliminates all 4-APs.
2. **Kernel-Verified Genuine $k = 4$-Native Separation Witness (`exists_3ap_in_signed_circle_slice`):**
   Proves strictly within `[propext, Quot.sound]` that at $s = 3$ ($q = 27$), $d = 7$, the three integers
   $$x_0 = 45{,}187{,}066, \qquad x_1 = 417{,}201{,}072, \qquad x_2 = 789{,}215{,}078 \qquad (\Delta = 372{,}014{,}006)$$
   form a nontrivial 3-AP lying inside the single 4-AP-free slice $(W = 1, R = 274)$ — proving that the construction is genuinely native to $k = 4$ and is not a recycled 3-AP-free set.
3. **Exact 12-Digit Kernel Exponential Certificate (`four_ap_constant_lt_260460654466`):**
   Proves strictly inside the Lean 4 kernel (zero floating-point arithmetic) that for $q = 10^{12}$ and $p = 847{,}996{,}906{,}555$, $9^q < 2^p \cdot 5^q$ and $8 \cdot p \cdot 10^{10} < 260{,}460{,}654{,}466^2$, certifying $C_4 = \sqrt{8\log_2(9/5)} < 2.60460654466$ (improving classical single-sphere Behrend $2\sqrt{2} \approx 2.828427$ by $-7.91\%$ and strictly below `555tery`'s Palomar-verified `2.665303` and Elsholtz–Roth's `2.60685`).

## Files

- `FourAPSignedCircle.lean` — Standalone zero-Mathlib Lean 4.36.0 formalization (936 lines).
- `axioms.txt` — Kernel `#print axioms` audit output (LF line endings).
- `verify.py` — Independent Python verification suite checking all 128 local cases, concrete slices, the 3-AP separation witness, and the 12-digit constant.
- `paper.tex` / `paper.pdf` — Publication-ready AMS-LaTeX preprint compiled via Tectonic.
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest of package files (LF line endings).

## Reproduction

```bash
lean -DwarningAsError=true FourAPSignedCircle.lean
python3 verify.py
tectonic paper.tex
```

## Honest Verification Boundaries

This preprint has not undergone external peer review; AI tooling assisted with formalization, witness search, and verification under human mathematical oversight. All six audited Lean 4 theorems depend strictly on standard axioms (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`). Because $r_4(N) \ge r_3(N)$ trivially, stronger 3-AP-free constructions (e.g., reflection-doubling operators at $C_3 < 2.505367$) achieve smaller asymptotic constants for $r_4(N)$ via 3-AP-freeness; the contribution here is a completely self-contained, zero-Mathlib, end-to-end machine-checked $k = 4$-native lower bound directly on $r_4(N)$ with a kernel-checked 3-AP separation witness. The unrestricted asymptotic formula sought in Erdős Problem #142 remains open.
