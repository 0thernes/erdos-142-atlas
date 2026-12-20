# Length three and the remaining gap

The unrestricted matching problem remains open. This note studies only the upper bound for three-term progressions. The analytic transfer is conditional on the inputs of Zachary J. Lewis listed in [the paper](Projection.pdf). No claim of priority, peer review or publication is made.

## Result

The fixed-rank interpolation at q = 3.983 changes the projection cost 35/8 to 17355789/3983000. The resulting strict exponent threshold is 500000/1856413 = 1/3.712826, conditional on the earlier packing, operator, coverage, contact and interval arguments. This strictly contains the range with endpoint 20000/74257 in the [pinned source](https://github.com/ZachL111/erdos-142/tree/d747596743effbbdb96fe55858a8ac78c483f1c5/predictable-columns). The difference of the thresholds is 240000/137851660141. The endpoint itself is excluded.

The [paper source](Projection.tex) gives the operator proof, all parameters, the two experiments and scope. The stronger exploratory calculation at cost 4 does not yet survive coordinate restriction. The diagonal example in the paper explains the gap. The exploratory floating point searches are unnecessary for verification.

## Limit of this approach

Two test points suffice to impose a ceiling on any retuning of these two experiments with this projection cost. After division by A, the high test at zero and the low test at B = 3A/2, g = 0 force A > 2000000/1168141. Consequently 1/(2+A) < 1168141/4336282, about 0.269387692. This is less than 0.000052 above the threshold obtained in this note. The obstruction concerns this particular method. It places no limit on the actual progression-free exponent.

[Ceiling.lean](Ceiling.lean) proves the normalized implication over the reals. The paper derives its assumptions from the two tests. See [the separate kernel replay](ceiling.log).

## Replay

Set MATHLIB_DIR to the built Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory use PowerShell.

```powershell
.\check.ps1
```

The script calls the same portable replay as python -I -B replay.py. It checks the supplied Mathlib revision, compiles [Scalar.lean](Scalar.lean) and [Ceiling.lean](Ceiling.lean), replays both modules in the kernel and runs [verify.py](verify.py) with Python 3.9 or later. The independent rational check alone is `python -I -B verify.py`. Compare [replay.log](replay.log).

Lean proves the parameter comparisons in `params`, the kernel and band interpolation arithmetic, balance of the cutoffs, and the uniform low and high margin over their real domains. All six theorem reports list only propext, Classical.choice and Quot.sound. The Python check covers eight vertices, two unbounded directions, the packing and interval parameter inequalities and negative controls. The analytic arguments and progression bound are outside the formal verification.

Compile the paper with `tectonic Projection.tex` from this directory using an available TeX bundle. No network access is needed for the mathematical replay.
