# Can two observed sites determine the complement count?

**AMOON1 · problem · computer-assisted · accepted.** For an extremal three-term-free set $A$ in $[7]$, the complement has one triple exactly when sites **3 and 5 have the same membership in $A$**. Otherwise it has zero triples. Of the 21 possible two-site observations, this pair alone determines the answer on all ten maximizers. No single-site observation improves on the majority prediction of 8/10 with the maximizers sampled uniformly. The ordinary complement count in the owner's transcript #16 is the observable. [Complement census](../astra_complement/README.md)

| Membership at 3,5 | Number of maximum sets | Complement triples |
|---|---:|---:|
| 0,0 | 1 | 1 |
| 0,1 | 4 | 0 |
| 1,0 | 4 | 0 |
| 1,1 | 1 | 1 |

The C program enumerates all 128 subsets. Its eight-qubit state assigns equal amplitude to the ten basis configurations given by the seven-site occupancy word and the complement count bit. For each of the 127 proper site masks it traces out the unseen sites using the native Moonlab CPU library. The diagonal of the reduced state is the joint probability table of observed sites and count. Picking the more frequent count at each observed word maximizes prediction accuracy. Direct enumeration verifies every diagonal probability to tolerance $10^{-12}$; the measured maximum error was $1.11\times10^{-16}$. Integer enumeration supplies the exact finite result. Simulation checks that the library realizes the same observation on this model. The result is restricted to these ten maximizers.

The run used local source checkout `cd3b2347e3739327548708073d7e4ac710cc6a6c` and an existing MinGW library with SHA-256 `b7c52ee784d908bcc3f37f89be38a5e87e1cbee4a0e7fbcdaf2cce192d4d492b`. The prebuilt binary is pinned by its own digest; its build provenance is separate from the checkout revision. The exercised API consists of state initialization from amplitudes, partial trace, and freeing a state. [Pinned Moonlab source](https://github.com/tsotchke/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/quantum/state.c) · [Source of the readout](readout.c)

From the atlas root on Windows PowerShell, set `$moonRepo` to the Moonlab checkout containing the local MinGW build, then run

```powershell
gcc -O2 -std=c11 -I "$moonRepo/src/quantum" lab/astra_moonlab/readout.c -L "$moonRepo/build_mingw" -lquantumsim -o "$env:TEMP/moon-readout.exe"
$env:PATH = "$moonRepo/build_mingw;" + $env:PATH
& "$env:TEMP/moon-readout.exe"
```

