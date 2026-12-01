# Independent replay of the four-term cyclic certificates

**Computer-assisted.** Fix a period \(P\) between 23 and 48. A cyclic word
avoiding every four-term progression of step 1 through 22 has weight at most
\(\lfloor 11P/27\rfloor\). For each of the 26 periods the replay rebuilt the
DIMACS input, generated a fresh LRAT refutation with CaDiCaL and ran
`cake_lpr` on that input and trace. Together the inputs contain 561,579
bytes and the proofs contain 4,740,168,696 bytes. Every input digest, proof
digest and proof length agrees with the historical record. The unrestricted
density \(16/39\) uses a separate interval certificate and a period-78
construction. [Original receipts](../results.jsonl) · [Per-period replay observations](results.jsonl) · [Unrestricted result](../../../../lab/cutoff22-future/README.md)

The encoding has one Boolean variable per residue. For each start and step
it forbids occupying all residues in the progression, including progressions
that revisit a residue. A totalizer requires at least
\(\lfloor 11P/27\rfloor+1\) occupied residues. A verified refutation thus
proves the stated upper bound for that period. Period 35, for example, has
216 variables and 1,337 clauses and rules out weight 15. Together with the
14-site witness this determines the period-35 maximum. [Period-35 construction](../../../../lab/cutoff27-period35/README.md)

**Computer-assisted.** An independent short-cycle test compares direct
enumeration with satisfiability of the emitted DIMACS after fixing all
point variables. Its 1,512 assignments cover periods 2 through 8 and cutoffs
drawn from \(1,\lfloor P/2\rfloor,P\), including repeated residues and the
step equal to the period. [Encoding and regression tests](../test_cyclic_replay.py)

**Verified.** The replay used PySAT 1.9.dev25 and CaDiCaL 3.1.0.
Its checksum comparison is against the historical receipts at commit
`9e891757618ebbf5232ceabf611d52ecddccb169`. The provenance file records
the solver and checker revisions, executable digests, commands, and the
two execution intervals. A CaDiCaL answer required both exit code 20 and
the UNSAT verdict. A checker answer required both exit code zero and
the line `s VERIFIED UNSAT`. An empty proof supplied with the genuine
period-23 input gave exit code zero and the diagnostic
`empty clause not derived at end of proof`. It produced no verification
verdict. [Toolchain and control](provenance.json) · [CaDiCaL source](https://github.com/arminbiere/cadical/tree/6b3d70b9ce00ecbce3f829bab76d185f0e92618c) · [Checker source](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2)

## Reproduce the comparison

From the repository root, run the standard-library receipt comparison.

```sh
python3 grok-dossier/certs/cyclic_k4_d22/independent-replay/verify.py
```

To rerun both native programs, install `python-sat==1.9.dev25` in Python 3.12
and build the linked revisions of CaDiCaL and cake_lpr. With `CADICAL` and
`CAKE_LPR` set to their absolute executable paths, use a fresh output directory.
The following example regenerates the period-23 input and proof and compares
them with the historical case.

```sh
base=grok-dossier/certs/cyclic_k4_d22
out="$(mktemp -d)"
python3 "$base/prove_cyclic.py" --cadical "$CADICAL" --cake-lpr "$CAKE_LPR" \
  --from-P 23 --to-P 23 --out "$out"
python3 "$base/independent-replay/verify.py" --observed "$out/results.jsonl" --period 23
```

For all 26 cases, omit the two period arguments from the first command and
`--period 23` from the second. Allow at least 5 GB for the generated proof
files. A default comparison reads only the two small receipt files and their
provenance. Replaying the SAT calculation regenerates and checks the proofs.

## Proof hashing

**Computer-assisted.** The reproduction tool hashes each LRAT with a reusable
8 MiB buffer. Five interleaved measurements per implementation on the same
128 MiB prefix of the period-48 proof gave median times of 2.676 s for the
earlier whole-file read and 2.146 s for the buffered read. Median peak Python
allocation fell from 134,219,130 to 8,389,821 bytes. All ten digests matched.
The measurement used CPython 3.12.3 in WSL2 reading a Windows-mounted drive.
It covers the hashing step. SAT solving and proof checking have separate
per-case times. [Input digest and individual measurements](hash-measurements.json)
