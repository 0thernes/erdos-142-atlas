# The 43-site witness at length 211

**C21 · issue · proof-checked.** Mehmet Ergezer's witness has 43 distinct occupied sites between 3 and 211 inclusive. The primary archive labels the campaign length 212 and explicitly gives the discovery length as 211. The same coordinates therefore certify both lower bounds. Subtracting two from every coordinate gives a set in $[1,209]$. The local Lean theorem proves $43\le r_3(211)$ against the atlas's interval maximum. The recorded equality at 211 uses the separate upper bound in OEIS A003002. This replay also leaves the existence of a 44-site set in $[1,212]$ open. [Ergezer, §3.1](https://arxiv.org/html/2606.04016v1#S3.SS1) · [Author's original data](https://arxiv.org/src/2606.04016v1/anc/N212_K43_witness.json) · [OEIS numerical table](https://oeis.org/A003002/b003002.txt)

The [archived input](N212_K43_witness.json) is the author's 1,963-byte JSON file, SHA-256 `41377c0db2e50f2d7753434ac472e82d831d093013562a477fffb068f117eb28`. The [Python verifier](verify.py) checks the size, uniqueness and bounds of every coordinate. It examines all 11,025 pairs of a start and positive step that fit three terms in $[1,211]$, then all 12,341 triples of occupied sites using the midpoint identity. Both enumerations yield zero violations.

The [Lean proof](Witness211.lean) converts the author's one-based coordinates to the atlas convention $[0,211)$. `ErgezerWitness211.lower211` follows from admissibility, cardinality and `Erdos142Patched.interval_length_le_r`. On Lean 4.35.0 the cardinality theorem used no axioms, admissibility used `propext` and `Quot.sound`, and the lower-bound theorem used `propext`, `Classical.choice` and `Quot.sound`.

```sh
python -B lab/witness211/verify.py
cd lean
lake build IntervalMaximum
lake env lean -DwarningAsError=true ../lab/witness211/Witness211.lean
```
