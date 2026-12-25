# B17 / OP-15B: pairwise majorant counting obstruction

For N=3m, m≥1, on the cyclic group Z/NZ define v(x)=0 if x≡0 (mod 3), and v(x)=3/2 otherwise. All expectations are normalized by the numbers of elements or (x,d) pairs and include d=0. The underlying Lean definition nu is 2v, an integer weight.

* Ev=1; Ev²=3/2<2; 0≤v≤3/2.
* E[v(x+id)v(x+jd)]=1 for each 0≤i<j≤2.
* E[v(x)v(x+d)v(x+2d)]=3/4, not 1.

For any distinct two forms, the residues of x and d project bijectively onto the two selected form residues modulo 3; thus support contains four of nine residue pairs. For a three-term progression with d not divisible by 3 all three residues occur and one factor vanishes. For d≡0 and x≠0 mod 3, two of nine pairs contribute (3/2)^3. This proves the assertions for every m by equal residue multiplicity. In normalized terms the triple defect is exactly -1/4. Omitting d=0 has vanishing effect as m→∞, but the omitted-step result is not a separately formalized theorem.

Formal results in PairwiseMajorant.lean use Std only, compute with Nat, and prove all-positive-size formulas and exact cyclic-wrap equality. Main theorem B17Pairwise.obstruction; also mass, second, pairs, AP3, nu_wrap, counting_counterexample, nu_cap, pair_cyclic, triple_cyclic. Ten axiom reports, only standard Lean axioms (propext, Quot.sound, Classical.choice). Build receipt lean-build.log. Independent Python replay of all x,d for m=1..64 (804,960 pairs), three rejected negative controls and one constant-weight positive control, replay.json.

## Source comparison / limitation

Pinned source ElevenBlindspots/B17_SparseTransference.lean eeb17d779... actually proves a Cauchy–Schwarz bound involving convolution energy, a telescoping identity, and a non-unit-mean spike-family estimate. This new obstruction does not refute those correct results. It rules out the inference from exact first- and pairwise-moment normalizations plus bounded second moment (even bounded L∞) to a correct higher-order relative counting formula. Any generic theorem purporting to infer approximate 3-AP counts needs a hypothesis that excludes this defect; controlling the triple linear-form error is an explicit necessary test, not a complete sufficient transference theorem. The example is elementary and no novelty or priority claim is made.

Pinned CampaignV66/NilBohrAndUT4KillerABC.lean deea5e2ec... is relevant to OP15B as scope context; its Bohr-shell theorem has separate explicit hypotheses and is not contradicted. OP15B's actual analytic nil-Bohr counting and full B17 transference remain open; only this particular shortcut is rigorously excluded.
Fresh kernel replay: direct Lean 4.35.0 leanchecker --fresh PairwiseMajorant exit 0 (empty diagnostic log). No external checker or review claimed.
