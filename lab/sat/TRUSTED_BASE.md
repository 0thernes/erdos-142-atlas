# Trusted base of the SAT starter kit

## What is trusted

1. **The Python standard library.** The kit's own arithmetic, the bit-mask
   arithmetic in bruteforce.py and the DPLL in dpll.py are trusted to be
   correct. This is the usual assumption of any computational report.
2. **The external solver, when one is used.** When python-sat is importable,
   the satisfiability answers come from it. The kit does not verify the
   solver; it uses it as a trusted base component.
3. **The pinned values.** The expected values in instances.json are copied
   from lab/out/results.json, the canonical lab table, which is itself
   derived from the OEIS A003002 series and the Codex certificates. The test
   suite re-checks that the copy has not drifted from the lab table.

## What is proved here

**The clause encoding.** Let x_i mean that i belongs to S. For every
non-constant k-term progression P = (t_1, ..., t_k) inside the interval, the
encoder emits the single clause (-x_{t_1} OR ... OR -x_{t_k}). This clause is
satisfied exactly when at least one term of P is excluded from S. The
encoder emits one clause for every such progression and no other clause.
Therefore a total assignment satisfies the CNF exactly when its truth set
contains no non-constant k-term progression, that is, exactly when it is
k-AP-free. The maximum number of true variables over the satisfying
assignments is consequently r_k(N).

The alternative encoding, k clauses of k-1 positive literals per progression,
is not this condition: it requires at least two terms of the progression to
be present, and would reject the legal one-element sets. encode.py emits the
single negated clause.

**The maximisation.** The solver asks, for a candidate lower bound m, whether
the CNF admits a model with at least m of the x_i true. The answer is
certified by an explicit model when it is satisfiable and by an exhausted
search when it is not, so the maximum is bracketed from both sides.

**The independent enumerator.** bruteforce.py never builds a clause. It
searches subsets of the interval directly, using the bit-mask identity that
bit t of mask AND (mask >> d) AND ... AND (mask >> (k-1)d) is set exactly
when t, t+d, ..., t+(k-1)d all lie in the set. Its answer is therefore
derived by a different route from the encoder, which is what makes the
agreement meaningful.

## What is not proved

- **Bare-DPLL mode writes no proof trace.** The bundled DPLL (`dpll.py`) writes
  no UNSAT certificate, so bare-machine DPLL runs remain *computer-assisted*.
  By contrast, `--certify` mode (`solve.py --certify`, `smoke.py --certify`,
  `certify_suite.py --check`) emits a DRUP/DRAT proof via CaDiCaL/Glucose and
  independently verifies every RUP/RAT/deletion step through the empty clause
  with the zero-dependency checker in `drup.py` (while `cdcl_rup.py` and
  `verify_rup.py` provide a pure-Python CDCL+RUP path). Even in DRAT-certified
  mode, the encoder (`encode.py`) and Python verifier remain outside a proof
  assistant kernel (Lean-checked exact values `r_3(0..44)` live in
  `lean/MaxCardBitmask.lean`).
- **No asymptotic statement.** Every value here is finite. Nothing in this kit
  says anything about r_k(N) as N grows, and the problem of #142 remains
  open.
- **Small lengths only.** The enumerator cross-check runs at small N (accelerated
  with precomputed prefix bitmasks and inductive suffix-cap pruning). The SAT
  side alone scales further, and DRAT verification removes trust in the SAT
  solver on the UNSAT side.

## Label

The repository's vocabulary applies. A bare-DPLL run without proof checking is
**computer-assisted**. A `--certify` run whose lower bound is checked by
`bruteforce.is_ap_free` and whose upper/lower UNSAT bound is checked by the
independent DRAT/RUP verifier (`drup.py` / `verify_rup.py`) is a **verified**
finite SAT certificate (still distinct from **proof-checked**, which is reserved
for Lean 4 kernel proofs).
