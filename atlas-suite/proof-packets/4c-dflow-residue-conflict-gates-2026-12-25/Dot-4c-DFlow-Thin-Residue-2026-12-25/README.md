# Full thin residue-fibre carry-free preselection barrier
25 December 2026 UTC. Private; no public/atlas edits.

## Exact theorem
Fixed q≥2, mixed radices B_i=qL_i+r_i with L_i≥4, 0≤r_i<q.
Full digit residue fibre a consists of all actual digits of residue a;
every fibre contains a+q*{0,...,L_i-1}, size L_i or L_i+1.
Accept any arbitrary residue-word set S and take the FULL lift A.
Carry-free preselection means every accepted proper integer AP
has all digit carries zero; it may have coordinatewise APs.
No assumptions of state graph, state width, or product residue language.

Exact carry feasibility: for residues a,b,d and carries c,c' in
{-1,0,1}, necessary AND sufficient
c+a+d-2b ≡ r_i*c' mod q.
For sufficiency target t=(B_i*c'-c-a-d+2b)/q is integer and
|t|≤L_i+2≤2(L_i-1); all fine residuals u+w-2v in this
integer range occur. Realize every digit independently with
legal values in the full residue fibres. Holds for r_i=0
and all nonunits, not merely coprime radix.

Backward transform Ψ_n=0, Ψ_i=W_i+r_i Ψ_(i+1) mod q;
triangular bijection even for nonunit r_i. Fix Ψ_0.
For q≥3, adjacent cyclic pairs {a,a+1 mod q} weighted 1/2
cover each residue with total weight one, total q/2.
q=2 use sole unordered pair {0,1}, weight one, not duplicate edges.
Two distinct W,V with transformed words in same product pair
have c_i=Ψ_i(W)-Ψ_i(V) in cyclic representatives {-1,0,1},
c0=cn=0, at least one internal nonzero. Then
V_i-W_i ≡ r_i*c_(i+1)-c_i mod q.
Use endpoints W,V and midpoint W, realize exact actual digits
via preceding lemma; improper to claim safety because resulting
integer AP is proper and has nonzero carry. Thus at most one
transformed word per product pair. Weighted counting gives
|S| ≤ q(q/2)^(n-1), and actual full lift density
≤2^(1-n)*product(q ceil(B_i/q)/B_i)
≤2^(1-n)*product(1+1/L_i).
If q divides all B_i, exactly half-per-digit envelope 2^(1-n).
With min L_i →infinity asymptotic preselection rate ≤1/2+o(1).
For q=2 bound of two residue patterns is sharp: any two patterns
with distinct Ψ_0 have no carried AP, because midpoint coefficient2
vanishes modulo2; equal endpoint residues force all carry zero.
For even bases this attains actual density 2^(1-n).

## Scope
This is a different exact thin-fibre obstruction from thick full
interval / robust-interior result. It does not exclude joint
interval/residue restrictions, arbitrary proper residue subfibres,
or score-aware carry correction allowing carries before the final
score. No unrestricted 4c statement or priority claim.

## Evidence
AMS-LaTeX paper.tex, Tectonic compiled paper.pdf.
Exact Python verify.py replay: 157878 actual congruence feasibility
checks (actual digit triples, all radix residues, both carry signs);
16872 triangular transform bijection controls; 4899 fractional
pair-cover tests; 960 actual integer AP witnesses with carry
constructed from transformed adjacent pairs; 6 independently
brute-checked sharp q=2 even/odd mixed base fixtures.
Lean ResidueCarry.lean proves exact target bound and carry update
algebra (standard axioms only); build and fresh checker exit0.
This is not an end-to-end Lean proof of the combinatorial cover.
Exploratory state search not part of the theorem evidence.
Prior local interval theorem: Dot-4c-DFlow-Stateful-Search-2026-12-25,
manifest SHA256 512e9a118936699ddf3919248388e43cad1ad5ed9d5d272168f43941b3e02646.
