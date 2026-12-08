# Pre-Claim Novelty & Priority Checklist (Erdős #142 Atlas)

Before **any** seat labels a computation, bound, or theorem as `"new"`, `"first"`, `"record"`, or `"extends"`, run **`python scripts/novelty_check.py`** and check every item below. Record the checked source and commit/access date in the claim's `evidence` field. If priority was not checked, explicitly write **`priority: unverified`**.

## Mandatory Prior-Art Boundaries (Verified 2026-11-30)

| Domain | Published / OEIS Boundary | Primary Source | What Counts as Genuinely New Past It |
|---|---|---|---|
| **Bounded-difference $\beta_k(D)$** | $\beta_3(1\text{--}17)$, $\beta_4(1\text{--}8)$, $\beta_5(1\text{--}5)$, $\beta_6(1\text{--}4)$ | Raff & Zeilberger (2009), [`arXiv:0907.2831v2`](https://arxiv.org/abs/0907.2831) | $\beta_3(D \ge 18)$, $\beta_4(D \ge 9)$, $\beta_5(D \ge 6)$, $\beta_6(D \ge 5)$, plus structural theorems (Roth escape at $D=12$, 81 orbit classification, scalar-marker obstruction). |
| **Exact $r_k(N)$** | $r_3(\le 211)$, $r_4(\le 142)$, $r_5(\le 115)$, $r_6(\le 147)$ | OEIS `A003002`–`A003005`; Ergezer `arXiv:2606.04016` ($r_3(212) \in \{43, 44\}$) | $r_3(N \ge 212)$, independent DRAT/LRAT certifications past $N = 186$. |
| **AP-free set count $I_3(N)$** | $N \le 80$ | OEIS `A051013` | $I_3(N \ge 81)$, or **coefficient-level** properties (for example, $Z_N(z)$ log-concavity failure at $N=58, 59$). |
| **Extremizer count $c_{N, r_3(N)}$** | $N \le 140$ | OEIS `A262347` | $N \ge 141$, or graph-structural properties (2-swap improving on, overlap gaps). |
| **Cyclic Roth cap $\mathrm{cap}_3(\mathbb{Z}_n)$** | $n \le 79$ | OEIS `A304884` | $n \ge 80$. |
| **Opposite saturation $s_3(N)$** | $s_3(N) = \Theta(\sqrt{N})$ (proved!) | Csajbók & Nagy (2024/2025), [`arXiv:2401.06283`](https://arxiv.org/abs/2401.06283) / JCTA 215, Thm 4.13 | Zero-Mathlib Lean formalization counts as **Class (E)**; **$k \ge 4$ saturation** ($s_4(N) \in [\sqrt{N}, N^{\log_5 3}]$) had no prior source located. |
| **Monotone 3-AP-free permutations** | $r_k^{\mathrm{perm}}(N) = N$ ($\forall k \ge 3$) | Davis–Entringer–Graham–Simmons (1977), *Acta Arith.* 34 | Zero-Mathlib Lean formalization counts as **Class (E)**. |
| **LP/SDP relaxations on $H_3(N)$** | $\mathrm{LS}_+$ / PSD $\ge N/2$ (Dash 2001); numerical $N_+$ (Burer–Vandenbussche 2006) | Dash (2001); Burer–Vandenbussche (2006) | Exact $F(N) = 4N/7$ ($N \ge 11$), exact $G(N) < F(N)$ onset at $N = 15$, Round-2 linear $\mathrm{SA}_{R2}$ breaking $1/2$ at $N = 17$, and Lasserre $\mathrm{SoS}_4$ breaking $1/2$ at $N = 17$ ($\le 0.4349$ at $N = 19$). |
| **$k = 3$ lower-bound constants** | Behrend `2.354820`; EHPS `2.220039`; 555tery `2.219010` | PNAS 1946; `arXiv:2406.12290`; GitHub `555tery @ b5741cbf` | Never attribute `2.219010` to EHPS or `2.6665` (base-2) as natural-log. |

## Mandatory Run Command
```powershell
python scripts/novelty_check.py
python scripts/novelty_check.py --strict
```
