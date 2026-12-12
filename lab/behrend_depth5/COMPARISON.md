# A strict comparison of three fixed Behrend schedules

**D5B3 · computer-assisted · Everything · gap · accepted for the continuous recurrences**
11 December 2026 · Collaborative Erdős #142 Atlas and Frontier Dossier · priority unverified

The [five-stage paper](depth-five.pdf) gives a lower certificate. A second positive profile now bounds the same recurrence from above. Combining it with the [parallel team's two directed bounds](https://github.com/0thernes/erdos-142-atlas/tree/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c) separates three **fixed schedules**. All decimals in this table are exact rationals.

| Cuts and final notch | Lower rate | Upper rate | Certificate |
| --- | ---: | ---: | --- |
| [Kawane v4](https://doi.org/10.5281/zenodo.25081227), four stages | 0.560302790000 | 0.560302961000 | Kawane's reported lower bound, parallel team's upper bound |
| Five stages, six pairs in Section 2 | 0.560302983300 | 0.560302983399 | [Lower](profile.txt.xz) and [upper](upper.txt.xz) witnesses |
| Six stages, refined parallel calculation | 0.560302983400 | — | Parallel team's [fine profile](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c/fine.txt.gz) |

Subtracting an upper bound from the next lower bound gives **22,300 / 10¹²** between four and five and **1 / 10¹²** between five and six. The five-stage enclosure has width **99 / 10¹²**. These inequalities use no assumption about convergence of the normalized volumes. They compare specified cuts and the common LaVerdi apex-notch rule. They leave open the optimum over other cuts, the advantage of depth alone, and the asymptotic formula in [Erdős #142](https://www.erdosproblems.com/142). An upper bound on one tower's rate gives no upper bound on the integer extremal function.

## Why the upper certificate works

Use the notation of [Sections 2 and 3](depth-five.tex). Let $b_d$ and $f_d$ be the main slice profile and free volume in the unthinned recurrence. Take $a=560302983399/10^{12}$ and let $u$ be the upper witness. With $v_0=u$ and $v_j=\mathcal B_j(v_{j-1},a^{j-1})$, the two checks give

$$
\mathcal B_0(u,1)\le a u,\qquad
\int v_5+\mathcal N(v_4)\le a^6.
$$

The positive vertex minimum gives a positive lower bound on $u$ everywhere. Thus some finite $M$ dominates every bounded seed by $b_e\le M a^e u$ and $f_e\le M a^{e+1}$. The main inequality propagates the first comparison. For the free volume at dimension $d$, factor out $M a^{d-5}$. At side step $j$ the free input has index $d-5+j-2$, leaving a factor $a^{j-1}$. Positivity and linearity of the integral operators bound all intermediate slices, and the second inequality yields $f_d\le M a^{d+1}$. Taking $d$-th roots gives the upper bound on the limsup of both $f_d^{1/d}$ and $(\int b_d)^{1/d}$. The paper's lower induction gives the corresponding liminf bound for the stated positive seeds. The same argument works at general depth $K$ with 5 replaced by $K$ and 6 by $K+1$.

The pointwise checker uses the two-sided chord error $hD/4$ of the paper. For an upper bound it **adds** the larger adjacent error and rounds up, including the free input. It rounds the notch primitive difference up by one unit and adds the midpoint error. For a lower bound it reverses these choices. Both directions use 131072 panels on each side of the corner here. This finer integration explains why the lower margin differs from the paper's original, still valid [replay](replay.txt).

## Reproduce

From this directory run these commands with Python 3.9 or newer. The sign +1 requests a lower witness and −1 an upper witness.

```sh
python -I enclose.py profile.txt.xz 5603029833 10000000000 1
python -I enclose.py upper.txt.xz 560302983399 1000000000000 -1
```

| Direction | Cells | Minimum directed vertex slack | Directed side slack, rounded down |
| --- | ---: | ---: | ---: |
| Lower | 294912 | 4292896555057 / 10²⁵ | 25421 / 10¹⁵ |
| Upper | 786432 | 162338248078166 / 10²⁷ | 427 / 10¹⁵ |

The upper SHA-256 is `f05546bc50efaf68638b3bb5450abd0748fab2300036525cc2734d6f364b36e5`. The original certificate and the 16 Lean declarations retain their original scope. The upper calculation uses Python integer and rational arithmetic and the mathematical estimates above. To reconstruct a candidate in an empty directory, copy [propose.py](propose.py) and [enclose.py](enclose.py) there and run `python -B propose.py` with NumPy. The numerical search is outside the proof.

For a second check, use the Atlas checkout containing both directories and run `python -B crosscheck.py` from this directory. The Dossier copy accepts the path to the [pinned independent.py](https://github.com/0thernes/erdos-142-atlas/blob/43d018d21d7704491c9089362ff3cfeacf595e7e/lab/behrend_4c/independent.py) as an argument. This uses the parallel team's quadratic extrema and cubic notch primitive. Running that team's `python -I independent.py` with its three supplied gzip files checks the surrounding four- and six-stage endpoints. Both approaches passed. They share the recurrence and their agreement is a computational cross-check. The integer consequence remains conditional on the geometric construction and potential arguments.

Credit for the tower goes to Elsholtz and Roth, for the notch to Alexander LaVerdi and for the variable-depth schedule to Reid Ryo Kawane. The four-stage upper witness, six-stage schedule and quadratic checker are the parallel 0thernes team's work. This comparison adds a five-stage upper witness and its directed check. Prepared with Codex agents in Alexander Stephen Donahue's research project.
