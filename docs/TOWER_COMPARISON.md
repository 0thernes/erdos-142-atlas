# Three-term reflection and doubling bounds

**12 December 2026 · Review of [Atlas issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6)**

For three-term progressions write $C_3$ for the limsup of $\log_2(N/r_3(N))/\sqrt{\log_2 N}$. A smaller upper bound for this quantity gives a stronger asymptotic lower bound on the size of a progression-free set. Multiply a binary coefficient by $\sqrt{\ln 2}$ to convert it to the natural-log convention. This comparison concerns the leading coefficient only. It leaves the exponent and the asymptotic equivalent open.

## What the sources establish

| Register | Source | Claim and evidence |
|---|---|---|
| CONE6A | [Dylan Strijker, Lean statement](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/lean/Statements.lean#L74-L91) | Reports an eventual interval bound with binary coefficient 2.50735. The statement was inspected. This review did not rebuild the external Lean project. |
| CONE6B | [Strijker, companion theorem](https://github.com/dhrstrijker/roth-cone-tower-diamond/blob/3eafa7520bcba2c56e42603ef81edb311c1f1283/paper/main.tex) | Reports a 482-bin certificate at rate 0.580036 and coefficients below 2.50725 for both three and four terms. This stronger version uses a Python certificate. |
| DELD6 | [Deldor14, two-state displacement](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) | Reports a rate in [0.580509532383, 0.580509588166] for the specified feedback and a natural-log coefficient 2.08585534 with an additional logarithmic prefactor. Deldor14 supplies the two-state geometry, reflected successor and height method. |
| POK57 | [Danil Pokulevskii (555tery), step 57](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7558369402) | Historical candidate at rate 0.58050957. Its lower endpoint lies inside the preceding enclosure. These two lower bounds alone cannot order the true rates. |
| POK61 | [555tery, subsequent public package](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) | The refined displacement gives a certified operator lower rate of 0.58050963. This exceeds the previous reported upper endpoint by 0.000000041834. The comparison concerns the two specified operators. The [written transfer](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) gives $C_3<2.5053671906$. |

POK61 and TSD4C describe the same external rate. Keep them together when counting distinct bounds. The Atlas row OS6B concerns a further conditional estimate, outside this replay.

The historical [B050 Lean replay](../seats/astra-constant-replay.md) remains useful for its own statement. The numerical order of the rows above gives no priority claim. Each row retains its own verification status.

## Exact replay of POK61

The [upstream recipe](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/reproduce.sh) uses UBSan. The local Windows toolchain lacked its runtime. A build with overflow traps also exited before producing a witness. The successful local replay used Python 3.12, MinGW GCC 16.1 and the following commands from the pinned package directory, with no source edits.

~~~sh
python -B parameters.py
g++ -std=c++17 -static -O2 -D_GLIBCXX_ASSERTIONS -fno-strict-overflow generate_exact.cpp -o generate_exact.exe
./generate_exact.exe
sha256sum -c SHA256SUMS
g++ -std=c++17 -static -O2 -D_GLIBCXX_ASSERTIONS -fno-strict-overflow replay.cpp -o replay.exe
./replay.exe
python -B log_bound.py
~~~

The local runner compared the SHA-256 using Python hashlib. The recreated witness hash was `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`. The generator first passed at iteration 7, counting from zero. The checker read 4,227,201 positive entries ranging from 1,169,628,590 to 10,000,000,000. With $L_s=15{,}832{,}645{,}632$ and $L_t=15{,}441{,}088$, the interpolation allowance was 20 and the minimum margin was 4. There were zero failures. The separate rational logarithm comparison passed. This was a replay of the authors' checker. The generator and checker share integral arithmetic, so this provides limited protection against a common implementation error.

## Independent integration check

From the Atlas root, point the [Python checker](../scripts/check_tw6.py) at the witness created above. Python 3.9 or newer suffices.

~~~sh
python -B scripts/check_tw6.py /path/to/new_witness.bin
~~~

The checker reconstructs endpoint functions from the rational parameters. It evaluates each piece at the ends of the parent interval, uses a common denominator for the four limits and integrates the piecewise linear interpolants at the exact rational limits. The two integrals are combined before rounding down. Python integers have arbitrary precision. The implementation reads neither the C++ endpoint table nor its rounded microgrid values.

All 4,227,201 inequalities passed again. The smallest integer slack was 4 at $(i,j)=(0,128)$. Rounding the integral down and the target up can lose almost two units. Without these roundings, the smallest slack is $2422863091350692163427999/464313498377420800000000$ at $(4,123)$. The checker compares this fraction and its location with the [parallel exact replay](../lab/behrend_issue6_exact/README.md). All implementations share the proposed witness and the written analytic formulas. Agreement checks the arithmetic against those formulas.

## How the transfer compares with the Atlas construction

The [Atlas affine tower](../lab/behrend_4c/README.md) treats the volume estimate and the application to integer sets separately. The six-stage rate of 0.5603029834 concerns its particular recurrence. [Signed operator bounds](../lab/behrend_signed_radius/README.md) control the difference between components. They do not supply the geometric exclusion needed for an integer set. Replacing the growth rate in one method by a rate from another requires proving that the operator describes the volumes of the blocks used in that method. See the [parallel review of the height argument](../lab/reflection_transfer/README.md) for the details of the two-state construction.

In the new two-state paper the children use second coordinates $s$ and $-2s$. On each parent grid interval the child index crosses an interpolation knot only at a grid boundary. Thus each integral permits a one-coordinate chord estimate on that interval. The two error bounds add because linear interpolation uses nonnegative weights of sum one. Inward rounding of both integrals preserves a lower bound for a positive witness.

For the geometric step, the cap on each row is $1/2+s$. Three states of sum zero give a total cap of $3/2$, with strict upper endpoints. A target sum congruent to $1/2$ must therefore equal $1/2$. Every row then lies in the low branch, reducing the target exclusion to the next depth. Trimming around the branch seam supplies a positive separation in the exceptional cases. A Lipschitz constant for the displacement and a bound on state propagation are allowed to depend on the fixed depth. The order of the limits matters.

For a block of volume $\mu$ in dimension $d$, form $u$ independent copies and set $D=du$. The map $n\mapsto n\theta+\alpha$ sends distinct endpoints to independent uniform torus points since the two-by-two integer matrix has nonzero determinant. A potential bin of width $\eta=N^{-2/D}/32$ bounds every endpoint distance after multiplication by the block modulus by $\sqrt{2\eta}$. For fixed endpoints the probability of the first lying in the product block and the required closeness is $\mu^u 2^{-D}/N$. Summing over at most $N^2$ progressions, deleting one point per surviving progression and choosing a bin gives the paper's leading coefficient after optimizing $u$. First take the large-$N$ limit at fixed trim and depth, then remove the trim, then increase depth. This argument does not recover the additional logarithmic prefactor in DELD6.

**Review boundary.** The analytic steps above are a reading of the written proof. Both implementations check the finite arithmetic. Independent verification of the entire geometry and transfer remains useful. No claim of peer review, global optimality or a solution of [Erdős #142](https://www.erdosproblems.com/142) is made.
