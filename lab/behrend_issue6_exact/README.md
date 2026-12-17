# Atlas issue 6 · Independent check of the two-state certificate

**17 December · Separate signed-memory construction.** The [v3 corrigendum](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/releases/tag/v1.0.2) addresses a later model. At negative memory its printed comparison fails at the cutoff. Using a strict indicator there preserves the integrals. The finite rate conversion constrains one witness. The integer transfer remains under review. The [two-regime paper by Lewis](https://github.com/ZachL111/erdos-142/tree/29393e1f42d1cdb228e50ca50c3a28eb05492c03/two-regime-tower) separately reports 2.505331886. These later studies use different state spaces from the witness below.

**Follow-up.** The [two-sided enclosure](../two_state_audit/README.md) uses the same witness and evaluates the minimum and maximum corrected ratios. This page preserves the original target.

**[Two-state certificate](SHIFT.md) · computer-assisted.** Subtracting 28 from each entry of the published witness gives a certified operator rate above 0.58050965680760636. The geometric and probabilistic transfer requires a separate argument.

**Computer-assisted · gap · 12 December 2026** · Alexander Stephen Donahue and Codex agents

[555tery’s update](https://github.com/0thernes/erdos-142-atlas/issues/6#issuecomment-7586066305) · [Pinned source](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) · [Original replay log](source.txt) · [Independent implementation](independent.py) · [Exact replay log](exact.txt)

The report concerns a two-state displacement construction developed from Deldor14’s geometry. Its claimed base-two coefficient is below **2.5053671906**. The finite computation supports the proposed rate $\lambda=58050963/10^8$. The application to integer sets remains **reported** pending independent review of the continuous argument. [Erdős #142](https://www.erdosproblems.com/142) remains open.

## Two checks of the same witness

The upstream generator produced 4,227,201 positive integers in seven iterations. Their binary encoding occupies 33,817,608 bytes. The SHA-256 is `e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`. Both checks use this witness and the same published operator. They differ in their integration and logarithm calculations.

| Check | Endpoint treatment | Result after subtracting the interpolation allowance of 20 |
|---|---|---|
| Upstream C++ on Windows, GCC 16.1.0 with overflow traps | Endpoints rounded inward, two integrals floored separately, target rounded up | All nodes pass. Minimum integer slack 4. |
| Independent Python using integer numerators | Exact endpoints recovered from strip corners, both integrals combined before comparison | All nodes pass. Minimum slack $2422863091350692163427999/464313498377420800000000$ at zero-based node $(4,123)$. |

The second implementation reads no upstream parameter table. It recomputes the coordinate Lipschitz constants $L_s=15832645632$ and $L_t=15441088$ and checks the strip bounds used in the interpolation estimate. It uses 80 terms of the Taylor series for $-\log(1-z)$ with a geometric tail to obtain

$$2.5053671905 < \sqrt{8\log_2(1/\lambda)} < 2.5053671906.$$

The corresponding natural-log coefficient is strictly between 2.085854 and 2.085856. These inequalities concern the displayed expression. The checker does not turn a growth rate into an integer construction.

## What the geometry still needs

The [companion analytic review](../reflection_transfer/README.md) supplies separate row and height arguments and a transfer check.

The [analytic argument](https://github.com/555tery/quandle-orbit-series/blob/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367/PROOF.md) treats the two child states $(z,s)$ and $(z,-2s)$. The shift depends on the second state variable. The high branch also changes the angular coordinate by reflection and doubling. Consequently the common weight and joint spectral radius in the [one-variable affine study](../behrend_signed_radius/README.md) do not apply directly. The [fixed affine schedules](../behrend_depth5/COMPARISON.md) still have a valid internal ordering. Comparing their rates to this one requires preserving the different geometric hypotheses.

There are three points worth checking independently before promoting the integer claim.

1. On a grid rectangle the child coordinate stays in a single interpolation strip. Derive the two coordinate error bounds across all endpoint knots, including zero-length intervals. The arithmetic checks the constants and corner inequalities. Lifting the node results to every point uses the analytic interpolation argument.
2. In the trimmed charts, track the first exceptional carry. For the negative carry with low, high, low roles the constant term is $2(y_X+y_Z)-4y_Y+2=0$. This cancellation uses the common affine state update. The wrong-role and seam cases need the earlier-coordinate separation estimate with the trim held fixed. A nodal check cannot certify this assertion.
3. The height modulus is allowed to depend on the fixed depth. Pairwise Haar independence suffices for the endpoint estimate, since the event only uses a pair. Keep the depth and trim fixed while sending the integer length to infinity. Only then remove the trim and increase depth. A uniform-in-depth estimate would be a stronger assertion.

The Atlas multi-species comparison MS23B1 separately needs geometric realizability and the asymptotic transfer of its own carrier, shaping and free-volume states. Substituting this two-state witness into that recurrence would change the operator. The [scope of the older transfer](https://github.com/0thernes/erdos-142-atlas/blob/edd2a76f5d1c029296bf322d1895afc892c014d8/lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md) is unchanged.

## Reproduce

Check out the pinned source and use its documented reproduction procedure in the package directory. The original run here used the commands and compiler flags recorded in [source.txt](source.txt). With the resulting little-endian witness, run the following from this directory.

~~~text
python -I -B independent.py path/to/new_witness.bin
~~~

Only Python 3.9 or newer and its standard library are required for this second pass. The program rejects an unexpected witness digest before reading any entries. Neither implementation establishes priority or peer review. This note records a replication of an external result.
