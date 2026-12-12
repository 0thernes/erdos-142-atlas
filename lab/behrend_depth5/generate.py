# SPDX-License-Identifier: Apache-2.0
"""Numerical search for a lower profile. Only verify.py is trusted.

Run with Python >= 3.9. Binary64 arithmetic is used for discovery alone.
All outputs are integers and the verifier recomputes every inequality.
"""
import lzma
import sys
from pathlib import Path

import numpy as np

from verify import CUTS, DEN, N, P, R, SCALE, check


def discover():
    n = N
    c, s = (x / DEN for x in CUTS[0])
    u = 4*n*c + s*(np.arange(n+1) + n)
    v = 4*n*c + s*np.arange(2*n+1)

    def mapping(x):
        i = np.clip(np.floor(x).astype(int) + n, 0, 4*n-1)
        y = np.maximum(x+n-i, 0.)
        return i, y

    um, up, high = map(mapping, (u-n, u, v))

    def apply(b, low, x1, x2=None):
        # A jump at 1/4 has separate left and right traces.
        left = np.zeros(4*n)
        right = np.zeros(4*n)
        left[n:2*n], right[n:2*n] = b[:n], b[1:n+1]
        if low:
            left[2*n:] = right[2*n:] = 1.
        else:
            left[2*n:], right[2*n:] = b[n+1:-1], b[n+2:]
        area = np.r_[0., np.cumsum((left+right)/2)]
        variation = np.abs(right-left)
        jump = np.r_[0., np.abs(left[1:]-right[:-1])]
        tv = np.cumsum(variation+jump)
        start = tv-variation

        def evaluate(ix):
            i, y = ix
            integrals = area[i] + y*(left[i] + y*(right[i]-left[i])/2)
            widths = tv[i[1:]] - start[i[:-1]]
            return integrals, widths

        val, loss = evaluate(x1)
        if low:
            btm, more = evaluate(x2)
            val, loss = 2*(val-btm), 2*(loss+more)
        else:
            val = area[-1]-val
        return (val - (s/4)*np.maximum(np.r_[0.,loss],np.r_[loss,0.]))/(4*n)

    b = np.ones(3*n+2)
    for _ in range(300):
        y = np.r_[apply(b, True, up, um), apply(b, False, high)] * (R/P)
        if np.max(np.abs(y-b)) < 2e-13:
            break
        b = y
    else:
        raise RuntimeError("The search did not converge")
    # Allow room for the errors of the numerical solve, including at joins.
    # Shrinking uniformly alone would leave zero relative slack on F-free rows.
    for _ in range(120):
        y = np.r_[apply(b, True, up, um), apply(b, False, high)] * (R/P) - 2e-12
        if np.max(np.abs(y-b)) < 1e-14:
            break
        b = y
    return np.floor(b*SCALE).astype(np.int64).tolist()


if __name__ == "__main__":
    profile = discover()
    check(profile)
    dest = Path(sys.argv[1]) if len(sys.argv)>1 else Path("candidate.txt.xz")
    dest.write_bytes(lzma.compress(("".join(str(x)+"\n" for x in profile)).encode("ascii")))
