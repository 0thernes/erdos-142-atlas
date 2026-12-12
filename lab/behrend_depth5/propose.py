# SPDX-License-Identifier: Apache-2.0
"""Optional numerical proposal only. enclose.py decides acceptance."""
import lzma
from pathlib import Path
import numpy as np
from enclose import CUTS, DEN, SCALE, verify

N = 262144
P, R = 560302983399, 10**12


def sums(x):
    # Block sums keep the accumulated floating-point error small.
    z = np.cumsum(x.reshape(-1,512),axis=1)
    return (z + np.r_[0.,np.cumsum(z[:-1,-1])][:,None]).ravel()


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
        area = np.r_[0., sums((left+right)/2)]
        variation = np.abs(right-left)
        jump = np.r_[0., np.abs(left[1:]-right[:-1])]
        tv = sums(variation+jump)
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
        return (val + (s/4)*np.maximum(np.r_[0.,loss],np.r_[loss,0.]))/(4*n)

    b = np.ones(3*n+2)
    for _ in range(300):
        y = np.r_[apply(b, True, up, um), apply(b, False, high)] * (R/P)
        if np.max(np.abs(y-b)) < 2e-13:
            break
        b = y
    else:
        raise RuntimeError("The search did not converge")
    # Allow room for the errors of the numerical solve, including at joins.
    # A uniform scaling alone would leave zero relative slack on F-free rows.
    for _ in range(120):
        y = np.r_[apply(b, True, up, um), apply(b, False, high)] * (R/P) + 3e-13
        if np.max(np.abs(y-b)) < 1e-14:
            break
        b = y
    return np.floor(b*SCALE).astype(np.int64).tolist()


if __name__ == "__main__":
    path = Path("upper.txt.xz")
    if not path.exists():
        b = discover()
        path.write_bytes(lzma.compress("".join(str(i)+chr(10) for i in b).encode("ascii")))
    verify(path, P, R, -1)
