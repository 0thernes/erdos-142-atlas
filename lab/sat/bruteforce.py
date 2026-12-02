#!/usr/bin/env python3
"""Independent reference enumerator for r_k(N) (pure Python, no solver).

This module deliberately shares no code with encode.py.  The encoder builds a
clause list and hands it to a solver; this enumerator works directly on
subsets of {1..N}, represented as bit masks (bit i-1 set <=> i in S), and
detects forbidden progressions by scanning arithmetic-progression chains.

It is the cross-check for the SAT side of the kit, never the production tool:
its cost is exponential in N (worst case 2^N subsets), so it is usable only at
small N.  The search is a depth-first branch and bound over the elements in
increasing order; because the elements are added in increasing order, any
progression completed by a newly added element t must end at t, which is what
makes the incremental test cheap.

Usage
-----
    python -B lab/sat/bruteforce.py --n 9 --k 3
    python -B lab/sat/bruteforce.py --n 12 --k 3 --max-d 1
"""
from __future__ import annotations

import argparse
import sys


def has_progression(mask, n, k, max_d=None):
    """True iff the set encoded by mask contains a forbidden k-term progression.

    Chain scan: for every step d, bit t of mask & (mask >> d) & ... &
    (mask >> (k-1)d) is set exactly when t, t+d, ..., t+(k-1)d are all in S.
    """
    largest_step = (n - 1) // (k - 1)
    if max_d is not None:
        largest_step = min(largest_step, max_d)
    for d in range(1, largest_step + 1):
        chain = mask
        for _ in range(k - 1):
            chain &= mask >> d
        if chain:
            return True
    return False


def is_ap_free(elements, k, max_d=None):
    """True iff the given iterable of elements is k-AP-free."""
    elements = sorted(set(elements))
    if not elements:
        return True
    n = elements[-1]
    mask = 0
    for e in elements:
        mask |= 1 << (e - 1)
    return not has_progression(mask, n, k, max_d)


def _completes_progression(mask, t, k, max_d):
    """True iff adding the element t (the largest so far) completes a progression.

    Only progressions ending at t can be new, so only the differences
    d with t - (k-1)d >= 1 are inspected.
    """
    limit = (t - 1) // (k - 1)
    if max_d is not None:
        limit = min(limit, max_d)
    for d in range(1, limit + 1):
        complete = True
        for j in range(1, k):
            if not (mask >> (t - 1 - j * d)) & 1:
                complete = False
                break
        if complete:
            return True
    return False


def max_size(n, k, max_d=None):
    """Exact maximum size of a k-AP-free subset of {1..n}.

    Returns (value, witness) where witness is a sorted tuple of that size.
    """
    if k < 2:
        raise ValueError("k must be at least 2")
    if n < 1:
        return 0, ()
    best = 0
    best_witness = ()
    chosen = []

    def search(t, mask):
        nonlocal best, best_witness
        if len(chosen) > best:
            best = len(chosen)
            best_witness = tuple(chosen)
        if len(chosen) + (n - t + 1) <= best:
            return
        for x in range(t, n + 1):
            if len(chosen) + 1 + (n - x) <= best:
                break
            new_mask = mask | (1 << (x - 1))
            if _completes_progression(new_mask, x, k, max_d):
                continue
            chosen.append(x)
            search(x + 1, new_mask)
            chosen.pop()

    search(1, 0)
    return best, best_witness


def main(argv=None):
    parser = argparse.ArgumentParser(description="Brute-force r_k(N) (no solver needed).")
    parser.add_argument("--n", type=int, required=True, help="interval length N")
    parser.add_argument("--k", type=int, required=True, help="number of terms in the forbidden progression")
    parser.add_argument("--max-d", type=int, default=None,
                        help="only forbid progressions with common difference <= D")
    args = parser.parse_args(argv)
    value, witness = max_size(args.n, args.k, args.max_d)
    print(f"N={args.n} k={args.k} max_d={args.max_d} r_k(N)={value}")
    print("witness: " + " ".join(str(e) for e in witness))
    return 0


if __name__ == "__main__":
    sys.exit(main())
