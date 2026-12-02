#!/usr/bin/env python3
"""Independent reference enumerator for r_k(N) (pure Python, no solver).

This module deliberately shares no code with encode.py.  The encoder builds a
clause list and hands it to a solver; this enumerator works directly on
subsets of {1..N}, represented as bit masks (bit i-1 set <=> i in S), and
detects forbidden progressions by scanning arithmetic-progression chains.

It uses precomputed prefix bitmasks and translation-invariant suffix upper-bound
pruning (`len(chosen) + caps[rem] <= best`, mirroring `lean/MaxCardBitmask.lean`)
to keep the independent reference check fast across all starter-kit instances.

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
        for j in range(1, k):
            chain &= mask >> (j * d)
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


def _precompute_prefix_masks(n, k, max_d):
    """For each x in 1..n, precompute bitmasks of all (k-1)-element prefixes ending at x."""
    table = [()] * (n + 1)
    for x in range(1, n + 1):
        limit = (x - 1) // (k - 1)
        if max_d is not None:
            limit = min(limit, max_d)
        masks = []
        for d in range(1, limit + 1):
            pm = 0
            for j in range(1, k):
                pm |= 1 << (x - 1 - j * d)
            masks.append(pm)
        table[x] = tuple(masks)
    return table


def _search_fixed_n(n, prev_masks, caps):
    """Exact maximum size and witness on {1..n} using certified suffix caps[0..n-1]."""
    best = caps[n - 1] if n > 1 and len(caps) >= n else 0
    best_witness = ()
    chosen: list[int] = []

    def search(t: int, mask: int) -> None:
        nonlocal best, best_witness
        cur = len(chosen)
        if cur > best:
            best = cur
            best_witness = tuple(chosen)
        rem = n - t + 1
        if rem <= 0:
            return
        cap_rem = caps[rem] if rem < len(caps) else rem
        if cur + cap_rem <= best:
            return
        for x in range(t, n + 1):
            tail = n - x
            cap_tail = caps[tail] if tail < len(caps) else tail
            if cur + 1 + cap_tail <= best:
                break
            bad = False
            for pm in prev_masks[x]:
                if (mask & pm) == pm:
                    bad = True
                    break
            if bad:
                continue
            chosen.append(x)
            search(x + 1, mask | (1 << (x - 1)))
            chosen.pop()

    # First try beating caps[n-1]; if none beats it, witness is inherited from n-1.
    search(1, 0)
    return best, best_witness


def max_size(n, k, max_d=None):
    """Exact maximum size of a k-AP-free subset of {1..n}.

    Returns (value, witness) where witness is a sorted tuple of that size.
    """
    if k < 2:
        raise ValueError("k must be at least 2")
    if n < 1:
        return 0, ()

    prev_masks = _precompute_prefix_masks(n, k, max_d)

    # For small n, direct single-pass search with precomputed bitmasks is instantaneous.
    if n <= 14:
        best, witness = _search_fixed_n(n, prev_masks, [0])
        return best, witness

    # For larger n, build exact suffix caps inductively (translation invariance).
    caps = [0]
    best_witness: tuple[int, ...] = ()
    for m in range(1, n + 1):
        val, w = _search_fixed_n(m, prev_masks, caps)
        if w:
            best_witness = w
            caps.append(val)
        else:
            caps.append(caps[-1])
    return caps[n], best_witness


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
