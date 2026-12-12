"""Exact triples test for Section 5 of degree-transfer.tex. Python 3.10+, stdlib."""
import argparse
import csv
import io
from pathlib import Path


def triples(n):
    return [((1 << a) | (1 << ((a+b)//2)) | (1 << b))
            for a in range(n) for b in range(a+2, n, 2)]


def best(n):
    # The objective in bits is log2(2^size (7/8)^edges).
    # At fixed size it suffices to minimize the number of edges.
    edges = triples(n)
    assert len(edges) < 256
    at = [[t ^ (1 << i) for t in edges if t & (1 << i)] for i in range(n)]
    table = bytearray(1 << n)
    record = [(len(edges)+1, None)]*(n+1)
    record[0] = (0, 0)
    for mask in range(1, 1 << n):
        top = mask.bit_length()-1
        prev = mask ^ (1 << top)
        count = table[prev] + sum(prev & pair == pair for pair in at[top])
        table[mask] = count
        size = mask.bit_count()
        if count < record[size][0]:
            record[size] = (count, mask)
    if n <= 12:
        # Rebuild all progression masks using common differences.
        direct = [sum(1 << (a+i*d) for i in range(3))
                  for d in range(1, n) for a in range(n-2*d)]
        assert sorted(edges) == sorted(direct)
        for mask, value in enumerate(table):
            assert value == sum(t & mask == t for t in direct)
    r = max(s for s, (e, _) in enumerate(record) if e == 0)
    def score(s):
        e = record[s][0]
        # Common denominator 8^|H| keeps the comparison exact.
        return (7**e) << (s+3*(len(edges)-e))
    size = max(range(n+1), key=score)
    e, mask = record[size]
    degree = max(sum(t & mask == t and bool(t & (1 << i)) for t in edges)
                 for i in range(n))
    assert degree <= 5 and score(size) >= score(r)
    assert e == sum(t & mask == t for t in edges)
    return n, r, size, e, degree, hex(mask), int(score(size) > score(r))


def overlap_example():
    """Check the grouped Harris lower bound on the optimizing length-20 host."""
    fibers = [[x for x in range(20) if x % 3 == a] for a in (0, 1)]
    mask = sum(1 << x for fiber in fibers for x in fiber)
    assert mask == 0xdb6db
    induced = {t for t in triples(20) if t & mask == t}
    groups = (("012", "123"), ("234", "345"), ("024", "246"), ("036", "456"), ("135",))
    claimed = []
    for fiber in fibers:
        for group in groups:
            parts = [sum(1 << fiber[int(i)] for i in key) for key in group]
            claimed.extend(parts)
            if len(parts) == 2:
                assert (parts[0] & parts[1]).bit_count() == (1 if group[0] == "036" else 2)
    assert len(claimed) == len(induced) == 18 and set(claimed) == induced
    small = triples(7)
    assert sum(all(s & t != t for t in small) for s in range(128)) == 65
    count, s = 0, mask
    while True:
        count += all(s & t != t for t in induced)
        if not s:
            break
        s = (s-1) & mask
    assert count == 65**2
    assert count * 8**18 * 49**8 >= 2**14 * 7**18 * 52**6 * 50**2
    print("Length-20 witness independent sets", count)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="regenerate the companion CSV")
    args = p.parse_args()
    rows = [best(n) for n in range(1, 21)]
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(("n", "r3", "size", "triples", "max_degree", "host_bitmask", "strict_excess"))
    writer.writerows(rows)
    expected = stream.getvalue().encode("ascii")
    target = Path(__file__).with_name("degree-five.csv")
    if args.write:
        target.write_bytes(expected)
    assert expected == target.read_bytes()
    print("Exact degree-five test, n=1..20")
    print("Subsets", sum(1 << row[0] for row in rows))
    print("Lengths with strict excess", sum(row[-1] for row in rows))
    assert rows[-1][-2] == "0xdb6db"
    overlap_example()
    print("PASS")


if __name__ == "__main__":
    main()
