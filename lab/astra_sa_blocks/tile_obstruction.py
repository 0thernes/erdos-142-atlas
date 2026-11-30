"""Exact obstruction to a fractional cover by copies of the seven-site five-row proof."""
from itertools import combinations

# Separating vertex prices found by LP; only integers enter the verification.
PRICES = {
    11: (-4,-1,4,-1,-1,4,-1,-1,4,-1,-4),
    12: (-5,-5,2,2,2,2,2,2,2,2,-5,-5),
    13: (-2,-2,-1,-1,2,2,2,2,2,-1,-1,-2,-2),
}


def tiles(n):
    aps = {frozenset((i,i+d,i+2*d)) for d in range(1,n) for i in range(n-2*d)}
    masks = set()
    for x in range(n):
        wings = [(e,u) for e in aps if x not in e for u in e
                 if (e-{u}) | {x} in aps]
        for (left,u), (right,v) in combinations(wings, 2):
            if left.isdisjoint(right) and frozenset((u,x,v)) in aps:
                masks.add(left | right | {x})
    return masks


def main():
    for n, prices in PRICES.items():
        supports = tiles(n)
        costs = [sum(prices[i] for i in support) for support in supports]
        assert sum(prices) < 0 and min(costs) == 0
        assert len(supports) == {11:40, 12:52, 13:65}[n]
        print(f"N={n}: {len(supports)} tiles, minimum tile price {min(costs)}, total price {sum(prices)}")


if __name__ == "__main__":
    main()
