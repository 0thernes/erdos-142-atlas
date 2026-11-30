// Count the high-degree coefficients of the interval three-AP independence polynomial.
// Compile with a C++20 compiler. Sites are numbered from zero.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
using Counts = std::array<Mask, 61>;
constexpr int block = 15;
constexpr int table_size = 1 << block;

Mask bit(int i) { return Mask{1} << i; }

bool has_progression(Mask set, int n) {
    for (int step = 1; 2 * step < n; ++step)
        if (set & (set >> step) & (set >> (2 * step))) return true;
    return false;
}

// cap[m] is the largest legal subset of the mask m on one contiguous block.
// A forbidden triple forces at least one deletion, so scanning all one-bit
// deletions gives an exact recurrence on smaller masks.
std::array<int, table_size> capacities() {
    std::array<int, table_size> cap{};
    for (unsigned mask = 1; mask < table_size; ++mask) {
        if (!has_progression(mask, block)) {
            cap[mask] = std::popcount(mask);
            continue;
        }
        for (unsigned rest = mask; rest; rest &= rest - 1)
            cap[mask] = std::max(cap[mask], cap[mask & ~(rest & -rest)]);
    }
    return cap;
}

class Counter {
    static constexpr int chunk = 6;
    static constexpr int chunks = 10;
    int n, target;
    std::array<int, table_size> const& cap;
    std::array<std::array<std::array<Mask, 1 << chunk>, chunks>, 60> conflicts{};
    Counts histogram{};

    int capacity(Mask available) const {
        int sum = 0;
        while (available) {
            sum += cap[available & (table_size - 1)];
            available >>= block;
        }
        return sum;
    }

    // Branch in the order even coordinates first, odd coordinates second.
    // Including one site rules out every triple completion with a chosen site.
    void count(Mask even, Mask odd, Mask chosen, int size) {
        if (size >= target) ++histogram[size];
        while (even || odd) {
            if (size + capacity(even | odd) < target) return;
            Mask& next = even ? even : odd;
            int x = std::countr_zero(next);
            next &= next - 1;
            Mask forbidden = 0, remaining = chosen;
            for (int i = 0; remaining; ++i, remaining >>= chunk)
                forbidden |= conflicts[x][i][remaining & ((1 << chunk) - 1)];
            count(even & ~forbidden, odd & ~forbidden, chosen | bit(x), size + 1);
        }
    }

public:
    Counter(int n_sites, int min_size, std::array<int, table_size> const& cap_in)
        : n(n_sites), target(min_size), cap(cap_in) {
        if (n < 1 || n > 60 || target < 0 || target > n)
            throw std::invalid_argument("count ranges require 1 <= n <= 60 and 0 <= target <= n");
        std::array<std::array<Mask, 60>, 60> pair{};
        for (int d = 1; 2 * d < n; ++d) {
            for (int a = 0; a + 2 * d < n; ++a) {
                std::array<int,3> triple{a, a + d, a + 2 * d};
                for (int i : triple) for (int j : triple)
                    if (i != j) pair[i][j] |= bit(3 * (a + d) - i - j);
            }
        }
        for (int x = 0; x < n; ++x) for (int i = 0; i < chunks; ++i)
            for (unsigned m = 1; m < (1u << chunk); ++m)
                conflicts[x][i][m] = conflicts[x][i][m & (m - 1)] |
                    pair[x][chunk * i + std::countr_zero(m)];
    }

    Counts run() {
        Mask all = bit(n) - 1, even = all & 0x5555555555555555ULL;
        count(even, all ^ even, 0, 0);
        return histogram;
    }
};

int main() {
    auto cap = capacities();
    for (int n = 1; n <= 18; ++n) {
        Counts brute{};
        for (Mask mask = 0; mask < bit(n); ++mask)
            if (!has_progression(mask, n)) ++brute[std::popcount(mask)];
        for (int min_size : {0, n / 2}) {
            auto actual = Counter(n, min_size, cap).run();
            for (int j = 0; j <= n; ++j)
                if (actual[j] != (j < min_size ? 0 : brute[j]))
                    throw std::runtime_error("exhaustive small-instance cross-check failed");
        }
    }
    std::cout << "Small exhaustive cross-check: n=1..18, two thresholds each\n";
    std::cout << "N,c17,c18,c19,c20_or_larger,c18_squared,c17_times_c19\n";
    for (int n : {58, 59}) {
        auto h = Counter(n, 17, cap).run();
        Mask larger = 0;
        for (int j = 20; j <= n; ++j) larger += h[j];
        std::cout << n << ',' << h[17] << ',' << h[18] << ',' << h[19] << ','
                  << larger << ',' << h[18] * h[18] << ',' << h[17] * h[19] << std::endl;
    }
}
