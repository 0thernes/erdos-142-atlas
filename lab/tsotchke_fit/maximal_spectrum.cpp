// Enumerate every 3-AP-free subset of [0,39] exactly once and extract the
// inclusion-maximal size histograms of all initial intervals simultaneously.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

namespace {
constexpr int length = 40;
constexpr int chunk_bits = 8;
constexpr int chunks = (length + chunk_bits - 1) / chunk_bits;
using Mask = std::uint64_t;
constexpr Mask all = (Mask{1} << length) - 1;
constexpr Mask bit(int i) { return Mask{1} << i; }

struct Census {
    // For a newly added site q, cache the union of all completions contributed
    // by the old sites in one eight-bit part of the selected mask.
    Mask completions[length][chunks][1 << chunk_bits]{};
    std::array<std::array<std::uint64_t, length + 1>, length + 1> count{};
    std::uint64_t visited = 0;

    Census() {
        for (int q = 0; q < length; ++q) {
            for (int part = 0; part < chunks; ++part) {
                for (unsigned value = 1; value < (1U << chunk_bits); ++value) {
                    int p = chunk_bits * part + std::countr_zero(value);
                    Mask result = completions[q][part][value & (value - 1)];
                    if (p < q) {
                        if (2 * p - q >= 0) result |= bit(2 * p - q);
                        if ((p + q) % 2 == 0) result |= bit((p + q) / 2);
                        if (2 * q - p < length) result |= bit(2 * q - p);
                    }
                    completions[q][part][value] = result;
                }
            }
        }
    }

    void visit(Mask selected, Mask covered, int last, int size) {
        ++visited;
        // A set fits every interval of length n > last. It is maximal exactly
        // when all sites < n are either selected or complete an occupied pair.
        Mask addable = all & ~covered;
        int first_addable = addable == 0 ? length : std::countr_zero(addable);
        for (int n = last + 1; n <= first_addable; ++n) ++count[n][size];
        Mask later = addable & (all << (last + 1));
        while (later != 0) {
            int q = std::countr_zero(later);
            later &= later - 1;
            Mask next_covered = covered | bit(q);
            Mask remaining = selected;
            for (int part = 0; remaining != 0; ++part) {
                next_covered |= completions[q][part][remaining & 255];
                remaining >>= chunk_bits;
            }
            visit(selected | bit(q), next_covered, q, size + 1);
        }
    }
};
}

int main() {
    static Census census;
    census.visit(0, 0, -1, 0);
    std::cout << "n\tsize\tmaximal_sets\n";
    for (int n = 1; n <= length; ++n) {
        for (int size = 1; size <= n; ++size) {
            if (census.count[n][size] > 0)
                std::cout << n << '\t' << size << '\t' << census.count[n][size] << '\n';
        }
    }
    std::cerr << "independent subsets on " << length << " sites: " << census.visited << '\n';
}

