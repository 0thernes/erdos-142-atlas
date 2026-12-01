// SPDX-License-Identifier: Apache-2.0
// Exact fixed-weight decision search on Z/PZ, for P <= 128 (GCC/Clang).
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <set>
#include <string_view>
#include <vector>

using Wide = unsigned __int128;

template<class Mask>
struct PeriodSearch {
    int period, cutoff, weight;
    std::uint64_t budget, nodes = 0;
    Mask full, witness = 0;
    std::array<std::vector<Mask>, sizeof(Mask)*8> incident{};
    bool limited = false;

    PeriodSearch(int n, int dmax, int w, std::uint64_t cap)
        : period(n), cutoff(dmax), weight(w), budget(cap),
          full(n == int(sizeof(Mask)*8) ? ~Mask(0) : (Mask(1) << n) - 1) {
        std::set<Mask> distinct;
        for (int a = 0; a < period; ++a) {
            for (int d = 1; d <= cutoff; ++d) {
                Mask edge = 0;
                for (int k = 0; k < 4; ++k)
                    edge |= Mask(1) << ((a + k*d) % period);
                distinct.insert(edge);
            }
        }
        for (Mask edge : distinct)
            for (int a = 0; a < period; ++a)
                if (edge & (Mask(1) << a)) incident[a].push_back(edge);
    }

    static int count(Mask m) {
        int n = std::popcount(std::uint64_t(m));
        if constexpr (sizeof(Mask)>8) n += std::popcount(std::uint64_t(m >> 64));
        return n;
    }

    static int first(Mask m) {
        if constexpr (sizeof(Mask)>8)
            if (std::uint64_t(m) == 0) return 64 + std::countr_zero(std::uint64_t(m >> 64));
        return std::countr_zero(std::uint64_t(m));
    }

    // Rotate a fixed-weight periodic solution after a minimum of
    // P*(prefix weight) - weight*(prefix length). Every prefix of that
    // rotation has nonnegative score. Any heavier witness can be thinned.
    bool search(int pos, int ones, Mask selected, Mask available) {
        if (nodes >= budget) { limited = true; return false; }
        ++nodes;
        if (ones == weight) { witness = selected; return true; }
        if (ones*period < pos*weight || ones + count(available) < weight)
            return false;
        if (!available) return false;
        int site = first(available);
        if (ones*period < site*weight) return false;
        Mask bit = Mask(1) << site;
        Mask rest = available ^ bit;
        Mask chosen = selected | bit;
        Mask canFollow = rest;
        bool legal = true;
        for (Mask edge : incident[site]) {
            Mask missing = edge & ~chosen;
            if (!missing) { legal = false; break; }
            if ((missing & (missing-1)) == 0) canFollow &= ~missing;
        }
        if (legal && search(site+1, ones+1, chosen, canFollow)) return true;
        return !limited && search(site+1, ones, selected, rest);
    }
};

static bool number(std::string_view text, std::uint64_t& out) {
    auto [end, status] = std::from_chars(text.data(), text.data()+text.size(), out);
    return status == std::errc{} && end == text.data()+text.size();
}

template<class Mask>
void report(int n, int d, int w, std::uint64_t cap) {
    PeriodSearch<Mask> instance(n, d, w, cap);
    bool found = instance.search(0, 0, 0, instance.full);
    std::cout << n << '\t' << d << '\t' << w << '\t'
              << (found ? "WITNESS" : instance.limited ? "LIMIT" : "EXHAUSTED")
              << '\t' << instance.nodes << '\t';
    if (found)
        for (int a = 0; a < n; ++a) std::cout << unsigned((instance.witness >> a) & 1);
    else std::cout << '-';
    std::cout << '\n';
}

int main(int argc, char** argv) {
    std::uint64_t n, d, w, cap;
    if (argc != 5 || !number(argv[1], n) || !number(argv[2], d) ||
        !number(argv[3], w) || !number(argv[4], cap) ||
        n < 1 || n > 128 || d < 1 || d > 128 || w < 1 || w > n || cap == 0) {
        std::cerr << "Usage: period_search PERIOD(1..128) CUTOFF(1..128) WEIGHT NODE_LIMIT\n";
        return 2;
    }
    if (n <= 64) report<std::uint64_t>(int(n), int(d), int(w), cap);
    else report<Wide>(int(n), int(d), int(w), cap);
}
