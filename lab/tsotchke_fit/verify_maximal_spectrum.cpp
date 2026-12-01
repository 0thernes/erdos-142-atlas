// Independent prefix enumeration. At each length use bit shifts to compute
// all sites that complete a progression, including the next site in the word.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

namespace {
constexpr int length = 40;
using Mask = std::uint64_t;
using Histogram = std::array<std::array<std::uint64_t, length + 1>, length + 1>;
Histogram histogram{};
std::uint64_t full_words = 0;

void enumerate(int n, Mask sites) {
    Mask covered = sites;
    for (int d = 1; 2 * d <= n; ++d) {
        const Mask adjacent = sites & (sites >> d);
        const Mask endpoints = sites & (sites >> (2 * d));
        covered |= (adjacent << (2 * d)) | (adjacent >> d) | (endpoints << d);
    }
    const Mask next = Mask{1} << n;
    const Mask prefix = next - 1;
    if ((covered & prefix) == prefix)
        ++histogram[n][std::popcount(sites)];
    if (n == length) {
        ++full_words;
        return;
    }
    enumerate(n + 1, sites);
    if ((covered & next) == 0)
        enumerate(n + 1, sites | next);
}
}

int main() {
    enumerate(0, 0);
    std::cout << "n\tsize\tmaximal_sets\n";
    for (int n = 1; n <= length; ++n)
        for (int size = 1; size <= n; ++size)
            if (histogram[n][size])
                std::cout << n << '\t' << size << '\t' << histogram[n][size] << '\n';
    std::cerr << "independent subsets on " << length << " sites: " << full_words << '\n';
}
