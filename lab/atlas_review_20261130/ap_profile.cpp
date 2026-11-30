// Count the high-degree coefficients of the interval 3-AP independence polynomial.
// Positions are 0,...,n-1, visited in increasing order. No cyclic wraparound.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

using Mask = unsigned __int128;
constexpr int width = 12;
constexpr int chunk_masks = 1 << width;
std::array<int, chunk_masks> capacity{};
std::array<std::uint64_t, 128> by_size{};
std::array<std::array<std::array<Mask, 16>, 32>, 128> third{};
int minimum;

bool free_chunk(int mask) {
    for (int d = 1; 2*d < width; ++d)
        if (mask & (mask >> d) & (mask >> (2*d))) return false;
    return true;
}

void prepare(int n) {
    for (int m = 1; m < chunk_masks; ++m) {
        if (free_chunk(m)) {
            capacity[m] = std::popcount(unsigned(m));
        } else {
            for (int bits = m; bits; bits &= bits-1)
                capacity[m] = std::max(capacity[m], capacity[m ^ (bits & -bits)]);
        }
    }
    for (int x = 0; x < n; ++x) {
        for (int block = 0; 4*block < x; ++block) {
            for (int m = 1; m < 16; ++m) {
                int first = 4*block + std::countr_zero(unsigned(m));
                int z = 2*x-first;
                third[x][block][m] = third[x][block][m & (m-1)];
                if (first < x && z < n) third[x][block][m] |= Mask(1) << z;
            }
        }
    }
}

int max_additional(Mask allowed) {
    int bound = 0;
    while (allowed) {
        bound += capacity[allowed & (chunk_masks-1)];
        allowed >>= width;
    }
    return bound;
}

void visit(Mask chosen, int size, Mask allowed) {
    if (size >= minimum) ++by_size[size];
    while (allowed && size + max_additional(allowed) >= minimum) {
        std::uint64_t low = static_cast<std::uint64_t>(allowed);
        int x = low ? std::countr_zero(low) : 64 + std::countr_zero(static_cast<std::uint64_t>(allowed >> 64));
        allowed &= allowed-1;
        Mask bad = 0;
        int block = 0;
        for (Mask past = chosen; past; past >>= 4)
            bad |= third[x][block++][past & 15];
        visit(chosen | (Mask(1) << x), size+1, allowed & ~bad);
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int n = std::stoi(argv[1]);
    minimum = std::stoi(argv[2]);
    if (n < 1 || n > 80 || minimum < 0 || minimum > n) return 2;
    prepare(n);
    visit(0, 0, (Mask(1) << n)-1);
    for (int i = minimum; i <= n; ++i)
        std::cout << n << ',' << i << ',' << by_size[i] << '\n';
}
