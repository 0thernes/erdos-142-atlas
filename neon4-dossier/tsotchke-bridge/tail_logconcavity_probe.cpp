// TS-1: GCC 16 C++20 __uint128_t Top-Tail Log-Concavity & Crystalline-Jump Probe for Z_N(z) (N = 58..75)
// Tests whether the N=58,59 log-concavity break (c_18^2 < c_17*c_19) recurs at higher r_3 jumps:
//   N=58 (18->19), N=63 (19->20), N=71 (20->21), N=74 (21->22).
// Compile: g++ -O3 -std=c++20 -march=native tail_logconcavity_probe.cpp -o tail_logconcavity_probe.exe
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using Counts = std::array<u64, 128>;

constexpr int BLOCK = 15;
constexpr int TABLE_SIZE = 1 << BLOCK;

inline u128 bit128(int i) { return u128{1} << i; }
inline int ctz128(u128 m) {
    u64 lo = static_cast<u64>(m);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<u64>(m >> 64));
}

bool has_progression_u64(u64 set, int n) {
    for (int step = 1; 2 * step < n; ++step)
        if (set & (set >> step) & (set >> (2 * step))) return true;
    return false;
}

std::array<int, TABLE_SIZE> build_capacities() {
    std::array<int, TABLE_SIZE> cap{};
    for (unsigned mask = 1; mask < TABLE_SIZE; ++mask) {
        if (!has_progression_u64(mask, BLOCK)) {
            cap[mask] = std::popcount(mask);
            continue;
        }
        int best = 0;
        for (unsigned rest = mask; rest; rest &= rest - 1)
            best = std::max(best, cap[mask & ~(rest & -rest)]);
        cap[mask] = best;
    }
    return cap;
}

class TailCounter128 {
    static constexpr int CHUNK = 6;
    static constexpr int MAX_N = 96;
    static constexpr int MAX_CHUNKS = (MAX_N + CHUNK - 1) / CHUNK;
    int n, target, n_chunks;
    const std::array<int, TABLE_SIZE>& cap;
    std::vector<std::array<std::array<u128, 1 << CHUNK>, MAX_CHUNKS>> conflicts;
    Counts histogram{};
    u64 nodes = 0;

    inline int capacity(u128 available) const {
        int sum = 0;
        while (available) {
            sum += cap[static_cast<unsigned>(available) & (TABLE_SIZE - 1)];
            available >>= BLOCK;
        }
        return sum;
    }

    void dfs(u128 even, u128 odd, u128 chosen, int size) {
        ++nodes;
        if (size >= target) ++histogram[size];
        while (even || odd) {
            if (size + capacity(even | odd) < target) return;
            u128& next = even ? even : odd;
            int x = ctz128(next);
            next &= next - 1;
            u128 forbidden = 0;
            u128 rem = chosen;
            for (int i = 0; rem; ++i, rem >>= CHUNK)
                forbidden |= conflicts[x][i][static_cast<unsigned>(rem) & ((1u << CHUNK) - 1)];
            dfs(even & ~forbidden, odd & ~forbidden, chosen | bit128(x), size + 1);
        }
    }

public:
    TailCounter128(int n_sites, int min_size, const std::array<int, TABLE_SIZE>& cap_in)
        : n(n_sites), target(min_size), n_chunks((n_sites + CHUNK - 1) / CHUNK),
          cap(cap_in), conflicts(n_sites) {
        if (n < 1 || n > MAX_N || target < 0 || target > n)
            throw std::invalid_argument("n or target out of bounds");
        std::vector<std::vector<u128>> pair(n, std::vector<u128>(n, 0));
        for (int d = 1; 2 * d < n; ++d) {
            for (int a = 0; a + 2 * d < n; ++a) {
                int tr[3] = {a, a + d, a + 2 * d};
                for (int i : tr)
                    for (int j : tr)
                        if (i != j) pair[i][j] |= bit128(3 * (a + d) - i - j);
            }
        }
        for (int x = 0; x < n; ++x)
            for (int i = 0; i < n_chunks; ++i)
                for (unsigned m = 1; m < (1u << CHUNK); ++m) {
                    int y = CHUNK * i + std::countr_zero(m);
                    conflicts[x][i][m] = conflicts[x][i][m & (m - 1)] | (y < n ? pair[x][y] : u128{0});
                }
    }

    Counts run() {
        u128 all = bit128(n) - 1;
        u128 even_mask = (u128{0x5555555555555555ULL} << 64) | u128{0x5555555555555555ULL};
        u128 even = all & even_mask;
        dfs(even, all ^ even, 0, 0);
        return histogram;
    }
    u64 visits() const { return nodes; }
};

void print_u128(u128 x) {
    if (x == 0) { std::cout << '0'; return; }
    std::string s;
    while (x) { s.push_back(static_cast<char>('0' + (x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    std::cout << s;
}

int main(int argc, char** argv) {
    int n_start = argc >= 2 ? std::stoi(argv[1]) : 58;
    int n_end = argc >= 3 ? std::stoi(argv[2]) : 66;
    auto cap = build_capacities();

    // Exact exhaustive cross-check n = 1..18
    for (int n = 1; n <= 18; ++n) {
        Counts brute{};
        for (u64 mask = 0; mask < (u64{1} << n); ++mask)
            if (!has_progression_u64(mask, n)) ++brute[std::popcount(mask)];
        for (int min_sz : {0, n / 2}) {
            auto got = TailCounter128(n, min_sz, cap).run();
            for (int j = 0; j <= n; ++j)
                if (got[j] != (j < min_sz ? 0 : brute[j]))
                    throw std::runtime_error("Small cross-check mismatch!");
        }
    }
    std::cout << "EXHAUSTIVE_CROSSCHECK_1_TO_18: PASS\n";

    // Exact r_3(N) from OEIS A003002 for N = 55..80
    static constexpr int R3[81] = {
        0,1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,9,9,9,9,10,10,
        11,11,11,11,12,12,13,13,13,13,14,14,14,14,15,16,16,16,16,16,16,16,16,16,16,
        17,17,17,18,18,18,18,19,19,19,19,19,20,20,20,20,20,20,20,20,21,21,21,22,22,22,22,22,22,22
    };

    std::cout << "N,r3,c_r_minus_2,c_r_minus_1,c_r,c_gt_r,lhs_sq,rhs_prod,log_concave_top,ratio,time_s\n";
    for (int n = n_start; n <= n_end; ++n) {
        int r = R3[n];
        auto t0 = std::chrono::steady_clock::now();
        TailCounter128 tc(n, r - 2, cap);
        auto h = tc.run();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        u64 gt = 0;
        for (int j = r + 1; j <= n; ++j) gt += h[j];
        u128 lhs = u128{h[r - 1]} * u128{h[r - 1]};
        u128 rhs = u128{h[r - 2]} * u128{h[r]};
        bool lc = (lhs >= rhs);
        double ratio = rhs > 0 ? static_cast<double>(lhs) / static_cast<double>(rhs) : 999.0;
        std::cout << n << ',' << r << ',' << h[r - 2] << ',' << h[r - 1] << ',' << h[r] << ',' << gt << ',';
        print_u128(lhs);
        std::cout << ',';
        print_u128(rhs);
        std::cout << ',' << (lc ? "PASS" : "FAIL_TOP") << ',' << ratio << ',' << dt << std::endl;
    }
    return 0;
}
