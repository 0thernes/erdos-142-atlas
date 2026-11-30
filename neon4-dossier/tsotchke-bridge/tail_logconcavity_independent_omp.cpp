// STRIKE 4: Independent 24-Core OpenMP Second-Algorithm Top-Tail Counter (Right-to-Left Ordering!)
// Uses a COMPLETELY DIFFERENT branching order (right-to-left descending coordinates, NOT even-then-odd!)
// to independently double-verify Neon 4's N = 63, 64, 65 log-concavity failure AND close the remaining
// N = 67, 68, 69 gap so the complete top-tail log-concavity phase diagram N = 1..75 has ZERO gaps!
// Compile: g++ -O3 -std=c++20 -fopenmp -march=native tail_logconcavity_independent_omp.cpp -o tail_omp.exe
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using Counts = std::array<u64, 128>;

constexpr int BLOCK = 15;
constexpr int TABLE_SIZE = 1 << BLOCK;

inline u128 bit128(int i) { return u128{1} << i; }
inline int msb128(u128 m) {
    u64 hi = static_cast<u64>(m >> 64);
    return hi ? 127 - std::countl_zero(hi) : 63 - std::countl_zero(static_cast<u64>(m));
}

bool has_ap3_u64(u64 set, int n) {
    for (int d = 1; 2 * d < n; ++d)
        if (set & (set >> d) & (set >> (2 * d))) return true;
    return false;
}

std::array<int, TABLE_SIZE> build_caps() {
    std::array<int, TABLE_SIZE> cap{};
    for (unsigned m = 1; m < TABLE_SIZE; ++m) {
        if (!has_ap3_u64(m, BLOCK)) { cap[m] = std::popcount(m); continue; }
        int b = 0;
        for (unsigned r = m; r; r &= r - 1) b = std::max(b, cap[m & ~(r & -r)]);
        cap[m] = b;
    }
    return cap;
}

struct TaskState { u128 avail, chosen; int sz; };

class IndependentCounterRTL {
    static constexpr int CHUNK = 6;
    static constexpr int MAX_N = 84;
    static constexpr int MAX_CHUNKS = (MAX_N + CHUNK - 1) / CHUNK;
    int n, target, n_chunks;
    const std::array<int, TABLE_SIZE>& cap;
    std::vector<std::array<std::array<u128, 1 << CHUNK>, MAX_CHUNKS>> conflicts;

    inline int capacity(u128 av) const {
        int sum = 0;
        while (av) {
            sum += cap[static_cast<unsigned>(av) & (TABLE_SIZE - 1)];
            av >>= BLOCK;
        }
        return sum;
    }

    inline u128 forbid_for(int x, u128 chosen) const {
        u128 forb = 0;
        for (int i = 0; chosen; ++i, chosen >>= CHUNK)
            forb |= conflicts[x][i][static_cast<unsigned>(chosen) & ((1u << CHUNK) - 1)];
        return forb;
    }

    void dfs_rtl(u128 avail, u128 chosen, int sz, Counts& hist) const {
        if (sz >= target) ++hist[sz];
        while (avail) {
            if (sz + capacity(avail) < target) return;
            int x = msb128(avail);
            u128 bx = bit128(x);
            avail ^= bx;
            dfs_rtl(avail & ~forbid_for(x, chosen), chosen | bx, sz + 1, hist);
        }
    }

    void collect_tasks(u128 avail, u128 chosen, int sz, int split_depth,
                       std::vector<TaskState>& tasks, Counts& early_hist) const {
        if (sz >= target) ++early_hist[sz];
        if (split_depth == 0) {
            if (avail) tasks.push_back({avail, chosen, sz});
            return;
        }
        while (avail) {
            if (sz + capacity(avail) < target) return;
            int x = msb128(avail);
            u128 bx = bit128(x);
            avail ^= bx;
            collect_tasks(avail & ~forbid_for(x, chosen), chosen | bx, sz + 1, split_depth - 1, tasks, early_hist);
        }
    }

public:
    IndependentCounterRTL(int n_sites, int min_sz, const std::array<int, TABLE_SIZE>& cap_in)
        : n(n_sites), target(min_sz), n_chunks((n_sites + CHUNK - 1) / CHUNK),
          cap(cap_in), conflicts(n_sites) {
        std::vector<std::vector<u128>> pair(n, std::vector<u128>(n, 0));
        for (int d = 1; 2 * d < n; ++d)
            for (int a = 0; a + 2 * d < n; ++a) {
                int tr[3] = {a, a + d, a + 2 * d};
                for (int i : tr) for (int j : tr)
                    if (i != j) pair[i][j] |= bit128(3 * (a + d) - i - j);
            }
        for (int x = 0; x < n; ++x)
            for (int i = 0; i < n_chunks; ++i)
                for (unsigned m = 1; m < (1u << CHUNK); ++m) {
                    int y = CHUNK * i + std::countr_zero(m);
                    conflicts[x][i][m] = conflicts[x][i][m & (m - 1)] | (y < n ? pair[x][y] : u128{0});
                }
    }

    Counts run_omp() const {
        Counts total{};
        std::vector<TaskState> tasks;
        collect_tasks(bit128(n) - 1, 0, 0, (n >= 50 ? 3 : 0), tasks, total);
        int nt = static_cast<int>(tasks.size());
        #pragma omp parallel
        {
            Counts local{};
            #pragma omp for schedule(dynamic, 1)
            for (int idx = 0; idx < nt; ++idx) {
                const auto& t = tasks[idx];
                u128 avail = t.avail;
                while (avail) {
                    if (t.sz + capacity(avail) < target) break;
                    int x = msb128(avail);
                    u128 bx = bit128(x);
                    avail ^= bx;
                    dfs_rtl(avail & ~forbid_for(x, t.chosen), t.chosen | bx, t.sz + 1, local);
                }
            }
            #pragma omp critical
            for (int j = 0; j < 128; ++j) total[j] += local[j];
        }
        return total;
    }
};

void print_u128(u128 x) {
    if (x == 0) { std::cout << '0'; return; }
    std::string s;
    while (x) { s.push_back(static_cast<char>('0' + (x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    std::cout << s;
}

int main() {
    auto cap = build_caps();
    // Cross-check 1..16 exhaustively
    for (int n = 1; n <= 16; ++n) {
        Counts brute{};
        for (u64 m = 0; m < (u64{1} << n); ++m)
            if (!has_ap3_u64(m, n)) ++brute[std::popcount(m)];
        auto got = IndependentCounterRTL(n, 0, cap).run_omp();
        for (int j = 0; j <= n; ++j)
            if (got[j] != brute[j]) throw std::runtime_error("RTL cross-check fail!");
    }
    std::cout << "INDEPENDENT_RTL_OMP_CROSSCHECK_1_TO_16: PASS (threads=" << omp_get_max_threads() << ")\n";
    std::cout << "N,r3,c_r_minus_2,c_r_minus_1,c_r,c_gt_r,lhs_sq,rhs_prod,verdict,ratio,time_s\n";

    // Double-verify N = 63, 64, 65, 66 AND close gap N = 67, 68, 69!
    for (int n = 63; n <= 69; ++n) {
        int r = 20; // exact r_3(63..70) = 20
        auto t0 = std::chrono::steady_clock::now();
        auto h = IndependentCounterRTL(n, r - 2, cap).run_omp();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        u64 gt = 0;
        for (int j = r + 1; j <= n; ++j) gt += h[j];
        u128 lhs = u128{h[r - 1]} * u128{h[r - 1]};
        u128 rhs = u128{h[r - 2]} * u128{h[r]};
        double ratio = rhs > 0 ? static_cast<double>(lhs) / static_cast<double>(rhs) : 999.0;
        std::cout << n << ',' << r << ',' << h[r - 2] << ',' << h[r - 1] << ',' << h[r] << ',' << gt << ',';
        print_u128(lhs); std::cout << ','; print_u128(rhs);
        std::cout << ',' << (lhs >= rhs ? "PASS" : "FAIL_TOP") << ',' << ratio << ',' << dt << std::endl;
    }
    return 0;
}
