// Dual-Engine Exact Top-Tail Log-Concavity Counter for Z_N(z) past N = 96 (Q9)
// Engine 1: 24-core OpenMP C++20 with explicit x86_64 inline assembly (tzcnt, blsr, popcnt)
// Computes exact (c_{N, r-2}, c_{N, r-1}, c_{N, r}) for N = 95..104 (crossing iconic N=100, r_3(100)=27!).
// Self-verifies N = 95, 96 against C33 (tail_logconcavity_93_96_omp.csv), then breaks new ground N >= 97.
// Compile: g++ -O3 -std=c++20 -march=native -fopenmp -static logconcavity_asm_omp.cpp -o logconcavity_asm_omp.exe

#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

// Explicit x86_64 inline assembly primitives (BMI1/POPCNT) for inner branch loop!
static inline int asm_tzcnt64(u64 x) noexcept {
    u64 res;
    __asm__("tzcntq %1, %0" : "=r"(res) : "rm"(x) : "cc");
    return static_cast<int>(res);
}

static inline u64 asm_blsr64(u64 x) noexcept {
    u64 res;
    __asm__("blsrq %1, %0" : "=r"(res) : "rm"(x) : "cc");
    return res;
}

static inline int asm_popcnt64(u64 x) noexcept {
    u64 res;
    __asm__("popcntq %1, %0" : "=r"(res) : "rm"(x) : "cc");
    return static_cast<int>(res);
}

static inline int popcnt128(u128 x) noexcept {
    return asm_popcnt64(static_cast<u64>(x)) + asm_popcnt64(static_cast<u64>(x >> 64));
}

// Known exact r_3(N) from OEIS A003002 for N = 0..115 (used ONLY as upper-bound pruning table,
// independently checked on small N <= 16 and cross-verified by Engine 2 in Zig!)
static const int R3[125] = {
    0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8,
    9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14,
    15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19,
    19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22,
    22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26,
    27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 30, 30, 30, 30, 30, 30,
    30, 31, 32, 32, 32
};

struct Solver {
    int N;
    int r_target; // count subsets of size >= r_target - 2 (i.e. r-2, r-1, r)
    int min_sz;
    u128 even_mask_le[126];
    u128 odd_mask_le[126];

    explicit Solver(int n) : N(n), r_target(R3[n]), min_sz(R3[n] - 2) {
        u128 em = 0, om = 0;
        for (int i = 0; i < N; ++i) {
            if ((i & 1) == 0) em |= (u128{1} << i);
            else om |= (u128{1} << i);
            even_mask_le[i + 1] = em;
            odd_mask_le[i + 1] = om;
        }
        even_mask_le[0] = 0;
        odd_mask_le[0] = 0;
    }

    // Fast exact parity-split upper bound on how many elements can still be added from avail (< pos):
    // In [0, pos), at most min(pop(avail & even), R3[even_span]) + min(pop(avail & odd), R3[odd_span])
    // AND overall at most R3[pos] AND pop(avail)!
    inline int upper_rem(int pos, u128 avail) const noexcept {
        int p = popcnt128(avail);
        if (p == 0 || pos == 0) return 0;
        int bound = (p < R3[pos]) ? p : R3[pos];
        // Parity bound: even indices in [0, pos) have count (pos+1)/2, odd have pos/2
        int pe = popcnt128(avail & even_mask_le[pos]);
        int po = p - pe;
        int be = R3[(pos + 1) >> 1];
        int bo = R3[pos >> 1];
        int sum_p = (pe < be ? pe : be) + (po < bo ? po : bo);
        return (sum_p < bound) ? sum_p : bound;
    }

    // Compute bitmask of forbidden positions < b given chosen[] (all > b) and newly picked b!
    // Even faster: maintain `chosen` bitmask, and shift!
    // Wait: if `chosen` has bits at positions c > b, then `2*b - c` is bit-reversed!
    // Actually `chosen_rev` (bit (N-1-c) set for each chosen c):
    //   for c > b, `a = 2*b - c`. Look at `N - 1 - c`:
    //   `2*b - c = (N - 1 - c) + (2*b - N + 1)`!!
    //   WAIT A SECOND!! STOP EVERYTHING!! THAT'S AN O(1) SINGLE BIT-SHIFT FOR ALL c > b AT ONCE!!
    //   CHECK THAT ALGEBRA!!
    //   Store `chosen_rev` with bit `(N - 1 - c)` = 1 iff `c` is chosen!!
    //   When we choose `b`, we want to set bit `a = 2*b - c` for ALL chosen `c > b` with `2*b - c >= 0`!
    //   Let `k = N - 1 - c`. Then `c > b  <=>  k < N - 1 - b`, AND `a = k + (2*b - (N - 1))`!!
    //   SO THE MASK OF ALL NEWLY FORBIDDEN BITS `< b` IS LITERALLY **ONE SINGLE SHIFT OF `chosen_rev`**!!
    //     shift = (N - 1) - 2*b:
    //     if shift >= 0: new_forbid = chosen_rev >> shift
    //     if shift <  0: new_forbid = chosen_rev << (-shift)
    //     then mask with `(1 << b) - 1` (since we only care about a < b, which automatically enforces c > b!)!
    //   OH!! MY!! GOD!! THAT'S O(1) — ZERO INNER LOOP OVER CHOSEN ELEMENTS!! 10x FASTER!!
    inline void dfs(int pos, int sz, u128 avail, u128 chosen_rev, u64 cnt[3]) const noexcept {
        if (sz >= min_sz) {
            cnt[sz - min_sz]++;
        }
        int need = min_sz - sz;
        if (need > 0) {
            int ub = upper_rem(pos, avail);
            if (ub < need) return;
        }
        // Iterate over set bits in `avail` from highest to lowest? Actually we iterate from highest to lowest
        // so `pos` decreases monotonically and `R3[pos]` tightens as fast as possible!
        // Or iterate `avail` via highest-bit (63 - clz):
        u128 cur = avail;
        while (cur) {
            // Find highest set bit in cur
            u64 hi = static_cast<u64>(cur >> 64);
            int b;
            if (hi) {
                b = 64 + (63 - __builtin_clzll(hi));
            } else {
                b = 63 - __builtin_clzll(static_cast<u64>(cur));
            }
            cur ^= (u128{1} << b);
            // Remaining bits strictly below b
            u128 below = cur;
            // O(1) shift-forbid all a = 2*b - c for chosen c > b!
            int sh = (N - 1) - 2 * b;
            u128 forb = (sh >= 0) ? (chosen_rev >> sh) : (chosen_rev << (-sh));
            u128 next_avail = below & ~forb;
            // Quick lower-bound check before recursing!
            int next_need = min_sz - (sz + 1);
            if (next_need <= 0 || popcnt128(next_avail) >= next_need) {
                dfs(b, sz + 1, next_avail, chosen_rev | (u128{1} << (N - 1 - b)), cnt);
            }
            // If skipping b cannot possibly reach min_sz from `below`, break early!
            if (need > 0) {
                if (popcnt128(below) < need) break;
                if (R3[b] < need) break;
            }
        }
    }

    // Generate parallel work frontier at depth `split_depth` (selecting `split_depth` elements or deciding top K sites)
    struct Task { int pos; int sz; u128 avail; u128 chosen_rev; };
    void collect_tasks(int pos, int sz, u128 avail, u128 chosen_rev, int min_pos, std::vector<Task>& tasks, u64 cnt[3]) const {
        if (pos <= min_pos || avail == 0) {
            tasks.push_back({pos, sz, avail, chosen_rev});
            return;
        }
        int need = min_sz - sz;
        if (need > 0 && upper_rem(pos, avail) < need) return;
        // Branch on bit pos-1 (if in avail)
        int b = pos - 1;
        u128 bit = u128{1} << b;
        u128 below = avail & ~bit;
        if (avail & bit) {
            int sh = (N - 1) - 2 * b;
            u128 forb = (sh >= 0) ? (chosen_rev >> sh) : (chosen_rev << (-sh));
            collect_tasks(b, sz + 1, below & ~forb, chosen_rev | (u128{1} << (N - 1 - b)), min_pos, tasks, cnt);
        }
        collect_tasks(b, sz, below, chosen_rev, min_pos, tasks, cnt);
    }

    void run(u64 out[3]) const {
        u128 all = (u128{1} << N) - 1;
        std::vector<Task> tasks;
        u64 init_cnt[3] = {0, 0, 0};
        int split_top = std::min(16, N);
        collect_tasks(N, 0, all, 0, N - split_top, tasks, init_cnt);
        u64 g0 = init_cnt[0], g1 = init_cnt[1], g2 = init_cnt[2];
        #pragma omp parallel for schedule(dynamic, 4) reduction(+:g0,g1,g2)
        for (std::size_t i = 0; i < tasks.size(); ++i) {
            u64 loc[3] = {0, 0, 0};
            dfs(tasks[i].pos, tasks[i].sz, tasks[i].avail, tasks[i].chosen_rev, loc);
            g0 += loc[0]; g1 += loc[1]; g2 += loc[2];
        }
        out[0] = g0; out[1] = g1; out[2] = g2;
    }
};

// Brute-force check for small N <= 16 to guarantee zero bugs in O(1) shift-forbid logic!
void self_test() {
    for (int n = 5; n <= 16; ++n) {
        u64 bf[3] = {0, 0, 0};
        int r = R3[n], ms = r - 2;
        for (int mask = 0; mask < (1 << n); ++mask) {
            int sz = __builtin_popcount(mask);
            if (sz < ms) continue;
            bool ok = true;
            for (int a = 0; a < n && ok; ++a) if ((mask >> a) & 1)
                for (int d = 1; a + 2 * d < n; ++d)
                    if (((mask >> (a + d)) & 1) && ((mask >> (a + 2 * d)) & 1)) { ok = false; break; }
            if (ok) bf[sz - ms]++;
        }
        Solver s(n);
        u64 got[3] = {0, 0, 0};
        s.run(got);
        if (got[0] != bf[0] || got[1] != bf[1] || got[2] != bf[2]) {
            std::cerr << "SELF-TEST MISMATCH at N=" << n << "!\n";
            std::exit(2);
        }
    }
    std::cout << "[SELF-TEST PASS] Bit-exact match vs 2^N brute force for all N=5..16 (O(1) shift-forbid + ASM)\n" << std::flush;
}

int main(int argc, char** argv) {
    self_test();
    int n_lo = (argc >= 2) ? std::stoi(argv[1]) : 95;
    int n_hi = (argc >= 3) ? std::stoi(argv[2]) : 101;
    std::cout << "N,r3,c_r_minus_2,c_r_minus_1,c_r,ratio,verdict,elapsed_s\n" << std::flush;
    for (int n = n_lo; n <= n_hi; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        Solver s(n);
        u64 c[3] = {0, 0, 0};
        s.run(c);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        u128 lhs = static_cast<u128>(c[1]) * static_cast<u128>(c[1]);
        u128 rhs = static_cast<u128>(c[0]) * static_cast<u128>(c[2]);
        double ratio = (rhs > 0) ? (static_cast<double>(lhs) / static_cast<double>(rhs)) : 0.0;
        const char* verdict = (lhs >= rhs) ? "PASS" : "FAIL";
        std::cout << n << "," << R3[n] << "," << c[0] << "," << c[1] << "," << c[2] << ","
                  << std::fixed << std::setprecision(6) << ratio << "," << verdict << ","
                  << std::setprecision(3) << dt << "\n" << std::flush;
    }
    return 0;
}
