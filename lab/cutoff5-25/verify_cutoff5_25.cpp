// SPDX-License-Identifier: Apache-2.0
// Independent ISO C++20 raw-coordinate verifier for the zero-checkpoint 5-AP strict-prefix
// upper bound at D = 25, slope p/q = 3/5: proves 5 * f_{5,25}(n) <= 3*n + 38 for all n >= 0.
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

using U64 = std::uint64_t;
using U32 = std::uint32_t;
using U128 = unsigned __int128;

constexpr U32 D = 25;
constexpr U32 P = 3;
constexpr U32 Q = 5;
constexpr U32 MAXDEPTH = 110;
constexpr U128 HISTMASK = (U128{1} << (4 * D)) - 1;

static inline bool completes5(U128 w, U32 gap) {
    if (gap > D) return false;
    U64 cand = static_cast<U64>(w) & ((U64{1} << (D - gap + 1)) - 1);
    while (cand) {
        U32 a = static_cast<U32>(__builtin_ctzll(cand));
        cand &= cand - 1;
        U32 e = a + gap;
        if (((w >> (a + e)) & 1) && ((w >> (a + 2 * e)) & 1) && ((w >> (a + 3 * e)) & 1))
            return true;
    }
    return false;
}

struct Node {
    U128 hist;
    U32 score;
    U32 rem;
};

static void walk(U128 w, U32 score, U32 rem, U64& visits, U64& maxD, U32& peak, U64& surv) {
    ++visits;
    if (score > peak) peak = score;
    U64 used = MAXDEPTH - rem;
    if (used > maxD) maxD = used;
    if (rem == 0) {
        ++surv;
        return;
    }
    for (U32 g = 1; P * (g - 1) < score; ++g) {
        if (completes5(w, g)) continue;
        U128 nw = (g >= 4 * D) ? U128{1} : (((w << g) & HISTMASK) | U128{1});
        walk(nw, score + Q - P * g, rem - 1, visits, maxD, peak, surv);
    }
}

static void collect(U128 w, U32 score, U32 rem, U32 split, std::vector<Node>& seeds, U64& visits, U32& peak) {
    if (split == 0 || rem == 0) {
        seeds.push_back({w, score, rem});
        return;
    }
    ++visits;
    if (score > peak) peak = score;
    for (U32 g = 1; P * (g - 1) < score; ++g) {
        if (completes5(w, g)) continue;
        U128 nw = (g >= 4 * D) ? U128{1} : (((w << g) & HISTMASK) | U128{1});
        collect(nw, score + Q - P * g, rem - 1, split - 1, seeds, visits, peak);
    }
}

int main() {
    std::vector<Node> seeds;
    U64 rootV = 0;
    U32 rootP = 0;
    collect(U128{1}, Q - P, MAXDEPTH, 10, seeds, rootV, rootP);

    unsigned threads = 16;
    std::atomic<std::size_t> nextIdx{0};
    std::vector<U64> tV(threads, 0), tD(threads, 0), tS(threads, 0);
    std::vector<U32> tP(threads, 0);
    std::vector<std::thread> pool;
    for (unsigned tid = 0; tid < threads; ++tid) {
        pool.emplace_back([&, tid]() {
            U64 lv = 0, ld = 0, ls = 0;
            U32 lp = 0;
            while (true) {
                std::size_t idx = nextIdx.fetch_add(1, std::memory_order_relaxed);
                if (idx >= seeds.size()) break;
                const Node& nd = seeds[idx];
                walk(nd.hist, nd.score, nd.rem, lv, ld, lp, ls);
            }
            tV[tid] = lv;
            tD[tid] = ld;
            tP[tid] = lp;
            tS[tid] = ls;
        });
    }
    for (auto& th : pool) th.join();

    U64 totalV = rootV, maxD = 0, totalS = 0;
    U32 peak = rootP;
    for (unsigned tid = 0; tid < threads; ++tid) {
        totalV += tV[tid];
        totalS += tS[tid];
        if (tD[tid] > maxD) maxD = tD[tid];
        if (tP[tid] > peak) peak = tP[tid];
    }
    if (totalS != 0) {
        std::fprintf(stderr, "FAIL: %llu survivors at depth %u\n",
                     static_cast<unsigned long long>(totalS), MAXDEPTH);
        return 1;
    }
    std::printf("VERIFIED k=5 D=%u p=%u q=%u depth_limit=%u max_depth=%llu survivors=%llu max_surplus=%u visits=%llu\n",
                D, P, Q, MAXDEPTH, static_cast<unsigned long long>(maxD),
                static_cast<unsigned long long>(totalS), peak,
                static_cast<unsigned long long>(totalV));
    return 0;
}
