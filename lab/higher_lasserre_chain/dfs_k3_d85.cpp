// Zero-loop 3-instruction u128 strict-positive-prefix DFS engine for k=3 open cutoff D=85..95!
// For k=3, a 3-AP ending at +s (1<=s<=D) is {+s, 0, -s}, so EVERY past 1 at -s (1<=s<=D)
// immediately blocks +s! Thus:
//   newRecent  = ((recent << gap) | 1) & maskD
//   newBlocked = (blocked >> gap) | ((shifted >> 1) & maskD)
// ZERO inner loop! Blasts billions of states/sec!
// Compile: g++ -O3 -std=c++20 -fopenmp -static dfs_k3_d85.cpp -o dfs_k3_d85.exe

#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <string>
#include <vector>

using u128 = unsigned __int128;

struct K3Engine {
    int D;
    uint32_t P, Q;
    int maxDepth;
    u128 maskD;

    K3Engine(int d, uint32_t p, uint32_t q, int md)
        : D(d), P(p), Q(q), maxDepth(md) {
        maskD = (((u128)1) << D) - 1;
    }

    struct State { u128 recent, blocked; };
    struct Seed  { State st; uint32_t score; int rem; };

    inline bool step(const State &s, int gap, State &out) const {
        if (gap <= D && (((s.blocked >> (gap - 1)) & (u128)1) != 0)) return false;
        u128 shifted = (gap > D) ? (u128)1 : ((s.recent << gap) | (u128)1);
        u128 nb = (gap >= D) ? (u128)0 : (s.blocked >> gap);
        // Every 1 at offset -t (1 <= t <= D) in shifted (bit t of shifted, i.e. bit t-1 of shifted>>1)
        // forms {+t, 0, -t}, blocking +t!
        nb |= ((shifted >> 1) & maskD);
        out.recent = shifted & maskD;
        out.blocked = nb & maskD;
        return true;
    }

    void collect(const State &st, uint32_t score, int rem, int split,
                 std::vector<Seed> &seeds, uint64_t &visits, uint32_t &peak) const {
        if (split == 0 || rem == 0) {
            seeds.push_back({st, score, rem});
            return;
        }
        ++visits;
        if (score > peak) peak = score;
        int maxGap = (int)(1 + (score - 1) / P);
        for (int gap = 1; gap <= maxGap; ++gap) {
            State ns;
            if (step(st, gap, ns)) {
                collect(ns, score + Q - P * (uint32_t)gap, rem - 1, split - 1, seeds, visits, peak);
            }
        }
    }

    void walk(const State &st, uint32_t score, int rem,
              uint64_t &visits, int &maxD, uint32_t &peak, uint64_t &surv,
              std::atomic<bool> &abortFlag) const {
        if ((visits & 262143) == 0 && abortFlag.load(std::memory_order_relaxed)) return;
        ++visits;
        if (score > peak) peak = score;
        int used = maxDepth - rem;
        if (used > maxD) maxD = used;
        if (rem == 0) {
            ++surv;
            abortFlag.store(true, std::memory_order_relaxed);
            return;
        }
        int maxGap = (int)(1 + (score - 1) / P);
        for (int gap = 1; gap <= maxGap; ++gap) {
            State ns;
            if (step(st, gap, ns)) {
                walk(ns, score + Q - P * (uint32_t)gap, rem - 1, visits, maxD, peak, surv, abortFlag);
                if (surv) return;
            }
        }
    }

    void run(int splitDepth) const {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<Seed> seeds;
        uint64_t rootV = 0;
        uint32_t rootP = 0;
        State s0{(u128)1, (u128)0};
        collect(s0, Q - P, maxDepth, splitDepth, seeds, rootV, rootP);
        std::atomic<uint64_t> totV{rootV}, totS{0};
        std::atomic<uint32_t> gPeak{rootP};
        std::atomic<int> gMaxD{0};
        std::atomic<bool> abortFlag{false};

        #pragma omp parallel for schedule(dynamic, 16)
        for (int i = 0; i < (int)seeds.size(); ++i) {
            if (abortFlag.load(std::memory_order_relaxed)) continue;
            uint64_t lv = 0, ls = 0;
            uint32_t lp = 0;
            int ld = 0;
            walk(seeds[i].st, seeds[i].score, seeds[i].rem, lv, ld, lp, ls, abortFlag);
            totV.fetch_add(lv, std::memory_order_relaxed);
            if (ls) totS.fetch_add(ls, std::memory_order_relaxed);
            uint32_t cur = gPeak.load(std::memory_order_relaxed);
            while (lp > cur && !gPeak.compare_exchange_weak(cur, lp, std::memory_order_relaxed)) {}
            int cd = gMaxD.load(std::memory_order_relaxed);
            while (ld > cd && !gMaxD.compare_exchange_weak(cd, ld, std::memory_order_relaxed)) {}
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("k=3 D=%2d p/q=%u/%u (%.6f) | %s | maxD=%d/%d | peak=%u | seeds=%zu | visits=%llu | %.2fs\n",
                    D, P, Q, (double)P / Q,
                    totS.load() == 0 ? "PROVED UPPER" : "SURVIVOR_FOUND",
                    gMaxD.load(), maxDepth, gPeak.load(), seeds.size(),
                    (unsigned long long)totV.load(), dt);
        std::fflush(stdout);
    }
};

int main(int argc, char **argv) {
    if (argc < 5) {
        std::printf("Usage: dfs_k3_d85 <D> <P> <Q> <maxDepth> [splitDepth]\n");
        return 1;
    }
    int D = std::stoi(argv[1]);
    uint32_t P = std::stoul(argv[2]);
    uint32_t Q = std::stoul(argv[3]);
    int md = std::stoi(argv[4]);
    int sp = (argc >= 6) ? std::stoi(argv[5]) : 7;
    K3Engine E(D, P, Q, md);
    E.run(sp);
    return 0;
}
