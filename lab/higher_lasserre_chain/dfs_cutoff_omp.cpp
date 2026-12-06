// 24-core OpenMP zero-checkpoint DFS strict-positive-prefix verifier for open bounded-difference cutoffs:
//   - k=6, D=11 (64-bit register state! 4*11 + 11 = 55 bits!)
//   - k=5, D=25 (128-bit state! 3*25 + 25 = 100 bits!)
//   - k=4, D=35 (128-bit state! 2*35 + 35 = 105 bits!)
// Proves q * f_{k,D}(n) <= p * n + max_surplus for ALL n >= 0 when survivors == 0!
// Compile: g++ -O3 -std=c++20 -mbmi2 -mpopcnt -fopenmp -static dfs_cutoff_omp.cpp -o dfs_cutoff_omp.exe

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <vector>

using u128 = unsigned __int128;

// ==================== k = 6, D <= 12 (pure u64!) ====================
struct K6Engine {
    int D;
    uint32_t P, Q;
    int maxDepth;
    uint64_t mask4D, maskD;
    int recBits;

    K6Engine(int d, uint32_t p, uint32_t q, int md)
        : D(d), P(p), Q(q), maxDepth(md), recBits(4 * d) {
        mask4D = (1ULL << recBits) - 1;
        maskD  = (1ULL << D) - 1;
    }

    inline bool step(uint64_t key, int gap, uint64_t &out) const {
        uint64_t recent = key & mask4D;
        uint64_t blocked = key >> recBits;
        if (gap <= D && ((blocked >> (gap - 1)) & 1ULL)) return false;
        uint64_t shifted = (gap > recBits) ? 1ULL : ((recent << gap) | 1ULL);
        uint64_t newBlocked = (gap >= D) ? 0ULL : (blocked >> gap);
        uint64_t cand = (shifted >> 1) & maskD;
        while (cand) {
            int sm1 = std::countr_zero(cand);
            int s = sm1 + 1;
            if (((shifted >> (2 * s)) & 1ULL) &&
                ((shifted >> (3 * s)) & 1ULL) &&
                ((shifted >> (4 * s)) & 1ULL)) {
                newBlocked |= (1ULL << sm1);
            }
            cand &= cand - 1;
        }
        out = (shifted & mask4D) | (newBlocked << recBits);
        return true;
    }

    struct Seed { uint64_t key; uint32_t score; int rem; };

    void collect(uint64_t key, uint32_t score, int rem, int split,
                 std::vector<Seed> &seeds, uint64_t &visits, uint32_t &peak) const {
        if (split == 0 || rem == 0) {
            seeds.push_back({key, score, rem});
            return;
        }
        ++visits;
        if (score > peak) peak = score;
        int maxGap = (int)(1 + (score - 1) / P);
        for (int gap = 1; gap <= maxGap; ++gap) {
            uint64_t nk;
            if (step(key, gap, nk)) {
                collect(nk, score + Q - P * (uint32_t)gap, rem - 1, split - 1, seeds, visits, peak);
            }
        }
    }

    void walk(uint64_t key, uint32_t score, int rem,
              uint64_t &visits, int &maxD, uint32_t &peak, uint64_t &surv,
              std::atomic<bool> &abortFlag) const {
        if ((visits & 131071) == 0 && abortFlag.load(std::memory_order_relaxed)) return;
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
            uint64_t nk;
            if (step(key, gap, nk)) {
                walk(nk, score + Q - P * (uint32_t)gap, rem - 1, visits, maxD, peak, surv, abortFlag);
                if (surv) return;
            }
        }
    }

    void run(int splitDepth) const {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<Seed> seeds;
        uint64_t rootV = 0;
        uint32_t rootP = 0;
        collect(1ULL, Q - P, maxDepth, splitDepth, seeds, rootV, rootP);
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
            walk(seeds[i].key, seeds[i].score, seeds[i].rem, lv, ld, lp, ls, abortFlag);
            totV.fetch_add(lv, std::memory_order_relaxed);
            if (ls) totS.fetch_add(ls, std::memory_order_relaxed);
            uint32_t cur = gPeak.load(std::memory_order_relaxed);
            while (lp > cur && !gPeak.compare_exchange_weak(cur, lp, std::memory_order_relaxed)) {}
            int cd = gMaxD.load(std::memory_order_relaxed);
            while (ld > cd && !gMaxD.compare_exchange_weak(cd, ld, std::memory_order_relaxed)) {}
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("k=6 D=%2d p/q=%u/%u (%.6f) | %s | maxD=%d/%d | peak=%u | seeds=%zu | visits=%llu | %.2fs\n",
                    D, P, Q, (double)P / Q,
                    totS.load() == 0 ? "PROVED UPPER" : "SURVIVOR_FOUND",
                    gMaxD.load(), maxDepth, gPeak.load(), seeds.size(),
                    (unsigned long long)totV.load(), dt);
        std::fflush(stdout);
    }
};

// ==================== k = 5, D <= 31 (u128!) ====================
struct K5Engine {
    int D;
    uint32_t P, Q;
    int maxDepth;
    u128 mask3D;
    uint64_t maskD;
    int recBits;

    K5Engine(int d, uint32_t p, uint32_t q, int md)
        : D(d), P(p), Q(q), maxDepth(md), recBits(3 * d) {
        mask3D = (((u128)1) << recBits) - 1;
        maskD  = (1ULL << D) - 1;
    }

    inline bool step(u128 key, int gap, u128 &out) const {
        u128 recent = key & mask3D;
        uint64_t blocked = (uint64_t)(key >> recBits);
        if (gap <= D && ((blocked >> (gap - 1)) & 1ULL)) return false;
        u128 shifted = (gap > recBits) ? (u128)1 : ((recent << gap) | (u128)1);
        uint64_t newBlocked = (gap >= D) ? 0ULL : (blocked >> gap);
        uint64_t cand = (uint64_t)(shifted >> 1) & maskD;
        while (cand) {
            int sm1 = std::countr_zero(cand);
            int s = sm1 + 1;
            if ((((shifted >> (2 * s)) & (u128)1) != 0) &&
                (((shifted >> (3 * s)) & (u128)1) != 0)) {
                newBlocked |= (1ULL << sm1);
            }
            cand &= cand - 1;
        }
        out = (shifted & mask3D) | (((u128)newBlocked) << recBits);
        return true;
    }

    struct Seed { u128 key; uint32_t score; int rem; };

    void collect(u128 key, uint32_t score, int rem, int split,
                 std::vector<Seed> &seeds, uint64_t &visits, uint32_t &peak) const {
        if (split == 0 || rem == 0) {
            seeds.push_back({key, score, rem});
            return;
        }
        ++visits;
        if (score > peak) peak = score;
        int maxGap = (int)(1 + (score - 1) / P);
        for (int gap = 1; gap <= maxGap; ++gap) {
            u128 nk;
            if (step(key, gap, nk)) {
                collect(nk, score + Q - P * (uint32_t)gap, rem - 1, split - 1, seeds, visits, peak);
            }
        }
    }

    void walk(u128 key, uint32_t score, int rem,
              uint64_t &visits, int &maxD, uint32_t &peak, uint64_t &surv,
              std::atomic<bool> &abortFlag) const {
        if ((visits & 131071) == 0 && abortFlag.load(std::memory_order_relaxed)) return;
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
            u128 nk;
            if (step(key, gap, nk)) {
                walk(nk, score + Q - P * (uint32_t)gap, rem - 1, visits, maxD, peak, surv, abortFlag);
                if (surv) return;
            }
        }
    }

    void run(int splitDepth) const {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<Seed> seeds;
        uint64_t rootV = 0;
        uint32_t rootP = 0;
        collect((u128)1, Q - P, maxDepth, splitDepth, seeds, rootV, rootP);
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
            walk(seeds[i].key, seeds[i].score, seeds[i].rem, lv, ld, lp, ls, abortFlag);
            totV.fetch_add(lv, std::memory_order_relaxed);
            if (ls) totS.fetch_add(ls, std::memory_order_relaxed);
            uint32_t cur = gPeak.load(std::memory_order_relaxed);
            while (lp > cur && !gPeak.compare_exchange_weak(cur, lp, std::memory_order_relaxed)) {}
            int cd = gMaxD.load(std::memory_order_relaxed);
            while (ld > cd && !gMaxD.compare_exchange_weak(cd, ld, std::memory_order_relaxed)) {}
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("k=5 D=%2d p/q=%u/%u (%.6f) | %s | maxD=%d/%d | peak=%u | seeds=%zu | visits=%llu | %.2fs\n",
                    D, P, Q, (double)P / Q,
                    totS.load() == 0 ? "PROVED UPPER" : "SURVIVOR_FOUND",
                    gMaxD.load(), maxDepth, gPeak.load(), seeds.size(),
                    (unsigned long long)totV.load(), dt);
        std::fflush(stdout);
    }
};

// ==================== k = 4, D <= 42 (u128!) ====================
struct K4Engine {
    int D;
    uint32_t P, Q;
    int maxDepth;
    u128 mask2D;
    uint64_t maskD;
    int recBits;

    K4Engine(int d, uint32_t p, uint32_t q, int md)
        : D(d), P(p), Q(q), maxDepth(md), recBits(2 * d) {
        mask2D = (((u128)1) << recBits) - 1;
        maskD  = (1ULL << D) - 1;
    }

    inline bool step(u128 key, int gap, u128 &out) const {
        u128 recent = key & mask2D;
        uint64_t blocked = (uint64_t)(key >> recBits);
        if (gap <= D && ((blocked >> (gap - 1)) & 1ULL)) return false;
        u128 shifted = (gap > recBits) ? (u128)1 : ((recent << gap) | (u128)1);
        uint64_t newBlocked = (gap >= D) ? 0ULL : (blocked >> gap);
        uint64_t cand = (uint64_t)(shifted >> 1) & maskD;
        while (cand) {
            int sm1 = std::countr_zero(cand);
            int s = sm1 + 1;
            if (((shifted >> (2 * s)) & (u128)1) != 0) {
                newBlocked |= (1ULL << sm1);
            }
            cand &= cand - 1;
        }
        out = (shifted & mask2D) | (((u128)newBlocked) << recBits);
        return true;
    }

    struct Seed { u128 key; uint32_t score; int rem; };

    void collect(u128 key, uint32_t score, int rem, int split,
                 std::vector<Seed> &seeds, uint64_t &visits, uint32_t &peak) const {
        if (split == 0 || rem == 0) {
            seeds.push_back({key, score, rem});
            return;
        }
        ++visits;
        if (score > peak) peak = score;
        int maxGap = (int)(1 + (score - 1) / P);
        for (int gap = 1; gap <= maxGap; ++gap) {
            u128 nk;
            if (step(key, gap, nk)) {
                collect(nk, score + Q - P * (uint32_t)gap, rem - 1, split - 1, seeds, visits, peak);
            }
        }
    }

    void walk(u128 key, uint32_t score, int rem,
              uint64_t &visits, int &maxD, uint32_t &peak, uint64_t &surv,
              std::atomic<bool> &abortFlag) const {
        if ((visits & 131071) == 0 && abortFlag.load(std::memory_order_relaxed)) return;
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
            u128 nk;
            if (step(key, gap, nk)) {
                walk(nk, score + Q - P * (uint32_t)gap, rem - 1, visits, maxD, peak, surv, abortFlag);
                if (surv) return;
            }
        }
    }

    void run(int splitDepth) const {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<Seed> seeds;
        uint64_t rootV = 0;
        uint32_t rootP = 0;
        collect((u128)1, Q - P, maxDepth, splitDepth, seeds, rootV, rootP);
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
            walk(seeds[i].key, seeds[i].score, seeds[i].rem, lv, ld, lp, ls, abortFlag);
            totV.fetch_add(lv, std::memory_order_relaxed);
            if (ls) totS.fetch_add(ls, std::memory_order_relaxed);
            uint32_t cur = gPeak.load(std::memory_order_relaxed);
            while (lp > cur && !gPeak.compare_exchange_weak(cur, lp, std::memory_order_relaxed)) {}
            int cd = gMaxD.load(std::memory_order_relaxed);
            while (ld > cd && !gMaxD.compare_exchange_weak(cd, ld, std::memory_order_relaxed)) {}
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("k=4 D=%2d p/q=%u/%u (%.6f) | %s | maxD=%d/%d | peak=%u | seeds=%zu | visits=%llu | %.2fs\n",
                    D, P, Q, (double)P / Q,
                    totS.load() == 0 ? "PROVED UPPER" : "SURVIVOR_FOUND",
                    gMaxD.load(), maxDepth, gPeak.load(), seeds.size(),
                    (unsigned long long)totV.load(), dt);
        std::fflush(stdout);
    }
};

int main(int argc, char **argv) {
    if (argc < 6) {
        std::printf("Usage: dfs_cutoff_omp <k> <D> <P> <Q> <maxDepth> [splitDepth]\n");
        return 1;
    }
    int k = std::stoi(argv[1]);
    int D = std::stoi(argv[2]);
    uint32_t P = std::stoul(argv[3]);
    uint32_t Q = std::stoul(argv[4]);
    int md = std::stoi(argv[5]);
    int sp = (argc >= 7) ? std::stoi(argv[6]) : 10;
    if (k == 6) { K6Engine E(D, P, Q, md); E.run(sp); }
    else if (k == 5) { K5Engine E(D, P, Q, md); E.run(sp); }
    else if (k == 4) { K4Engine E(D, P, Q, md); E.run(sp); }
    return 0;
}
