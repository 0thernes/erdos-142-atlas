// 24-core OpenMP flat-hash-table bitboard solver for k=5 Maker-Breaker (Open Problem Q14).
// Uses x86-64 BMI2/POPCNT, 0-ply and 1-ply Erdos-Selfridge potential cutoffs,
// forced-threat propagation, double-threat fork detection, reflection canonicalization,
// and root-move parallelism across all CPU threads.
// Compile: g++ -O3 -std=c++20 -mbmi2 -mpopcnt -fopenmp -static mb_k5_omp.cpp -o mb_k5_omp.exe

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <omp.h>
#include <vector>

struct Game {
    int k, N;
    uint64_t fullMask;
    std::vector<uint64_t> lines;

    Game(int k_, int N_) : k(k_), N(N_), fullMask((N_ == 64) ? ~0ULL : ((1ULL << N_) - 1)) {
        for (int a = 0; a < N; ++a)
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                uint64_t m = 0;
                for (int j = 0; j < k; ++j) m |= (1ULL << (a + j * d));
                lines.push_back(m);
            }
    }

    inline uint64_t reflectMask(uint64_t S) const {
        uint64_t R = 0;
        while (S) {
            int bit = std::countr_zero(S);
            R |= (1ULL << (N - 1 - bit));
            S &= S - 1;
        }
        return R;
    }
};

struct FlatTT {
    struct Entry {
        uint64_t M, B;
        int8_t res;   // 0=empty, +1=Maker, -1=Breaker
        uint8_t turn;
    };
    std::vector<Entry> tab;
    size_t mask;

    explicit FlatTT(size_t pow2 = 22) : tab(1ULL << pow2), mask((1ULL << pow2) - 1) {}

    inline size_t hash(uint64_t M, uint64_t B, uint8_t turn) const {
        uint64_t h = M * 0x9e3779b97f4a7c15ULL ^ (B * 0xbf58476d1ce4e5b9ULL);
        h ^= (h >> 30);
        h *= 0x94d049bb133111ebULL;
        return (size_t)((h ^ (h >> 31) ^ turn) & mask);
    }

    inline int8_t probe(uint64_t M, uint64_t B, uint8_t turn) const {
        size_t idx = hash(M, B, turn);
        for (int i = 0; i < 8; ++i) {
            const auto &e = tab[(idx + i) & mask];
            if (e.res == 0) return 0;
            if (e.M == M && e.B == B && e.turn == turn) return e.res;
        }
        return 0;
    }

    inline void store(uint64_t M, uint64_t B, uint8_t turn, int8_t res) {
        size_t idx = hash(M, B, turn);
        for (int i = 0; i < 8; ++i) {
            auto &e = tab[(idx + i) & mask];
            if (e.res == 0 || (e.M == M && e.B == B && e.turn == turn)) {
                e.M = M; e.B = B; e.turn = turn; e.res = res;
                return;
            }
        }
        // Always-replace slot 0
        auto &e = tab[idx];
        e.M = M; e.B = B; e.turn = turn; e.res = res;
    }
};

struct Worker {
    const Game &G;
    FlatTT tt;
    uint64_t nodes = 0;
    uint64_t limit;
    std::atomic<bool> &stopFlag;

    Worker(const Game &g, size_t ttPow2, uint64_t lim, std::atomic<bool> &sf)
        : G(g), tt(ttPow2), limit(lim), stopFlag(sf) {}

    int solve(uint64_t M, uint64_t B, bool makerTurn) {
        if ((nodes & 4095) == 0 && stopFlag.load(std::memory_order_relaxed)) return 0;
        if (++nodes > limit) return 0;

        // Canonicalize under reflection
        uint64_t rM = G.reflectMask(M), rB = G.reflectMask(B);
        uint64_t cM = M, cB = B;
        if (rM < M || (rM == M && rB < B)) { cM = rM; cB = rB; }

        int8_t cached = tt.probe(cM, cB, (uint8_t)makerTurn);
        if (cached != 0) return cached;

        uint64_t free = G.fullMask & ~(cM | cB);
        if (!free) { tt.store(cM, cB, (uint8_t)makerTurn, -1); return -1; }

        uint64_t wES[40] = {};
        uint64_t score[40] = {};
        uint64_t threatMask = 0;
        uint64_t pot = 0;

        for (uint64_t L : G.lines) {
            if (cB & L) continue;
            uint64_t rem = L & ~cM;
            int r = std::popcount(rem);
            if (r == 0) { tt.store(cM, cB, (uint8_t)makerTurn, +1); return +1; }
            uint64_t w = (1ULL << (G.k - r));
            pot += w;
            if (r == 1) {
                if (makerTurn) { tt.store(cM, cB, 1, +1); return +1; }
                threatMask |= rem;
            }
            uint64_t wOrder = (r == 2) ? (w * 16) : ((r == 3) ? (w * 4) : w);
            uint64_t tmp = rem;
            while (tmp) {
                int sq = std::countr_zero(tmp);
                wES[sq] += w;
                score[sq] += wOrder;
                tmp &= tmp - 1;
            }
        }

        uint64_t esThresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
        if (pot < esThresh) { tt.store(cM, cB, (uint8_t)makerTurn, -1); return -1; }

        int moves[40];
        int nmoves = 0;

        if (!makerTurn) {
            uint64_t halfThresh = (1ULL << (G.k - 1));
            uint64_t f2 = free;
            while (f2) {
                int sq = std::countr_zero(f2);
                if (pot - wES[sq] < halfThresh) {
                    tt.store(cM, cB, 0, -1);
                    return -1;
                }
                f2 &= f2 - 1;
            }
            if (threatMask) {
                if (std::popcount(threatMask) >= 2) { tt.store(cM, cB, 0, +1); return +1; }
                moves[nmoves++] = std::countr_zero(threatMask);
            }
        }

        if (nmoves == 0) {
            int dummy = -1;
            uint64_t f3 = free;
            while (f3) {
                int sq = std::countr_zero(f3);
                if (score[sq] > 0) moves[nmoves++] = sq;
                else if (dummy == -1) dummy = sq;
                f3 &= f3 - 1;
            }
            if (nmoves == 0 && dummy != -1) moves[nmoves++] = dummy;
            std::sort(moves, moves + nmoves, [&](int a, int b) {
                if (score[a] != score[b]) return score[a] > score[b];
                if (wES[a] != wES[b]) return wES[a] > wES[b];
                return std::abs(2 * a - (G.N - 1)) < std::abs(2 * b - (G.N - 1));
            });
        }

        if (makerTurn) {
            for (int i = 0; i < nmoves; ++i) {
                int r = solve(cM | (1ULL << moves[i]), cB, false);
                if (r == 0) return 0;
                if (r == +1) { tt.store(cM, cB, 1, +1); return +1; }
            }
            tt.store(cM, cB, 1, -1);
            return -1;
        } else {
            for (int i = 0; i < nmoves; ++i) {
                int r = solve(cM, cB | (1ULL << moves[i]), true);
                if (r == 0) return 0;
                if (r == -1) { tt.store(cM, cB, 0, -1); return -1; }
            }
            tt.store(cM, cB, 0, +1);
            return +1;
        }
    }
};

// Parallel solve of root move m1 (Maker's first move, up to symmetry 0 <= m1 <= (N-1)/2)
int solveRootParallel(const Game &G, uint64_t perBranchLimit, bool makerFirst) {
    auto t0 = std::chrono::steady_clock::now();
    // By reflection symmetry, first player only needs moves 0 .. (N-1)/2!
    int half = (G.N + 1) / 2;
    std::vector<int> firstMoves;
    for (int x = 0; x < half; ++x) firstMoves.push_back(x);
    // Try center-outward first!
    std::sort(firstMoves.begin(), firstMoves.end(), [&](int a, int b) {
        return std::abs(2 * a - (G.N - 1)) < std::abs(2 * b - (G.N - 1));
    });

    int target = makerFirst ? +1 : -1;
    std::atomic<bool> foundTarget{false};
    std::atomic<int> winningMove{-1};
    std::atomic<uint64_t> totalNodes{0};
    std::vector<int> results(firstMoves.size(), 0);

    #pragma omp parallel for schedule(dynamic, 1) num_threads(std::min((int)firstMoves.size(), 16))
    for (int idx = 0; idx < (int)firstMoves.size(); ++idx) {
        if (foundTarget.load(std::memory_order_relaxed)) continue;
        int mv = firstMoves[idx];
        Worker W(G, 21, perBranchLimit, foundTarget); // 2^21 entries = ~50MB per thread
        int r = makerFirst ? W.solve(1ULL << mv, 0, false) : W.solve(0, 1ULL << mv, true);
        totalNodes.fetch_add(W.nodes, std::memory_order_relaxed);
        results[idx] = r;
        if (r == target) {
            winningMove.store(mv, std::memory_order_relaxed);
            foundTarget.store(true, std::memory_order_relaxed);
        }
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (foundTarget.load()) {
        std::printf("k=%d N=%2d %s => %s (bestMove=%d) | totalNodes=%llu | %.2fs\n",
                    G.k, G.N, makerFirst ? "MF" : "BF",
                    target == +1 ? "Maker  " : "Breaker",
                    winningMove.load(), (unsigned long long)totalNodes.load(), dt);
        std::fflush(stdout);
        return target;
    }
    bool allOpp = true;
    int timeouts = 0;
    for (int r : results) {
        if (r == 0) { allOpp = false; ++timeouts; }
    }
    if (allOpp) {
        std::printf("k=%d N=%2d %s => %s (all %d sym moves refuted) | totalNodes=%llu | %.2fs\n",
                    G.k, G.N, makerFirst ? "MF" : "BF",
                    target == +1 ? "Breaker" : "Maker  ",
                    (int)firstMoves.size(), (unsigned long long)totalNodes.load(), dt);
        std::fflush(stdout);
        return -target;
    }
    std::printf("k=%d N=%2d %s => UNKNOWN (%d/%d timeouts) | totalNodes=%llu | %.2fs\n",
                G.k, G.N, makerFirst ? "MF" : "BF",
                timeouts, (int)firstMoves.size(), (unsigned long long)totalNodes.load(), dt);
    std::fflush(stdout);
    return 0;
}

int main(int argc, char **argv) {
    uint64_t limit = (argc >= 2) ? std::stoull(argv[1]) : 80000000ULL;
    int nLo = (argc >= 3) ? std::stoi(argv[2]) : 26;
    int nHi = (argc >= 4) ? std::stoi(argv[3]) : 29;
    bool mf = (argc >= 5) ? (std::stoi(argv[4]) != 0) : true;
    for (int N = nLo; N <= nHi; ++N) {
        Game G(5, N);
        solveRootParallel(G, limit, mf);
    }
    return 0;
}
