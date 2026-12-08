// SPDX-License-Identifier: Apache-2.0
// Exact Breaker-First 5-AP Maker-Breaker finisher for N = 34 (the 5 remaining symmetric openings:
// mv in {9, 12, 14, 15, 16}) plus optional assault on N = 33 if N = 34 closes to Maker!
// Built on the exact 8-case k=3,4 self-checked bitboard + canonical reflection + 2-ply fork pruner
// + 2^24-entry flat TT per thread (5 threads in parallel, zero lock contention).
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
    struct Entry { uint64_t M, B; int8_t res; uint8_t turn; };
    std::vector<Entry> tab;
    size_t mask;
    explicit FlatTT(size_t pow2 = 24) : tab(1ULL << pow2), mask((1ULL << pow2) - 1) {}
    inline size_t hash(uint64_t M, uint64_t B, uint8_t turn) const {
        uint64_t h = M * 0x9e3779b97f4a7c15ULL ^ (B * 0xbf58476d1ce4e5b9ULL);
        h ^= (h >> 30); h *= 0x94d049bb133111ebULL;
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
                e.M = M; e.B = B; e.turn = turn; e.res = res; return;
            }
        }
        tab[idx] = {M, B, res, turn};
    }
};

struct Worker {
    const Game &G;
    FlatTT tt;
    uint64_t nodes = 0, forkPrunes = 0, limit;
    int killer[64][2];
    Worker(const Game &g, size_t ttPow2, uint64_t lim) : G(g), tt(ttPow2), limit(lim) {
        for (int i = 0; i < 64; ++i) killer[i][0] = killer[i][1] = -1;
    }

    int solve(uint64_t M, uint64_t B, bool makerTurn, int ply) {
        if (++nodes > limit) return 0;
        uint64_t rM = G.reflectMask(M), rB = G.reflectMask(B);
        uint64_t cM = M, cB = B;
        if (rM < M || (rM == M && rB < B)) { cM = rM; cB = rB; }

        int8_t cached = tt.probe(cM, cB, (uint8_t)makerTurn);
        if (cached != 0) return cached;

        uint64_t free = G.fullMask & ~(cM | cB);
        if (!free) { tt.store(cM, cB, (uint8_t)makerTurn, -1); return -1; }

        uint64_t wES[40] = {}, score[40] = {}, partnerSeen[40] = {};
        uint64_t threatMask = 0, forkMask = 0, pot = 0;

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
            } else if (r == 2) {
                int u = std::countr_zero(rem);
                int v = std::countr_zero(rem & (rem - 1));
                uint64_t bu = 1ULL << u, bv = 1ULL << v;
                if (partnerSeen[u] && (partnerSeen[u] & ~bv)) forkMask |= bu;
                partnerSeen[u] |= bv;
                if (partnerSeen[v] && (partnerSeen[v] & ~bu)) forkMask |= bv;
                partnerSeen[v] |= bu;
            }
            uint64_t wOrder = (r == 2) ? (w * 20) : ((r == 3) ? (w * 4) : w);
            uint64_t tmp = rem;
            while (tmp) {
                int sq = std::countr_zero(tmp);
                wES[sq] += w; score[sq] += wOrder; tmp &= tmp - 1;
            }
        }
        if (makerTurn && forkMask) { ++forkPrunes; tt.store(cM, cB, 1, +1); return +1; }

        uint64_t esThresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
        if (pot < esThresh) { tt.store(cM, cB, (uint8_t)makerTurn, -1); return -1; }

        int moves[40], nmoves = 0;
        if (!makerTurn) {
            uint64_t halfThresh = (1ULL << (G.k - 1));
            for (uint64_t f2 = free; f2; f2 &= f2 - 1) {
                int sq = std::countr_zero(f2);
                if (pot - wES[sq] < halfThresh) { tt.store(cM, cB, 0, -1); return -1; }
            }
            if (threatMask) {
                if (std::popcount(threatMask) >= 2) { tt.store(cM, cB, 0, +1); return +1; }
                moves[nmoves++] = std::countr_zero(threatMask);
            } else if (forkMask) {
                uint64_t mustCover = free;
                for (uint64_t fm = forkMask; fm; fm &= fm - 1) {
                    int u = std::countr_zero(fm);
                    uint64_t killers = (1ULL << u);
                    if (std::popcount(partnerSeen[u]) == 2) killers |= partnerSeen[u];
                    mustCover &= killers;
                }
                if (mustCover == 0) { ++forkPrunes; tt.store(cM, cB, 0, +1); return +1; }
                for (uint64_t mc = mustCover; mc; mc &= mc - 1) moves[nmoves++] = std::countr_zero(mc);
                std::sort(moves, moves + nmoves, [&](int a, int b) {
                    return score[a] != score[b] ? score[a] > score[b] : wES[a] > wES[b];
                });
            }
        }
        if (nmoves == 0) {
            int dummy = -1;
            int k0 = (ply < 64) ? killer[ply][0] : -1;
            int k1 = (ply < 64) ? killer[ply][1] : -1;
            for (uint64_t f3 = free; f3; f3 &= f3 - 1) {
                int sq = std::countr_zero(f3);
                if (score[sq] > 0) {
                    if (sq == k0) score[sq] += 80;
                    else if (sq == k1) score[sq] += 40;
                    moves[nmoves++] = sq;
                } else if (dummy == -1) dummy = sq;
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
                int r = solve(cM | (1ULL << moves[i]), cB, false, ply + 1);
                if (r == 0) return 0;
                if (r == +1) {
                    if (ply < 64 && killer[ply][0] != moves[i]) {
                        killer[ply][1] = killer[ply][0]; killer[ply][0] = moves[i];
                    }
                    tt.store(cM, cB, 1, +1); return +1;
                }
            }
            tt.store(cM, cB, 1, -1); return -1;
        } else {
            for (int i = 0; i < nmoves; ++i) {
                int r = solve(cM, cB | (1ULL << moves[i]), true, ply + 1);
                if (r == 0) return 0;
                if (r == -1) {
                    if (ply < 64 && killer[ply][0] != moves[i]) {
                        killer[ply][1] = killer[ply][0]; killer[ply][0] = moves[i];
                    }
                    tt.store(cM, cB, 0, -1); return -1;
                }
            }
            tt.store(cM, cB, 0, +1); return +1;
        }
    }
};

int check_game(int k, int N, bool mf, int expected) {
    Game G(k, N);
    Worker W(G, 18, 20000000ULL);
    int r = W.solve(0, 0, mf, 0);
    std::printf("SELF_CHECK k=%d N=%2d %s => %s (expected %s) nodes=%llu forks=%llu\n",
                k, N, mf ? "MF" : "BF", r == +1 ? "Maker" : "Breaker",
                expected == +1 ? "Maker" : "Breaker",
                (unsigned long long)W.nodes, (unsigned long long)W.forkPrunes);
    return (r == expected) ? 0 : 1;
}

int main(int argc, char **argv) {
    int err = 0;
    err |= check_game(3, 4, true, -1);
    err |= check_game(3, 5, true, +1);
    err |= check_game(3, 9, false, -1);
    err |= check_game(3, 10, false, +1);
    err |= check_game(4, 12, true, -1);
    err |= check_game(4, 13, true, +1);
    err |= check_game(4, 16, false, -1);
    err |= check_game(4, 17, false, +1);
    if (err) { std::fprintf(stderr, "SELF-CHECK FAILED!\n"); return 9; }
    std::printf("ALL 8 EXACT k=3,4 SELF-CHECKS PASSED!\n");
    std::fflush(stdout);

    int targetN = (argc >= 2) ? std::atoi(argv[1]) : 34;
    uint64_t nodeCap = (argc >= 3) ? std::strtoull(argv[2], nullptr, 10) : 3500000000ULL;
    size_t ttPow = (argc >= 4) ? (size_t)std::atoi(argv[3]) : 24;

    Game G(5, targetN);
    std::vector<int> mvs;
    if (argc >= 5) {
        for (int a = 4; a < argc; ++a) mvs.push_back(std::atoi(argv[a]));
    } else if (targetN == 34) {
        // The 5 remaining symmetric openings from receipts/mbf5_n34_12of17_receipt.txt
        mvs = {9, 12, 14, 15, 16};
    } else {
        for (int m = 0; m < (targetN + 1) / 2; ++m) mvs.push_back(m);
    }

    int nMvs = (int)mvs.size();
    std::vector<int> res(nMvs, 0);
    std::atomic<int> breakerFound{0};
    int nThreads = std::min(nMvs, 5);
    std::printf("LAUNCHING k=5 N=%d BF on %d openings (%d threads, TT=2^%zu, cap=%llu)...\n",
                targetN, nMvs, nThreads, ttPow, (unsigned long long)nodeCap);
    std::fflush(stdout);

    #pragma omp parallel for num_threads(nThreads) schedule(dynamic, 1)
    for (int i = 0; i < nMvs; ++i) {
        auto t0 = std::chrono::steady_clock::now();
        Worker W(G, ttPow, nodeCap);
        int r = W.solve(0, 1ULL << mvs[i], true, 1);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        res[i] = r;
        if (r == -1) breakerFound.store(1);
        #pragma omp critical
        {
            std::printf("[k=5 N=%d BF] mv=%2d => %s | nodes=%llu | forks=%llu | %.2fs\n",
                        targetN, mvs[i], r == +1 ? "Maker" : (r == -1 ? "Breaker" : "TIMEOUT"),
                        (unsigned long long)W.nodes, (unsigned long long)W.forkPrunes, dt);
            std::fflush(stdout);
        }
    }

    int makerCnt = 0, breakerCnt = 0, toCnt = 0;
    for (int r : res) {
        if (r == +1) ++makerCnt;
        else if (r == -1) ++breakerCnt;
        else ++toCnt;
    }
    std::printf("SUMMARY k=5 N=%d BF: Maker=%d/%d, Breaker=%d/%d, Timeout=%d/%d\n",
                targetN, makerCnt, nMvs, breakerCnt, nMvs, toCnt, nMvs);
    if (breakerCnt > 0) {
        std::printf("EXACT_LOWER_BOUND_PROVED: Breaker wins at N=%d => M_BF(5) >= %d!\n", targetN, targetN + 1);
    } else if (toCnt == 0 && makerCnt == nMvs) {
        std::printf("ALL_TESTED_OPENINGS_MAKER_WINS at N=%d!\n", targetN);
    }
    return 0;
}
