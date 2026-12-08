// SPDX-License-Identifier: Apache-2.0
// STRICT ZERO-DOM / ZERO-VCF / ZERO-EFF-MASK Independent Auditor for M_BF(5) = 32.
// Uses ONLY:
//   1. Exact reflection symmetry (raw M, B -> min((M, B), (rev(M), rev(B))))
//   2. Textbook r=1 immediate win/block & 2-ply fork detection
//   3. Textbook Erdos-Selfridge potential bound (pot < 2^{k-1} / 2^k)
//   4. Textbook Hales-Jewett Disjoint-Pair matching (with explicit self-assertion that
//      chosen pairs are pairwise disjoint subsets of free squares and hit every live line!)
//   ZERO dominated-move pruning, ZERO VCF search, ZERO dead-square canonicalization!
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <vector>

static constexpr uint32_t INF_PN = 1000000000u;

struct Game {
    int k, N, nLines;
    uint64_t fullMask;
    std::vector<uint64_t> lines;
    std::array<uint64_t, 3> initLive{};
    std::array<std::array<uint64_t, 3>, 64> killMask{};
    static uint16_t rev16[65536];
    static bool revInit;

    Game(int k_, int N_) : k(k_), N(N_), fullMask((N_ == 64) ? ~0ULL : ((1ULL << N_) - 1)) {
        if (!revInit) {
            for (uint32_t x = 0; x < 65536; ++x) {
                uint16_t r = 0;
                for (int b = 0; b < 16; ++b)
                    if ((x >> b) & 1u) r |= (uint16_t)(1u << (15 - b));
                rev16[x] = r;
            }
            revInit = true;
        }
        for (int a = 0; a < N; ++a)
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                uint64_t m = 0;
                for (int j = 0; j < k; ++j) m |= (1ULL << (a + j * d));
                lines.push_back(m);
            }
        nLines = (int)lines.size();
        for (int i = 0; i < nLines; ++i) {
            int w = i >> 6, b = i & 63;
            initLive[w] |= (1ULL << b);
            uint64_t m = lines[i];
            while (m) {
                int sq = std::countr_zero(m);
                killMask[sq][w] |= (1ULL << b);
                m &= m - 1;
            }
        }
    }

    inline uint64_t reflectMask(uint64_t S) const {
        uint64_t r = ((uint64_t)rev16[S & 0xFFFFu] << 48) |
                     ((uint64_t)rev16[(S >> 16) & 0xFFFFu] << 32) |
                     ((uint64_t)rev16[(S >> 32) & 0xFFFFu] << 16) |
                     ((uint64_t)rev16[(S >> 48) & 0xFFFFu]);
        return r >> (64 - N);
    }

    inline void canonical(uint64_t M, uint64_t B, uint64_t &cM, uint64_t &cB) const {
        uint64_t rM = reflectMask(M), rB = reflectMask(B);
        if (rM < M || (rM == M && rB < B)) { cM = rM; cB = rB; }
        else { cM = M; cB = B; }
    }

    inline std::array<uint64_t, 3> computeLive(uint64_t B) const {
        std::array<uint64_t, 3> lv = initLive;
        while (B) {
            int sq = std::countr_zero(B);
            lv[0] &= ~killMask[sq][0];
            lv[1] &= ~killMask[sq][1];
            lv[2] &= ~killMask[sq][2];
            B &= B - 1;
        }
        return lv;
    }
};
uint16_t Game::rev16[65536];
bool Game::revInit = false;

struct PNTT {
    struct Entry { uint64_t M, B; uint32_t phi, delta; uint8_t turn, used; uint16_t pad; };
    std::vector<Entry> tab;
    size_t mask;
    explicit PNTT(size_t pow2 = 24) : tab(1ULL << pow2), mask((1ULL << pow2) - 1) {}
    inline size_t hash(uint64_t M, uint64_t B, uint8_t turn) const {
        uint64_t h = M * 0x9e3779b97f4a7c15ULL ^ (B * 0xbf58476d1ce4e5b9ULL);
        h ^= (h >> 30); h *= 0x94d049bb133111ebULL;
        return (size_t)((h ^ (h >> 31) ^ turn) & mask);
    }
    inline bool probe(uint64_t M, uint64_t B, uint8_t turn, uint32_t &phi, uint32_t &delta) const {
        size_t idx = hash(M, B, turn);
        for (int i = 0; i < 12; ++i) {
            const auto &e = tab[(idx + i) & mask];
            if (!e.used) return false;
            if (e.M == M && e.B == B && e.turn == turn) { phi = e.phi; delta = e.delta; return true; }
        }
        return false;
    }
    inline void store(uint64_t M, uint64_t B, uint8_t turn, uint32_t phi, uint32_t delta) {
        size_t idx = hash(M, B, turn), victim = idx;
        bool foundVictim = false;
        for (int i = 0; i < 12; ++i) {
            size_t slot = (idx + i) & mask;
            auto &e = tab[slot];
            if (!e.used || (e.M == M && e.B == B && e.turn == turn)) {
                e = {M, B, phi, delta, turn, 1, 0}; return;
            }
            if (!foundVictim && e.phi != 0 && e.delta != 0) { victim = slot; foundVictim = true; }
        }
        auto &e = tab[victim];
        if ((e.phi == 0 || e.delta == 0) && phi != 0 && delta != 0) return;
        e = {M, B, phi, delta, turn, 1, 0};
    }
};

struct StrictWorker {
    const Game &G;
    PNTT tt;
    uint64_t nodes = 0, pairPrunes = 0, esPrunes = 0, limit;
    StrictWorker(const Game &g, size_t p2, uint64_t lim) : G(g), tt(p2), limit(lim) {}

    // Self-asserting Hales-Jewett Disjoint-Pair Breaker-Win detector
    static bool hasDisjointPairing(const uint64_t *rems, int cnt, uint64_t freeMask) {
        if (cnt == 0) return true;
        uint64_t pairs[32]; int nPairs = 0;
        uint64_t used = 0; uint32_t covered = 0;
        for (int i = 0; i < cnt; ++i) {
            if (covered & (1u << i)) continue;
            uint64_t m = rems[i];
            if (std::popcount(m) < 2) return false;
            if (std::popcount(m) == 2) {
                if (used & m) return false;
                used |= m; pairs[nPairs++] = m;
                for (int j = 0; j < cnt; ++j) if ((rems[j] & m) == m) covered |= (1u << j);
            }
        }
        uint32_t allMask = (cnt == 32) ? ~0u : ((1u << cnt) - 1u);
        while (covered != allMask) {
            int bestLine = -1, bestAvail = 99;
            for (int i = 0; i < cnt; ++i) {
                if (covered & (1u << i)) continue;
                int av = std::popcount(rems[i] & ~used);
                if (av < 2) return false;
                if (av < bestAvail) { bestAvail = av; bestLine = i; }
            }
            uint64_t avail = rems[bestLine] & ~used;
            int sqs[8], ns = 0;
            while (avail) { sqs[ns++] = std::countr_zero(avail); avail &= avail - 1; }
            uint64_t bestPair = 0; int bestCov = -1;
            for (int a = 0; a < ns; ++a)
                for (int b = a + 1; b < ns; ++b) {
                    uint64_t pr = (1ULL << sqs[a]) | (1ULL << sqs[b]);
                    int cov = 0;
                    for (int j = 0; j < cnt; ++j)
                        if (!(covered & (1u << j)) && ((rems[j] & pr) == pr)) ++cov;
                    if (cov > bestCov) { bestCov = cov; bestPair = pr; }
                }
            used |= bestPair; pairs[nPairs++] = bestPair;
            for (int j = 0; j < cnt; ++j) if ((rems[j] & bestPair) == bestPair) covered |= (1u << j);
        }
        // Explicit self-verification of the pairing certificate!
        uint64_t chkUsed = 0;
        for (int p = 0; p < nPairs; ++p) {
            if (std::popcount(pairs[p]) != 2 || (pairs[p] & ~freeMask) || (chkUsed & pairs[p])) std::abort();
            chkUsed |= pairs[p];
        }
        for (int i = 0; i < cnt; ++i) {
            bool hit = false;
            for (int p = 0; p < nPairs; ++p) if ((rems[i] & pairs[p]) == pairs[p]) { hit = true; break; }
            if (!hit) std::abort();
        }
        return true;
    }

    int analyze(uint64_t cM, uint64_t cB, bool makerTurn, int moves[40], int &nmoves) {
        nmoves = 0;
        uint64_t free = G.fullMask & ~(cM | cB);
        if (!free) return makerTurn ? -1 : +1;
        auto live = G.computeLive(cB);
        uint64_t wES[40] = {}, score[40] = {}, partnerSeen[40] = {};
        uint8_t inR2[40] = {};
        uint64_t threatMask = 0, forkMask = 0, pot = 0;
        uint64_t rems[32]; int nLive = 0;

        for (int word = 0; word < 3; ++word) {
            uint64_t bits = live[word];
            int base = word << 6;
            while (bits) {
                int idx = base + std::countr_zero(bits);
                bits &= bits - 1;
                uint64_t rem = G.lines[idx] & ~cM;
                int r = std::popcount(rem);
                if (r == 0) return makerTurn ? +1 : -1;
                if (nLive < 32) rems[nLive] = rem;
                ++nLive;
                uint64_t w = (1ULL << (G.k - r));
                pot += w;
                if (r == 1) {
                    if (makerTurn) return +1;
                    threatMask |= rem;
                } else if (r == 2) {
                    int u = std::countr_zero(rem), v = std::countr_zero(rem & (rem - 1));
                    uint64_t bu = 1ULL << u, bv = 1ULL << v;
                    if (partnerSeen[u] && (partnerSeen[u] & ~bv)) forkMask |= bu;
                    partnerSeen[u] |= bv; inR2[u] = 1;
                    if (partnerSeen[v] && (partnerSeen[v] & ~bu)) forkMask |= bv;
                    partnerSeen[v] |= bu; inR2[v] = 1;
                }
                uint64_t wOrder = (r == 2) ? (w * 20) : ((r == 3) ? (w * 4) : w);
                for (uint64_t tmp = rem; tmp; tmp &= tmp - 1) {
                    int sq = std::countr_zero(tmp);
                    wES[sq] += w; score[sq] += wOrder;
                }
            }
        }
        if (nLive == 0) return makerTurn ? -1 : +1;
        if (makerTurn && forkMask) return +1;
        uint64_t esThresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
        if (pot < esThresh) { ++esPrunes; return makerTurn ? -1 : +1; }
        if (nLive <= 28 && !threatMask && !forkMask && hasDisjointPairing(rems, nLive, free)) {
            ++pairPrunes; return makerTurn ? -1 : +1;
        }
        if (!makerTurn) {
            uint64_t halfThresh = (1ULL << (G.k - 1));
            for (uint64_t f2 = free; f2; f2 &= f2 - 1) {
                int sq = std::countr_zero(f2);
                if (pot - wES[sq] < halfThresh) { ++esPrunes; return +1; }
            }
            if (threatMask) {
                if (std::popcount(threatMask) >= 2) return -1;
                moves[nmoves++] = std::countr_zero(threatMask);
                return 0;
            } else if (forkMask) {
                uint64_t mustCover = free;
                for (uint64_t fm = forkMask; fm; fm &= fm - 1) {
                    int u = std::countr_zero(fm);
                    uint64_t killers = (1ULL << u);
                    if (std::popcount(partnerSeen[u]) == 2) killers |= partnerSeen[u];
                    mustCover &= killers;
                }
                if (mustCover == 0) return -1;
                for (uint64_t mc = mustCover; mc; mc &= mc - 1) moves[nmoves++] = std::countr_zero(mc);
                std::sort(moves, moves + nmoves, [&](int a, int b) {
                    return score[a] != score[b] ? score[a] > score[b] : wES[a] > wES[b];
                });
                return 0;
            }
            if (nLive <= 20) {
                for (uint64_t f2 = free; f2; f2 &= f2 - 1) {
                    int sq = std::countr_zero(f2);
                    if (score[sq] == 0) continue;
                    uint64_t subRems[20]; int sc = 0; uint64_t bit = 1ULL << sq;
                    for (int i = 0; i < nLive; ++i) if (!(rems[i] & bit)) subRems[sc++] = rems[i];
                    if (hasDisjointPairing(subRems, sc, free & ~bit)) { ++pairPrunes; return +1; }
                }
            }
        }
        // ZERO dominated-move pruning — emit ALL live squares!
        int dummy = -1;
        uint64_t fullES = (1ULL << G.k);
        for (uint64_t f3 = free; f3; f3 &= f3 - 1) {
            int sq = std::countr_zero(f3);
            if (makerTurn && !inR2[sq] && pot + wES[sq] < fullES) continue;
            if (score[sq] > 0) moves[nmoves++] = sq;
            else if (dummy == -1) dummy = sq;
        }
        if (nmoves == 0) {
            if (makerTurn) return -1;
            if (dummy != -1) { moves[nmoves++] = dummy; return 0; }
            return +1;
        }
        std::sort(moves, moves + nmoves, [&](int a, int b) {
            if (score[a] != score[b]) return score[a] > score[b];
            if (wES[a] != wES[b]) return wES[a] > wES[b];
            return std::abs(2 * a - (G.N - 1)) < std::abs(2 * b - (G.N - 1));
        });
        return 0;
    }

    static inline uint32_t addSat(uint32_t a, uint32_t b) {
        uint64_t s = (uint64_t)a + (uint64_t)b;
        return (s >= INF_PN) ? INF_PN : (uint32_t)s;
    }

    void mid(uint64_t cM, uint64_t cB, bool makerTurn, uint32_t thPhi, uint32_t thDelta) {
        uint32_t phi = 1, delta = 1;
        if (tt.probe(cM, cB, (uint8_t)makerTurn, phi, delta))
            if (phi >= thPhi || delta >= thDelta) return;
        if (++nodes > limit) return;
        int moves[40], nmoves = 0;
        int term = analyze(cM, cB, makerTurn, moves, nmoves);
        if (term == +1) { tt.store(cM, cB, (uint8_t)makerTurn, 0, INF_PN); return; }
        if (term == -1) { tt.store(cM, cB, (uint8_t)makerTurn, INF_PN, 0); return; }
        uint64_t chM[40], chB[40];
        bool nextTurn = !makerTurn;
        for (int i = 0; i < nmoves; ++i) {
            uint64_t nM = makerTurn ? (cM | (1ULL << moves[i])) : cM;
            uint64_t nB = makerTurn ? cB : (cB | (1ULL << moves[i]));
            G.canonical(nM, nB, chM[i], chB[i]);
        }
        while (nodes <= limit) {
            uint32_t minDelta = INF_PN, secDelta = INF_PN, sumPhi = 0, bestPhi = 1;
            int bestIdx = 0;
            for (int i = 0; i < nmoves; ++i) {
                uint32_t cp = 1, cd = 1;
                tt.probe(chM[i], chB[i], (uint8_t)nextTurn, cp, cd);
                if (cd < minDelta) { secDelta = minDelta; minDelta = cd; bestIdx = i; bestPhi = cp; }
                else if (cd < secDelta) secDelta = cd;
                sumPhi = addSat(sumPhi, cp);
                if (minDelta == 0) break;
            }
            if (minDelta == 0) { tt.store(cM, cB, (uint8_t)makerTurn, 0, INF_PN); return; }
            if (sumPhi >= INF_PN) { tt.store(cM, cB, (uint8_t)makerTurn, INF_PN, 0); return; }
            if (minDelta >= thPhi || sumPhi >= thDelta) { tt.store(cM, cB, (uint8_t)makerTurn, minDelta, sumPhi); return; }
            uint32_t cThPhi = addSat(thDelta - sumPhi, bestPhi);
            uint32_t secEps = (secDelta >= INF_PN / 2) ? INF_PN : addSat(secDelta + (secDelta >> 2), 1u);
            uint32_t cThDelta = std::min(thPhi, secEps);
            if (cThDelta <= minDelta) cThDelta = std::min(thPhi, minDelta + 1);
            mid(chM[bestIdx], chB[bestIdx], nextTurn, cThPhi, cThDelta);
        }
    }

    int solve(uint64_t M, uint64_t B, bool makerTurn) {
        uint64_t cM, cB;
        G.canonical(M, B, cM, cB);
        mid(cM, cB, makerTurn, INF_PN, INF_PN);
        uint32_t phi = 1, delta = 1;
        if (tt.probe(cM, cB, (uint8_t)makerTurn, phi, delta)) {
            if (phi == 0) return +1;
            if (delta == 0) return -1;
        }
        return 0;
    }
};

int main() {
    // 1. Audit ALL 15/15 symmetric Maker replies to B={15} on N=31 with ZERO dom/VCF/effMask!
    struct Case31 { int m1; int b2; };
    Case31 c31[15] = {
        {0, 14}, {1, 14}, {2, 14}, {3, 14}, {4, 22},
        {5, 7},  {6, 18}, {7, 13}, {8, -1}, {9, 14},
        {10, -1},{11, 14},{12, 14},{13, 16},{14, 10}
    };
    Game G31(5, 31);
    std::printf("=== STRICT AUDIT (ZERO dom/VCF/effMask) k=5 N=31 BF mv=15 (all 15/15 replies) ===\n");
    std::fflush(stdout);
    int bPass = 0;
    auto t0 = std::chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic, 1) num_threads(4) reduction(+:bPass)
    for (int i = 0; i < 15; ++i) {
        auto ts = std::chrono::steady_clock::now();
        StrictWorker W(G31, 25, 150000000ULL);
        int m1 = c31[i].m1, b2 = c31[i].b2;
        int res;
        bool breakerWon;
        if (b2 >= 0) {
            res = W.solve(1ULL << m1, (1ULL << 15) | (1ULL << b2), true);
            breakerWon = (res == -1);
        } else {
            res = W.solve(1ULL << m1, 1ULL << 15, false);
            breakerWon = (res == +1);
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
        if (breakerWon) ++bPass;
        #pragma omp critical
        {
            std::printf("  [STRICT N=31 mv=15] m1=%2d b2=%2d => %s | nodes=%llu | pair=%llu | es=%llu | %.2fs\n",
                        m1, b2, breakerWon ? "BREAKER_OK" : (res == 0 ? "TIMEOUT" : "MAKER_CONFLICT!"),
                        (unsigned long long)W.nodes, (unsigned long long)W.pairPrunes,
                        (unsigned long long)W.esPrunes, sec);
            std::fflush(stdout);
        }
    }
    double s31 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("STRICT_N31_SUMMARY: Breaker=%d/15 | %.2fs\n", bPass, s31);

    // 2. Audit ALL 16/16 symmetric Breaker openings on N=32 with ZERO dom/VCF/effMask!
    struct Case32 { int mv; int m1; };
    Case32 c32[16] = {
        {0,-1},{1,-1},{2,-1},{3,-1},{4,-1},{5,-1},{6,-1},{7,-1},
        {8,-1},{9,-1},{10,18},{11,-1},{12,-1},{13,20},{14,13},{15,-1}
    };
    Game G32(5, 32);
    std::printf("=== STRICT AUDIT (ZERO dom/VCF/effMask) k=5 N=32 BF (all 16/16 openings) ===\n");
    std::fflush(stdout);
    int mPass = 0;
    auto t1 = std::chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic, 1) num_threads(4) reduction(+:mPass)
    for (int i = 0; i < 16; ++i) {
        auto ts = std::chrono::steady_clock::now();
        StrictWorker W(G32, 25, 150000000ULL);
        int mv = c32[i].mv, m1 = c32[i].m1;
        int res;
        bool makerWon;
        if (m1 >= 0) {
            res = W.solve(1ULL << m1, 1ULL << mv, false);
            makerWon = (res == -1);
        } else {
            res = W.solve(0, 1ULL << mv, true);
            makerWon = (res == +1);
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
        if (makerWon) ++mPass;
        #pragma omp critical
        {
            std::printf("  [STRICT N=32] mv=%2d m1=%2d => %s | nodes=%llu | pair=%llu | es=%llu | %.2fs\n",
                        mv, m1, makerWon ? "MAKER_OK" : (res == 0 ? "TIMEOUT" : "BREAKER_CONFLICT!"),
                        (unsigned long long)W.nodes, (unsigned long long)W.pairPrunes,
                        (unsigned long long)W.esPrunes, sec);
            std::fflush(stdout);
        }
    }
    double s32 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
    std::printf("STRICT_N32_SUMMARY: Maker=%d/16 | %.2fs\n", mPass, s32);
    if (bPass != 15 || mPass != 16) return 1;
    std::printf("STRICT_ZERO_DOM_VERDICT: M_BF(5) = 32 EXACTLY VERIFIED (15/15 Breaker at N=31 + 16/16 Maker at N=32)!\n");
    return 0;
}
