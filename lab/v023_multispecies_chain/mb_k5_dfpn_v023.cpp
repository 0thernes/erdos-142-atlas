// SPDX-License-Identifier: Apache-2.0
// Exact Depth-First Proof-Number Search (df-pn, Nagai 2002) Maker-Breaker k-AP Solver (v0.23.0).
// Maker-Breaker is a strictly finite DAG (|M| + |B| increases by 1 every ply), so df-pn has ZERO
// cycle / Graph-History-Interaction issues: phi == 0 (current side wins) and delta == 0 (current side loses)
// are 100% mathematically exact!
// Combines df-pn with:
//   - Precomputed 16-bit reflection LUT (O(1) canonicalization)
//   - Incremental active-line bitmasks live[3]
//   - 100% sound r=1, 2-ply forkMask, threatMask, mustCover, and Erdos-Selfridge potential pruning
//   - Mandatory 8/8 exact k=3,4 MF/BF self-check gate before every run.
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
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
        for (int a = 0; a < N; ++a) {
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                uint64_t m = 0;
                for (int j = 0; j < k; ++j) m |= (1ULL << (a + j * d));
                lines.push_back(m);
            }
        }
        nLines = (int)lines.size();
        if (nLines > 192) {
            std::fprintf(stderr, "FATAL: nLines=%d > 192\n", nLines);
            std::exit(2);
        }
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
        if (rM < M || (rM == M && rB < B)) {
            cM = rM; cB = rB;
        } else {
            cM = M; cB = B;
        }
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
    struct Entry {
        uint64_t M, B;
        uint32_t phi, delta;
        uint8_t turn;
        uint8_t used;
        uint16_t pad;
    };
    std::vector<Entry> tab;
    size_t mask;

    explicit PNTT(size_t pow2 = 23) : tab(1ULL << pow2), mask((1ULL << pow2) - 1) {}

    inline size_t hash(uint64_t M, uint64_t B, uint8_t turn) const {
        uint64_t h = M * 0x9e3779b97f4a7c15ULL ^ (B * 0xbf58476d1ce4e5b9ULL);
        h ^= (h >> 30);
        h *= 0x94d049bb133111ebULL;
        return (size_t)((h ^ (h >> 31) ^ turn) & mask);
    }

    inline bool probe(uint64_t M, uint64_t B, uint8_t turn, uint32_t &phi, uint32_t &delta) const {
        size_t idx = hash(M, B, turn);
        for (int i = 0; i < 12; ++i) {
            const auto &e = tab[(idx + i) & mask];
            if (!e.used) return false;
            if (e.M == M && e.B == B && e.turn == turn) {
                phi = e.phi; delta = e.delta;
                return true;
            }
        }
        return false;
    }

    inline void store(uint64_t M, uint64_t B, uint8_t turn, uint32_t phi, uint32_t delta) {
        size_t idx = hash(M, B, turn);
        size_t victim = idx;
        bool foundVictim = false;
        for (int i = 0; i < 12; ++i) {
            size_t slot = (idx + i) & mask;
            auto &e = tab[slot];
            if (!e.used || (e.M == M && e.B == B && e.turn == turn)) {
                e.M = M; e.B = B; e.turn = turn; e.phi = phi; e.delta = delta; e.used = 1;
                return;
            }
            if (!foundVictim && e.phi != 0 && e.delta != 0) {
                victim = slot;
                foundVictim = true;
            }
        }
        auto &e = tab[victim];
        // Never clobber a proved entry with an unproved entry
        if ((e.phi == 0 || e.delta == 0) && phi != 0 && delta != 0) return;
        e.M = M; e.B = B; e.turn = turn; e.phi = phi; e.delta = delta; e.used = 1;
    }
};

struct DFPNWorker {
    const Game &G;
    PNTT tt;
    uint64_t nodes = 0, forkPrunes = 0, esPrunes = 0, limit;

    DFPNWorker(const Game &g, size_t ttPow2, uint64_t lim) : G(g), tt(ttPow2), limit(lim) {}

    // Evaluate terminal status + legal moves for canonical (cM, cB, makerTurn).
    // Returns +1 if current side to move WINS immediately, -1 if current side LOSES immediately, 0 if non-terminal.
    int analyze(uint64_t cM, uint64_t cB, bool makerTurn, int moves[40], int &nmoves) {
        nmoves = 0;
        uint64_t free = G.fullMask & ~(cM | cB);
        if (!free) return makerTurn ? -1 : +1;

        auto live = G.computeLive(cB);
        uint64_t wES[40] = {}, score[40] = {}, partnerSeen[40] = {};
        uint8_t inR2[40] = {};
        uint64_t threatMask = 0, forkMask = 0, pot = 0;

        for (int word = 0; word < 3; ++word) {
            uint64_t bits = live[word];
            int base = word << 6;
            while (bits) {
                int idx = base + std::countr_zero(bits);
                bits &= bits - 1;
                uint64_t L = G.lines[idx];
                uint64_t rem = L & ~cM;
                int r = std::popcount(rem);
                if (r == 0) return makerTurn ? +1 : -1;
                uint64_t w = (1ULL << (G.k - r));
                pot += w;
                if (r == 1) {
                    if (makerTurn) return +1;
                    threatMask |= rem;
                } else if (r == 2) {
                    int u = std::countr_zero(rem);
                    int v = std::countr_zero(rem & (rem - 1));
                    uint64_t bu = 1ULL << u, bv = 1ULL << v;
                    if (partnerSeen[u] && (partnerSeen[u] & ~bv)) forkMask |= bu;
                    partnerSeen[u] |= bv;
                    inR2[u] = 1;
                    if (partnerSeen[v] && (partnerSeen[v] & ~bu)) forkMask |= bv;
                    partnerSeen[v] |= bu;
                    inR2[v] = 1;
                }
                uint64_t wOrder = (r == 2) ? (w * 20) : ((r == 3) ? (w * 4) : w);
                uint64_t tmp = rem;
                while (tmp) {
                    int sq = std::countr_zero(tmp);
                    wES[sq] += w;
                    score[sq] += wOrder;
                    tmp &= tmp - 1;
                }
            }
        }

        if (makerTurn && forkMask) {
            ++forkPrunes;
            return +1;
        }
        uint64_t esThresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
        if (pot < esThresh) {
            ++esPrunes;
            return makerTurn ? -1 : +1;
        }

        if (!makerTurn) {
            uint64_t halfThresh = (1ULL << (G.k - 1));
            for (uint64_t f2 = free; f2; f2 &= f2 - 1) {
                int sq = std::countr_zero(f2);
                if (pot - wES[sq] < halfThresh) {
                    ++esPrunes;
                    return +1; // Breaker wins immediately
                }
            }
            if (threatMask) {
                if (std::popcount(threatMask) >= 2) return -1; // Maker has 2 threats -> Breaker loses!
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
                if (mustCover == 0) {
                    ++forkPrunes;
                    return -1; // Breaker cannot cover all forks -> Breaker loses!
                }
                for (uint64_t mc = mustCover; mc; mc &= mc - 1) moves[nmoves++] = std::countr_zero(mc);
                std::sort(moves, moves + nmoves, [&](int a, int b) {
                    return score[a] != score[b] ? score[a] > score[b] : wES[a] > wES[b];
                });
                return 0;
            }
        }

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
        if (tt.probe(cM, cB, (uint8_t)makerTurn, phi, delta)) {
            if (phi >= thPhi || delta >= thDelta) return;
        }
        if (++nodes > limit) return;

        int moves[40], nmoves = 0;
        int term = analyze(cM, cB, makerTurn, moves, nmoves);
        if (term == +1) { tt.store(cM, cB, (uint8_t)makerTurn, 0, INF_PN); return; }
        if (term == -1) { tt.store(cM, cB, (uint8_t)makerTurn, INF_PN, 0); return; }

        // Precompute canonical child keys once
        uint64_t chM[40], chB[40];
        bool nextTurn = !makerTurn;
        for (int i = 0; i < nmoves; ++i) {
            uint64_t nM = makerTurn ? (cM | (1ULL << moves[i])) : cM;
            uint64_t nB = makerTurn ? cB : (cB | (1ULL << moves[i]));
            G.canonical(nM, nB, chM[i], chB[i]);
        }

        while (nodes <= limit) {
            uint32_t minDelta = INF_PN, secDelta = INF_PN;
            uint32_t sumPhi = 0;
            int bestIdx = 0;
            uint32_t bestPhi = 1;

            for (int i = 0; i < nmoves; ++i) {
                uint32_t cp = 1, cd = 1;
                tt.probe(chM[i], chB[i], (uint8_t)nextTurn, cp, cd);
                if (cd < minDelta) {
                    secDelta = minDelta;
                    minDelta = cd;
                    bestIdx = i;
                    bestPhi = cp;
                } else if (cd < secDelta) {
                    secDelta = cd;
                }
                sumPhi = addSat(sumPhi, cp);
                if (minDelta == 0) break;
            }

            if (minDelta == 0) {
                tt.store(cM, cB, (uint8_t)makerTurn, 0, INF_PN);
                return;
            }
            if (sumPhi == 0) {
                tt.store(cM, cB, (uint8_t)makerTurn, INF_PN, 0);
                return;
            }

            tt.store(cM, cB, (uint8_t)makerTurn, minDelta, sumPhi);
            if (minDelta >= thPhi || sumPhi >= thDelta) return;

            uint32_t otherPhi = (sumPhi >= bestPhi) ? (sumPhi - bestPhi) : 0;
            uint32_t childThPhi = (thDelta > otherPhi) ? (thDelta - otherPhi) : 1;
            if (childThPhi >= INF_PN) childThPhi = INF_PN;
            // Pawlewicz-Lew (1+eps) threshold scaling eliminates quadratic df-pn thrashing while staying 100% exact!
            uint32_t bumpedSec = (secDelta >= INF_PN) ? INF_PN : addSat(secDelta, std::max(1u, secDelta >> 3));
            uint32_t childThDelta = std::min(thPhi, bumpedSec);
            mid(chM[bestIdx], chB[bestIdx], nextTurn, childThPhi, childThDelta);
        }
    }

    // Returns +1 if Maker wins, -1 if Breaker wins, 0 if node limit reached.
    int solveMaker(uint64_t M, uint64_t B, bool makerTurn) {
        uint64_t cM, cB;
        G.canonical(M, B, cM, cB);
        mid(cM, cB, makerTurn, INF_PN, INF_PN);
        uint32_t phi = 1, delta = 1;
        if (!tt.probe(cM, cB, (uint8_t)makerTurn, phi, delta)) return 0;
        if (phi == 0) return makerTurn ? +1 : -1;
        if (delta == 0) return makerTurn ? -1 : +1;
        return 0;
    }
};

static int check_game(int k, int N, bool mf, int expected) {
    Game G(k, N);
    DFPNWorker W(G, 18, 20000000ULL);
    int r = W.solveMaker(0, 0, mf);
    std::printf("DFPN_SELF_CHECK k=%d N=%2d %s => %s (expected %s) nodes=%llu forks=%llu es=%llu\n",
                k, N, mf ? "MF" : "BF", r == +1 ? "Maker" : (r == -1 ? "Breaker" : "TIMEOUT"),
                expected == +1 ? "Maker" : "Breaker",
                (unsigned long long)W.nodes, (unsigned long long)W.forkPrunes, (unsigned long long)W.esPrunes);
    std::fflush(stdout);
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
    if (err) {
        std::fprintf(stderr, "FATAL: DFPN SELF-CHECK FAILED!\n");
        return 9;
    }
    std::printf("ALL 8 EXACT k=3,4 DFPN SELF-CHECKS PASSED!\n");
    std::fflush(stdout);

    if (argc < 5) {
        std::printf("Usage: mb_k5_dfpn_v023 <N> <ttPow2> <limitM> <threads> [mv1 mv2 ...]\n");
        return 0;
    }
    int N = std::atoi(argv[1]);
    size_t ttPow2 = (size_t)std::atoi(argv[2]);
    uint64_t limit = (uint64_t)std::atoll(argv[3]) * 1000000ULL;
    int threads = std::atoi(argv[4]);
    std::vector<int> mvs;
    if (argc > 5) {
        for (int i = 5; i < argc; ++i) mvs.push_back(std::atoi(argv[i]));
    } else {
        int half = (N + 1) / 2;
        for (int m = 0; m < half; ++m) mvs.push_back(m);
    }

    Game G(5, N);
    std::vector<int> res(mvs.size(), 0);
    std::printf("=== DFPN Assault k=5 N=%d BF (nLines=%d, %zu openings, tt=2^%zu, lim=%lluM, threads=%d) ===\n",
                N, G.nLines, mvs.size(), ttPow2, (unsigned long long)(limit / 1000000ULL), threads);
    std::fflush(stdout);

    auto tAll = std::chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic, 1) num_threads(threads)
    for (int i = 0; i < (int)mvs.size(); ++i) {
        auto t0 = std::chrono::steady_clock::now();
        DFPNWorker W(G, ttPow2, limit);
        int r = W.solveMaker(0, 1ULL << mvs[i], true);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        res[i] = r;
        #pragma omp critical
        {
            std::printf("  [DFPN k=5 N=%d BF] mv=%2d => %s | nodes=%llu | forks=%llu | es=%llu | %.2fs\n",
                        N, mvs[i], r == +1 ? "Maker" : (r == -1 ? "Breaker" : "TIMEOUT"),
                        (unsigned long long)W.nodes, (unsigned long long)W.forkPrunes,
                        (unsigned long long)W.esPrunes, dt);
            std::fflush(stdout);
        }
    }
    int nM = 0, nB = 0, nT = 0;
    for (int r : res) {
        if (r == +1) nM++;
        else if (r == -1) nB++;
        else nT++;
    }
    double dtAll = std::chrono::duration<double>(std::chrono::steady_clock::now() - tAll).count();
    std::printf("DFPN_SUMMARY k=5 N=%d BF: Maker=%d/%zu Breaker=%d Timeout=%d | %.2fs\n",
                N, nM, mvs.size(), nB, nT, dtAll);
    if (nB > 0) std::printf("VERDICT: BREAKER_WINS at N=%d => M_BF(5) >= %d!\n", N, N + 1);
    else if (nT == 0 && (int)mvs.size() == (N + 1) / 2)
        std::printf("VERDICT: ALL_%d_OPENINGS_CLOSED => MAKER_WINS at N=%d => M_BF(5) <= %d!\n", nM, N, N);
    else if (nT == 0)
        std::printf("VERDICT: ALL_%d_REQUESTED_OPENINGS_CLOSED (Maker) at N=%d!\n", nM, N);
    return 0;
}
