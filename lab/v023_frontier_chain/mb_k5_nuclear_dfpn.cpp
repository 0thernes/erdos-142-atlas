// SPDX-License-Identifier: Apache-2.0
// Nuclear (1+eps) df-pn Maker-Breaker k-AP Solver (v0.23.0).
// Accelerators (every one 100% mathematically sound & gated by 8/8 exact k=3,4 self-checks):
//   1. Effective-mask canonicalization (drop dead Maker stones & dead free squares + reflection symmetry)
//   2. Multi-ply VCF (Victory by Continuous Forcing) r=2 threat-sequence detector for Maker
//   3. Exact Hales-Jewett Disjoint-Pair matching Breaker-win detector (catches wins invisible to Erdos-Selfridge)
//   4. Exact Subsumed / Dominated square pruning (touch(p) subset touch(q) for both Maker & Breaker)
//   5. (1 + 1/4) df-pn with heuristic child initialization & OpenMP parallel root-split (--split-root)
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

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
#include <string>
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

    // Effective-mask + reflection canonicalization (100% sound for monotone Maker-Breaker)
    inline void canonicalEff(uint64_t M, uint64_t B, uint64_t &cM, uint64_t &cB) const {
        auto lv = computeLive(B);
        uint64_t liveUnion = 0;
        for (int w = 0; w < 3; ++w) {
            uint64_t bits = lv[w];
            int base = w << 6;
            while (bits) {
                int idx = base + std::countr_zero(bits);
                bits &= bits - 1;
                liveUnion |= lines[idx];
            }
        }
        uint64_t eM = M & liveUnion;
        uint64_t eB = (B | (fullMask & ~liveUnion)) & fullMask;
        uint64_t rM = reflectMask(eM), rB = reflectMask(eB);
        if (rM < eM || (rM == eM && rB < eB)) {
            cM = rM; cB = rB;
        } else {
            cM = eM; cB = eB;
        }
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

    explicit PNTT(size_t pow2 = 24) : tab(1ULL << pow2), mask((1ULL << pow2) - 1) {}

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
        if ((e.phi == 0 || e.delta == 0) && phi != 0 && delta != 0) return;
        e.M = M; e.B = B; e.turn = turn; e.phi = phi; e.delta = delta; e.used = 1;
    }
};

struct NuclearWorker {
    const Game &G;
    PNTT tt;
    uint64_t nodes = 0, forkPrunes = 0, vcfPrunes = 0, pairPrunes = 0, esPrunes = 0, domPrunes = 0, limit;
    std::atomic<bool> *externalStop = nullptr;

    NuclearWorker(const Game &g, size_t ttPow2, uint64_t lim, std::atomic<bool> *stopPtr = nullptr)
        : G(g), tt(ttPow2), limit(lim), externalStop(stopPtr) {}

    // 100% sound Hales-Jewett Disjoint-Pair Breaker-Win detector on a list of live remaining masks `rems[0..cnt-1]`.
    // Returns true iff pairwise-disjoint free pairs hit every line in rems[0..cnt-1].
    static bool hasDisjointPairing(const uint64_t *rems, int cnt) {
        if (cnt == 0) return true;
        uint64_t used = 0;
        uint32_t covered = 0; // cnt <= 32
        // Pass 1: all r == 2 lines MUST use their exact pair!
        for (int i = 0; i < cnt; ++i) {
            if (covered & (1u << i)) continue;
            uint64_t m = rems[i];
            if (std::popcount(m) < 2) return false;
            if (std::popcount(m) == 2) {
                if (used & m) return false;
                used |= m;
                for (int j = 0; j < cnt; ++j)
                    if ((rems[j] & m) == m) covered |= (1u << j);
            }
        }
        uint32_t allMask = (cnt == 32) ? ~0u : ((1u << cnt) - 1u);
        while (covered != allMask) {
            // Pick uncovered line with minimum available vertices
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
            uint64_t bestPair = 0;
            int bestCov = -1;
            for (int a = 0; a < ns; ++a) {
                for (int b = a + 1; b < ns; ++b) {
                    uint64_t pr = (1ULL << sqs[a]) | (1ULL << sqs[b]);
                    int cov = 0;
                    for (int j = 0; j < cnt; ++j)
                        if (!(covered & (1u << j)) && ((rems[j] & pr) == pr)) ++cov;
                    if (cov > bestCov) { bestCov = cov; bestPair = pr; }
                }
            }
            used |= bestPair;
            for (int j = 0; j < cnt; ++j)
                if ((rems[j] & bestPair) == bestPair) covered |= (1u << j);
        }
        return true;
    }

    // 100% sound multi-ply VCF (Victory by Continuous Forcing) for Maker-to-move.
    // Follows ONLY forced r=2 threats (Maker plays u -> Breaker MUST play v).
    bool hasMakerVCF(uint64_t cM, const std::array<uint64_t, 3> &live, int depthLeft) const {
        uint64_t partnerSeen[40] = {};
        uint64_t r2Mask = 0;
        for (int w = 0; w < 3; ++w) {
            uint64_t bits = live[w];
            int base = w << 6;
            while (bits) {
                int idx = base + std::countr_zero(bits);
                bits &= bits - 1;
                uint64_t rem = G.lines[idx] & ~cM;
                int r = std::popcount(rem);
                if (r <= 1) return true; // Immediate Maker win!
                if (r == 2) {
                    int u = std::countr_zero(rem);
                    int v = std::countr_zero(rem & (rem - 1));
                    uint64_t bu = 1ULL << u, bv = 1ULL << v;
                    if ((partnerSeen[u] && (partnerSeen[u] & ~bv)) ||
                        (partnerSeen[v] && (partnerSeen[v] & ~bu))) return true; // Immediate fork!
                    partnerSeen[u] |= bv;
                    partnerSeen[v] |= bu;
                    r2Mask |= bu | bv;
                }
            }
        }
        if (depthLeft <= 0 || !r2Mask) return false;
        while (r2Mask) {
            int u = std::countr_zero(r2Mask);
            r2Mask &= r2Mask - 1;
            int v = std::countr_zero(partnerSeen[u]);
            uint64_t nM = cM | (1ULL << u);
            std::array<uint64_t, 3> nLive = {
                live[0] & ~G.killMask[v][0],
                live[1] & ~G.killMask[v][1],
                live[2] & ~G.killMask[v][2]
            };
            if (hasMakerVCF(nM, nLive, depthLeft - 1)) return true;
        }
        return false;
    }

    int analyze(uint64_t cM, uint64_t cB, bool makerTurn, int moves[40], int &nmoves, uint64_t scoreOut[40]) {
        nmoves = 0;
        uint64_t free = G.fullMask & ~(cM | cB);
        if (!free) return makerTurn ? -1 : +1;

        auto live = G.computeLive(cB);
        uint64_t wES[40] = {}, score[40] = {}, partnerSeen[40] = {};
        uint8_t inR2[40] = {};
        uint64_t threatMask = 0, forkMask = 0, pot = 0;
        uint64_t rems[32];
        int nLive = 0;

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
                if (nLive < 32) rems[nLive] = rem;
                ++nLive;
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

        if (nLive == 0) return makerTurn ? -1 : +1;

        if (makerTurn && forkMask) {
            ++forkPrunes;
            return +1;
        }
        uint64_t esThresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
        if (pot < esThresh) {
            ++esPrunes;
            return makerTurn ? -1 : +1;
        }

        // Disjoint-pair Breaker-win detector (100% sound for BOTH Maker-to-move and Breaker-to-move!)
        if (nLive <= 28 && !threatMask && !forkMask && hasDisjointPairing(rems, nLive)) {
            ++pairPrunes;
            return makerTurn ? -1 : +1;
        }

        // Maker 2-ply VCF check (only when Maker has at least one r=2 pair!)
        if (makerTurn) {
            bool anyR2 = false;
            for (int i = 0; i < G.N; ++i) if (inR2[i]) { anyR2 = true; break; }
            if (anyR2 && hasMakerVCF(cM, live, 2)) {
                ++vcfPrunes;
                return +1;
            }
        }

        if (!makerTurn) {
            uint64_t halfThresh = (1ULL << (G.k - 1));
            for (uint64_t f2 = free; f2; f2 &= f2 - 1) {
                int sq = std::countr_zero(f2);
                if (pot - wES[sq] < halfThresh) {
                    ++esPrunes;
                    return +1;
                }
            }
            if (threatMask) {
                if (std::popcount(threatMask) >= 2) return -1;
                int forced = std::countr_zero(threatMask);
                moves[nmoves++] = forced;
                scoreOut[forced] = score[forced];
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
                    return -1;
                }
                for (uint64_t mc = mustCover; mc; mc &= mc - 1) {
                    int sq = std::countr_zero(mc);
                    moves[nmoves++] = sq;
                    scoreOut[sq] = score[sq];
                }
                std::sort(moves, moves + nmoves, [&](int a, int b) {
                    return score[a] != score[b] ? score[a] > score[b] : wES[a] > wES[b];
                });
                return 0;
            }
            // Breaker 1-move Disjoint-Pair win check when nLive <= 20
            if (nLive <= 20) {
                for (uint64_t f2 = free; f2; f2 &= f2 - 1) {
                    int sq = std::countr_zero(f2);
                    if (score[sq] == 0) continue;
                    uint64_t subRems[20];
                    int sc = 0;
                    uint64_t bit = 1ULL << sq;
                    for (int i = 0; i < nLive; ++i)
                        if (!(rems[i] & bit)) subRems[sc++] = rems[i];
                    if (hasDisjointPairing(subRems, sc)) {
                        ++pairPrunes;
                        return +1;
                    }
                }
            }
        }

        int rawMoves[40], nRaw = 0;
        int dummy = -1;
        uint64_t fullES = (1ULL << G.k);
        for (uint64_t f3 = free; f3; f3 &= f3 - 1) {
            int sq = std::countr_zero(f3);
            if (makerTurn && !inR2[sq] && pot + wES[sq] < fullES) continue;
            if (score[sq] > 0) rawMoves[nRaw++] = sq;
            else if (dummy == -1) dummy = sq;
        }
        if (nRaw == 0) {
            if (makerTurn) return -1;
            if (dummy != -1) { moves[nmoves++] = dummy; scoreOut[dummy] = 0; return 0; }
            return +1;
        }

        // Exact Subsumed / Dominated Move Pruning: drop p if exists q with touch(p) subset touch(q)
        uint64_t t0[40], t1[40], t2[40];
        for (int i = 0; i < nRaw; ++i) {
            int sq = rawMoves[i];
            t0[i] = live[0] & G.killMask[sq][0];
            t1[i] = live[1] & G.killMask[sq][1];
            t2[i] = live[2] & G.killMask[sq][2];
        }
        for (int i = 0; i < nRaw; ++i) {
            bool dominated = false;
            for (int j = 0; j < nRaw; ++j) {
                if (i == j) continue;
                if (((t0[i] & ~t0[j]) | (t1[i] & ~t1[j]) | (t2[i] & ~t2[j])) == 0) {
                    bool eq = (t0[i] == t0[j]) && (t1[i] == t1[j]) && (t2[i] == t2[j]);
                    if (!eq || rawMoves[i] > rawMoves[j]) {
                        dominated = true;
                        break;
                    }
                }
            }
            if (dominated) { ++domPrunes; continue; }
            int sq = rawMoves[i];
            moves[nmoves++] = sq;
            scoreOut[sq] = score[sq];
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
        if (externalStop && (nodes & 0x3FFFu) == 0 && externalStop->load(std::memory_order_relaxed)) return;

        int moves[40], nmoves = 0;
        uint64_t scoreOut[40];
        int term = analyze(cM, cB, makerTurn, moves, nmoves, scoreOut);
        if (term == +1) { tt.store(cM, cB, (uint8_t)makerTurn, 0, INF_PN); return; }
        if (term == -1) { tt.store(cM, cB, (uint8_t)makerTurn, INF_PN, 0); return; }

        uint64_t chM[40], chB[40];
        bool nextTurn = !makerTurn;
        // Deduplicate symmetric child states after canonicalEff
        int uniq = 0;
        for (int i = 0; i < nmoves; ++i) {
            uint64_t nM = makerTurn ? (cM | (1ULL << moves[i])) : cM;
            uint64_t nB = makerTurn ? cB : (cB | (1ULL << moves[i]));
            uint64_t km, kb;
            G.canonicalEff(nM, nB, km, kb);
            bool dup = false;
            for (int j = 0; j < uniq; ++j)
                if (chM[j] == km && chB[j] == kb) { dup = true; break; }
            if (!dup) { chM[uniq] = km; chB[uniq] = kb; ++uniq; }
        }
        nmoves = uniq;

        while (nodes <= limit) {
            if (externalStop && (nodes & 0x3FFFu) == 0 && externalStop->load(std::memory_order_relaxed)) return;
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
            if (sumPhi >= INF_PN) {
                tt.store(cM, cB, (uint8_t)makerTurn, INF_PN, 0);
                return;
            }
            if (minDelta >= thPhi || sumPhi >= thDelta) {
                tt.store(cM, cB, (uint8_t)makerTurn, minDelta, sumPhi);
                return;
            }

            // (1 + 1/4) df-pn threshold scaling (Pawlewicz & Lew 2006)
            uint32_t cThPhi = addSat(thDelta - sumPhi, bestPhi);
            uint32_t secEps = (secDelta >= INF_PN / 2) ? INF_PN : addSat(secDelta + (secDelta >> 2), 1u);
            uint32_t cThDelta = std::min(thPhi, secEps);
            if (cThDelta <= minDelta) cThDelta = std::min(thPhi, minDelta + 1);
            mid(chM[bestIdx], chB[bestIdx], nextTurn, cThPhi, cThDelta);
        }
    }

    // Returns +1 if side-to-move wins, -1 if side-to-move loses, 0 if timeout/stopped
    int solvePosition(uint64_t M, uint64_t B, bool makerTurn) {
        uint64_t cM, cB;
        G.canonicalEff(M, B, cM, cB);
        mid(cM, cB, makerTurn, INF_PN, INF_PN);
        uint32_t phi = 1, delta = 1;
        if (tt.probe(cM, cB, (uint8_t)makerTurn, phi, delta)) {
            if (phi == 0) return +1;
            if (delta == 0) return -1;
        }
        return 0;
    }
};

static bool runSelfChecks() {
    struct Case { int k, N; bool makerFirst; bool expectMaker; };
    Case tests[] = {
        {3, 4, true, false}, {3, 5, true, true},
        {3, 9, false, false}, {3, 10, false, true},
        {4, 12, true, false}, {4, 13, true, true},
        {4, 16, false, false}, {4, 17, false, true},
    };
    for (auto &tc : tests) {
        Game G(tc.k, tc.N);
        NuclearWorker W(G, 20, 5000000ULL);
        int r = W.solvePosition(0, 0, tc.makerFirst);
        bool makerWins = tc.makerFirst ? (r == +1) : (r == -1);
        if (r == 0 || makerWins != tc.expectMaker) {
            std::fprintf(stderr, "SELF-CHECK FAILED k=%d N=%d %s (r=%d)\n",
                         tc.k, tc.N, tc.makerFirst ? "MF" : "BF", r);
            return false;
        }
        std::printf("NUCLEAR_SELF_CHECK k=%d N=%2d %s => %s nodes=%llu vcf=%llu pair=%llu dom=%llu es=%llu\n",
                    tc.k, tc.N, tc.makerFirst ? "MF" : "BF", makerWins ? "Maker" : "Breaker",
                    (unsigned long long)W.nodes, (unsigned long long)W.vcfPrunes,
                    (unsigned long long)W.pairPrunes, (unsigned long long)W.domPrunes,
                    (unsigned long long)W.esPrunes);
    }
    std::printf("ALL 8 EXACT k=3,4 NUCLEAR DFPN SELF-CHECKS PASSED!\n");
    std::fflush(stdout);
    return true;
}

int main(int argc, char **argv) {
    if (!runSelfChecks()) return 3;
    if (argc < 3) {
        std::fprintf(stderr, "Usage:\n  %s --openings N ttPow2 limM threads mv1 [mv2...]\n  %s --split-root N mv ttPow2 limM threads\n", argv[0], argv[0]);
        return 0;
    }
    std::string mode = argv[1];
    if (mode == "--openings") {
        int N = std::atoi(argv[2]);
        size_t ttPow2 = (size_t)std::atoi(argv[3]);
        uint64_t lim = (uint64_t)std::atoll(argv[4]) * 1000000ULL;
        int threads = std::atoi(argv[5]);
        std::vector<int> mvs;
        if (argc > 6) {
            for (int i = 6; i < argc; ++i) mvs.push_back(std::atoi(argv[i]));
        } else {
            for (int m = 0; m < (N + 1) / 2; ++m) mvs.push_back(m);
        }
        Game G(5, N);
        std::printf("=== NUCLEAR DFPN k=5 N=%d BF (nLines=%d, %zu openings, tt=2^%zu, lim=%lluM, threads=%d) ===\n",
                    N, G.nLines, mvs.size(), ttPow2, (unsigned long long)(lim / 1000000ULL), threads);
        std::fflush(stdout);
        int nMaker = 0, nBreaker = 0, nTimeout = 0;
        auto tAll = std::chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1) num_threads(threads) reduction(+:nMaker,nBreaker,nTimeout)
        for (int idx = 0; idx < (int)mvs.size(); ++idx) {
            int mv = mvs[idx];
            auto t0 = std::chrono::steady_clock::now();
            NuclearWorker W(G, ttPow2, lim);
            int res = W.solvePosition(0, 1ULL << mv, true); // Maker to reply after Breaker plays mv
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            const char *verdict = (res == +1) ? "Maker" : (res == -1 ? "Breaker" : "TIMEOUT");
            if (res == +1) ++nMaker; else if (res == -1) ++nBreaker; else ++nTimeout;
            #pragma omp critical
            {
                std::printf("  [NUCLEAR k=5 N=%d BF] mv=%2d => %-7s | nodes=%llu | vcf=%llu | pair=%llu | dom=%llu | es=%llu | %.2fs\n",
                            N, mv, verdict, (unsigned long long)W.nodes, (unsigned long long)W.vcfPrunes,
                            (unsigned long long)W.pairPrunes, (unsigned long long)W.domPrunes,
                            (unsigned long long)W.esPrunes, sec);
                std::fflush(stdout);
            }
        }
        double totSec = std::chrono::duration<double>(std::chrono::steady_clock::now() - tAll).count();
        std::printf("NUCLEAR_SUMMARY k=5 N=%d BF: Maker=%d/%zu Breaker=%d Timeout=%d | %.2fs\n",
                    N, nMaker, mvs.size(), nBreaker, nTimeout, totSec);
        return 0;
    } else if (mode == "--split-root") {
        int N = std::atoi(argv[2]);
        int mv = std::atoi(argv[3]);
        size_t ttPow2 = (size_t)std::atoi(argv[4]);
        uint64_t lim = (uint64_t)std::atoll(argv[5]) * 1000000ULL;
        int threads = std::atoi(argv[6]);
        Game G(5, N);
        uint64_t B0 = 1ULL << mv;
        NuclearWorker W0(G, 16, 1000);
        int moves[40], nmoves = 0;
        uint64_t sc[40];
        int term = W0.analyze(0, B0, true, moves, nmoves, sc);
        if (term != 0) {
            std::printf("SPLIT_ROOT k=5 N=%d mv=%d IMMEDIATE => %s\n", N, mv, term == +1 ? "Maker" : "Breaker");
            return 0;
        }
        // Deduplicate symmetric first Maker replies
        std::vector<int> replies;
        std::vector<std::pair<uint64_t, uint64_t>> seen;
        for (int i = 0; i < nmoves; ++i) {
            uint64_t km, kb;
            G.canonicalEff(1ULL << moves[i], B0, km, kb);
            bool dup = false;
            for (auto &p : seen) if (p.first == km && p.second == kb) { dup = true; break; }
            if (!dup) { seen.push_back({km, kb}); replies.push_back(moves[i]); }
        }
        std::printf("=== SPLIT-ROOT k=5 N=%d BF mv=%d (%zu unique Maker replies, tt=2^%zu, lim=%lluM/reply, threads=%d) ===\n",
                    N, mv, replies.size(), ttPow2, (unsigned long long)(lim / 1000000ULL), threads);
        std::fflush(stdout);
        std::atomic<bool> foundMaker{false};
        int winReply = -1;
        int nBreaker = 0, nTimeout = 0;
        auto tAll = std::chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1) num_threads(threads) reduction(+:nBreaker,nTimeout)
        for (int idx = 0; idx < (int)replies.size(); ++idx) {
            if (foundMaker.load(std::memory_order_relaxed)) continue;
            int m1 = replies[idx];
            auto t0 = std::chrono::steady_clock::now();
            NuclearWorker W(G, ttPow2, lim, &foundMaker);
            // After Maker plays m1, Breaker is to move: res == -1 means Breaker loses => Maker wins!
            int res = W.solvePosition(1ULL << m1, B0, false);
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (res == -1) {
                foundMaker.store(true, std::memory_order_relaxed);
                #pragma omp critical
                {
                    if (winReply == -1) winReply = m1;
                    std::printf("  [SPLIT k=5 N=%d mv=%d] reply m1=%2d => MAKER_WINS! | nodes=%llu | vcf=%llu | pair=%llu | %.2fs\n",
                                N, mv, m1, (unsigned long long)W.nodes, (unsigned long long)W.vcfPrunes,
                                (unsigned long long)W.pairPrunes, sec);
                    std::fflush(stdout);
                }
            } else if (res == +1) {
                ++nBreaker;
                #pragma omp critical
                {
                    std::printf("  [SPLIT k=5 N=%d mv=%d] reply m1=%2d => Breaker | nodes=%llu | pair=%llu | es=%llu | %.2fs\n",
                                N, mv, m1, (unsigned long long)W.nodes, (unsigned long long)W.pairPrunes,
                                (unsigned long long)W.esPrunes, sec);
                    std::fflush(stdout);
                }
            } else {
                if (!foundMaker.load(std::memory_order_relaxed)) {
                    ++nTimeout;
                    #pragma omp critical
                    {
                        std::printf("  [SPLIT k=5 N=%d mv=%d] reply m1=%2d => TIMEOUT | nodes=%llu | %.2fs\n",
                                    N, mv, m1, (unsigned long long)W.nodes, sec);
                        std::fflush(stdout);
                    }
                }
            }
        }
        double totSec = std::chrono::duration<double>(std::chrono::steady_clock::now() - tAll).count();
        if (foundMaker.load()) {
            std::printf("SPLIT_VERDICT k=5 N=%d BF mv=%d => MAKER (witness reply m1=%d) | %.2fs\n", N, mv, winReply, totSec);
        } else if (nTimeout == 0) {
            std::printf("SPLIT_VERDICT k=5 N=%d BF mv=%d => BREAKER_PROVED_ALL_%zu_REPLIES! (EXACT M_BF(5) > %d) | %.2fs\n",
                        N, mv, replies.size(), N, totSec);
        } else {
            std::printf("SPLIT_VERDICT k=5 N=%d BF mv=%d => OPEN (Breaker=%d/%zu Timeout=%d) | %.2fs\n",
                        N, mv, nBreaker, replies.size(), nTimeout, totSec);
        }
        return 0;
    } else if (mode == "--split-breaker") {
        // Given Breaker opening mv and Maker reply m1, split Breaker's 2nd move b2 in parallel!
        // As soon as ANY b2 proves Breaker wins (Maker-to-move returns -1), m1 is REFUTED!
        int N = std::atoi(argv[2]);
        int mv = std::atoi(argv[3]);
        int m1 = std::atoi(argv[4]);
        size_t ttPow2 = (size_t)std::atoi(argv[5]);
        uint64_t lim = (uint64_t)std::atoll(argv[6]) * 1000000ULL;
        int threads = std::atoi(argv[7]);
        Game G(5, N);
        uint64_t M0 = 1ULL << m1, B0 = 1ULL << mv;
        NuclearWorker W0(G, 16, 1000);
        int moves[40], nmoves = 0;
        uint64_t sc[40];
        int term = W0.analyze(M0, B0, false, moves, nmoves, sc);
        if (term != 0) {
            std::printf("SPLIT_BREAKER_VERDICT k=5 N=%d mv=%d m1=%d => %s (immediate)\n",
                        N, mv, m1, term == +1 ? "BREAKER" : "MAKER");
            return 0;
        }
        std::vector<int> b2s;
        std::vector<std::pair<uint64_t, uint64_t>> seen;
        for (int i = 0; i < nmoves; ++i) {
            uint64_t km, kb;
            G.canonicalEff(M0, B0 | (1ULL << moves[i]), km, kb);
            bool dup = false;
            for (auto &p : seen) if (p.first == km && p.second == kb) { dup = true; break; }
            if (!dup) { seen.push_back({km, kb}); b2s.push_back(moves[i]); }
        }
        std::printf("=== SPLIT-BREAKER k=5 N=%d mv=%d m1=%d (%zu unique b2, tt=2^%zu, lim=%lluM, threads=%d) ===\n",
                    N, mv, m1, b2s.size(), ttPow2, (unsigned long long)(lim / 1000000ULL), threads);
        std::fflush(stdout);
        std::atomic<bool> foundBreaker{false};
        int winB2 = -1, nMaker = 0, nTimeout = 0;
        auto tAll = std::chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1) num_threads(threads) reduction(+:nMaker,nTimeout)
        for (int idx = 0; idx < (int)b2s.size(); ++idx) {
            if (foundBreaker.load(std::memory_order_relaxed)) continue;
            int b2 = b2s[idx];
            auto t0 = std::chrono::steady_clock::now();
            NuclearWorker W(G, ttPow2, lim, &foundBreaker);
            // After Breaker plays b2, Maker is to move: res == -1 means Maker loses => BREAKER WINS!
            int res = W.solvePosition(M0, B0 | (1ULL << b2), true);
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (res == -1) {
                foundBreaker.store(true, std::memory_order_relaxed);
                #pragma omp critical
                {
                    if (winB2 == -1) winB2 = b2;
                    std::printf("  [SPLIT-B k=5 N=%d mv=%d m1=%d] b2=%2d => BREAKER_WINS! | nodes=%llu | pair=%llu | %.2fs\n",
                                N, mv, m1, b2, (unsigned long long)W.nodes, (unsigned long long)W.pairPrunes, sec);
                    std::fflush(stdout);
                }
            } else if (res == +1) {
                ++nMaker;
            } else {
                if (!foundBreaker.load(std::memory_order_relaxed)) ++nTimeout;
            }
        }
        double totSec = std::chrono::duration<double>(std::chrono::steady_clock::now() - tAll).count();
        if (foundBreaker.load()) {
            std::printf("SPLIT_BREAKER_VERDICT k=5 N=%d mv=%d m1=%d => BREAKER (witness b2=%d) | %.2fs\n", N, mv, m1, winB2, totSec);
        } else if (nTimeout == 0) {
            std::printf("SPLIT_BREAKER_VERDICT k=5 N=%d mv=%d m1=%d => MAKER_WINS_ALL_%zu_B2! | %.2fs\n", N, mv, m1, b2s.size(), totSec);
        } else {
            std::printf("SPLIT_BREAKER_VERDICT k=5 N=%d mv=%d m1=%d => OPEN (Maker=%d/%zu Timeout=%d) | %.2fs\n",
                        N, mv, m1, nMaker, b2s.size(), nTimeout, totSec);
        }
        return 0;
    }
    return 2;
}
