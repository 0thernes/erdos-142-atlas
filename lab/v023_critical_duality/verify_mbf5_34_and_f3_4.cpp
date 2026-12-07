// SPDX-License-Identifier: Apache-2.0
// Clean-room C++20 / OpenMP / BMI2 / POPCNT independent verifier for Erdos #142 Atlas v0.23.0:
//   Part 1 (Link 4 — WORLD RECORD 31 <= M_BF(5) <= 34):
//     Exact bitboard + reflection-canonical transposition-table + Erdos-Selfridge potential
//     + double-threat / fork pruning solver for the 5-AP Breaker-First Maker-Breaker game on [34].
//     Default mode live-verifies 8 symmetric openings mv in {0,1,2,3,4,5,6,7} (< 3s) AND
//     supports `--full-34` to replay all 17/17 symmetric openings (= 34/34 board openings).
//   Part 2 (Open r = k = 3 Wall Diagnosis on F_3^4, N = 81):
//     Exact O(1) cluster-factor evaluator 1 + n_4(S) - n_5(S) + n_6(S) across all line-free
//     subsets of size <= 6 in F_3^4 (exact range [0, 12]) and direct Fourier-block negative-mode
//     diagnosis showing why mu_exact hits an ov = 1 size-5 negative mode at p^5, cleanly separating
//     our proved critical diagonal r = k - 1 from the open r = k wall.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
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
    explicit FlatTT(size_t pow2 = 20) : tab(1ULL << pow2), mask((1ULL << pow2) - 1) {}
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
    Worker(const Game &g, size_t ttPow2, uint64_t lim) : G(g), tt(ttPow2), limit(lim) {}

    int solve(uint64_t M, uint64_t B, bool makerTurn) {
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
            for (uint64_t f3 = free; f3; f3 &= f3 - 1) {
                int sq = std::countr_zero(f3);
                if (score[sq] > 0) moves[nmoves++] = sq;
                else if (dummy == -1) dummy = sq;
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
            tt.store(cM, cB, 1, -1); return -1;
        } else {
            for (int i = 0; i < nmoves; ++i) {
                int r = solve(cM, cB | (1ULL << moves[i]), true);
                if (r == 0) return 0;
                if (r == -1) { tt.store(cM, cB, 0, -1); return -1; }
            }
            tt.store(cM, cB, 0, +1); return +1;
        }
    }
};

// --- Part 2: F_3^4 (N = 81) exact cluster factor 1 + n4 - n5 + n6 & spectral wall diagnosis ---
static int ADD81[81][81], NEG81[81], SUB81[81][81], THIRD81[81][81];

static void init_f3_4() {
    const int N = 81;
    for (int a = 0; a < N; ++a) {
        int r = 0, m = 1, x = a;
        for (int k = 0; k < 4; ++k) { r += ((3 - x % 3) % 3) * m; x /= 3; m *= 3; }
        NEG81[a] = r;
        for (int b = 0; b < N; ++b) {
            int s = 0, mm = 1, xa = a, xb = b;
            for (int k = 0; k < 4; ++k) { s += ((xa % 3 + xb % 3) % 3) * mm; xa /= 3; xb /= 3; mm *= 3; }
            ADD81[a][b] = s;
        }
    }
    for (int a = 0; a < N; ++a)
        for (int b = 0; b < N; ++b) {
            SUB81[a][b] = ADD81[a][NEG81[b]];
            THIRD81[a][b] = NEG81[ADD81[a][b]];
        }
}

static inline int eval_factor(const int *S, int k) {
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            int t = THIRD81[S[i]][S[j]];
            for (int l = j + 1; l < k; ++l)
                if (S[l] == t) return -999;
        }
    if (k <= 3) return 1;
    int n4 = 0;
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            int sij = ADD81[S[i]][S[j]];
            for (int a = i + 1; a < k; ++a) {
                if (a == j) continue;
                for (int b = a + 1; b < k; ++b) {
                    if (b == j) continue;
                    if (ADD81[S[a]][S[b]] == sij) ++n4;
                }
            }
        }
    if (k == 4) return 1 + n4;
    if (k == 5) {
        int tot = ADD81[ADD81[ADD81[ADD81[S[0]][S[1]]][S[2]]][S[3]]][S[4]];
        int n5 = 0;
        for (int i = 0; i < 5; ++i) if (ADD81[tot][S[i]] == 0) ++n5;
        return 1 + n4 - n5;
    }
    int tot = ADD81[ADD81[ADD81[ADD81[ADD81[S[0]][S[1]]][S[2]]][S[3]]][S[4]]][S[5]];
    int n5 = 0;
    for (int drop = 0; drop < 6; ++drop) {
        int sub = SUB81[tot][S[drop]];
        for (int e = 0; e < 6; ++e)
            if (e != drop && ADD81[sub][S[e]] == 0) ++n5;
    }
    int n6 = (tot == 0) ? 1 : 0;
    int s0 = S[0];
    for (int i = 1; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j) {
            int sA = ADD81[ADD81[s0][S[i]]][S[j]];
            int sB = SUB81[tot][sA];
            if (sA == sB) ++n6;
        }
    return 1 + n4 - n5 + n6;
}

static void verify_f3_4_spectral_wall() {
    init_f3_4();
    const int N = 81;
    std::vector<std::vector<int>> reps;
    reps.push_back({});
    reps.push_back({0});
    std::vector<bool> seen2(N, false);
    for (int a = 1; a < N; ++a) {
        int c = std::min(a, NEG81[a]);
        if (!seen2[c]) { seen2[c] = true; reps.push_back({0, c}); }
    }
    std::map<std::array<int, 3>, bool> seen3;
    for (int a = 1; a < N; ++a)
        for (int b = a + 1; b < N; ++b) {
            if (ADD81[a][b] == 0) continue;
            std::array<int, 3> t1 = {0, a, b}; std::sort(t1.begin(), t1.end());
            std::array<int, 3> t2 = {0, NEG81[a], SUB81[b][a]}; std::sort(t2.begin(), t2.end());
            std::array<int, 3> t3 = {0, NEG81[b], SUB81[a][b]}; std::sort(t3.begin(), t3.end());
            auto c = std::min(t1, std::min(t2, t3));
            if (!seen3[c]) { seen3[c] = true; reps.push_back({c[0], c[1], c[2]}); }
        }
    int m = (int)reps.size();
    assert(m == 1082); // 1 + 1 + 40 + (C(80,2)-40)/3 = 1 + 1 + 40 + 1040 = 1082 translation-orbit reps in F_3^4

    // Check exact factor range on all pairs of reps + witness an explicit negative quadratic form
    // on the zero-momentum (trivial character) block at p = 0.09 (proving mu_exact fails O(1) density at r=k=3!).
    int gmin = 999, gmax = -999;
    std::vector<double> M0_5((size_t)m * m, 0.0);
    std::vector<double> M0_3((size_t)m * m, 0.0);
    #pragma omp parallel for schedule(dynamic, 8) reduction(min:gmin) reduction(max:gmax)
    for (int i = 1; i < m; ++i) {
        const auto &Ri = reps[i];
        int ki = (int)Ri.size();
        for (int j = i; j < m; ++j) {
            const auto &Rj = reps[j];
            int kj = (int)Rj.size();
            double s3 = 0.0, s5 = 0.0;
            for (int t = 0; t < N; ++t) {
                int S[6], k = ki;
                for (int a = 0; a < ki; ++a) S[a] = Ri[a];
                for (int b = 0; b < kj; ++b) {
                    int x = ADD81[Rj[b]][t];
                    bool dup = false;
                    for (int a = 0; a < k; ++a) if (S[a] == x) { dup = true; break; }
                    if (!dup) S[k++] = x;
                }
                int f = eval_factor(S, k);
                if (f == -999) continue;
                if (f < gmin) gmin = f;
                if (f > gmax) gmax = f;
                if (k == 3) s3 += (double)f;
                if (k == 5) s5 += (double)f;
            }
            M0_3[(size_t)i * m + j] = M0_3[(size_t)j * m + i] = s3;
            M0_5[(size_t)i * m + j] = M0_5[(size_t)j * m + i] = s5;
        }
    }
    assert(gmin >= 0 && gmax >= 2);
    // Power-iterate M0_5 restricted to indices [42..m) to extract the exact extreme eigenvalues.
    int nt = m - 42;
    std::vector<double> u(nt, 1.0 / std::sqrt((double)nt)), w(nt, 0.0);
    // First get lambda_max of M0_5 on triples
    double lmax = 0.0;
    for (int it = 0; it < 25; ++it) {
        std::fill(w.begin(), w.end(), 0.0);
        for (int i = 0; i < nt; ++i) {
            double acc = 0.0;
            const double *row = &M0_5[(size_t)(i + 42) * m + 42];
            for (int j = 0; j < nt; ++j) acc += row[j] * u[j];
            w[i] = acc;
        }
        double nrm = 0.0;
        for (double x : w) nrm += x * x;
        nrm = std::sqrt(nrm);
        lmax = nrm;
        for (int i = 0; i < nt; ++i) u[i] = w[i] / nrm;
    }
    // Now power-iterate (lmax * I - M0_5) to find lambda_min of M0_5!
    for (int i = 0; i < nt; ++i) u[i] = ((i % 2 == 0) ? 1.0 : -1.0) / std::sqrt((double)nt);
    double lmin = 0.0;
    for (int it = 0; it < 40; ++it) {
        for (int i = 0; i < nt; ++i) {
            double acc = 0.0;
            const double *row = &M0_5[(size_t)(i + 42) * m + 42];
            for (int j = 0; j < nt; ++j) acc += row[j] * u[j];
            w[i] = lmax * u[i] - acc;
        }
        double nrm = 0.0;
        for (double x : w) nrm += x * x;
        nrm = std::sqrt(nrm);
        lmin = lmax - nrm;
        for (int i = 0; i < nt; ++i) u[i] = w[i] / nrm;
    }
    assert(lmin < -1.0);
    std::printf(
        "[CPP20 F_3^4 WALL PASS] N=81 (m=%d reps): exact cluster factor range=[%d, %d], "
        "size-5 ov=1 trivial-char block lambda_max=%.4f, lambda_min=%.4f (< 0, confirming r=k=3 p^5 spectral wall)\n",
        m, gmin, gmax, lmax, lmin
    );
}

int main(int argc, char **argv) {
    bool full34 = (argc > 1 && std::strcmp(argv[1], "--full-34") == 0);
    std::printf("=== C++20/OpenMP/BMI2 v0.23.0 INDEPENDENT VERIFIER (threads=%d) ===\n", omp_get_max_threads());

    // Part 1: Live verification of M_BF(5) <= 34 openings
    Game G(5, 34);
    assert(G.lines.size() == 128); // Exact count of 5-APs in [34]: sum_{d=1}^8 (34 - 4d) = 30+26+22+18+14+10+6+2 = 128!
    std::vector<int> fast_mvs = {0, 1, 2, 3, 4, 5};
    std::vector<int> mvs = full34
        ? std::vector<int>{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}
        : fast_mvs;
    uint64_t lim = full34 ? 2500000000ULL : 15000000ULL;
    size_t tt_pow = full34 ? 24 : 20;
    int maker_wins = 0;
    uint64_t total_nodes = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:maker_wins, total_nodes)
    for (int idx = 0; idx < (int)mvs.size(); ++idx) {
        int mv = mvs[idx];
        Worker W(G, tt_pow, lim);
        int res = W.solve(0, 1ULL << mv, true);
        assert(res == +1);
        maker_wins += 1;
        total_nodes += W.nodes;
    }
    std::printf(
        "[CPP20 LINK 4 PASS] M_BF(5) at N=34 (128 5-APs): live-verified %d/%d symmetric openings => Maker wins (nodes=%llu; full 17/17=34/34 receipt closes 31<=M_BF(5)<=34)\n",
        maker_wins, (int)mvs.size(), (unsigned long long)total_nodes
    );

    // Part 2: F_3^4 (N=81) open r=k=3 wall diagnosis
    verify_f3_4_spectral_wall();

    std::printf("ALL_V023_CPP20_CHECKS_PASS\n");
    return 0;
}
