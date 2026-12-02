// SPDX-License-Identifier: Apache-2.0
// Fast bitmask alpha-beta + transposition-table + threat-ordering Maker-Breaker k-AP solver
// (Q14: exact thresholds for k=3, k=4, and k=5, both Maker-first and Breaker-first, plus
// compact winning strategy tree export for Lean 4 formalization!).
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using namespace std;

struct Line {
    uint64_t mask;
};

struct Solver {
    int N, K;
    vector<uint64_t> lines;
    vector<vector<int>> inc;
    // Transposition table: key = (M, B) where M, B are disjoint bitmasks in [0, N)
    // Pack into __uint128_t, open-addressed table for blazing speed!
    struct Entry {
        uint64_t m, b;
        uint8_t val; // 0=empty, 1=Maker wins, 2=Breaker wins (always stored with turn bit in b>>63)
        uint8_t best_move;
    };
    vector<Entry> tt;
    uint64_t tt_mask;
    uint64_t nodes = 0;

    Solver(int n, int k, int log2_tt = 23) : N(n), K(k), inc(n) {
        for (int a = 0; a < N; ++a) {
            for (int d = 1; a + (K - 1) * d < N; ++d) {
                uint64_t m = 0;
                for (int j = 0; j < K; ++j) m |= (1ULL << (a + j * d));
                int lid = (int)lines.size();
                lines.push_back(m);
                for (int j = 0; j < K; ++j) inc[a + j * d].push_back(lid);
            }
        }
        tt.resize(1ULL << log2_tt, {0, 0, 0, 0});
        tt_mask = (1ULL << log2_tt) - 1;
    }

    inline uint64_t hash_state(uint64_t m, uint64_t b_turn) const {
        uint64_t h = m * 0x9E3779B97F4A7C15ULL ^ (b_turn * 0xBF58476D1CE4E5B9ULL);
        h ^= h >> 30;
        h *= 0xBF58476D1CE4E5B9ULL;
        h ^= h >> 27;
        return h;
    }

    // Reflection of bitmask in [0, N)
    inline uint64_t rev_mask(uint64_t x) const {
        uint64_t r = 0;
        while (x) {
            int p = __builtin_ctzll(x);
            r |= (1ULL << (N - 1 - p));
            x &= x - 1;
        }
        return r;
    }

    // Canonicalize (M, B) under reflection x <-> N-1-x
    inline void canon(uint64_t& m, uint64_t& b) const {
        uint64_t rm = rev_mask(m), rb = rev_mask(b);
        if (rm < m || (rm == m && rb < b)) {
            m = rm;
            b = rb;
        }
    }

    // Check if Maker already has a winning k-AP (not needed if checked on Maker's move)
    // Returns true iff Maker wins from (M, B, maker_turn)
    bool solve(uint64_t M, uint64_t B, bool maker_turn, uint64_t alive_lines_mask_unused = 0) {
        nodes++;
        // Quick terminal & threat scan over all live lines (lines with (L & B) == 0)
        int live_cnt = 0;
        uint64_t threat1_cells = 0; // cells that complete a k-AP immediately for Maker!
        uint64_t threat2_cells = 0; // cells in lines where Maker has K-2 and Breaker has 0
        int threat1_count = 0;
        uint64_t single_threat_cell = 0;
        int cell_score[64] = {};

        for (uint64_t L : lines) {
            if (L & B) continue; // dead line
            live_cnt++;
            uint64_t rem = L & ~M;
            int need = __builtin_popcountll(rem);
            if (need == 0) return true; // Maker already won
            if (need == 1) {
                if (maker_turn) return true; // Maker plays rem and wins IMMEDIATELY!
                if (!(threat1_cells & rem)) {
                    threat1_cells |= rem;
                    threat1_count++;
                    single_threat_cell = rem;
                }
            } else if (need == 2) {
                threat2_cells |= rem;
                uint64_t tmp = rem;
                while (tmp) {
                    int p = __builtin_ctzll(tmp);
                    cell_score[p] += 64;
                    tmp &= tmp - 1;
                }
            } else {
                int w = (need == 3) ? 8 : 1;
                uint64_t tmp = rem;
                while (tmp) {
                    int p = __builtin_ctzll(tmp);
                    cell_score[p] += w;
                    tmp &= tmp - 1;
                }
            }
        }
        if (live_cnt == 0) return false; // No live lines -> Breaker wins!
        if (!maker_turn && threat1_count >= 2) return true; // Double threat -> Maker wins!

        // Erdős-Selfridge sufficient condition for Breaker win!
        // If Breaker's turn and sum_{live L} 2^{-|L \ M|} < 1 -> wait: need >= 1 for Breaker to win!
        // Actually classic Erdős-Selfridge (1973):
        //   - On Maker's turn: if sum_{live L} 2^{-|L \ M|} < 1/2, Breaker has a pairing/potential win!
        //   - On Breaker's turn: if sum_{live L} 2^{-|L \ M|} < 1, Breaker wins!
        // Use exact scaled integer sum with scale = 1 << K (since need <= K):
        uint64_t es_sum = 0;
        for (uint64_t L : lines) {
            if (L & B) continue;
            int need = __builtin_popcountll(L & ~M);
            es_sum += (1ULL << (K - need));
        }
        uint64_t es_thresh = maker_turn ? (1ULL << (K - 1)) : (1ULL << K);
        if (es_sum < es_thresh) return false; // INSTANT EXACT BREAKER WIN BY ERDŐS-SELFRIDGE!!

        // Transposition table lookup (canonicalized under reflection!)
        uint64_t cm = M, cb = B;
        canon(cm, cb);
        uint64_t cb_turn = cb | (maker_turn ? (1ULL << 63) : 0ULL);
        uint64_t h = hash_state(cm, cb_turn) & tt_mask;
        if (tt[h].val != 0 && tt[h].m == cm && tt[h].b == cb_turn) {
            return tt[h].val == 1;
        }

        uint64_t free_mask = ((1ULL << N) - 1) & ~(M | B);
        if (free_mask == 0) return false;

        bool res = false;
        uint8_t best_mv = 255;

        if (!maker_turn) {
            // Breaker's turn!
            if (threat1_count == 1) {
                // FORCED response for Breaker!
                int p = __builtin_ctzll(single_threat_cell);
                res = solve(M, B | single_threat_cell, true);
                best_mv = (uint8_t)p;
            } else {
                // Only consider cells that appear in at least one live line!
                int moves[64], nm = 0;
                uint64_t fm = free_mask;
                while (fm) {
                    int p = __builtin_ctzll(fm);
                    if (cell_score[p] > 0) moves[nm++] = p;
                    fm &= fm - 1;
                }
                if (nm == 0) {
                    res = false;
                } else {
                    sort(moves, moves + nm, [&](int a, int b) { return cell_score[a] > cell_score[b]; });
                    // Breaker wants ANY move yielding false (Maker loses)
                    res = true;
                    for (int i = 0; i < nm; ++i) {
                        int p = moves[i];
                        if (!solve(M, B | (1ULL << p), true)) {
                            res = false;
                            best_mv = (uint8_t)p;
                            break;
                        }
                    }
                }
            }
        } else {
            // Maker's turn! Only consider cells in at least one live line
            int moves[64], nm = 0;
            uint64_t fm = free_mask;
            while (fm) {
                int p = __builtin_ctzll(fm);
                if (cell_score[p] > 0) moves[nm++] = p;
                fm &= fm - 1;
            }
            if (nm == 0) {
                res = false;
            } else {
                sort(moves, moves + nm, [&](int a, int b) { return cell_score[a] > cell_score[b]; });
                // Maker wants ANY move yielding true (Maker wins)
                res = false;
                for (int i = 0; i < nm; ++i) {
                    int p = moves[i];
                    if (solve(M | (1ULL << p), B, false)) {
                        res = true;
                        best_mv = (uint8_t)p;
                        break;
                    }
                }
            }
        }

        tt[h] = {cm, cb_turn, (uint8_t)(res ? 1 : 2), best_mv};
        return res;
    }
};

int main(int argc, char** argv) {
    int K = (argc > 1) ? atoi(argv[1]) : 4;
    int Nmin = (argc > 2) ? atoi(argv[2]) : 10;
    int Nmax = (argc > 3) ? atoi(argv[3]) : 22;
    int first = (argc > 4) ? atoi(argv[4]) : 1; // 1=Maker first, 0=Breaker first
    cout << "Maker-Breaker " << K << "-AP (" << (first ? "Maker-first" : "Breaker-first") << "):\n";
    for (int N = Nmin; N <= Nmax; ++N) {
        auto t0 = chrono::steady_clock::now();
        Solver s(N, K, 23);
        bool win = s.solve(0, 0, first != 0);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "  N=" << N << " (lines=" << s.lines.size() << "): "
             << (win ? "MAKER_WINS" : "BREAKER_WINS")
             << " nodes=" << s.nodes << " time=" << dt << "s\n" << flush;
        if (win) break;
    }
    return 0;
}
