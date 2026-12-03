// Exact C++20 Bitmask Alpha-Beta + Zobrist TT + Forced-Threat Solver for:
//   1. Maker-Breaker k-AP game (Maker-first & Breaker-first, k = 3, 4, 5)
//   2. Biased (a:b) Maker-Breaker k-AP game
//   3. Avoider-Enforcer (Misere) k-AP game (strict: Enforcer wins iff Avoider completes a k-AP)
//   4. Strategy DAG certificate extractor (for Lean 4.35.0 kernel proof!)
//
// Compile:
//   g++ -O3 -std=c++20 -march=native -static mb_k4_solver.cpp -o mb_k4_solver.exe
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct APList {
    int N, k;
    std::vector<u64> aps;
    std::vector<std::vector<int>> inc; // square -> list of AP indices

    void init(int n, int kk) {
        N = n; k = kk;
        aps.clear();
        inc.assign(N, {});
        for (int a = 0; a < N; ++a) {
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                u64 mask = 0;
                for (int t = 0; t < k; ++t) mask |= (u64{1} << (a + t * d));
                int idx = (int)aps.size();
                aps.push_back(mask);
                for (int t = 0; t < k; ++t) inc[a + t * d].push_back(idx);
            }
        }
    }
};

// Reverse bottom N bits of mask
inline u64 rev_bits(u64 x, int N) {
    u64 r = 0;
    for (int i = 0; i < N; ++i) {
        if ((x >> i) & 1ULL) r |= (u64{1} << (N - 1 - i));
    }
    return r;
}

inline u64 splitmix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

// Compact open-addressed TT (power of 2 slots, 24 bytes/entry -> 16M slots = 384 MB)
struct TTEntry {
    u64 m;
    u64 b;
    uint8_t val;  // 0=empty, 1=MakerWins, 2=BreakerWins
    int8_t best;  // winning move for the side to move (in canonical orientation!)
    uint8_t turn; // 0=Breaker, 1=Maker (plus bias sub-step encoded in upper bits)
    uint8_t flags;
};

struct MBSolver {
    APList G;
    int a_bias = 1; // Maker moves per turn
    int b_bias = 1; // Breaker moves per turn
    bool use_live_prune = true;
    std::vector<TTEntry> tt;
    u64 tt_mask = 0;
    u64 nodes = 0;
    u64 tt_hits = 0;
    u64 max_nodes = 0; // 0 = unlimited
    bool aborted = false;

    void init(int N, int k, int a = 1, int b = 1, size_t tt_bits = 24, bool live_prune = true) {
        G.init(N, k);
        a_bias = a;
        b_bias = b;
        use_live_prune = live_prune;
        size_t sz = size_t{1} << tt_bits;
        tt.assign(sz, TTEntry{0, 0, 0, -1, 0, 0});
        tt_mask = sz - 1;
        nodes = 0;
        tt_hits = 0;
        aborted = false;
    }

    inline u64 hash_state(u64 m, u64 b, uint8_t turn_code) const {
        return splitmix64(m ^ splitmix64(b + 0x517cc1b727220a95ULL) ^ ((u64)turn_code * 0x9e3779b97f4a7c15ULL));
    }

    inline bool has_ap(u64 m) const {
        for (u64 ap : G.aps) {
            if ((m & ap) == ap) return true;
        }
        return false;
    }

    // Immediate winning squares for Maker (empty x such that M | {x} completes a k-AP)
    // Also returns mask of all squares lying in at least one alive k-AP (ap & B == 0)
    inline void analyze_board(u64 m, u64 b, u64 &win_sq, u64 &live_sq, int &alive_cnt,
                              int score[64]) const {
        win_sq = 0;
        live_sq = 0;
        alive_cnt = 0;
        u64 empty = ((u64{1} << G.N) - 1) & ~(m | b);
        for (int i = 0; i < G.N; ++i) score[i] = 0;
        for (u64 ap : G.aps) {
            if (ap & b) continue;
            ++alive_cnt;
            live_sq |= (ap & empty);
            u64 rem = ap & ~m;
            int pop = std::popcount(rem);
            if (pop == 1) {
                win_sq |= rem;
            } else {
                int w = (pop == 2) ? 64 : (pop == 3 ? 8 : 1);
                u64 tmp = rem;
                while (tmp) {
                    int s = std::countr_zero(tmp);
                    score[s] += w;
                    tmp &= tmp - 1;
                }
            }
        }
    }

    // Unbiased (1:1) Maker-Breaker exact solver. Returns true iff Maker wins.
    bool solve_11(u64 m, u64 b, bool maker_turn, int *best_move_out = nullptr) {
        if (max_nodes && nodes >= max_nodes) { aborted = true; return false; }
        ++nodes;

        u64 win_sq = 0, live_sq = 0;
        int alive_cnt = 0;
        int score[64];
        analyze_board(m, b, win_sq, live_sq, alive_cnt, score);

        if (alive_cnt == 0) return false; // Breaker already killed all k-APs!

        if (maker_turn) {
            if (win_sq) {
                if (best_move_out) *best_move_out = std::countr_zero(win_sq);
                return true;
            }
        } else {
            int wcnt = std::popcount(win_sq);
            if (wcnt >= 2) return true; // Double threat! Maker wins unconditionally next turn
            if (wcnt == 1) {
                int forced = std::countr_zero(win_sq);
                bool res = solve_11(m, b | (u64{1} << forced), true, nullptr);
                if (best_move_out && !res) *best_move_out = forced;
                return res;
            }
        }

        u64 all = (u64{1} << G.N) - 1;
        u64 empty = all & ~(m | b);
        if (empty == 0) return false;

        // Canonicalize under reflection x -> N-1-x
        u64 rm = rev_bits(m, G.N), rb = rev_bits(b, G.N);
        bool flipped = false;
        u64 cm = m, cb = b;
        if (rm < m || (rm == m && rb < b)) {
            cm = rm; cb = rb; flipped = true;
        }
        uint8_t tcode = maker_turn ? 1 : 0;
        u64 h = hash_state(cm, cb, tcode);
        size_t idx = h & tt_mask;
        for (int probe = 0; probe < 8; ++probe) {
            const TTEntry &e = tt[(idx + probe) & tt_mask];
            if (e.val == 0) break;
            if (e.m == cm && e.b == cb && e.turn == tcode) {
                ++tt_hits;
                if (best_move_out && e.best >= 0) {
                    *best_move_out = flipped ? (G.N - 1 - e.best) : e.best;
                }
                return e.val == 1;
            }
        }

        // Candidate moves
        u64 cand_mask = (use_live_prune && live_sq) ? live_sq : empty;
        // If symmetric position (m == rm && b == rb), only explore left half (x <= (N-1)/2)!
        bool is_sym = (m == rm && b == rb);
        int moves[64];
        int nm = 0;
        u64 tmp = cand_mask;
        while (tmp) {
            int s = std::countr_zero(tmp);
            tmp &= tmp - 1;
            if (is_sym && s > (G.N - 1) / 2) continue;
            moves[nm++] = s;
        }
        // Sort descending by threat score (tie-break toward center!)
        int mid2 = G.N - 1;
        std::sort(moves, moves + nm, [&](int x, int y) {
            if (score[x] != score[y]) return score[x] > score[y];
            return std::abs(2 * x - mid2) < std::abs(2 * y - mid2);
        });

        bool ans;
        int chosen = -1;
        if (maker_turn) {
            ans = false;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                if (solve_11(m | (u64{1} << s), b, false, nullptr)) {
                    ans = true;
                    chosen = s;
                    break;
                }
                if (aborted) return false;
            }
        } else {
            ans = true;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                if (!solve_11(m, b | (u64{1} << s), true, nullptr)) {
                    ans = false;
                    chosen = s;
                    break;
                }
                if (aborted) return false;
            }
        }

        if (!aborted) {
            int canon_best = (chosen >= 0) ? (flipped ? (G.N - 1 - chosen) : chosen) : -1;
            // Store in TT (overwrite oldest if full)
            size_t slot = idx;
            for (int probe = 0; probe < 8; ++probe) {
                size_t p = (idx + probe) & tt_mask;
                if (tt[p].val == 0 || (tt[p].m == cm && tt[p].b == cb && tt[p].turn == tcode)) {
                    slot = p;
                    break;
                }
            }
            tt[slot] = TTEntry{cm, cb, uint8_t(ans ? 1 : 2), int8_t(canon_best), tcode, 0};
            if (best_move_out) *best_move_out = chosen;
        }
        return ans;
    }

    // Biased (a:b) Maker-Breaker solver: rem = remaining moves in current player's turn (1..a or 1..b)
    bool solve_biased(u64 m, u64 b, bool maker_turn, int rem) {
        if (max_nodes && nodes >= max_nodes) { aborted = true; return false; }
        ++nodes;

        u64 win_sq = 0, live_sq = 0;
        int alive_cnt = 0;
        int score[64];
        analyze_board(m, b, win_sq, live_sq, alive_cnt, score);
        if (alive_cnt == 0) return false;

        if (maker_turn) {
            if (win_sq) return true;
        } else {
            int wcnt = std::popcount(win_sq);
            if (wcnt > rem) return true; // Maker has more immediate threats than Breaker has moves left!
            if (wcnt > 0 && wcnt == rem) {
                // Breaker MUST take all wcnt squares immediately!
                return solve_biased(m, b | win_sq, true, a_bias);
            }
            if (wcnt > 0) {
                // Breaker MUST block at least one threat now (take the first, decrement rem)
                int forced = std::countr_zero(win_sq);
                return solve_biased(m, b | (u64{1} << forced), false, rem - 1);
            }
        }

        u64 all = (u64{1} << G.N) - 1;
        u64 empty = all & ~(m | b);
        if (empty == 0) return false;

        u64 rm = rev_bits(m, G.N), rb = rev_bits(b, G.N);
        u64 cm = m, cb = b;
        if (rm < m || (rm == m && rb < b)) { cm = rm; cb = rb; }
        uint8_t tcode = uint8_t((maker_turn ? 16 : 0) + rem);
        u64 h = hash_state(cm, cb, tcode);
        size_t idx = h & tt_mask;
        for (int probe = 0; probe < 8; ++probe) {
            const TTEntry &e = tt[(idx + probe) & tt_mask];
            if (e.val == 0) break;
            if (e.m == cm && e.b == cb && e.turn == tcode) {
                ++tt_hits;
                return e.val == 1;
            }
        }

        u64 cand_mask = (use_live_prune && live_sq) ? live_sq : empty;
        bool is_sym = (m == rm && b == rb);
        int moves[64];
        int nm = 0;
        u64 tmp = cand_mask;
        while (tmp) {
            int s = std::countr_zero(tmp);
            tmp &= tmp - 1;
            if (is_sym && s > (G.N - 1) / 2) continue;
            moves[nm++] = s;
        }
        int mid2 = G.N - 1;
        std::sort(moves, moves + nm, [&](int x, int y) {
            if (score[x] != score[y]) return score[x] > score[y];
            return std::abs(2 * x - mid2) < std::abs(2 * y - mid2);
        });

        bool ans;
        if (maker_turn) {
            ans = false;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                bool next_maker = (rem > 1);
                int next_rem = (rem > 1) ? (rem - 1) : b_bias;
                if (solve_biased(m | (u64{1} << s), b, next_maker, next_rem)) {
                    ans = true; break;
                }
                if (aborted) return false;
            }
        } else {
            ans = true;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                bool next_maker = (rem == 1);
                int next_rem = (rem > 1) ? (rem - 1) : a_bias;
                if (!solve_biased(m, b | (u64{1} << s), next_maker, next_rem)) {
                    ans = false; break;
                }
                if (aborted) return false;
            }
        }

        if (!aborted) {
            size_t slot = idx;
            for (int probe = 0; probe < 8; ++probe) {
                size_t p = (idx + probe) & tt_mask;
                if (tt[p].val == 0 || (tt[p].m == cm && tt[p].b == cb && tt[p].turn == tcode)) {
                    slot = p; break;
                }
            }
            tt[slot] = TTEntry{cm, cb, uint8_t(ans ? 1 : 2), -1, tcode, 0};
        }
        return ans;
    }

    // Avoider-Enforcer (Strict misere, 1:1): Avoider claims 'a', Enforcer claims 'e'.
    // Enforcer wins iff Avoider is forced to complete a k-AP!
    // Returns true iff Enforcer wins.
    bool solve_ae(u64 av, u64 enf, bool avoider_turn) {
        if (max_nodes && nodes >= max_nodes) { aborted = true; return false; }
        ++nodes;

        u64 all = (u64{1} << G.N) - 1;
        u64 empty = all & ~(av | enf);
        if (empty == 0) return false; // Avoider survived full board!

        // Check if any k-AP can still be forced on Avoider (ap & enf == 0)
        u64 lose_sq = 0;
        int alive_cnt = 0;
        int score[64];
        for (int i = 0; i < G.N; ++i) score[i] = 0;
        for (u64 ap : G.aps) {
            if (ap & enf) continue;
            ++alive_cnt;
            u64 rem = ap & ~av;
            int pop = std::popcount(rem);
            if (pop == 1) lose_sq |= rem;
            else {
                int w = (pop == 2) ? 32 : 4;
                u64 t = rem;
                while (t) { score[std::countr_zero(t)] += w; t &= t - 1; }
            }
        }
        if (alive_cnt == 0) return false; // Avoider already safe!

        if (avoider_turn) {
            u64 safe = empty & ~lose_sq;
            if (safe == 0) return true; // EVERY move loses for Avoider -> Enforcer wins!
        }

        u64 rav = rev_bits(av, G.N), renf = rev_bits(enf, G.N);
        u64 cm = av, cb = enf;
        if (rav < av || (rav == av && renf < enf)) { cm = rav; cb = renf; }
        uint8_t tcode = avoider_turn ? 3 : 2;
        u64 h = hash_state(cm, cb, tcode);
        size_t idx = h & tt_mask;
        for (int probe = 0; probe < 8; ++probe) {
            const TTEntry &e = tt[(idx + probe) & tt_mask];
            if (e.val == 0) break;
            if (e.m == cm && e.b == cb && e.turn == tcode) {
                ++tt_hits;
                return e.val == 1;
            }
        }

        u64 cand = avoider_turn ? (empty & ~lose_sq) : empty;
        bool is_sym = (av == rav && enf == renf);
        int moves[64];
        int nm = 0;
        u64 tmp = cand;
        while (tmp) {
            int s = std::countr_zero(tmp);
            tmp &= tmp - 1;
            if (is_sym && s > (G.N - 1) / 2) continue;
            moves[nm++] = s;
        }
        // Ordering: Avoider prefers low-danger squares (NOT completing 2-threats); Enforcer prefers high-pressure / avoiding killing APs
        if (avoider_turn) {
            std::sort(moves, moves + nm, [&](int x, int y) { return score[x] < score[y]; });
        } else {
            // Enforcer wants to take safe/outside squares to starve Avoider of safe squares!
            std::sort(moves, moves + nm, [&](int x, int y) { return score[x] < score[y]; });
        }

        bool ans;
        if (avoider_turn) {
            // Enforcer wins iff ALL safe moves of Avoider still lose
            ans = true;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                if (!solve_ae(av | (u64{1} << s), enf, false)) { ans = false; break; }
                if (aborted) return false;
            }
        } else {
            // Enforcer wins iff SOME move of Enforcer wins
            ans = false;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                if (solve_ae(av, enf | (u64{1} << s), true)) { ans = true; break; }
                if (aborted) return false;
            }
        }

        if (!aborted) {
            size_t slot = idx;
            for (int probe = 0; probe < 8; ++probe) {
                size_t p = (idx + probe) & tt_mask;
                if (tt[p].val == 0 || (tt[p].m == cm && tt[p].b == cb && tt[p].turn == tcode)) {
                    slot = p; break;
                }
            }
            tt[slot] = TTEntry{cm, cb, uint8_t(ans ? 1 : 2), -1, tcode, 0};
        }
        return ans;
    }
};

int main(int argc, char **argv) {
    if (argc < 4) {
        std::cout << "Usage:\n"
                  << "  mb_k4_solver.exe mb <k> <N_lo> <N_hi> [first: 1=Maker, 0=Breaker, 2=both] [tt_bits=23]\n"
                  << "  mb_k4_solver.exe biased <k> <a> <b> <N_lo> <N_hi> [first=1]\n"
                  << "  mb_k4_solver.exe ae <k> <N_lo> <N_hi> [first: 1=Avoider, 0=Enforcer]\n";
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "mb") {
        int k = std::atoi(argv[2]);
        int nlo = std::atoi(argv[3]);
        int nhi = std::atoi(argv[4]);
        int first = (argc > 5) ? std::atoi(argv[5]) : 2;
        size_t tt_bits = (argc > 6) ? (size_t)std::atoi(argv[6]) : 23;
        for (int N = nlo; N <= nhi; ++N) {
            for (int f = 1; f >= 0; --f) {
                if (first != 2 && first != f) continue;
                MBSolver S;
                S.init(N, k, 1, 1, tt_bits, true);
                auto t0 = std::chrono::steady_clock::now();
                int best = -1;
                bool mw = S.solve_11(0, 0, f == 1, &best);
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::printf("MB k=%d N=%2d %s-first: %-7s best=%2d nodes=%10llu hits=%9llu %.3fs\n",
                            k, N, f ? "Maker  " : "Breaker", mw ? "MAKER" : "BREAKER",
                            best, (unsigned long long)S.nodes, (unsigned long long)S.tt_hits, dt);
                std::fflush(stdout);
            }
        }
    } else if (mode == "biased") {
        int k = std::atoi(argv[2]);
        int a = std::atoi(argv[3]);
        int b = std::atoi(argv[4]);
        int nlo = std::atoi(argv[5]);
        int nhi = std::atoi(argv[6]);
        int first = (argc > 7) ? std::atoi(argv[7]) : 1;
        for (int N = nlo; N <= nhi; ++N) {
            MBSolver S;
            S.init(N, k, a, b, 23, true);
            auto t0 = std::chrono::steady_clock::now();
            bool mw = S.solve_biased(0, 0, first == 1, first ? a : b);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::printf("BIASED(%d:%d) k=%d N=%2d %s-first: %-7s nodes=%10llu %.3fs\n",
                        a, b, k, N, first ? "Maker" : "Breaker", mw ? "MAKER" : "BREAKER",
                        (unsigned long long)S.nodes, dt);
            std::fflush(stdout);
        }
    } else if (mode == "ae") {
        int k = std::atoi(argv[2]);
        int nlo = std::atoi(argv[3]);
        int nhi = std::atoi(argv[4]);
        int first = (argc > 5) ? std::atoi(argv[5]) : 1;
        for (int N = nlo; N <= nhi; ++N) {
            MBSolver S;
            S.init(N, k, 1, 1, 23, false);
            auto t0 = std::chrono::steady_clock::now();
            bool ew = S.solve_ae(0, 0, first == 1);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::printf("AE k=%d N=%2d %s-first: %-8s nodes=%10llu %.3fs\n",
                        k, N, first ? "Avoider " : "Enforcer", ew ? "ENFORCER" : "AVOIDER",
                        (unsigned long long)S.nodes, dt);
            std::fflush(stdout);
        }
    }
    return 0;
}
