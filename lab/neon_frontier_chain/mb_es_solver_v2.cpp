// Exact Maker-Breaker k-AP Solver v2:
//   - Sound Erdos-Selfridge potential pruning (Phi < 2^k on Breaker turn => proven Breaker win!)
//   - Exact 2-move Maker fork pruning (free m creating >= 2 distinct (k-1)-threats => proven Maker win!)
//   - Mirror symmetry canonicalization in flat open-addressed transposition table (8M slots = 192 MB)
//   - Exports compact verified strategy trees (with ES leaf certificates) for Lean 4.35.0 kernel proof!
//
// Compile: g++ -O3 -std=c++20 -march=native -static mb_es_solver_v2.cpp -o mb_es_solver_v2.exe
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct FlatTT {
    struct Entry {
        u64 M;
        u64 B;
        int8_t val; // 0 = empty, 1 = Maker wins, -1 = Breaker wins
        int8_t best_move;
    };
    std::vector<Entry> tab;
    u64 mask = 0;

    void init(int log2_sz) {
        u64 cap = u64(1) << log2_sz;
        tab.assign(cap, Entry{0, 0, 0, -1});
        mask = cap - 1;
    }

    static inline u64 hash(u64 M, u64 B, bool maker_turn) {
        u64 h = M * 0x9e3779b97f4a7c15ULL ^ (B * 0xbf58476d1ce4e5b9ULL) ^ (maker_turn ? 0x517cc1b727220a95ULL : 0ULL);
        h ^= h >> 30;
        h *= 0x94d049bb133111ebULL;
        return h ^ (h >> 31);
    }

    inline int8_t probe(u64 M, u64 B, bool maker_turn, int8_t& mv_out) const {
        u64 idx = hash(M, B, maker_turn) & mask;
        u64 tagB = B | (maker_turn ? (u64(1) << 63) : 0ULL);
        for (int p = 0; p < 4; ++p) {
            const auto& e = tab[(idx + p) & mask];
            if (e.val == 0) return 0;
            if (e.M == M && e.B == tagB) { mv_out = e.best_move; return e.val; }
        }
        return 0;
    }

    inline void store(u64 M, u64 B, bool maker_turn, int8_t val, int8_t best_mv) {
        u64 idx = hash(M, B, maker_turn) & mask;
        u64 tagB = B | (maker_turn ? (u64(1) << 63) : 0ULL);
        for (int p = 0; p < 4; ++p) {
            auto& e = tab[(idx + p) & mask];
            if (e.val == 0 || (e.M == M && e.B == tagB)) {
                e.M = M; e.B = tagB; e.val = val; e.best_move = best_mv;
                return;
            }
        }
        // Replace first slot
        tab[idx] = Entry{M, tagB, val, best_mv};
    }
};

struct GameV2 {
    int k, N, two_k;
    std::vector<u64> aps;
    FlatTT tt;
    u64 nodes = 0, es_prunes = 0, fork_prunes = 0, forced_prunes = 0, tt_hits = 0;
    u64 node_limit = 200000000ULL;
    bool aborted = false;

    inline u64 rev_bits(u64 x) const {
        u64 r = 0;
        while (x) {
            int v = __builtin_ctzll(x);
            x &= x - 1;
            r |= (u64(1) << (N - 1 - v));
        }
        return r;
    }

    inline void canon(u64 M, u64 B, u64& cM, u64& cB, bool& flipped) const {
        u64 rM = rev_bits(M), rB = rev_bits(B);
        if (rM < M || (rM == M && rB < B)) {
            cM = rM; cB = rB; flipped = true;
        } else {
            cM = M; cB = B; flipped = false;
        }
    }

    void init(int k_, int N_, int tt_log2 = 23) {
        k = k_; N = N_; two_k = 1 << k;
        aps.clear();
        for (int a = 0; a < N; ++a) {
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                u64 mask = 0;
                for (int j = 0; j < k; ++j) mask |= (u64(1) << (a + j * d));
                aps.push_back(mask);
            }
        }
        tt.init(tt_log2);
        nodes = es_prunes = fork_prunes = forced_prunes = tt_hits = 0;
        aborted = false;
    }

    // Evaluate potential, weights, threats (k-1), AND 2-move fork candidates (k-2)
    inline int eval_pot(u64 M, u64 B, int* w, u64& threat_mask, int& n_threats,
                        bool& maker_won, u64& fork_move_mask) const {
        int phi = 0;
        for (int v = 0; v < N; ++v) w[v] = 0;
        threat_mask = 0;
        n_threats = 0;
        maker_won = false;
        // Track per-vertex distinct threat partners from (k-2)-filled APs!
        // If a vertex v completes TWO (k-2)-APs whose other missing vertices are DISTINCT,
        // then taking v creates >= 2 distinct threats -> INSTANT MAKER WIN!
        u64 partner_seen[64] = {};
        fork_move_mask = 0;

        for (u64 A : aps) {
            if (A & B) continue;
            int cnt = __builtin_popcountll(A & M);
            if (cnt == k) { maker_won = true; return two_k; }
            int wt = 1 << cnt;
            phi += wt;
            u64 rem = A & ~M;
            if (cnt == k - 1) {
                if ((threat_mask & rem) == 0) ++n_threats;
                threat_mask |= rem;
            } else if (cnt == k - 2) {
                // rem has exactly 2 bits: u and v!
                int u = __builtin_ctzll(rem);
                int v = __builtin_ctzll(rem & (rem - 1));
                u64 bu = u64(1) << u, bv = u64(1) << v;
                if (partner_seen[u] && (partner_seen[u] & ~bv)) fork_move_mask |= bu;
                partner_seen[u] |= bv;
                if (partner_seen[v] && (partner_seen[v] & ~bu)) fork_move_mask |= bv;
                partner_seen[v] |= bu;
            }
            while (rem) {
                int v = __builtin_ctzll(rem);
                rem &= rem - 1;
                w[v] += wt;
            }
        }
        return phi;
    }

    bool solve_maker(u64 M, u64 B);
    bool solve_breaker(u64 M, u64 B);

    // Export strategy tree as compact JSON (only call on solved small instances k=4!)
    void export_maker_tree(u64 M, u64 B, std::ostream& out, int& tree_nodes) {
        ++tree_nodes;
        int w[64]; u64 tm = 0, fm = 0; int nt = 0; bool won = false;
        eval_pot(M, B, w, tm, nt, won, fm);
        if (won) { out << "{\"t\":\"W\"}"; return; }
        if (nt > 0) {
            int mv = __builtin_ctzll(tm);
            out << "{\"t\":\"M\",\"m\":" << mv << ",\"c\":{}}";
            return;
        }
        u64 cM, cB; bool fl;
        canon(M, B, cM, cB, fl);
        int8_t bmv = -1;
        int8_t res = tt.probe(cM, cB, true, bmv);
        if (res != 1 || bmv < 0) {
            // Re-find winning move
            u64 free_mask = (((u64(1) << N) - 1)) & ~(M | B);
            for (u64 t = free_mask; t; t &= t - 1) {
                int v = __builtin_ctzll(t);
                if (solve_breaker(M | (u64(1) << v), B)) { bmv = (int8_t)(fl ? (N - 1 - v) : v); break; }
            }
        }
        int mv = fl ? (N - 1 - bmv) : bmv;
        u64 M1 = M | (u64(1) << mv);
        // Check if Maker immediately wins on mv
        eval_pot(M1, B, w, tm, nt, won, fm);
        if (won) {
            out << "{\"t\":\"M\",\"m\":" << mv << ",\"c\":{}}";
            return;
        }
        // If Breaker has >= 2 threats, Maker wins on the next move regardless of Breaker's move!
        if (nt >= 2) {
            int t1 = __builtin_ctzll(tm);
            int t2 = __builtin_ctzll(tm & (tm - 1));
            out << "{\"t\":\"F\",\"m\":" << mv << ",\"a\":" << t1 << ",\"b\":" << t2 << "}";
            return;
        }
        out << "{\"t\":\"M\",\"m\":" << mv << ",\"c\":{";
        u64 free_mask = (((u64(1) << N) - 1)) & ~(M1 | B);
        bool first = true;
        if (nt == 1) {
            // Only Breaker's forced block needs a subtree; any other Breaker move loses immediately to tm!
            int b = __builtin_ctzll(tm);
            out << "\"forced\":" << b << ",\"sub\":";
            export_maker_tree(M1, B | (u64(1) << b), out, tree_nodes);
        } else {
            for (u64 t = free_mask; t; t &= t - 1) {
                int b = __builtin_ctzll(t);
                if (!first) out << ",";
                first = false;
                out << "\"" << b << "\":";
                export_maker_tree(M1, B | (u64(1) << b), out, tree_nodes);
            }
        }
        out << "}}";
    }

    void export_breaker_tree(u64 M, u64 B, bool breaker_turn, std::ostream& out, int& tree_nodes) {
        ++tree_nodes;
        int w[64]; u64 tm = 0, fm = 0; int nt = 0; bool won = false;
        int phi = eval_pot(M, B, w, tm, nt, won, fm);
        if (breaker_turn) {
            if (phi < two_k) {
                out << "{\"t\":\"E\"}"; // Proven Erdos-Selfridge leaf!
                return;
            }
            u64 free_mask = (((u64(1) << N) - 1)) & ~(M | B);
            if (free_mask == 0) { out << "{\"t\":\"E\"}"; return; }
            int mv = -1;
            if (nt == 1) {
                mv = __builtin_ctzll(tm);
            } else {
                u64 cM, cB; bool fl;
                canon(M, B, cM, cB, fl);
                int8_t bmv = -1;
                if (tt.probe(cM, cB, false, bmv) == -1 && bmv >= 0) {
                    mv = fl ? (N - 1 - bmv) : bmv;
                } else {
                    for (u64 t = free_mask; t; t &= t - 1) {
                        int v = __builtin_ctzll(t);
                        if (!solve_maker(M, B | (u64(1) << v))) { mv = v; break; }
                    }
                }
            }
            out << "{\"t\":\"B\",\"m\":" << mv << ",\"sub\":";
            export_breaker_tree(M, B | (u64(1) << mv), false, out, tree_nodes);
            out << "}";
        } else {
            // Maker's turn: check ES on Maker's turn!
            int max_w = 0;
            u64 free_mask = (((u64(1) << N) - 1)) & ~(M | B);
            if (free_mask == 0) { out << "{\"t\":\"E\"}"; return; }
            for (u64 t = free_mask; t; t &= t - 1) {
                int v = __builtin_ctzll(t);
                if (w[v] > max_w) max_w = w[v];
            }
            if (phi + max_w < two_k) {
                out << "{\"t\":\"E\"}"; // Every Maker move lands in Phi < 2^k!
                return;
            }
            out << "{\"t\":\"A\",\"c\":{";
            bool first = true;
            for (u64 t = free_mask; t; t &= t - 1) {
                int m = __builtin_ctzll(t);
                if (phi + w[m] < two_k) continue; // ES leaf handled implicitly!
                if (!first) out << ",";
                first = false;
                out << "\"" << m << "\":";
                export_breaker_tree(M | (u64(1) << m), B, true, out, tree_nodes);
            }
            out << "}}";
        }
    }
};

bool GameV2::solve_maker(u64 M, u64 B) {
    if (aborted) return false;
    if (++nodes > node_limit) { aborted = true; return false; }

    u64 cM, cB; bool fl;
    canon(M, B, cM, cB, fl);
    int8_t bmv = -1;
    int8_t cached = tt.probe(cM, cB, true, bmv);
    if (cached != 0) { ++tt_hits; return cached > 0; }

    int w[64]; u64 tm = 0, fm = 0; int nt = 0; bool won = false;
    int phi = eval_pot(M, B, w, tm, nt, won, fm);
    if (won || nt > 0) {
        int mv = (nt > 0) ? __builtin_ctzll(tm) : 0;
        tt.store(cM, cB, true, 1, (int8_t)(fl ? (N - 1 - mv) : mv));
        return true;
    }
    if (fm != 0) {
        // Taking any bit in fm creates >= 2 distinct threats -> instant 2-move Maker win!
        ++fork_prunes;
        int mv = __builtin_ctzll(fm);
        tt.store(cM, cB, true, 1, (int8_t)(fl ? (N - 1 - mv) : mv));
        return true;
    }
    u64 free_mask = (((u64(1) << N) - 1)) & ~(M | B);
    if (free_mask == 0) { tt.store(cM, cB, true, -1, -1); return false; }

    int max_w = 0, moves[64], nm = 0;
    for (u64 t = free_mask; t; t &= t - 1) {
        int v = __builtin_ctzll(t);
        if (w[v] > 0) { moves[nm++] = v; if (w[v] > max_w) max_w = w[v]; }
    }
    if (phi + max_w < two_k) {
        ++es_prunes;
        tt.store(cM, cB, true, -1, -1);
        return false;
    }

    std::sort(moves, moves + nm, [&](int a, int b) { return w[a] > w[b]; });
    bool sym_root = (M == 0 && B == 0);
    for (int i = 0; i < nm; ++i) {
        int v = moves[i];
        if (sym_root && v > (N - 1) / 2) continue;
        if (phi + w[v] < two_k) { ++es_prunes; continue; }
        if (solve_breaker(M | (u64(1) << v), B)) {
            tt.store(cM, cB, true, 1, (int8_t)(fl ? (N - 1 - v) : v));
            return true;
        }
        if (aborted) return false;
    }
    tt.store(cM, cB, true, -1, -1);
    return false;
}

bool GameV2::solve_breaker(u64 M, u64 B) {
    if (aborted) return false;
    if (++nodes > node_limit) { aborted = true; return false; }

    u64 cM, cB; bool fl;
    canon(M, B, cM, cB, fl);
    int8_t bmv = -1;
    int8_t cached = tt.probe(cM, cB, false, bmv);
    if (cached != 0) { ++tt_hits; return cached > 0; }

    int w[64]; u64 tm = 0, fm = 0; int nt = 0; bool won = false;
    int phi = eval_pot(M, B, w, tm, nt, won, fm);
    if (won) { tt.store(cM, cB, false, 1, -1); return true; }
    if (phi < two_k) { ++es_prunes; tt.store(cM, cB, false, -1, -1); return false; }
    if (nt >= 2) { tt.store(cM, cB, false, 1, -1); return true; }
    u64 free_mask = (((u64(1) << N) - 1)) & ~(M | B);
    if (free_mask == 0) { tt.store(cM, cB, false, -1, -1); return false; }
    if (nt == 1) {
        ++forced_prunes;
        int v = __builtin_ctzll(tm);
        bool res = solve_maker(M, B | (u64(1) << v));
        if (!aborted) tt.store(cM, cB, false, res ? 1 : -1, (int8_t)(fl ? (N - 1 - v) : v));
        return res;
    }

    int moves[64], nm = 0;
    for (u64 t = free_mask; t; t &= t - 1) {
        int v = __builtin_ctzll(t);
        if (w[v] > 0) moves[nm++] = v;
    }
    std::sort(moves, moves + nm, [&](int a, int b) { return w[a] > w[b]; });
    bool sym_root = (M == 0 && B == 0);
    for (int i = 0; i < nm; ++i) {
        int v = moves[i];
        if (sym_root && v > (N - 1) / 2) continue;
        if (!solve_maker(M, B | (u64(1) << v))) {
            tt.store(cM, cB, false, -1, (int8_t)(fl ? (N - 1 - v) : v));
            return false;
        }
        if (aborted) return false;
    }
    tt.store(cM, cB, false, 1, -1);
    return true;
}

int main(int argc, char** argv) {
    // 1. Export k=4 Lean strategy trees (N=12 MF, N=13 MF, N=16 BF, N=17 BF)!
    {
        std::ofstream jf("k4_strategy_trees.json");
        jf << "{\n";
        struct Spec { const char* name; int N; bool mf; bool expect_maker; };
        Spec specs[] = {
            {"k4_N12_MF", 12, true, false},
            {"k4_N13_MF", 13, true, true},
            {"k4_N16_BF", 16, false, false},
            {"k4_N17_BF", 17, false, true},
        };
        for (int i = 0; i < 4; ++i) {
            GameV2 g;
            g.init(4, specs[i].N, 20);
            bool mw = specs[i].mf ? g.solve_maker(0, 0) : g.solve_breaker(0, 0);
            if (mw != specs[i].expect_maker) { std::printf("FATAL k4 mismatch!\n"); return 2; }
            int tn = 0;
            jf << "  \"" << specs[i].name << "\": ";
            if (mw) {
                if (specs[i].mf) {
                    g.export_maker_tree(0, 0, jf, tn);
                } else {
                    // Breaker moves first; export Maker subtree for EVERY Breaker opening move!
                    jf << "{\"t\":\"BF_M\",\"c\":{";
                    for (int b = 0; b < specs[i].N; ++b) {
                        if (b > 0) jf << ",";
                        jf << "\"" << b << "\":";
                        g.export_maker_tree(0, u64(1) << b, jf, tn);
                    }
                    jf << "}}";
                }
            } else {
                g.export_breaker_tree(0, 0, !specs[i].mf, jf, tn);
            }
            jf << (i < 3 ? ",\n" : "\n");
            std::printf("[EXPORT %s] winner=%s nodes_search=%llu tree_nodes=%d\n",
                        specs[i].name, mw ? "MAKER" : "BREAKER", (unsigned long long)g.nodes, tn);
        }
        jf << "}\n";
    }

    // 2. Attack Q14 exact 5-AP threshold: N = 26, 27, 28, 29, 30!
    int targets[] = {29, 28, 27, 26};
    for (int N : targets) {
        GameV2 g;
        g.init(5, N, 24); // 16M TT slots = 384 MB
        g.node_limit = 200000000ULL;
        auto t0 = std::chrono::steady_clock::now();
        bool mw = g.solve_maker(0, 0);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("[Q14] k=5 N=%2d MF (aps=%2zu) => %-12s | nodes=%llu es=%llu fork=%llu forced=%llu tt=%llu t=%.3fs\n",
                    N, g.aps.size(), g.aborted ? "ABORTED" : (mw ? "MAKER_WINS" : "BREAKER_WINS"),
                    (unsigned long long)g.nodes, (unsigned long long)g.es_prunes,
                    (unsigned long long)g.fork_prunes, (unsigned long long)g.forced_prunes,
                    (unsigned long long)g.tt_hits, dt);
        std::fflush(stdout);
    }
    return 0;
}
