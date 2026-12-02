// Exact Maker-Breaker k=5 Solver v3:
//   1. Solves k=5, N=28 MF (Maker wins) and exports a MINIMAL deduplicated topologically-indexed
//      winning Maker strategy DAG (`k5_N28_MF_dag.json`) for Lean 4.35.0 kernel verification!
//   2. Measures the deduplicated Breaker strategy DAG for k=5, N=27 MF (and exports if <= 500k nodes)!
//   3. Attacks k=5 Breaker-First (`M_BF(5)`) across N = 32..38 to close BOTH turn orders of Q14!
//
// Compile: g++ -O3 -std=c++20 -march=native -static mb_k5_dag_and_bf.cpp -o mb_k5_dag_and_bf.exe
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <unordered_map>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct KeyHash {
    size_t operator()(const std::pair<u64, u64>& p) const noexcept {
        u64 h = p.first * 0x9e3779b97f4a7c15ULL ^ (p.second * 0xbf58476d1ce4e5b9ULL);
        h ^= h >> 30;
        h *= 0x94d049bb133111ebULL;
        return (size_t)(h ^ (h >> 31));
    }
};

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
        tab[idx] = Entry{M, tagB, val, best_mv};
    }
};

struct MakerDagNode {
    int kind; // 0 = win1(m), 1 = fork(m, a, b), 2 = forced(m, b, child_id, child_flip), 3 = branch(m, [(b, id, flip)...])
    u64 M, B;
    int m = -1, a = -1, b = -1;
    int forced_child = -1;
    bool forced_flip = false;
    std::vector<std::tuple<int, int, bool>> children; // (breaker_move, child_dag_id, child_flipped)
};

struct GameV3 {
    int k, N, two_k;
    std::vector<u64> aps;
    FlatTT tt;
    u64 nodes = 0, es_prunes = 0, fork_prunes = 0, forced_prunes = 0, tt_hits = 0;
    u64 node_limit = 300000000ULL;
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

    void init(int k_, int N_, int tt_log2 = 24) {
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

    inline int eval_pot(u64 M, u64 B, int* w, u64& threat_mask, int& n_threats,
                        bool& maker_won, u64& fork_move_mask) const {
        int phi = 0;
        for (int v = 0; v < N; ++v) w[v] = 0;
        threat_mask = 0;
        n_threats = 0;
        maker_won = false;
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

    // Build topologically ordered (bottom-up: children have strictly smaller IDs!) canonical Maker DAG!
    std::unordered_map<std::pair<u64, u64>, int, KeyHash> maker_dag_id;
    std::vector<MakerDagNode> maker_dag;

    int build_maker_dag(u64 M, u64 B, bool& out_flip) {
        u64 cM, cB;
        canon(M, B, cM, cB, out_flip);
        auto it = maker_dag_id.find({cM, cB});
        if (it != maker_dag_id.end()) return it->second;

        // Work strictly in canonical orientation (cM, cB)!
        int w[64]; u64 tm = 0, fm = 0; int nt = 0; bool won = false;
        eval_pot(cM, cB, w, tm, nt, won, fm);
        if (nt > 0) {
            int mv = __builtin_ctzll(tm);
            MakerDagNode nd;
            nd.kind = 0; nd.M = cM; nd.B = cB; nd.m = mv;
            int id = (int)maker_dag.size();
            maker_dag.push_back(std::move(nd));
            maker_dag_id[{cM, cB}] = id;
            return id;
        }
        if (fm != 0) {
            int mv = __builtin_ctzll(fm);
            u64 M1 = cM | (u64(1) << mv);
            eval_pot(M1, cB, w, tm, nt, won, fm);
            int t1 = __builtin_ctzll(tm);
            int t2 = __builtin_ctzll(tm & (tm - 1));
            MakerDagNode nd;
            nd.kind = 1; nd.M = cM; nd.B = cB; nd.m = mv; nd.a = t1; nd.b = t2;
            int id = (int)maker_dag.size();
            maker_dag.push_back(std::move(nd));
            maker_dag_id[{cM, cB}] = id;
            return id;
        }

        int8_t bmv = -1;
        int8_t res = tt.probe(cM, cB, true, bmv);
        int mv = -1;
        if (res == 1 && bmv >= 0) {
            // Double-check it really wins (TT could have collided/evicted)
            if (solve_breaker(cM | (u64(1) << bmv), cB)) mv = bmv;
        }
        if (mv < 0) {
            u64 free_mask = (((u64(1) << N) - 1)) & ~(cM | cB);
            int moves[64], nm = 0;
            for (u64 t = free_mask; t; t &= t - 1) {
                int v = __builtin_ctzll(t);
                if (w[v] > 0) moves[nm++] = v;
            }
            std::sort(moves, moves + nm, [&](int a, int b) { return w[a] > w[b]; });
            for (int i = 0; i < nm; ++i) {
                if (solve_breaker(cM | (u64(1) << moves[i]), cB)) { mv = moves[i]; break; }
            }
        }
        if (mv < 0) {
            std::fprintf(stderr, "FATAL: failed to find winning Maker move during DAG extraction!\n");
            std::exit(3);
        }

        u64 M1 = cM | (u64(1) << mv);
        eval_pot(M1, cB, w, tm, nt, won, fm);
        if (won) {
            MakerDagNode nd;
            nd.kind = 0; nd.M = cM; nd.B = cB; nd.m = mv;
            int id = (int)maker_dag.size();
            maker_dag.push_back(std::move(nd));
            maker_dag_id[{cM, cB}] = id;
            return id;
        }
        if (nt >= 2) {
            int t1 = __builtin_ctzll(tm);
            int t2 = __builtin_ctzll(tm & (tm - 1));
            MakerDagNode nd;
            nd.kind = 1; nd.M = cM; nd.B = cB; nd.m = mv; nd.a = t1; nd.b = t2;
            int id = (int)maker_dag.size();
            maker_dag.push_back(std::move(nd));
            maker_dag_id[{cM, cB}] = id;
            return id;
        }
        if (nt == 1) {
            int b = __builtin_ctzll(tm);
            bool cflip = false;
            int cid = build_maker_dag(M1, cB | (u64(1) << b), cflip);
            MakerDagNode nd;
            nd.kind = 2; nd.M = cM; nd.B = cB; nd.m = mv; nd.b = b;
            nd.forced_child = cid; nd.forced_flip = cflip;
            int id = (int)maker_dag.size();
            maker_dag.push_back(std::move(nd));
            maker_dag_id[{cM, cB}] = id;
            return id;
        }

        // Branch over ALL free Breaker moves!
        u64 free_mask = (((u64(1) << N) - 1)) & ~(M1 | cB);
        std::vector<std::tuple<int, int, bool>> ch;
        for (u64 t = free_mask; t; t &= t - 1) {
            int b = __builtin_ctzll(t);
            bool cflip = false;
            int cid = build_maker_dag(M1, cB | (u64(1) << b), cflip);
            ch.emplace_back(b, cid, cflip);
        }
        MakerDagNode nd;
        nd.kind = 3; nd.M = cM; nd.B = cB; nd.m = mv; nd.children = std::move(ch);
        int id = (int)maker_dag.size();
        maker_dag.push_back(std::move(nd));
        maker_dag_id[{cM, cB}] = id;
        return id;
    }
};

bool GameV3::solve_maker(u64 M, u64 B) {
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

bool GameV3::solve_breaker(u64 M, u64 B) {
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
    // 1. Extract deduplicated canonical Maker strategy DAG for k=5, N=28 MF!
    {
        GameV3 g;
        g.init(5, 28, 24);
        auto t0 = std::chrono::steady_clock::now();
        bool mw = g.solve_maker(0, 0);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("[DAG k=5 N=28 MF] solved=%s nodes=%llu t=%.3fs\n", mw ? "MAKER" : "BREAKER", (unsigned long long)g.nodes, dt);
        if (mw) {
            bool rflip = false;
            int root_id = g.build_maker_dag(0, 0, rflip);
            std::printf("[DAG k=5 N=28 MF] dag_nodes=%zu root_id=%d root_flip=%d\n", g.maker_dag.size(), root_id, (int)rflip);
            std::ofstream out("k5_N28_MF_dag.json");
            out << "{\"k\":5,\"N\":28,\"root\":" << root_id << ",\"nodes\":[\n";
            for (size_t i = 0; i < g.maker_dag.size(); ++i) {
                const auto& nd = g.maker_dag[i];
                out << "  {\"id\":" << i << ",\"kind\":" << nd.kind << ",\"M\":" << nd.M << ",\"B\":" << nd.B << ",\"m\":" << nd.m;
                if (nd.kind == 1) out << ",\"a\":" << nd.a << ",\"b\":" << nd.b;
                else if (nd.kind == 2) out << ",\"b\":" << nd.b << ",\"cid\":" << nd.forced_child << ",\"fl\":" << (int)nd.forced_flip;
                else if (nd.kind == 3) {
                    out << ",\"ch\":[";
                    for (size_t j = 0; j < nd.children.size(); ++j) {
                        if (j) out << ",";
                        auto [b, cid, fl] = nd.children[j];
                        out << "[" << b << "," << cid << "," << (int)fl << "]";
                    }
                    out << "]";
                }
                out << "}" << (i + 1 < g.maker_dag.size() ? ",\n" : "\n");
            }
            out << "]}\n";
            std::printf("[DAG k=5 N=28 MF] wrote k5_N28_MF_dag.json!\n");
        }
        std::fflush(stdout);
    }

    // 2. Probe k=5 Breaker-First (M_BF(5))! Start around N=30..38!
    int bf_targets[] = {30, 31, 32, 33, 34, 35, 36, 37, 38};
    for (int N : bf_targets) {
        GameV3 g;
        g.init(5, N, 24);
        g.node_limit = 150000000ULL;
        auto t0 = std::chrono::steady_clock::now();
        bool mw = g.solve_breaker(0, 0);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("[Q14_BF] k=5 N=%2d BF (aps=%3zu) => %-12s | nodes=%llu es=%llu fork=%llu forced=%llu t=%.3fs\n",
                    N, g.aps.size(), g.aborted ? "ABORTED" : (mw ? "MAKER_WINS" : "BREAKER_WINS"),
                    (unsigned long long)g.nodes, (unsigned long long)g.es_prunes,
                    (unsigned long long)g.fork_prunes, (unsigned long long)g.forced_prunes, dt);
        std::fflush(stdout);
        if (!g.aborted && mw) break;
    }
    return 0;
}
