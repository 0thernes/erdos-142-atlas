// Extract minimal canonical deduplicated Breaker winning strategy DAG for k=5, N=27 MF!
// Every Breaker node picks ONE winning move `b`; every Maker node branches ONLY over moves
// with `Phi(M,B) + w[m] >= 32` (all other moves immediately satisfy Erdos-Selfridge Phi < 32!).
//
// Compile: g++ -O3 -std=c++20 -march=native -static mb_k5_n27_dag.cpp -o mb_k5_n27_dag.exe
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <tuple>
#include <unordered_map>
#include <vector>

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
    struct Entry { u64 M, B; int8_t val, best_move; };
    std::vector<Entry> tab;
    u64 mask = 0;
    void init(int log2_sz) {
        u64 cap = u64(1) << log2_sz;
        tab.assign(cap, Entry{0, 0, 0, -1});
        mask = cap - 1;
    }
    static inline u64 hash(u64 M, u64 B, bool mt) {
        u64 h = M * 0x9e3779b97f4a7c15ULL ^ (B * 0xbf58476d1ce4e5b9ULL) ^ (mt ? 0x517cc1b727220a95ULL : 0ULL);
        h ^= h >> 30; h *= 0x94d049bb133111ebULL; return h ^ (h >> 31);
    }
    inline int8_t probe(u64 M, u64 B, bool mt, int8_t& mv_out) const {
        u64 idx = hash(M, B, mt) & mask;
        u64 tagB = B | (mt ? (u64(1) << 63) : 0ULL);
        for (int p = 0; p < 4; ++p) {
            const auto& e = tab[(idx + p) & mask];
            if (e.val == 0) return 0;
            if (e.M == M && e.B == tagB) { mv_out = e.best_move; return e.val; }
        }
        return 0;
    }
    inline void store(u64 M, u64 B, bool mt, int8_t val, int8_t best_mv) {
        u64 idx = hash(M, B, mt) & mask;
        u64 tagB = B | (mt ? (u64(1) << 63) : 0ULL);
        for (int p = 0; p < 4; ++p) {
            auto& e = tab[(idx + p) & mask];
            if (e.val == 0 || (e.M == M && e.B == tagB)) {
                e.M = M; e.B = tagB; e.val = val; e.best_move = best_mv; return;
            }
        }
        tab[idx] = Entry{M, tagB, val, best_mv};
    }
};

// Breaker DAG on Maker-to-move states (cM, cB)!
// Each node at Maker-to-move (M, B) lists, for EVERY Maker move m with Phi(M|{m}, B) >= 32:
//   (m, b, cid, flip) where Breaker replies `b` and lands in canonical Maker-to-move node `cid`
//   (or `cid = -1` if Phi(M|{m}, B|{b}) + max_w < 32, i.e., immediate ES leaf on Maker's next turn!).
struct BreakerDagNode {
    u64 M, B;
    // (maker_move, breaker_reply, child_id_or_neg1_if_ES, child_flipped)
    std::vector<std::tuple<int, int, int, bool>> edges;
};

struct Solver27 {
    int k = 5, N = 27, two_k = 32;
    std::vector<u64> aps;
    FlatTT tt;
    u64 nodes = 0;

    inline u64 rev_bits(u64 x) const {
        u64 r = 0;
        while (x) { int v = __builtin_ctzll(x); x &= x - 1; r |= (u64(1) << (N - 1 - v)); }
        return r;
    }
    inline void canon(u64 M, u64 B, u64& cM, u64& cB, bool& flipped) const {
        u64 rM = rev_bits(M), rB = rev_bits(B);
        if (rM < M || (rM == M && rB < B)) { cM = rM; cB = rB; flipped = true; }
        else { cM = M; cB = B; flipped = false; }
    }

    void init(int N_) {
        N = N_;
        aps.clear();
        for (int a = 0; a < N; ++a)
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                u64 mask = 0;
                for (int j = 0; j < k; ++j) mask |= (u64(1) << (a + j * d));
                aps.push_back(mask);
            }
        tt.init(24);
        nodes = 0;
    }

    inline int eval_pot(u64 M, u64 B, int* w, u64& tm, int& nt, bool& won, u64& fm) const {
        int phi = 0;
        for (int v = 0; v < N; ++v) w[v] = 0;
        tm = 0; nt = 0; won = false; fm = 0;
        u64 partner[64] = {};
        for (u64 A : aps) {
            if (A & B) continue;
            int cnt = __builtin_popcountll(A & M);
            if (cnt == k) { won = true; return two_k; }
            int wt = 1 << cnt;
            phi += wt;
            u64 rem = A & ~M;
            if (cnt == k - 1) {
                if ((tm & rem) == 0) ++nt;
                tm |= rem;
            } else if (cnt == k - 2) {
                int u = __builtin_ctzll(rem), v = __builtin_ctzll(rem & (rem - 1));
                u64 bu = u64(1) << u, bv = u64(1) << v;
                if (partner[u] && (partner[u] & ~bv)) fm |= bu;
                partner[u] |= bv;
                if (partner[v] && (partner[v] & ~bu)) fm |= bv;
                partner[v] |= bu;
            }
            while (rem) { int v = __builtin_ctzll(rem); rem &= rem - 1; w[v] += wt; }
        }
        return phi;
    }

    bool solve_maker(u64 M, u64 B) {
        ++nodes;
        u64 cM, cB; bool fl; canon(M, B, cM, cB, fl);
        int8_t bmv = -1;
        int8_t c = tt.probe(cM, cB, true, bmv);
        if (c != 0) return c > 0;
        int w[64]; u64 tm, fm; int nt; bool won;
        int phi = eval_pot(M, B, w, tm, nt, won, fm);
        if (won || nt > 0 || fm != 0) { tt.store(cM, cB, true, 1, -1); return true; }
        u64 free_m = ((u64(1) << N) - 1) & ~(M | B);
        if (!free_m) { tt.store(cM, cB, true, -1, -1); return false; }
        int max_w = 0, moves[64], nm = 0;
        for (u64 t = free_m; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            if (w[v] > 0) { moves[nm++] = v; if (w[v] > max_w) max_w = w[v]; }
        }
        if (phi + max_w < two_k) { tt.store(cM, cB, true, -1, -1); return false; }
        std::sort(moves, moves + nm, [&](int a, int b) { return w[a] > w[b]; });
        bool sym_root = (M == 0 && B == 0);
        for (int i = 0; i < nm; ++i) {
            int v = moves[i];
            if (sym_root && v > (N - 1) / 2) continue;
            if (phi + w[v] < two_k) continue;
            if (solve_breaker(M | (u64(1) << v), B)) {
                tt.store(cM, cB, true, 1, (int8_t)(fl ? (N - 1 - v) : v));
                return true;
            }
        }
        tt.store(cM, cB, true, -1, -1);
        return false;
    }

    bool solve_breaker(u64 M, u64 B) {
        ++nodes;
        u64 cM, cB; bool fl; canon(M, B, cM, cB, fl);
        int8_t bmv = -1;
        int8_t c = tt.probe(cM, cB, false, bmv);
        if (c != 0) return c > 0;
        int w[64]; u64 tm, fm; int nt; bool won;
        int phi = eval_pot(M, B, w, tm, nt, won, fm);
        if (won) { tt.store(cM, cB, false, 1, -1); return true; }
        if (phi < two_k) { tt.store(cM, cB, false, -1, -1); return false; }
        if (nt >= 2) { tt.store(cM, cB, false, 1, -1); return true; }
        u64 free_m = ((u64(1) << N) - 1) & ~(M | B);
        if (!free_m) { tt.store(cM, cB, false, -1, -1); return false; }
        if (nt == 1) {
            int v = __builtin_ctzll(tm);
            bool r = solve_maker(M, B | (u64(1) << v));
            tt.store(cM, cB, false, r ? 1 : -1, (int8_t)(fl ? (N - 1 - v) : v));
            return r;
        }
        int moves[64], nm = 0;
        for (u64 t = free_m; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            if (w[v] > 0) moves[nm++] = v;
        }
        std::sort(moves, moves + nm, [&](int a, int b) { return w[a] > w[b]; });
        for (int i = 0; i < nm; ++i) {
            int v = moves[i];
            if (!solve_maker(M, B | (u64(1) << v))) {
                tt.store(cM, cB, false, -1, (int8_t)(fl ? (N - 1 - v) : v));
                return false;
            }
        }
        tt.store(cM, cB, false, 1, -1);
        return true;
    }

    std::unordered_map<std::pair<u64, u64>, int, KeyHash> bdag_id;
    std::vector<BreakerDagNode> bdag;

    // Returns -1 if Maker-to-move (M, B) is an immediate ES leaf (Phi + max_w < 32)!
    int build_breaker_dag(u64 M, u64 B, bool& out_flip) {
        u64 cM, cB; canon(M, B, cM, cB, out_flip);
        auto it = bdag_id.find({cM, cB});
        if (it != bdag_id.end()) return it->second;

        int w[64]; u64 tm, fm; int nt; bool won;
        int phi = eval_pot(cM, cB, w, tm, nt, won, fm);
        u64 free_m = ((u64(1) << N) - 1) & ~(cM | cB);
        int max_w = 0;
        for (u64 t = free_m; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            if (w[v] > max_w) max_w = w[v];
        }
        if (phi + max_w < two_k) {
            bdag_id[{cM, cB}] = -1;
            return -1;
        }

        std::vector<std::tuple<int, int, int, bool>> edges;
        for (u64 t = free_m; t; t &= t - 1) {
            int m = __builtin_ctzll(t);
            if (phi + w[m] < two_k) continue; // ES leaf directly on Breaker's turn!
            u64 M1 = cM | (u64(1) << m);
            // Find winning Breaker reply `b`!
            int w1[64]; u64 tm1, fm1; int nt1; bool won1;
            int phi1 = eval_pot(M1, cB, w1, tm1, nt1, won1, fm1);
            if (phi1 < two_k) continue; // safety check
            int b = -1;
            if (nt1 == 1) {
                b = __builtin_ctzll(tm1);
            } else {
                u64 cM1, cB1; bool fl1; canon(M1, cB, cM1, cB1, fl1);
                int8_t bmv = -1;
                if (tt.probe(cM1, cB1, false, bmv) == -1 && bmv >= 0) {
                    int cand = fl1 ? (N - 1 - bmv) : bmv;
                    if (((M1 | cB) & (u64(1) << cand)) == 0 && !solve_maker(M1, cB | (u64(1) << cand)))
                        b = cand;
                }
                if (b < 0) {
                    u64 fm_b = ((u64(1) << N) - 1) & ~(M1 | cB);
                    int bmoves[64], nbm = 0;
                    for (u64 u = fm_b; u; u &= u - 1) {
                        int v = __builtin_ctzll(u);
                        if (w1[v] > 0) bmoves[nbm++] = v;
                    }
                    std::sort(bmoves, bmoves + nbm, [&](int a, int bb) { return w1[a] > w1[bb]; });
                    for (int i = 0; i < nbm; ++i) {
                        if (!solve_maker(M1, cB | (u64(1) << bmoves[i]))) { b = bmoves[i]; break; }
                    }
                }
            }
            if (b < 0) { std::fprintf(stderr, "FATAL: no Breaker reply!\n"); std::exit(4); }
            bool cflip = false;
            int cid = build_breaker_dag(M1, cB | (u64(1) << b), cflip);
            edges.emplace_back(m, b, cid, cflip);
        }

        BreakerDagNode nd;
        nd.M = cM; nd.B = cB; nd.edges = std::move(edges);
        int id = (int)bdag.size();
        bdag.push_back(std::move(nd));
        bdag_id[{cM, cB}] = id;
        return id;
    }
};

int main() {
    for (int N : {24, 25, 26, 27}) {
        Solver27 s;
        s.init(N);
        auto t0 = std::chrono::steady_clock::now();
        bool mw = s.solve_maker(0, 0);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        bool rflip = false;
        int root = -2;
        size_t total_edges = 0;
        if (!mw) {
            root = s.build_breaker_dag(0, 0, rflip);
            for (const auto& nd : s.bdag) total_edges += nd.edges.size();
        }
        std::printf("[BDAG k=5 N=%2d MF] winner=%s search_nodes=%llu bdag_nodes=%zu bdag_edges=%zu root=%d t=%.3fs\n",
                    N, mw ? "MAKER" : "BREAKER", (unsigned long long)s.nodes, s.bdag.size(), total_edges, root, dt);
        std::fflush(stdout);
        if (N == 27 && !mw && s.bdag.size() <= 500000) {
            std::ofstream out("k5_N27_MF_bdag.json");
            out << "{\"k\":5,\"N\":27,\"root\":" << root << ",\"nodes\":[\n";
            for (size_t i = 0; i < s.bdag.size(); ++i) {
                const auto& nd = s.bdag[i];
                out << "  {\"id\":" << i << ",\"M\":" << nd.M << ",\"B\":" << nd.B << ",\"e\":[";
                for (size_t j = 0; j < nd.edges.size(); ++j) {
                    if (j) out << ",";
                    auto [m, b, cid, fl] = nd.edges[j];
                    out << "[" << m << "," << b << "," << cid << "," << (int)fl << "]";
                }
                out << "]}" << (i + 1 < s.bdag.size() ? ",\n" : "\n");
            }
            out << "]}\n";
            std::printf("[BDAG k=5 N=27 MF] wrote k5_N27_MF_bdag.json!\n");
        }
    }
    return 0;
}
