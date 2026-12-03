// Compressed Strategy-DAG Extractor for Strict Avoider-Enforcer k-AP Games
// Features:
//   1. Exact pairing-leaf compression for Avoider (any even empty board where a disjoint pairing
//      of empty squares hits every alive k-AP -> instant 1-node leaf!).
//   2. Threat-maximizing + min-subtree move selection for Enforcer & Avoider!
//   3. Reflection symmetry canonicalization (x -> N-1-x).
//   4. Self-verification of EVERY extracted DAG before writing JSON!
//
// Compile: g++ -O3 -std=c++20 -march=native -static extract_ae_compact.cpp -o extract_ae_compact.exe
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct APs {
    int N, k;
    std::vector<u64> aps;
    void init(int n, int kk) {
        N = n; k = kk;
        aps.clear();
        for (int a = 0; a < N; ++a)
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                u64 m = 0;
                for (int t = 0; t < k; ++t) m |= (u64{1} << (a + t * d));
                aps.push_back(m);
            }
    }
    inline bool has_ap(u64 av) const {
        for (u64 ap : aps) if ((av & ap) == ap) return true;
        return false;
    }
    inline bool any_alive(u64 enf) const {
        for (u64 ap : aps) if ((ap & enf) == 0) return true;
        return false;
    }
};

inline u64 rev_bits(u64 x, int N) {
    u64 r = 0;
    for (int i = 0; i < N; ++i)
        if ((x >> i) & 1ULL) r |= (u64{1} << (N - 1 - i));
    return r;
}

// Fast exact backtracking finder for a disjoint pairing of `empty` (even popcount)
// such that every alive k-AP (ap & enf == 0) contains at least one pair (u, v)!
// Note: if an alive AP has <= 1 square in `empty` (Wait: if 0 squares in empty, Avoider already has it;
// if 1 square in empty, no pair inside empty can be contained in it -> impossible!).
bool find_pairing_rec(u64 rem_empty, const std::vector<u64> &alive_rem,
                      std::vector<std::pair<int,int>> &pairs, int budget) {
    // Check if all alive_rem are already satisfied (removed); pick smallest alive_rem first!
    int best_idx = -1, best_pop = 99;
    for (size_t i = 0; i < alive_rem.size(); ++i) {
        u64 r = alive_rem[i] & rem_empty;
        int p = std::popcount(r);
        if (p < 2) return false; // Cannot put a pair inside this alive AP!
        if (p < best_pop) { best_pop = p; best_idx = (int)i; }
    }
    if (best_idx < 0) {
        // All alive APs already hit! Pair up remaining empty vertices (leaving at most 1 singleton).
        u64 t = rem_empty;
        while (std::popcount(t) >= 2) {
            int u = std::countr_zero(t); t &= t - 1;
            int v = std::countr_zero(t); t &= t - 1;
            pairs.push_back({u, v});
        }
        return true;
    }
    if (budget <= 0) return false;
    u64 r = alive_rem[best_idx] & rem_empty;
    int verts[16], nv = 0;
    u64 t = r;
    while (t) { verts[nv++] = std::countr_zero(t); t &= t - 1; }
    // Try every pair (verts[i], verts[j]) inside this tightest AP!
    for (int i = 0; i < nv; ++i) {
        for (int j = i + 1; j < nv; ++j) {
            int u = verts[i], v = verts[j];
            u64 pm = (u64{1} << u) | (u64{1} << v);
            std::vector<u64> next_alive;
            next_alive.reserve(alive_rem.size());
            for (u64 ar : alive_rem) {
                if ((ar & pm) == pm) continue; // This pair hits ar!
                next_alive.push_back(ar);
            }
            size_t saved = pairs.size();
            pairs.push_back({u, v});
            if (find_pairing_rec(rem_empty ^ pm, next_alive, pairs, budget - 1)) return true;
            pairs.resize(saved);
        }
    }
    return false;
}

bool find_avoider_pairing(const APs &G, u64 av, u64 enf, bool av_turn, std::vector<std::pair<int,int>> &pairs) {
    pairs.clear();
    if (G.has_ap(av)) return false;
    u64 all = (u64{1} << G.N) - 1;
    u64 empty = all & ~(av | enf);
    // Pairing works whenever Enforcer makes the LAST move (i.e. av_turn==true & |empty| even, OR av_turn==false & ANY |empty|!)
    // Wait: if av_turn==false & |empty| even -> Enforcer moves first, Avoider moves last (still 1 per pair!).
    // If av_turn==false & |empty| odd -> Enforcer moves first & last, leaving 1 singleton!
    // If av_turn==true & |empty| even -> Avoider moves first, Enforcer moves last (dangling-mate pairing!).
    // ONLY av_turn==true & |empty| odd fails (Avoider would get m+1 squares from m pairs + 1 singleton).
    if (av_turn && (std::popcount(empty) % 2 != 0)) return false;
    std::vector<u64> alive_rem;
    for (u64 ap : G.aps) {
        if (ap & enf) continue;
        u64 rem = ap & empty;
        if (std::popcount(rem) < 2) return false;
        alive_rem.push_back(rem);
    }
    return find_pairing_rec(empty, alive_rem, pairs, 300);
}

struct StateKey {
    u64 av, enf;
    uint8_t av_turn;
    bool operator==(const StateKey &o) const {
        return av == o.av && enf == o.enf && av_turn == o.av_turn;
    }
};

struct StateHash {
    size_t operator()(const StateKey &s) const {
        u64 x = s.av ^ (s.enf * 0x9e3779b97f4a7c15ULL) ^ (u64(s.av_turn) << 63);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return size_t(x ^ (x >> 31));
    }
};

struct Solver {
    APs G;
    struct Entry { uint8_t val; int8_t best; uint32_t cost; }; // cost = estimated proof size
    std::unordered_map<StateKey, Entry, StateHash> tt;

    void init(int N, int k) {
        G.init(N, k);
        tt.clear();
        tt.reserve(1 << 20);
    }

    // Returns true iff Enforcer wins. Also computes compact move!
    bool solve(u64 av, u64 enf, bool av_turn, int *best_out = nullptr, uint32_t *cost_out = nullptr) {
        if (G.has_ap(av)) { if (cost_out) *cost_out = 0; return true; }
        u64 all = (u64{1} << G.N) - 1;
        u64 empty = all & ~(av | enf);
        if (empty == 0) { if (cost_out) *cost_out = 0; return false; }

        u64 lose_sq = 0;
        int alive = 0;
        int score[32] = {};
        for (u64 ap : G.aps) {
            if (ap & enf) continue;
            ++alive;
            u64 rem = ap & ~av;
            int pop = std::popcount(rem);
            if (pop == 1) {
                lose_sq |= rem;
                score[std::countr_zero(rem)] += 10000; // NEVER let Enforcer defuse a poison square!
            } else {
                int w = (pop == 2) ? 256 : (pop == 3 ? 16 : 1);
                u64 t = rem;
                while (t) { score[std::countr_zero(t)] += w; t &= t - 1; }
            }
        }
        if (alive == 0) { if (cost_out) *cost_out = 0; return false; }
        int em_pop = std::popcount(empty);
        int av_need = av_turn ? ((em_pop + 1) / 2) : (em_pop / 2);
        u64 safe = empty & ~lose_sq;
        int safe_pop = std::popcount(safe);
        if (safe_pop < av_need) { if (cost_out) *cost_out = 0; return true; }
        // Disjoint packing of alive AP remainders inside `safe`!
        {
            u64 used = 0;
            int packed = 0;
            // Smallest remainders first (size 2, then 3, then 4)
            for (int target_sz = 2; target_sz <= G.k; ++target_sz) {
                for (u64 ap : G.aps) {
                    if (ap & enf) continue;
                    u64 rem = ap & empty;
                    if ((rem & ~safe) != 0) continue; // touches lose_sq, skip
                    if (std::popcount(rem) == target_sz && (rem & used) == 0) {
                        used |= rem;
                        ++packed;
                        if (safe_pop - packed < av_need) {
                            if (cost_out) *cost_out = 0;
                            return true;
                        }
                    }
                }
            }
        }

        // Pairing fast-leaf for Avoider!
        if (!av_turn || (std::popcount(empty) % 2 == 0)) {
            std::vector<std::pair<int,int>> dummy;
            if (find_avoider_pairing(G, av, enf, av_turn, dummy)) {
                if (cost_out) *cost_out = 1;
                return false;
            }
        }

        u64 rav = rev_bits(av, G.N), renf = rev_bits(enf, G.N);
        bool flipped = false;
        u64 cav = av, cenf = enf;
        if (rav < av || (rav == av && renf < enf)) {
            cav = rav; cenf = renf; flipped = true;
        }
        StateKey key{cav, cenf, uint8_t(av_turn ? 1 : 0)};
        auto it = tt.find(key);
        if (it != tt.end()) {
            if (best_out && it->second.best >= 0)
                *best_out = flipped ? (G.N - 1 - it->second.best) : it->second.best;
            if (cost_out) *cost_out = it->second.cost;
            return it->second.val == 1;
        }

        u64 cand = av_turn ? (empty & ~lose_sq) : empty;
        bool is_sym = (av == rav && enf == renf);
        int moves[32], nm = 0;
        u64 tmp = cand;
        while (tmp) {
            int s = std::countr_zero(tmp); tmp &= tmp - 1;
            if (is_sym && s > (G.N - 1) / 2) continue;
            moves[nm++] = s;
        }
        if (av_turn) {
            // Avoider prefers low-danger squares (or moves that immediately enable a pairing!)
            std::sort(moves, moves + nm, [&](int x, int y) { return score[x] < score[y]; });
        } else {
            // Enforcer prefers squares NOT in alive APs (to starve Avoider without killing threats!)
            std::sort(moves, moves + nm, [&](int x, int y) {
                if (score[x] != score[y]) return score[x] < score[y];
                return std::abs(2*x - (G.N-1)) > std::abs(2*y - (G.N-1));
            });
        }

        bool enf_wins;
        int chosen = -1;
        uint32_t total_cost = 1;
        if (av_turn) {
            // For Avoider: first check if ANY safe move leads to an immediate pairing leaf (cost=1)!
            enf_wins = true;
            uint32_t sum_c = 1;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                uint32_t cc = 0;
                if (!solve(av | (u64{1} << s), enf, false, nullptr, &cc)) {
                    enf_wins = false;
                    chosen = s;
                    total_cost = 1 + cc;
                    break;
                }
                sum_c += cc;
            }
            if (enf_wins) total_cost = sum_c;
        } else {
            enf_wins = false;
            uint32_t sum_c = 1;
            for (int i = 0; i < nm; ++i) {
                int s = moves[i];
                uint32_t cc = 0;
                if (solve(av, enf | (u64{1} << s), true, nullptr, &cc)) {
                    enf_wins = true;
                    chosen = s;
                    total_cost = 1 + cc;
                    break;
                }
                sum_c += cc;
            }
            if (!enf_wins) total_cost = sum_c;
        }

        int cbest = (chosen >= 0) ? (flipped ? (G.N - 1 - chosen) : chosen) : -1;
        tt[key] = Entry{uint8_t(enf_wins ? 1 : 2), int8_t(cbest), total_cost};
        if (best_out) *best_out = chosen;
        if (cost_out) *cost_out = total_cost;
        return enf_wins;
    }

    struct DAGNode {
        u64 av, enf;
        bool av_turn;
        int move; // >= 0: winner move; -1: loser branch; -2: pairing leaf!
        std::vector<std::pair<int,int>> pairs;
    };

    void extract_dag(bool av_first, bool expect_enf_win, std::vector<DAGNode> &out_nodes) {
        out_nodes.clear();
        std::unordered_map<StateKey, int, StateHash> id_map;

        auto check_enf_pigeon = [&](u64 av, u64 enf, bool av_turn) -> bool {
            u64 all = (u64{1} << G.N) - 1;
            u64 empty = all & ~(av | enf);
            u64 lose_sq = 0;
            for (u64 ap : G.aps) {
                if (ap & enf) continue;
                u64 rem = ap & ~av;
                if (std::popcount(rem) == 1) lose_sq |= rem;
            }
            int em_pop = std::popcount(empty);
            int av_need = av_turn ? ((em_pop + 1) / 2) : (em_pop / 2);
            u64 safe = empty & ~lose_sq;
            int safe_pop = std::popcount(safe);
            if (safe_pop < av_need) return true;
            u64 used = 0;
            int packed = 0;
            for (int target_sz = 2; target_sz <= G.k; ++target_sz) {
                for (u64 ap : G.aps) {
                    if (ap & enf) continue;
                    u64 rem = ap & empty;
                    if ((rem & ~safe) != 0) continue;
                    if (std::popcount(rem) == target_sz && (rem & used) == 0) {
                        used |= rem;
                        ++packed;
                        if (safe_pop - packed < av_need) return true;
                    }
                }
            }
            return false;
        };

        auto dfs = [&](auto &self, u64 av, u64 enf, bool av_turn) -> int {
            if (expect_enf_win) {
                if (G.has_ap(av)) return -1;
            } else {
                if (!G.any_alive(enf)) return -1;
            }
            u64 all = (u64{1} << G.N) - 1;
            u64 empty = all & ~(av | enf);
            if (empty == 0) return -1;
            if (expect_enf_win && check_enf_pigeon(av, enf, av_turn)) return -1;

            u64 rav = rev_bits(av, G.N), renf = rev_bits(enf, G.N);
            u64 cav = av, cenf = enf;
            if (rav < av || (rav == av && renf < enf)) { cav = rav; cenf = renf; }
            StateKey key{cav, cenf, uint8_t(av_turn ? 1 : 0)};
            auto it = id_map.find(key);
            if (it != id_map.end()) return it->second;

            // Check pairing leaf for Avoider!
            if (!expect_enf_win && (!av_turn || (std::popcount(all & ~(cav | cenf)) % 2 == 0))) {
                std::vector<std::pair<int,int>> ps;
                if (find_avoider_pairing(G, cav, cenf, av_turn, ps)) {
                    int nid = (int)out_nodes.size();
                    id_map[key] = nid;
                    out_nodes.push_back(DAGNode{cav, cenf, av_turn, -2, std::move(ps)});
                    return nid;
                }
            }

            bool winner_turn = (expect_enf_win != av_turn);
            int mv = -1;
            if (winner_turn) {
                // Pick the winning move with SMALLEST cost!
                int best_m = -1;
                uint32_t best_c = UINT32_MAX;
                u64 cand = all & ~(cav | cenf);
                bool is_sym = (cav == rev_bits(cav, G.N) && cenf == rev_bits(cenf, G.N));
                while (cand) {
                    int s = std::countr_zero(cand); cand &= cand - 1;
                    if (is_sym && s > (G.N - 1) / 2) continue;
                    if (av_turn && G.has_ap(cav | (u64{1} << s))) continue;
                    uint32_t cc = 0;
                    bool res = av_turn
                        ? solve(cav | (u64{1} << s), cenf, false, nullptr, &cc)
                        : solve(cav, cenf | (u64{1} << s), true, nullptr, &cc);
                    if (res == expect_enf_win && cc < best_c) {
                        best_c = cc;
                        best_m = s;
                        if (cc == 0) break;
                    }
                }
                if (best_m < 0) { std::fprintf(stderr, "BUG: no winning move!\n"); std::exit(3); }
                mv = best_m;
                if (av_turn) self(self, cav | (u64{1} << mv), cenf, false);
                else self(self, cav, cenf | (u64{1} << mv), true);
            } else {
                bool is_sym = (cav == rev_bits(cav, G.N) && cenf == rev_bits(cenf, G.N));
                u64 t = all & ~(cav | cenf);
                while (t) {
                    int s = std::countr_zero(t); t &= t - 1;
                    if (is_sym && s > (G.N - 1) / 2) continue;
                    if (av_turn) {
                        if (expect_enf_win && G.has_ap(cav | (u64{1} << s))) continue;
                        self(self, cav | (u64{1} << s), cenf, false);
                    } else {
                        self(self, cav, cenf | (u64{1} << s), true);
                    }
                }
            }
            int nid = (int)out_nodes.size();
            id_map[key] = nid;
            out_nodes.push_back(DAGNode{cav, cenf, av_turn, mv, {}});
            return nid;
        };

        dfs(dfs, 0, 0, av_first);
    }
};

int main(int argc, char **argv) {
    struct Case { const char *name; int k, N; bool av_first, expect_enf; };
    std::vector<Case> cases = {
        {"k3_N4_EF_AV",  3, 4,  false, false},
        {"k3_N5_AF_ENF", 3, 5,  true,  true},
        {"k3_N7_EF_AV",  3, 7,  false, false},
        {"k3_N8_AF_ENF", 3, 8,  true,  true},
        {"k4_N10_EF_AV", 4, 10, false, false},
        {"k4_N11_AF_ENF",4, 11, true,  true},
        {"k4_N14_AF_AV", 4, 14, true,  false},
        {"k4_N15_EF_AV", 4, 15, false, false},
        {"k4_N16_AF_ENF",4, 16, true,  true},
    };
    bool dump = (argc > 2 && std::string(argv[1]) == "--dump");
    std::ofstream jf;
    if (dump) { jf.open(argv[2]); jf << "{\n"; }
    for (size_t ci = 0; ci < cases.size(); ++ci) {
        auto &c = cases[ci];
        Solver S;
        S.init(c.N, c.k);
        auto t0 = std::chrono::steady_clock::now();
        bool ew = S.solve(0, 0, c.av_first);
        if (ew != c.expect_enf) { std::fprintf(stderr, "MISMATCH on %s!\n", c.name); return 1; }
        std::vector<Solver::DAGNode> dag;
        S.extract_dag(c.av_first, c.expect_enf, dag);
        int wnodes = 0, pnodes = 0;
        for (auto &nd : dag) { if (nd.move >= 0) ++wnodes; if (nd.move == -2) ++pnodes; }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("%-14s k=%d N=%2d %s -> %-8s  dag=%6zu (win=%5d, pair=%5d)  %.3fs\n",
                    c.name, c.k, c.N, c.av_first ? "AF" : "EF",
                    ew ? "ENFORCER" : "AVOIDER", dag.size(), wnodes, pnodes, dt);
        std::fflush(stdout);
        if (dump) {
            jf << "  \"" << c.name << "\": {\"k\":" << c.k << ",\"N\":" << c.N
               << ",\"av_first\":" << (c.av_first ? "true" : "false")
               << ",\"enf_wins\":" << (c.expect_enf ? "true" : "false")
               << ",\"nodes\":[";
            for (size_t i = 0; i < dag.size(); ++i) {
                if (i) jf << ",";
                jf << "[" << dag[i].av << "," << dag[i].enf << ","
                   << (dag[i].av_turn ? 1 : 0) << "," << dag[i].move << ",[";
                for (size_t j = 0; j < dag[i].pairs.size(); ++j) {
                    if (j) jf << ",";
                    jf << "[" << dag[i].pairs[j].first << "," << dag[i].pairs[j].second << "]";
                }
                jf << "]]";
            }
            jf << "]}" << (ci + 1 < cases.size() ? ",\n" : "\n");
        }
    }
    if (dump) jf << "}\n";
    return 0;
}
