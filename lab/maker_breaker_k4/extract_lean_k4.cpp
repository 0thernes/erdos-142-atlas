// Compact Pairing + Double-Threat + Default-Branch Strategy Extractor for Maker-Breaker 4-AP
// Produces exact Lean 4.35.0 strategy certificates for:
//   - N = 12 Maker-first   (BreakerWins 12 true 0 0)
//   - N = 13 Maker-first   (MakerWins   13 true 0 0)
//   - N = 16 Breaker-first (BreakerWins 16 false 0 0)
//   - N = 17 Breaker-first (MakerWins   17 false 0 0)
//
// Compile: g++ -O3 -std=c++20 -march=native -static extract_lean_k4.cpp -o extract_lean_k4.exe
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct AP4Board {
    int N;
    std::vector<u64> aps;
    void init(int n) {
        N = n;
        aps.clear();
        for (int a = 0; a < N; ++a)
            for (int d = 1; a + 3 * d < N; ++d)
                aps.push_back((u64{1} << a) | (u64{1} << (a + d)) | (u64{1} << (a + 2 * d)) | (u64{1} << (a + 3 * d)));
    }
    bool has_ap(u64 m) const {
        for (u64 ap : aps) if ((m & ap) == ap) return true;
        return false;
    }
    // Exact backtracking pairing finder: finds pairwise-disjoint empty pairs covering all alive 4-APs
    bool find_pairing_rec(const std::vector<u64> &rem_aps, u64 used, std::vector<std::pair<int,int>> &out) const {
        // Find an uncovered AP with fewest available empty squares (MRV heuristic)
        int best_idx = -1, best_cnt = 99;
        u64 best_avail = 0;
        for (int i = 0; i < (int)rem_aps.size(); ++i) {
            u64 ap = rem_aps[i];
            // Check if already covered by an existing pair in out? We filter covered APs before recursing!
            u64 avail = ap & ~used;
            int cnt = std::popcount(avail);
            if (cnt < 2) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_idx = i;
                best_avail = avail;
                if (cnt == 2) break;
            }
        }
        if (best_idx == -1) return true; // All covered!
        // Extract available squares in best_avail
        int sq[4], ns = 0;
        u64 tmp = best_avail;
        while (tmp) { sq[ns++] = std::countr_zero(tmp); tmp &= tmp - 1; }
        for (int i = 0; i < ns; ++i) {
            for (int j = i + 1; j < ns; ++j) {
                u64 pm = (u64{1} << sq[i]) | (u64{1} << sq[j]);
                std::vector<u64> next_aps;
                next_aps.reserve(rem_aps.size());
                for (u64 ap : rem_aps) {
                    if ((ap & pm) != pm) next_aps.push_back(ap);
                }
                out.push_back({sq[i], sq[j]});
                if (find_pairing_rec(next_aps, used | pm, out)) return true;
                out.pop_back();
            }
        }
        return false;
    }

    bool find_pairing(u64 m, u64 b, std::vector<std::pair<int,int>> &out) const {
        out.clear();
        std::vector<u64> alive;
        for (u64 ap : aps) {
            if (ap & b) continue;
            u64 empty_in_ap = ap & ~m;
            if (std::popcount(empty_in_ap) < 2) return false; // Immediate threat -> cannot pair!
            alive.push_back(empty_in_ap);
        }
        if (alive.empty()) return true;
        if (alive.size() > 24) return false; // Keep fast
        return find_pairing_rec(alive, m | b, out);
    }
};

inline u64 rev_bits(u64 x, int N) {
    u64 r = 0;
    for (int i = 0; i < N; ++i) if ((x >> i) & 1ULL) r |= (u64{1} << (N - 1 - i));
    return r;
}
inline u64 splitmix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct TTEntry { u64 m, b; uint8_t val, turn; int8_t best; };

struct ExactGame {
    AP4Board G;
    std::vector<TTEntry> tt;
    u64 tt_mask;
    void init(int N, size_t bits = 22) {
        G.init(N);
        size_t sz = size_t{1} << bits;
        tt.assign(sz, TTEntry{0, 0, 0, 0, -1});
        tt_mask = sz - 1;
    }
    inline u64 hkey(u64 m, u64 b, uint8_t t) const {
        return splitmix64(m ^ splitmix64(b + 0x517cc1b727220a95ULL) ^ ((u64)t * 0x9e3779b97f4a7c15ULL));
    }
    bool solve(u64 m, u64 b, bool maker_turn, int *best_out = nullptr) {
        u64 win_sq = 0, live_sq = 0;
        int alive = 0;
        int score[32] = {};
        u64 all = (u64{1} << G.N) - 1;
        u64 empty = all & ~(m | b);
        for (u64 ap : G.aps) {
            if (ap & b) continue;
            ++alive;
            live_sq |= (ap & empty);
            u64 rem = ap & ~m;
            int pop = std::popcount(rem);
            if (pop == 1) win_sq |= rem;
            else {
                int w = (pop == 2) ? 64 : (pop == 3 ? 8 : 1);
                u64 t = rem;
                while (t) { score[std::countr_zero(t)] += w; t &= t - 1; }
            }
        }
        if (alive == 0) return false;
        if (maker_turn) {
            if (win_sq) { if (best_out) *best_out = std::countr_zero(win_sq); return true; }
        } else {
            int wc = std::popcount(win_sq);
            if (wc >= 2) return true;
            if (wc == 1) {
                int forced = std::countr_zero(win_sq);
                bool r = solve(m, b | (u64{1} << forced), true, nullptr);
                if (best_out && !r) *best_out = forced;
                return r;
            }
        }
        if (!empty) return false;

        u64 rm = rev_bits(m, G.N), rb = rev_bits(b, G.N);
        bool fl = (rm < m || (rm == m && rb < b));
        u64 cm = fl ? rm : m, cb = fl ? rb : b;
        uint8_t tc = maker_turn ? 1 : 0;
        u64 h = hkey(cm, cb, tc);
        size_t idx = h & tt_mask;
        for (int p = 0; p < 8; ++p) {
            const auto &e = tt[(idx + p) & tt_mask];
            if (e.val == 0) break;
            if (e.m == cm && e.b == cb && e.turn == tc) {
                if (best_out && e.best >= 0) *best_out = fl ? (G.N - 1 - e.best) : e.best;
                return e.val == 1;
            }
        }
        u64 cand = live_sq ? live_sq : empty;
        int mv[32], nm = 0;
        u64 tmp = cand;
        while (tmp) { mv[nm++] = std::countr_zero(tmp); tmp &= tmp - 1; }
        int mid2 = G.N - 1;
        std::sort(mv, mv + nm, [&](int x, int y) {
            if (score[x] != score[y]) return score[x] > score[y];
            return std::abs(2 * x - mid2) < std::abs(2 * y - mid2);
        });
        bool ans = !maker_turn;
        int chosen = -1;
        for (int i = 0; i < nm; ++i) {
            int s = mv[i];
            if (maker_turn) {
                if (solve(m | (u64{1} << s), b, false, nullptr)) { ans = true; chosen = s; break; }
            } else {
                if (!solve(m, b | (u64{1} << s), true, nullptr)) { ans = false; chosen = s; break; }
            }
        }
        size_t slot = idx;
        for (int p = 0; p < 8; ++p) {
            size_t q = (idx + p) & tt_mask;
            if (tt[q].val == 0 || (tt[q].m == cm && tt[q].b == cb && tt[q].turn == tc)) { slot = q; break; }
        }
        int cbest = (chosen >= 0) ? (fl ? (G.N - 1 - chosen) : chosen) : -1;
        tt[slot] = TTEntry{cm, cb, uint8_t(ans ? 1 : 2), tc, int8_t(cbest)};
        if (best_out) *best_out = chosen;
        return ans;
    }

    // Collect ALL winning moves for the side to move (so we can pick the one giving the SMALLEST strategy subtree!)
    std::vector<int> all_winning_moves(u64 m, u64 b, bool maker_turn) {
        std::vector<int> res;
        u64 all = (u64{1} << G.N) - 1;
        u64 empty = all & ~(m | b);
        for (int s = 0; s < G.N; ++s) {
            if (!((empty >> s) & 1)) continue;
            if (maker_turn) {
                if (G.has_ap(m | (u64{1} << s)) || solve(m | (u64{1} << s), b, false, nullptr))
                    res.push_back(s);
            } else {
                if (!solve(m, b | (u64{1} << s), true, nullptr))
                    res.push_back(s);
            }
        }
        return res;
    }
};

// ===== MAKER STRATEGY TREE (with .winNow, .doubleThreat, .play, .branch) =====
struct MNode {
    enum Kind { WIN_NOW, DOUBLE_THREAT, PLAY, BRANCH } kind;
    int x = -1, y = -1;
    std::shared_ptr<MNode> next;
    std::vector<std::pair<int, std::shared_ptr<MNode>>> cases;
    std::shared_ptr<MNode> def;
    int nodes = 1;
};

// Check if Maker strategy node S wins from (m, b, maker_turn)
bool verify_mnode(const AP4Board &G, const std::shared_ptr<MNode> &S, u64 m, u64 b, bool maker_turn) {
    if (G.has_ap(m)) return true;
    u64 all = (u64{1} << G.N) - 1;
    u64 empty = all & ~(m | b);
    switch (S->kind) {
        case MNode::WIN_NOW:
            return maker_turn && ((empty >> S->x) & 1) && G.has_ap(m | (u64{1} << S->x));
        case MNode::DOUBLE_THREAT:
            return !maker_turn && S->x != S->y && ((empty >> S->x) & 1) && ((empty >> S->y) & 1) &&
                   G.has_ap(m | (u64{1} << S->x)) && G.has_ap(m | (u64{1} << S->y));
        case MNode::PLAY:
            return maker_turn && ((empty >> S->x) & 1) &&
                   verify_mnode(G, S->next, m | (u64{1} << S->x), b, false);
        case MNode::BRANCH: {
            if (maker_turn) return false;
            for (int mv = 0; mv < G.N; ++mv) {
                if (!((empty >> mv) & 1)) continue;
                std::shared_ptr<MNode> sub = S->def;
                for (auto &kv : S->cases) if (kv.first == mv) { sub = kv.second; break; }
                if (!sub || !verify_mnode(G, sub, m, b | (u64{1} << mv), true)) return false;
            }
            return true;
        }
    }
    return false;
}

std::shared_ptr<MNode> build_mstrat(ExactGame &E, u64 m, u64 b, bool maker_turn, int depth_cap = 20) {
    u64 all = (u64{1} << E.G.N) - 1;
    u64 empty = all & ~(m | b);
    // Check immediate threats
    std::vector<int> wins;
    for (int s = 0; s < E.G.N; ++s)
        if (((empty >> s) & 1) && E.G.has_ap(m | (u64{1} << s))) wins.push_back(s);

    if (maker_turn) {
        if (!wins.empty()) {
            auto n = std::make_shared<MNode>();
            n->kind = MNode::WIN_NOW; n->x = wins[0]; n->nodes = 1;
            return n;
        }
        // Check if any move immediately creates a double threat!
        auto wmoves = E.all_winning_moves(m, b, true);
        int best_mv = -1;
        // Prefer moves creating a double threat, then moves creating a forced single threat (1-branch reply!!)!
        for (int mv : wmoves) {
            u64 m2 = m | (u64{1} << mv);
            u64 e2 = empty & ~(u64{1} << mv);
            int tc = 0;
            for (int s = 0; s < E.G.N; ++s) if (((e2 >> s) & 1) && E.G.has_ap(m2 | (u64{1} << s))) ++tc;
            if (tc >= 2) { best_mv = mv; break; }
        }
        if (best_mv < 0) {
            // Prefer single-threat forcing moves! (Breaker has only 1 legal reply -> huge tree compression!)
            for (int mv : wmoves) {
                u64 m2 = m | (u64{1} << mv);
                u64 e2 = empty & ~(u64{1} << mv);
                int tc = 0;
                for (int s = 0; s < E.G.N; ++s) if (((e2 >> s) & 1) && E.G.has_ap(m2 | (u64{1} << s))) ++tc;
                if (tc == 1) { best_mv = mv; break; }
            }
        }
        if (best_mv < 0) {
            // Otherwise pick the solver's preferred move (center-most winning move)
            int s_best = -1;
            E.solve(m, b, true, &s_best);
            best_mv = s_best;
        }
        auto n = std::make_shared<MNode>();
        n->kind = MNode::PLAY;
        n->x = best_mv;
        n->next = build_mstrat(E, m | (u64{1} << best_mv), b, false, depth_cap - 1);
        n->nodes = 1 + n->next->nodes;
        return n;
    } else {
        if (wins.size() >= 2) {
            auto n = std::make_shared<MNode>();
            n->kind = MNode::DOUBLE_THREAT; n->x = wins[0]; n->y = wins[1]; n->nodes = 1;
            return n;
        }
        if (wins.size() == 1) {
            // Single threat! For ALL Breaker moves != wins[0], Maker wins immediately via WIN_NOW(wins[0])!
            auto def = std::make_shared<MNode>();
            def->kind = MNode::WIN_NOW; def->x = wins[0]; def->nodes = 1;
            auto forced_sub = build_mstrat(E, m, b | (u64{1} << wins[0]), true, depth_cap - 1);
            auto n = std::make_shared<MNode>();
            n->kind = MNode::BRANCH;
            n->cases.push_back({wins[0], forced_sub});
            n->def = def;
            n->nodes = 1 + forced_sub->nodes + 1;
            return n;
        }
        // General Breaker turn: find a DEFAULT strategy that defeats as many Breaker moves as possible!
        // First build strategy against an "irrelevant" or outside Breaker move (try a move that's least threatening or try each candidate)
        // Heuristic: pick a candidate Maker move that wins against the MAXIMUM number of Breaker moves!
        std::vector<int> bmoves;
        for (int s = 0; s < E.G.N; ++s) if ((empty >> s) & 1) bmoves.push_back(s);

        // Try building strategy on the "least disruptive" Breaker reply (edge square) as candidate default!
        std::shared_ptr<MNode> best_def = nullptr;
        int best_cov = -1;
        // Test edge-most 3 Breaker replies as seed for default strategy
        std::vector<int> seeds;
        if (!bmoves.empty()) seeds.push_back(bmoves.front());
        if (bmoves.size() >= 2) seeds.push_back(bmoves.back());
        if (bmoves.size() >= 3) seeds.push_back(bmoves[1]);
        for (int seed : seeds) {
            auto cand_def = build_mstrat(E, m, b | (u64{1} << seed), true, depth_cap - 1);
            int cov = 0;
            for (int mv : bmoves) {
                if (verify_mnode(E.G, cand_def, m, b | (u64{1} << mv), true)) ++cov;
            }
            if (cov > best_cov) {
                best_cov = cov;
                best_def = cand_def;
            }
        }
        auto n = std::make_shared<MNode>();
        n->kind = MNode::BRANCH;
        n->def = best_def;
        n->nodes = 1 + best_def->nodes;
        for (int mv : bmoves) {
            if (verify_mnode(E.G, best_def, m, b | (u64{1} << mv), true)) continue;
            auto sub = build_mstrat(E, m, b | (u64{1} << mv), true, depth_cap - 1);
            n->cases.push_back({mv, sub});
            n->nodes += sub->nodes;
        }
        return n;
    }
}

// ===== BREAKER STRATEGY TREE (with .pair, .play, .branch) =====
struct BNode {
    enum Kind { PAIR, PLAY, BRANCH } kind;
    int x = -1;
    std::vector<std::pair<int,int>> pairs;
    std::shared_ptr<BNode> next;
    std::vector<std::pair<int, std::shared_ptr<BNode>>> cases;
    std::shared_ptr<BNode> def;
    int nodes = 1;
};

bool verify_bnode(const AP4Board &G, const std::shared_ptr<BNode> &S, u64 m, u64 b, bool maker_turn) {
    if (G.has_ap(m)) return false;
    u64 all = (u64{1} << G.N) - 1;
    u64 empty = all & ~(m | b);
    switch (S->kind) {
        case BNode::PAIR: {
            if (!maker_turn) return false;
            u64 used = m | b;
            for (auto [u, v] : S->pairs) {
                if (u == v || u < 0 || u >= G.N || v < 0 || v >= G.N) return false;
                if (((used >> u) & 1) || ((used >> v) & 1)) return false;
                used |= (u64{1} << u) | (u64{1} << v);
            }
            for (u64 ap : G.aps) {
                if (ap & b) continue;
                bool cov = false;
                for (auto [u, v] : S->pairs) {
                    u64 pm = (u64{1} << u) | (u64{1} << v);
                    if ((ap & pm) == pm) { cov = true; break; }
                }
                if (!cov) return false;
            }
            return true;
        }
        case BNode::PLAY:
            if (maker_turn) return false;
            if (!((empty >> S->x) & 1)) return false;
            return verify_bnode(G, S->next, m, b | (u64{1} << S->x), true);
        case BNode::BRANCH: {
            if (!maker_turn) return false;
            for (int mv = 0; mv < G.N; ++mv) {
                if (!((empty >> mv) & 1)) continue;
                std::shared_ptr<BNode> sub = S->def;
                for (auto &kv : S->cases) if (kv.first == mv) { sub = kv.second; break; }
                if (!sub || !verify_bnode(G, sub, m | (u64{1} << mv), b, false)) return false;
            }
            return true;
        }
    }
    return false;
}

std::shared_ptr<BNode> build_bstrat(ExactGame &E, u64 m, u64 b, bool maker_turn) {
    u64 all = (u64{1} << E.G.N) - 1;
    u64 empty = all & ~(m | b);

    if (maker_turn) {
        // FIRST: check if a pairing immediately closes the entire remaining game!
        std::vector<std::pair<int,int>> pairs;
        if (E.G.find_pairing(m, b, pairs)) {
            auto n = std::make_shared<BNode>();
            n->kind = BNode::PAIR;
            n->pairs = pairs;
            n->nodes = 1;
            return n;
        }
        // Otherwise branch on Maker's moves; use dead/edge Maker move as default!
        std::vector<int> mmoves;
        for (int s = 0; s < E.G.N; ++s) if ((empty >> s) & 1) mmoves.push_back(s);

        // Try building strategy for edge-most move as default
        std::shared_ptr<BNode> best_def = nullptr;
        int best_cov = -1;
        std::vector<int> seeds;
        if (!mmoves.empty()) seeds.push_back(mmoves.front());
        if (mmoves.size() >= 2) seeds.push_back(mmoves.back());
        for (int seed : seeds) {
            auto cand = build_bstrat(E, m | (u64{1} << seed), b, false);
            int cov = 0;
            for (int mv : mmoves) if (verify_bnode(E.G, cand, m | (u64{1} << mv), b, false)) ++cov;
            if (cov > best_cov) { best_cov = cov; best_def = cand; }
        }
        auto n = std::make_shared<BNode>();
        n->kind = BNode::BRANCH;
        n->def = best_def;
        n->nodes = 1 + best_def->nodes;
        for (int mv : mmoves) {
            if (verify_bnode(E.G, best_def, m | (u64{1} << mv), b, false)) continue;
            auto sub = build_bstrat(E, m | (u64{1} << mv), b, false);
            n->cases.push_back({mv, sub});
            n->nodes += sub->nodes;
        }
        return n;
    } else {
        // Breaker's turn: first check if there is a forced threat!
        int forced = -1;
        for (int s = 0; s < E.G.N; ++s)
            if (((empty >> s) & 1) && E.G.has_ap(m | (u64{1} << s))) { forced = s; break; }
        if (forced >= 0) {
            auto n = std::make_shared<BNode>();
            n->kind = BNode::PLAY; n->x = forced;
            n->next = build_bstrat(E, m, b | (u64{1} << forced), true);
            n->nodes = 1 + n->next->nodes;
            return n;
        }
        // Check if ANY Breaker move immediately yields a pairing leaf!!
        std::vector<std::pair<int,int>> pairs;
        for (int s = 0; s < E.G.N; ++s) {
            if (!((empty >> s) & 1)) continue;
            if (E.G.find_pairing(m, b | (u64{1} << s), pairs)) {
                auto leaf = std::make_shared<BNode>();
                leaf->kind = BNode::PAIR; leaf->pairs = pairs; leaf->nodes = 1;
                auto n = std::make_shared<BNode>();
                n->kind = BNode::PLAY; n->x = s; n->next = leaf; n->nodes = 2;
                return n;
            }
        }
        // Otherwise pick solver's best Breaker move (or among winning moves, one that kills most live APs!)
        auto wmoves = E.all_winning_moves(m, b, false);
        int best_mv = wmoves[0];
        int best_killed = -1;
        for (int mv : wmoves) {
            int killed = 0;
            for (u64 ap : E.G.aps) if (!(ap & b) && ((ap >> mv) & 1)) ++killed;
            if (killed > best_killed) { best_killed = killed; best_mv = mv; }
        }
        auto n = std::make_shared<BNode>();
        n->kind = BNode::PLAY; n->x = best_mv;
        n->next = build_bstrat(E, m, b | (u64{1} << best_mv), true);
        n->nodes = 1 + n->next->nodes;
        return n;
    }
}

void emit_mnode(std::ostream &os, const std::shared_ptr<MNode> &S) {
    switch (S->kind) {
        case MNode::WIN_NOW:
            os << "(.winNow " << S->x << ")"; break;
        case MNode::DOUBLE_THREAT:
            os << "(.doubleThreat " << S->x << " " << S->y << ")"; break;
        case MNode::PLAY:
            os << "(.play " << S->x << " "; emit_mnode(os, S->next); os << ")"; break;
        case MNode::BRANCH:
            os << "(.branch [";
            for (size_t i = 0; i < S->cases.size(); ++i) {
                if (i) os << ", ";
                os << "(" << S->cases[i].first << ", ";
                emit_mnode(os, S->cases[i].second);
                os << ")";
            }
            os << "] ";
            emit_mnode(os, S->def);
            os << ")";
            break;
    }
}

void emit_bnode(std::ostream &os, const std::shared_ptr<BNode> &S) {
    switch (S->kind) {
        case BNode::PAIR:
            os << "(.pair [";
            for (size_t i = 0; i < S->pairs.size(); ++i) {
                if (i) os << ", ";
                os << "(" << S->pairs[i].first << ", " << S->pairs[i].second << ")";
            }
            os << "])"; break;
        case BNode::PLAY:
            os << "(.play " << S->x << " "; emit_bnode(os, S->next); os << ")"; break;
        case BNode::BRANCH:
            os << "(.branch [";
            for (size_t i = 0; i < S->cases.size(); ++i) {
                if (i) os << ", ";
                os << "(" << S->cases[i].first << ", ";
                emit_bnode(os, S->cases[i].second);
                os << ")";
            }
            os << "] ";
            emit_bnode(os, S->def);
            os << ")";
            break;
    }
}

int main() {
    std::ofstream out("k4_strats_dump.txt");
    {
        ExactGame E; E.init(12, 20);
        bool r = E.solve(0, 0, true);
        std::printf("N=12 Maker-first: %s\n", r ? "MAKER" : "BREAKER");
        auto S = build_bstrat(E, 0, 0, true);
        bool ok = verify_bnode(E.G, S, 0, 0, true);
        std::printf("  stratB12 nodes = %d, verified = %d\n", S->nodes, (int)ok);
        out << "def stratB12 : BStrat := "; emit_bnode(out, S); out << "\n\n";
    }
    {
        ExactGame E; E.init(13, 20);
        bool r = E.solve(0, 0, true);
        std::printf("N=13 Maker-first: %s\n", r ? "MAKER" : "BREAKER");
        auto S = build_mstrat(E, 0, 0, true);
        bool ok = verify_mnode(E.G, S, 0, 0, true);
        std::printf("  stratM13 nodes = %d, verified = %d\n", S->nodes, (int)ok);
        out << "def stratM13 : MStrat := "; emit_mnode(out, S); out << "\n\n";
    }
    {
        ExactGame E; E.init(16, 22);
        bool r = E.solve(0, 0, false);
        std::printf("N=16 Breaker-first: %s\n", r ? "MAKER" : "BREAKER");
        auto S = build_bstrat(E, 0, 0, false);
        bool ok = verify_bnode(E.G, S, 0, 0, false);
        std::printf("  stratB16 nodes = %d, verified = %d\n", S->nodes, (int)ok);
        out << "def stratB16 : BStrat := "; emit_bnode(out, S); out << "\n\n";
    }
    {
        ExactGame E; E.init(17, 22);
        bool r = E.solve(0, 0, false);
        std::printf("N=17 Breaker-first: %s\n", r ? "MAKER" : "BREAKER");
        auto S = build_mstrat(E, 0, 0, false);
        bool ok = verify_mnode(E.G, S, 0, 0, false);
        std::printf("  stratM17 nodes = %d, verified = %d\n", S->nodes, (int)ok);
        out << "def stratM17 : MStrat := "; emit_mnode(out, S); out << "\n\n";
    }
    return 0;
}
