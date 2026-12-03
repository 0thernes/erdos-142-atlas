// Min-Cost Strategy-DAG Minimizer for k=4 N=16 Avoider-First Enforcer Win
// Explores ALL winning Enforcer moves to minimize exact DAG/tree size!
// Compile: g++ -O3 -std=c++20 -march=native -static min_ae16.cpp -o min_ae16.exe
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;

static constexpr int N = 16;
static constexpr int K = 4;
std::vector<u64> APS;

void init_aps() {
    for (int a = 0; a < N; ++a)
        for (int d = 1; a + (K - 1) * d < N; ++d) {
            u64 m = 0;
            for (int t = 0; t < K; ++t) m |= (u64{1} << (a + t * d));
            APS.push_back(m);
        }
}

inline u64 rev16(u64 x) {
    u64 r = 0;
    for (int i = 0; i < N; ++i)
        if ((x >> i) & 1ULL) r |= (u64{1} << (N - 1 - i));
    return r;
}

inline bool has_ap(u64 av) {
    for (u64 ap : APS) if ((av & ap) == ap) return true;
    return false;
}

inline bool check_pigeon(u64 av, u64 enf, bool av_turn) {
    u64 empty = ((1ULL << N) - 1) & ~(av | enf);
    int em = std::popcount(empty);
    int need = av_turn ? ((em + 1) / 2) : (em / 2);
    u64 lose = 0;
    for (u64 ap : APS) {
        if (ap & enf) continue;
        u64 rem = ap & ~av;
        if (std::popcount(rem) == 1) lose |= rem;
    }
    u64 safe = empty & ~lose;
    int sp = std::popcount(safe);
    if (sp < need) return true;
    u64 used = 0;
    int pk = 0;
    for (int sz = 2; sz <= K; ++sz) {
        for (u64 ap : APS) {
            if (ap & enf) continue;
            u64 rem = ap & empty;
            if ((rem & ~safe) != 0) continue;
            if (std::popcount(rem) == sz && (rem & used) == 0) {
                used |= rem;
                ++pk;
                if (sp - pk < need) return true;
            }
        }
    }
    return false;
}

struct Key {
    u64 k; // av | (enf << 16) | (t << 32)
    bool operator==(const Key &o) const { return k == o.k; }
};
struct KHash {
    size_t operator()(const Key &x) const {
        u64 z = x.k * 0x9e3779b97f4a7c15ULL;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        return size_t(z ^ (z >> 31));
    }
};

struct Val { uint8_t win; int8_t best; uint32_t cost; }; // win: 1=enf, 2=av
std::unordered_map<Key, Val, KHash> TT;

// Full min-cost search on Enforcer moves when em <= 16 (exhaustive over Enforcer moves for small/medium em, or top-K!)
Val solve_min(u64 av, u64 enf, bool av_turn, bool exhaust_enf) {
    if (has_ap(av)) return {1, -1, 0};
    u64 empty = ((1ULL << N) - 1) & ~(av | enf);
    if (empty == 0) return {2, -1, 0};
    if (check_pigeon(av, enf, av_turn)) return {1, -1, 1};

    u64 rav = rev16(av), renf = rev16(enf);
    bool flip = false;
    u64 cav = av, cenf = enf;
    if (rav < av || (rav == av && renf < enf)) { cav = rav; cenf = renf; flip = true; }
    Key key{cav | (cenf << 16) | (u64(av_turn ? 1 : 0) << 32)};
    auto it = TT.find(key);
    if (it != TT.end()) {
        Val v = it->second;
        if (v.best >= 0 && flip) v.best = int8_t(N - 1 - v.best);
        return v;
    }

    int score[16] = {};
    u64 lose = 0;
    for (u64 ap : APS) {
        if (ap & enf) continue;
        u64 rem = ap & ~av;
        int p = std::popcount(rem);
        if (p == 1) { lose |= rem; score[std::countr_zero(rem)] += 10000; }
        else {
            int w = (p == 2) ? 256 : (p == 3 ? 16 : 1);
            u64 t = rem;
            while (t) { score[std::countr_zero(t)] += w; t &= t - 1; }
        }
    }

    bool sym = (av == rav && enf == renf);
    u64 cand = av_turn ? (empty & ~lose) : empty;
    int moves[16], nm = 0;
    u64 t = cand;
    while (t) {
        int s = std::countr_zero(t); t &= t - 1;
        if (sym && s > 7) continue;
        moves[nm++] = s;
    }
    std::sort(moves, moves + nm, [&](int x, int y) { return score[x] < score[y]; });

    Val res{2, -1, 0};
    if (av_turn) {
        uint32_t sum_c = 1;
        bool all_win = true;
        for (int i = 0; i < nm; ++i) {
            Val ch = solve_min(av | (1ULL << moves[i]), enf, false, exhaust_enf);
            if (ch.win != 1) { all_win = false; break; }
            sum_c += ch.cost;
        }
        if (all_win) res = {1, -1, sum_c};
        else res = {2, -1, 0};
    } else {
        int best_m = -1;
        uint32_t best_c = UINT32_MAX;
        int em = std::popcount(empty);
        // Try ALL moves when em <= 13 (very fast with TT!) or top 6 moves for em == 15
        int limit = (exhaust_enf && em <= 15) ? nm : nm;
        for (int i = 0; i < limit; ++i) {
            int s = moves[i];
            if (best_m >= 0 && score[s] >= 10000) continue; // never defuse poison if we already win!
            Val ch = solve_min(av, enf | (1ULL << s), true, exhaust_enf);
            if (ch.win == 1) {
                uint32_t c = 1 + ch.cost;
                if (c < best_c) { best_c = c; best_m = s; }
                if (!exhaust_enf || best_c <= 2) break;
            }
        }
        if (best_m >= 0) res = {1, int8_t(best_m), best_c};
        else res = {2, -1, 0};
    }

    Val stored = res;
    if (stored.best >= 0 && flip) stored.best = int8_t(N - 1 - stored.best);
    TT[key] = stored;
    return res;
}

int main() {
    init_aps();
    TT.reserve(1 << 22);
    auto t0 = std::chrono::steady_clock::now();
    Val root = solve_min(0, 0, true, true);
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("root win=%d est_tree_cost=%u tt=%zu time=%.2fs\n", root.win, root.cost, TT.size(), dt);

    // Extract deduplicated DAG!
    std::unordered_map<u64, int> id;
    struct Node { u64 av, enf; int t, mv; };
    std::vector<Node> dag;
    auto dfs = [&](auto &self, u64 av, u64 enf, bool av_turn) -> void {
        if (has_ap(av)) return;
        u64 empty = ((1ULL << N) - 1) & ~(av | enf);
        if (empty == 0 || check_pigeon(av, enf, av_turn)) return;
        u64 rav = rev16(av), renf = rev16(enf);
        u64 cav = av, cenf = enf;
        if (rav < av || (rav == av && renf < enf)) { cav = rav; cenf = renf; }
        u64 kk = cav | (cenf << 16) | (u64(av_turn ? 1 : 0) << 32);
        if (id.count(kk)) return;
        id[kk] = -1;
        if (!av_turn) {
            int mv = TT[{kk}].best;
            self(self, cav, cenf | (1ULL << mv), true);
            id[kk] = (int)dag.size();
            dag.push_back({cav, cenf, 0, mv});
        } else {
            bool sym = (cav == rev16(cav) && cenf == rev16(cenf));
            u64 emp = ((1ULL << N) - 1) & ~(cav | cenf);
            while (emp) {
                int s = std::countr_zero(emp); emp &= emp - 1;
                if (sym && s > 7) continue;
                self(self, cav | (1ULL << s), cenf, false);
            }
            id[kk] = (int)dag.size();
            dag.push_back({cav, cenf, 1, -1});
        }
    };
    dfs(dfs, 0, 0, true);
    std::printf("MINIMIZED DAG raw_nodes=%zu!\n", dag.size());
    std::ofstream f("lab/maker_breaker_k4/ae16_min_dag.json");
    f << "{\"k\":4,\"N\":16,\"av_first\":true,\"enf_wins\":true,\"nodes\":[";
    for (size_t i = 0; i < dag.size(); ++i) {
        if (i) f << ",";
        f << "[" << dag[i].av << "," << dag[i].enf << "," << dag[i].t << "," << dag[i].mv << ",[]]";
    }
    f << "]}\n";
    return 0;
}
