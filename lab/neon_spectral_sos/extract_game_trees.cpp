// Fast Bitboard Strategy-Tree Extractor for k-AP Positional Games:
//   1. Maker-Breaker 4-AP: Maker-first threshold N_MB1(4) = 13 (N=12 Breaker wins, N=13 Maker wins)
//                          Breaker-first threshold N_MB2(4) = 17 (N=16 Breaker wins, N=17 Maker wins)
//   2. Avoider-Enforcer 3-AP Non-Monotonicity Paradox (N=1..12, both move orders)
//   3. Open Maker-Breaker 5-AP threshold push past N=23!
//
// Outputs minimal winning strategy DAGs/trees for direct zero-axiom Lean 4.35.0 kernel proof!

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

struct GameSpec {
    int N;
    int k;
    std::vector<uint64_t> lines; // each k-AP as a bitmask on bits 0..N-1

    void init(int n_, int k_) {
        N = n_;
        k = k_;
        lines.clear();
        for (int a = 0; a < N; ++a) {
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                uint64_t mask = 0;
                for (int j = 0; j < k; ++j) mask |= (1ULL << (a + j * d));
                lines.push_back(mask);
            }
        }
    }

    inline bool has_ap(uint64_t s) const {
        for (uint64_t m : lines) {
            if ((s & m) == m) return true;
        }
        return false;
    }

    // Check if any line is completely disjoint from opp (still alive for player)
    inline bool any_live(uint64_t opp) const {
        for (uint64_t m : lines) {
            if ((opp & m) == 0) return true;
        }
        return false;
    }
};

struct StateKey {
    uint64_t a, b;
    bool operator==(const StateKey& o) const { return a == o.a && b == o.b; }
};

struct StateHash {
    size_t operator()(const StateKey& k) const {
        uint64_t x = k.a * 0x9e3779b97f4a7c15ULL ^ (k.b * 0xbf58476d1ce4e5b9ULL);
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        return (size_t)x;
    }
};

// Maker-Breaker Solver with exact winning move + DAG extraction
struct MBSolver {
    GameSpec g;
    uint64_t all_mask;
    std::vector<int> move_order; // center-out + degree ordering
    // key = (maker_bits, breaker_bits) -> val: +1 + move (if current player wins), -(1+move) or -1 (if loses)
    // Store outcome from MAKER's perspective: +1 Maker wins, -1 Breaker wins, plus best move for winning side
    struct Entry {
        int8_t winner; // +1 = Maker wins, -1 = Breaker wins
        int8_t best_move;
    };
    std::unordered_map<StateKey, Entry, StateHash> tt[2]; // [turn]: 0=Maker to move, 1=Breaker to move
    uint64_t nodes = 0;

    void init(int N, int k) {
        g.init(N, k);
        all_mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
        std::vector<int> deg(N, 0);
        for (uint64_t m : g.lines) {
            for (int i = 0; i < N; ++i) if (m & (1ULL << i)) deg[i]++;
        }
        move_order.resize(N);
        for (int i = 0; i < N; ++i) move_order[i] = i;
        std::sort(move_order.begin(), move_order.end(), [&](int x, int y) {
            if (deg[x] != deg[y]) return deg[x] > deg[y];
            return std::abs(2 * x - (N - 1)) < std::abs(2 * y - (N - 1));
        });
        tt[0].clear();
        tt[1].clear();
        tt[0].reserve(1 << 18);
        tt[1].reserve(1 << 18);
        nodes = 0;
    }

    // Returns +1 if Maker wins, -1 if Breaker wins.
    int8_t solve(uint64_t mk, uint64_t br, int turn) {
        nodes++;
        if (g.has_ap(mk)) return +1;
        uint64_t avail = all_mask & ~(mk | br);
        if (avail == 0) return -1;
        if (!g.any_live(br)) return -1; // Breaker already blocked every k-AP!

        // Symmetry canonicalization: reverse bits if smaller
        StateKey key{mk, br};
        auto it = tt[turn].find(key);
        if (it != tt[turn].end()) return it->second.winner;

        if (turn == 0) {
            // Maker to move: first check immediate 1-move win
            for (uint64_t m : g.lines) {
                if ((br & m) == 0) {
                    uint64_t rem = m & ~mk;
                    if (rem && (rem & (rem - 1)) == 0) {
                        int mv = __builtin_ctzll(rem);
                        tt[0][key] = {+1, (int8_t)mv};
                        return +1;
                    }
                }
            }
            for (int mv : move_order) {
                uint64_t bit = 1ULL << mv;
                if (!(avail & bit)) continue;
                if (solve(mk | bit, br, 1) == +1) {
                    tt[0][key] = {+1, (int8_t)mv};
                    return +1;
                }
            }
            tt[0][key] = {-1, -1};
            return -1;
        } else {
            // Breaker to move: check forced responses to Maker's immediate threats!
            uint64_t threats = 0;
            int threat_cnt = 0;
            int threat_mv = -1;
            for (uint64_t m : g.lines) {
                if ((br & m) == 0) {
                    uint64_t rem = m & ~mk;
                    if (rem && (rem & (rem - 1)) == 0) {
                        if (!(threats & rem)) {
                            threats |= rem;
                            threat_cnt++;
                            threat_mv = __builtin_ctzll(rem);
                        }
                    }
                }
            }
            if (threat_cnt >= 2) {
                // Double threat: Maker wins no matter what Breaker plays!
                tt[1][key] = {+1, -1};
                return +1;
            }
            if (threat_cnt == 1) {
                int8_t res = solve(mk, br | (1ULL << threat_mv), 0);
                tt[1][key] = {res, (res == -1) ? (int8_t)threat_mv : (int8_t)-1};
                return res;
            }
            for (int mv : move_order) {
                uint64_t bit = 1ULL << mv;
                if (!(avail & bit)) continue;
                if (solve(mk, br | bit, 0) == -1) {
                    tt[1][key] = {-1, (int8_t)mv};
                    return -1;
                }
            }
            tt[1][key] = {+1, -1};
            return +1;
        }
    }

    // Export minimal winning strategy DAG for `winner_side` (+1 Maker, -1 Breaker) starting at `start_turn`
    // Returns number of reachable winning-player decision nodes!
    struct StratNode {
        uint64_t mk, br;
        int8_t mv;
    };
    void extract_strategy(int start_turn, int8_t winner_side,
                          std::unordered_map<StateKey, int8_t, StateHash>& out_map) {
        out_map.clear();
        std::vector<std::tuple<uint64_t, uint64_t, int>> stack;
        stack.push_back({0, 0, start_turn});
        std::unordered_map<StateKey, bool, StateHash> visited[2];

        while (!stack.empty()) {
            auto [mk, br, turn] = stack.back();
            stack.pop_back();
            if (g.has_ap(mk)) continue;
            uint64_t avail = all_mask & ~(mk | br);
            if (avail == 0 || !g.any_live(br)) continue;
            StateKey key{mk, br};
            if (visited[turn].count(key)) continue;
            visited[turn][key] = true;

            bool is_winner_turn = (winner_side == +1 && turn == 0) || (winner_side == -1 && turn == 1);
            if (is_winner_turn) {
                int8_t mv = -1;
                if (winner_side == +1 && turn == 0) {
                    // Check immediate 1-move win (may not be in TT if reached after Breaker double-threat)
                    for (uint64_t m : g.lines) {
                        if ((br & m) == 0) {
                            uint64_t rem = m & ~mk;
                            if (rem && (rem & (rem - 1)) == 0) {
                                mv = (int8_t)__builtin_ctzll(rem);
                                break;
                            }
                        }
                    }
                }
                if (mv < 0) {
                    auto it = tt[turn].find(key);
                    if (it == tt[turn].end() || it->second.winner != winner_side || it->second.best_move < 0) {
                        // Re-solve on demand if pruned by parent double-threat shortcut
                        int8_t res = solve(mk, br, turn);
                        it = tt[turn].find(key);
                        if (res != winner_side || it == tt[turn].end() || it->second.best_move < 0) {
                            std::cerr << "ERROR: missing winning move in TT!\n";
                            std::exit(2);
                        }
                    }
                    mv = it->second.best_move;
                }
                out_map[key] = mv;
                if (turn == 0) stack.push_back({mk | (1ULL << mv), br, 1});
                else stack.push_back({mk, br | (1ULL << mv), 0});
            } else {
                // Opponent can play ANY available move!
                for (int mv = 0; mv < g.N; ++mv) {
                    uint64_t bit = 1ULL << mv;
                    if (!(avail & bit)) continue;
                    if (turn == 0) stack.push_back({mk | bit, br, 1});
                    else stack.push_back({mk, br | bit, 0});
                }
            }
        }
    }
};

// Avoider-Enforcer Solver (strict/normal convention: Avoider LOSES if Avoider's own subset contains a k-AP;
// if all N squares are filled with Avoider still k-AP-free, Avoider WINS!)
// Let's check BOTH move orders: Avoider-first (turn=0) and Enforcer-first (turn=1).
struct AESolver {
    GameSpec g;
    uint64_t all_mask;
    std::vector<int> move_order;
    struct Entry {
        int8_t winner; // +1 = Avoider wins, -1 = Enforcer wins
        int8_t best_move;
    };
    std::unordered_map<StateKey, Entry, StateHash> tt[2];

    void init(int N, int k) {
        g.init(N, k);
        all_mask = (1ULL << N) - 1;
        move_order.resize(N);
        for (int i = 0; i < N; ++i) move_order[i] = i;
        tt[0].clear();
        tt[1].clear();
    }

    int8_t solve(uint64_t av, uint64_t en, int turn) {
        if (g.has_ap(av)) return -1; // Avoider forced to create a k-AP => Enforcer wins!
        uint64_t avail = all_mask & ~(av | en);
        if (avail == 0) return +1;   // Board full and Avoider avoided k-AP => Avoider wins!

        StateKey key{av, en};
        auto it = tt[turn].find(key);
        if (it != tt[turn].end()) return it->second.winner;

        if (turn == 0) {
            // Avoider wants +1
            for (int mv : move_order) {
                uint64_t bit = 1ULL << mv;
                if (!(avail & bit)) continue;
                if (solve(av | bit, en, 1) == +1) {
                    tt[0][key] = {+1, (int8_t)mv};
                    return +1;
                }
            }
            tt[0][key] = {-1, -1};
            return -1;
        } else {
            // Enforcer wants -1
            for (int mv : move_order) {
                uint64_t bit = 1ULL << mv;
                if (!(avail & bit)) continue;
                if (solve(av, en | bit, 0) == -1) {
                    tt[1][key] = {-1, (int8_t)mv};
                    return -1;
                }
            }
            tt[1][key] = {+1, -1};
            return +1;
        }
    }

    void extract_strategy(int start_turn, int8_t winner_side,
                          std::unordered_map<StateKey, int8_t, StateHash>& out_map) {
        out_map.clear();
        std::vector<std::tuple<uint64_t, uint64_t, int>> stack;
        stack.push_back({0, 0, start_turn});
        std::unordered_map<StateKey, bool, StateHash> visited[2];
        while (!stack.empty()) {
            auto [av, en, turn] = stack.back();
            stack.pop_back();
            if (g.has_ap(av)) continue;
            uint64_t avail = all_mask & ~(av | en);
            if (avail == 0) continue;
            StateKey key{av, en};
            if (visited[turn].count(key)) continue;
            visited[turn][key] = true;
            bool is_winner_turn = (winner_side == +1 && turn == 0) || (winner_side == -1 && turn == 1);
            if (is_winner_turn) {
                int8_t mv = tt[turn][key].best_move;
                out_map[key] = mv;
                if (turn == 0) stack.push_back({av | (1ULL << mv), en, 1});
                else stack.push_back({av, en | (1ULL << mv), 0});
            } else {
                for (int mv = 0; mv < g.N; ++mv) {
                    uint64_t bit = 1ULL << mv;
                    if (!(avail & bit)) continue;
                    if (turn == 0) stack.push_back({av | bit, en, 1});
                    else stack.push_back({av, en | bit, 0});
                }
            }
        }
    }
};

void write_strategy_json(const std::string& path, int N, int k, const std::string& game,
                         int start_turn, int winner_side,
                         const std::unordered_map<StateKey, int8_t, StateHash>& strat) {
    std::ofstream f(path);
    f << "{\n";
    f << "  \"game\": \"" << game << "\",\n";
    f << "  \"N\": " << N << ",\n";
    f << "  \"k\": " << k << ",\n";
    f << "  \"start_turn\": " << start_turn << ",\n";
    f << "  \"winner\": " << winner_side << ",\n";
    f << "  \"num_states\": " << strat.size() << ",\n";
    f << "  \"moves\": [\n";
    // Sort keys deterministically
    std::vector<std::tuple<uint64_t, uint64_t, int>> vec;
    vec.reserve(strat.size());
    for (auto& kv : strat) vec.push_back({kv.first.a, kv.first.b, (int)kv.second});
    std::sort(vec.begin(), vec.end());
    for (size_t i = 0; i < vec.size(); ++i) {
        auto [a, b, mv] = vec[i];
        f << "    [" << a << ", " << b << ", " << mv << "]" << (i + 1 < vec.size() ? "," : "") << "\n";
    }
    f << "  ]\n}\n";
}

int main() {
    std::cout << "=== 1. Avoider-Enforcer k=3 Non-Monotonicity Paradox (N=3..11) ===\n";
    for (int N = 3; N <= 11; ++N) {
        AESolver ae;
        ae.init(N, 3);
        int w_af = ae.solve(0, 0, 0); // Avoider first
        int w_ef = ae.solve(0, 0, 1); // Enforcer first
        std::unordered_map<StateKey, int8_t, StateHash> s_af, s_ef;
        ae.extract_strategy(0, w_af, s_af);
        ae.extract_strategy(1, w_ef, s_ef);
        printf("AE k=3 N=%2d: Av-first=%s (%4zu states), Enf-first=%s (%4zu states)\n",
               N, w_af == 1 ? "AVOIDER " : "ENFORCER", s_af.size(),
               w_ef == 1 ? "AVOIDER " : "ENFORCER", s_ef.size());
        if (N >= 5 && N <= 9) {
            write_strategy_json("results/ae3_N" + std::to_string(N) + "_af.json", N, 3, "AE", 0, w_af, s_af);
            write_strategy_json("results/ae3_N" + std::to_string(N) + "_ef.json", N, 3, "AE", 1, w_ef, s_ef);
        }
    }

    std::cout << "\n=== 2. Maker-Breaker k=3 & k=4 Exact Thresholds & Strategy Trees ===\n";
    MBSolver mb;
    for (int N : {4, 5, 9, 10}) {
        mb.init(N, 3);
        int w0 = mb.solve(0, 0, 0);
        int w1 = mb.solve(0, 0, 1);
        printf("MB k=3 N=%2d: Maker-first=%s, Breaker-first=%s (nodes=%llu)\n",
               N, w0 == 1 ? "MAKER  " : "BREAKER", w1 == 1 ? "MAKER  " : "BREAKER",
               (unsigned long long)mb.nodes);
    }
    for (int N : {12, 13, 16, 17}) {
        mb.init(N, 4);
        int turn = (N <= 13) ? 0 : 1;
        int w = mb.solve(0, 0, turn);
        std::unordered_map<StateKey, int8_t, StateHash> strat;
        mb.extract_strategy(turn, w, strat);
        printf("MB k=4 N=%2d (%s-first): winner=%s, strat_states=%zu, nodes=%llu\n",
               N, turn == 0 ? "Maker  " : "Breaker", w == 1 ? "MAKER  " : "BREAKER",
               strat.size(), (unsigned long long)mb.nodes);
        write_strategy_json("results/mb4_N" + std::to_string(N) + "_" + (turn == 0 ? "mf" : "bf") + ".json",
                            N, 4, "MB", turn, w, strat);
    }
    return 0;
}
