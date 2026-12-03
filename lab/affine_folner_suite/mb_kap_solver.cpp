// High-performance bitboard Maker-Breaker k-AP solver & compact Lean-ready DAG extractor.
// Uses x86-64 BMI2/POPCNT hardware instructions, 1-ply & 0-ply Erdos-Selfridge potential
// cutoffs, double-threat fork detection, reflection canonicalization, and flat hash tables.
// Compile: g++ -O3 -std=c++20 -mbmi2 -mpopcnt -static mb_kap_solver.cpp -o mb_kap_solver.exe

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
#include <unordered_map>
#include <utility>
#include <vector>

struct Line {
    uint64_t mask;
    int pts[8];
};

struct Game {
    int k, N;
    uint64_t fullMask;
    std::vector<Line> lines;

    Game(int k_, int N_) : k(k_), N(N_), fullMask((N_ == 64) ? ~0ULL : ((1ULL << N_) - 1)) {
        for (int a = 0; a < N; ++a) {
            for (int d = 1; a + (k - 1) * d < N; ++d) {
                Line L{};
                L.mask = 0;
                for (int j = 0; j < k; ++j) {
                    L.pts[j] = a + j * d;
                    L.mask |= (1ULL << L.pts[j]);
                }
                lines.push_back(L);
            }
        }
    }

    inline bool hasWin(uint64_t M) const {
        for (const auto &L : lines) {
            if ((M & L.mask) == L.mask) return true;
        }
        return false;
    }

    // Immediate winning squares for Maker (free squares completing a k-AP in 1 move)
    inline uint64_t immWinMask(uint64_t M, uint64_t B) const {
        uint64_t wins = 0;
        for (const auto &L : lines) {
            if (B & L.mask) continue;
            uint64_t rem = L.mask & ~M;
            if (std::popcount(rem) == 1) wins |= rem;
        }
        return wins;
    }

    // Exact Erdos-Selfridge potential: sum over live lines of 2^(|L cap M|)
    inline uint64_t potential(uint64_t M, uint64_t B) const {
        uint64_t p = 0;
        for (const auto &L : lines) {
            if (B & L.mask) continue;
            p += (1ULL << std::popcount(M & L.mask));
        }
        return p;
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

struct StateKey {
    uint64_t M, B;
    bool turn;
    bool operator==(const StateKey &o) const { return M == o.M && B == o.B && turn == o.turn; }
};

struct StateHash {
    size_t operator()(const StateKey &s) const {
        uint64_t h = s.M * 0x9e3779b97f4a7c15ULL ^ (s.B * 0xbf58476d1ce4e5b9ULL);
        h ^= (h >> 30);
        h *= 0x94d049bb133111ebULL;
        return (size_t)(h ^ (uint64_t)s.turn);
    }
};

struct TTEntry {
    int8_t res;   // +1 Maker wins, -1 Breaker wins
    int8_t bestMove;
};

struct Solver {
    const Game &G;
    std::unordered_map<StateKey, TTEntry, StateHash> tt;
    uint64_t nodes = 0;
    uint64_t maxNodes = 20000000;
    bool aborted = false;
    bool breakerPureES = false;

    explicit Solver(const Game &g, uint64_t limit = 20000000, bool pureES = false)
        : G(g), maxNodes(limit), breakerPureES(pureES) {
        tt.reserve(1 << 20);
    }

    inline StateKey canon(uint64_t M, uint64_t B, bool turn, bool &flipped) const {
        uint64_t rM = G.reflectMask(M), rB = G.reflectMask(B);
        if (rM < M || (rM == M && rB < B)) {
            flipped = true;
            return {rM, rB, turn};
        }
        flipped = false;
        return {M, B, turn};
    }

    // Combined threat analysis + Erdos-Selfridge potential + 1-ply ES cutoff!
    // Returns: +1 immediate Maker win/fork, -1 immediate ES Breaker win, 0 continue
    int analyze(uint64_t M, uint64_t B, bool makerTurn,
                std::vector<int> &moves, int &quickMove) const {
        uint64_t free = G.fullMask & ~(M | B);
        quickMove = -1;
        if (!free) return -1;

        std::array<uint64_t, 64> wES{};
        std::array<uint64_t, 64> score{};
        uint64_t threatMask = 0;
        uint64_t pot = 0;

        for (const auto &L : G.lines) {
            if (B & L.mask) continue;
            uint64_t rem = L.mask & ~M;
            int r = std::popcount(rem);
            if (r == 0) return +1;
            uint64_t w = (1ULL << (G.k - r));
            pot += w;
            if (r == 1) {
                int sq = std::countr_zero(rem);
                if (makerTurn) {
                    quickMove = sq;
                    return +1;
                }
                threatMask |= rem;
            }
            uint64_t wOrder = (r == 2) ? (w * 12) : ((r == 3) ? (w * 3) : w);
            uint64_t tmp = rem;
            while (tmp) {
                int sq = std::countr_zero(tmp);
                wES[sq] += w;
                score[sq] += wOrder;
                tmp &= tmp - 1;
            }
        }

        uint64_t esThresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
        if (pot < esThresh) return -1;

        // 1-ply Erdos-Selfridge check on Breaker's turn:
        // If there exists a free square y such that pot - wES[y] < 2^(k-1), Breaker plays y and wins!
        if (!makerTurn) {
            uint64_t halfThresh = (1ULL << (G.k - 1));
            uint64_t f2 = free;
            while (f2) {
                int sq = std::countr_zero(f2);
                if (pot - wES[sq] < halfThresh) {
                    quickMove = sq;
                    return -1;
                }
                f2 &= f2 - 1;
            }
            if (threatMask) {
                if (std::popcount(threatMask) >= 2) return +1; // Double-threat fork!
                moves.push_back(std::countr_zero(threatMask));
                return 0;
            }
        }

        // Order moves by weighted threat score (breaking ties by ES weight then centrality)
        int dummy = -1;
        uint64_t f3 = free;
        while (f3) {
            int sq = std::countr_zero(f3);
            if (score[sq] > 0) moves.push_back(sq);
            else if (dummy == -1) dummy = sq;
            f3 &= f3 - 1;
        }
        if (moves.empty() && dummy != -1) moves.push_back(dummy);
        std::sort(moves.begin(), moves.end(), [&](int a, int b) {
            if (breakerPureES && !makerTurn) {
                if (wES[a] != wES[b]) return wES[a] > wES[b];
                if (score[a] != score[b]) return score[a] > score[b];
            } else {
                if (score[a] != score[b]) return score[a] > score[b];
                if (wES[a] != wES[b]) return wES[a] > wES[b];
            }
            int da = std::abs(2 * a - (G.N - 1));
            int db = std::abs(2 * b - (G.N - 1));
            return da < db;
        });
        return 0;
    }

    int solve(uint64_t M, uint64_t B, bool makerTurn) {
        if (aborted) return 0;
        if (++nodes > maxNodes) {
            aborted = true;
            return 0;
        }

        bool flipped = false;
        StateKey key = canon(M, B, makerTurn, flipped);
        auto it = tt.find(key);
        if (it != tt.end()) return it->second.res;

        std::vector<int> moves;
        moves.reserve(G.N);
        int qmv = -1;
        int fast = analyze(M, B, makerTurn, moves, qmv);
        if (fast != 0) {
            int cm = (qmv >= 0 && flipped) ? (G.N - 1 - qmv) : qmv;
            tt[key] = {(int8_t)fast, (int8_t)cm};
            return fast;
        }

        if (makerTurn) {
            for (int mv : moves) {
                int r = solve(M | (1ULL << mv), B, false);
                if (aborted) return 0;
                if (r == +1) {
                    int cm = flipped ? (G.N - 1 - mv) : mv;
                    tt[key] = {+1, (int8_t)cm};
                    return +1;
                }
            }
            tt[key] = {-1, -1};
            return -1;
        } else {
            for (int mv : moves) {
                int r = solve(M, B | (1ULL << mv), true);
                if (aborted) return 0;
                if (r == -1) {
                    int cm = flipped ? (G.N - 1 - mv) : mv;
                    tt[key] = {-1, (int8_t)cm};
                    return -1;
                }
            }
            tt[key] = {+1, -1};
            return +1;
        }
    }

    // Compact symmetry-aware DAG extractor!
    // Every node is canonicalized under reflection x -> N - 1 - x!
    // Each edge stores (x, child_id, flipped_child) where Lean applies `reflect` iff flipped_child!
    // Leaf kinds:
    //   Maker DAG (winner == +1):
    //     kind 0: immediate win (hasWin M) OR immWin1 (makerTurn & exists immediate win)
    //             OR doubleThreat (!makerTurn & >= 2 distinct immediate winning squares!)
    //     kind 1: Maker moves `mv` -> (child, flip)
    //     kind 2: Breaker branches [(x, child, flip), ...] for all free x
    //   Breaker DAG (winner == -1):
    //     kind 0: Erdos-Selfridge leaf (pot < 2^(k-1) on Maker turn, or pot < 2^k on Breaker turn)
    //     kind 1: Breaker moves `mv` -> (child, flip)
    //     kind 2: Maker branches [(x, child, flip), ...] for all free x
    struct Edge { int x, child; bool flip; };
    struct DAGNode {
        uint64_t M, B;
        bool turn;
        int kind; // 0=leaf, 1=winnerMove, 2=opponentBranch
        int mv;
        int child;
        bool flip;
        std::vector<Edge> branches;
    };

    std::unordered_map<StateKey, int, StateHash> dagMap;
    std::vector<DAGNode> dagNodes;

    std::pair<int, bool> buildCompactDAG(uint64_t M, uint64_t B, bool makerTurn, int winner) {
        bool flipped = false;
        StateKey key = canon(M, B, makerTurn, flipped);
        auto dit = dagMap.find(key);
        if (dit != dagMap.end()) return {dit->second, flipped};

        uint64_t cM = key.M, cB = key.B;
        if (winner == +1) {
            if (G.hasWin(cM)) {
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 0, 0, 0, false, {}});
                dagMap[key] = id;
                return {id, flipped};
            }
            uint64_t iw = G.immWinMask(cM, cB);
            if (makerTurn && iw != 0) {
                int x1 = std::countr_zero(iw);
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 3, x1, 0, false, {}});
                dagMap[key] = id;
                return {id, flipped};
            }
            if (!makerTurn && std::popcount(iw) >= 2) {
                int x1 = std::countr_zero(iw);
                uint64_t iw2 = iw & (iw - 1);
                int x2 = std::countr_zero(iw2);
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 4, x1, x2, false, {}});
                dagMap[key] = id;
                return {id, flipped};
            }
            auto it = tt.find(key);
            if (it == tt.end()) {
                int r = solve(cM, cB, makerTurn);
                if (r != +1) { std::fprintf(stderr, "ERR expected Maker win\n"); std::exit(2); }
                it = tt.find(key);
            }
            if (makerTurn) {
                int mv = it->second.bestMove;
                auto [ch, fl] = buildCompactDAG(cM | (1ULL << mv), cB, false, +1);
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 1, mv, ch, fl, {}});
                dagMap[key] = id;
                return {id, flipped};
            } else {
                uint64_t free = G.fullMask & ~(cM | cB);
                std::vector<Edge> br;
                while (free) {
                    int x = std::countr_zero(free);
                    auto [ch, fl] = buildCompactDAG(cM, cB | (1ULL << x), true, +1);
                    br.push_back({x, ch, fl});
                    free &= free - 1;
                }
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 2, 0, 0, false, std::move(br)});
                dagMap[key] = id;
                return {id, flipped};
            }
        } else {
            uint64_t pot = G.potential(cM, cB);
            uint64_t thresh = makerTurn ? (1ULL << (G.k - 1)) : (1ULL << G.k);
            if (pot < thresh) {
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 0, 0, 0, false, {}});
                dagMap[key] = id;
                return {id, flipped};
            }
            // Explicit 1-ply Erdos-Selfridge witness square y (kind = 3, mv = y)!
            if (!makerTurn && !G.hasWin(cM)) {
                uint64_t halfThresh = (1ULL << (G.k - 1));
                uint64_t free = G.fullMask & ~(cM | cB);
                while (free) {
                    int y = std::countr_zero(free);
                    if (G.potential(cM, cB | (1ULL << y)) < halfThresh) {
                        int id = (int)dagNodes.size();
                        dagNodes.push_back({cM, cB, makerTurn, 3, y, 0, false, {}});
                        dagMap[key] = id;
                        return {id, flipped};
                    }
                    free &= free - 1;
                }
            }
            auto it = tt.find(key);
            if (it == tt.end()) {
                int r = solve(cM, cB, makerTurn);
                if (r != -1) { std::fprintf(stderr, "ERR expected Breaker win\n"); std::exit(2); }
                it = tt.find(key);
            }
            if (!makerTurn) {
                int mv = it->second.bestMove;
                auto [ch, fl] = buildCompactDAG(cM, cB | (1ULL << mv), true, -1);
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 1, mv, ch, fl, {}});
                dagMap[key] = id;
                return {id, flipped};
            } else {
                uint64_t free = G.fullMask & ~(cM | cB);
                std::vector<Edge> br;
                while (free) {
                    int x = std::countr_zero(free);
                    auto [ch, fl] = buildCompactDAG(cM | (1ULL << x), cB, false, -1);
                    br.push_back({x, ch, fl});
                    free &= free - 1;
                }
                int id = (int)dagNodes.size();
                dagNodes.push_back({cM, cB, makerTurn, 2, 0, 0, false, std::move(br)});
                dagMap[key] = id;
                return {id, flipped};
            }
        }
    }

    void saveCompactDAG(const std::string &path, int rootId, bool rootFlip, int winner, bool initTurn) const {
        std::ofstream out(path);
        out << "{\n";
        out << "  \"schema\": \"erdos142.mb_compact_dag.v3\",\n";
        out << "  \"k\": " << G.k << ",\n";
        out << "  \"N\": " << G.N << ",\n";
        out << "  \"init_maker_turn\": " << (initTurn ? "true" : "false") << ",\n";
        out << "  \"winner\": \"" << (winner == +1 ? "Maker" : "Breaker") << "\",\n";
        out << "  \"root\": " << rootId << ",\n";
        out << "  \"root_flip\": " << (rootFlip ? "true" : "false") << ",\n";
        out << "  \"num_nodes\": " << dagNodes.size() << ",\n";
        out << "  \"nodes\": [\n";
        for (size_t i = 0; i < dagNodes.size(); ++i) {
            const auto &nd = dagNodes[i];
            out << "    {\"id\":" << i
                << ",\"turn\":" << (nd.turn ? "true" : "false")
                << ",\"M\":" << nd.M
                << ",\"B\":" << nd.B
                << ",\"kind\":" << nd.kind;
            if (nd.kind == 1) {
                out << ",\"mv\":" << nd.mv << ",\"child\":" << nd.child
                    << ",\"flip\":" << (nd.flip ? "true" : "false");
            } else if (nd.kind == 2) {
                out << ",\"branches\":[";
                for (size_t j = 0; j < nd.branches.size(); ++j) {
                    if (j) out << ",";
                    out << "[" << nd.branches[j].x << "," << nd.branches[j].child
                        << "," << (nd.branches[j].flip ? 1 : 0) << "]";
                }
                out << "]";
            } else if (nd.kind == 3) {
                out << ",\"mv\":" << nd.mv;
            } else if (nd.kind == 4) {
                out << ",\"mv\":" << nd.mv << ",\"child\":" << nd.child;
            }
            out << "}" << (i + 1 < dagNodes.size() ? "," : "") << "\n";
        }
        out << "  ]\n}\n";
    }
};

int main(int argc, char **argv) {
    if (argc >= 2 && std::string(argv[1]) == "min_bf16") {
        std::string outPath = (argc >= 3) ? argv[2] : "mb_k4_N16_bf_breaker.json";
        Game G(4, 16);
        size_t bestSize = (size_t)-1;
        for (int pure = 0; pure <= 1; ++pure) {
            for (int mv = 0; mv < 8; ++mv) {
                Solver S(G, 50000000, pure != 0);
                int r = S.solve(0, 1ULL << mv, true);
                if (r == -1) {
                    auto [ch, fl] = S.buildCompactDAG(0, 1ULL << mv, true, -1);
                    int rootId = (int)S.dagNodes.size();
                    S.dagNodes.push_back({0, 0, false, 1, mv, ch, fl, {}});
                    std::printf("BF16 pureES=%d open=%d => Breaker | search=%llu | DAG=%zu\n",
                                pure, mv, (unsigned long long)S.nodes, S.dagNodes.size());
                    if (S.dagNodes.size() < bestSize) {
                        bestSize = S.dagNodes.size();
                        S.saveCompactDAG(outPath, rootId, false, -1, false);
                    }
                }
            }
        }
        std::printf("BEST BF16 DAG = %zu nodes -> %s\n", bestSize, outPath.c_str());
        return 0;
    }

    if (argc >= 2 && std::string(argv[1]) == "export_k4") {
        std::string dir = (argc >= 3) ? argv[2] : ".";
        struct Case { int N; bool mf; const char *name; };
        Case cases[] = {
            {12, true,  "mb_k4_N12_mf_breaker.json"},
            {13, true,  "mb_k4_N13_mf_maker.json"},
            {16, false, "mb_k4_N16_bf_breaker.json"},
            {17, false, "mb_k4_N17_bf_maker.json"},
        };
        for (auto &c : cases) {
            auto t0 = std::chrono::steady_clock::now();
            Game G(4, c.N);
            Solver S(G, 50000000);
            int r = S.solve(0, 0, c.mf);
            auto [root, rfl] = S.buildCompactDAG(0, 0, c.mf, r);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::string path = dir + "/" + c.name;
            S.saveCompactDAG(path, root, rfl, r, c.mf);
            std::printf("k=4 N=%2d %s => %s | search_nodes=%llu | compact_DAG=%zu | %.3fs -> %s\n",
                        c.N, c.mf ? "MF" : "BF", r == +1 ? "Maker  " : "Breaker",
                        (unsigned long long)S.nodes, S.dagNodes.size(), dt, path.c_str());
            std::fflush(stdout);
        }
        return 0;
    }

    if (argc >= 2 && std::string(argv[1]) == "probe_k5") {
        uint64_t limit = (argc >= 3) ? std::stoull(argv[2]) : 25000000ULL;
        int nLo = (argc >= 4) ? std::stoi(argv[3]) : 24;
        int nHi = (argc >= 5) ? std::stoi(argv[4]) : 33;
        bool mf = (argc >= 6) ? (std::stoi(argv[5]) != 0) : true;
        for (int N = nLo; N <= nHi; ++N) {
            auto t0 = std::chrono::steady_clock::now();
            Game G(5, N);
            Solver S(G, limit);
            int r = S.solve(0, 0, mf);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            const char *label = S.aborted ? "TIMEOUT" : (r == +1 ? "Maker  " : "Breaker");
            std::printf("k=5 N=%2d %s (lines=%zu) => %s | nodes=%llu | tt=%zu | %.3fs\n",
                        N, mf ? "MF" : "BF", G.lines.size(), label,
                        (unsigned long long)S.nodes, S.tt.size(), dt);
            std::fflush(stdout);
        }
        return 0;
    }

    if (argc >= 2 && std::string(argv[1]) == "export_k5_one") {
        int N = std::stoi(argv[2]);
        bool mf = (std::stoi(argv[3]) != 0);
        uint64_t limit = std::stoull(argv[4]);
        std::string outPath = argv[5];
        auto t0 = std::chrono::steady_clock::now();
        Game G(5, N);
        Solver S(G, limit);
        int r = S.solve(0, 0, mf);
        if (S.aborted) {
            std::printf("k=5 N=%d %s TIMEOUT\n", N, mf ? "MF" : "BF");
            return 1;
        }
        auto [root, rfl] = S.buildCompactDAG(0, 0, mf, r);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        S.saveCompactDAG(outPath, root, rfl, r, mf);
        std::printf("k=5 N=%d %s => %s | search_nodes=%llu | compact_DAG=%zu | %.3fs -> %s\n",
                    N, mf ? "MF" : "BF", r == +1 ? "Maker" : "Breaker",
                    (unsigned long long)S.nodes, S.dagNodes.size(), dt, outPath.c_str());
        return 0;
    }

    return 0;
}
