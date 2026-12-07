// SPDX-License-Identifier: Apache-2.0
// Fast multi-start periodic k-AP-free word finder for bounded-difference ladders (k=9 D=9..14, k=8 D=10..13).
// Every reported witness is exhaustively verified over ALL a in [0, P-1] and ALL d in [1, max(D, 2*P)].
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

static int first_ap_step(const std::vector<int> &w, int K, int maxD) {
    int P = (int)w.size();
    for (int d = 1; d <= maxD; ++d) {
        for (int a = 0; a < P; ++a) {
            bool ok = true;
            for (int j = 0; j < K; ++j) {
                if (!w[(a + j * d) % P]) { ok = false; break; }
            }
            if (ok) return d;
        }
    }
    return -1;
}

static void search_KD(int K, int D, const std::vector<int> &periods, int restarts = 120) {
    double bestDens = 0.0;
    int bestP = 0, bestW = 0, bestFap = 0;
    std::string bestWord;
    std::mt19937_64 rng(0x20261207ULL ^ (K * 1009 + D * 37));

    for (int P : periods) {
        // Build list of cyclic K-APs of step 1..D (as bitsets or small arrays)
        struct AP { int idx[10]; };
        std::vector<AP> aps;
        std::vector<std::vector<int>> adj(P);
        for (int d = 1; d <= D; ++d) {
            for (int a = 0; a < P; ++a) {
                AP ap;
                bool dup = false;
                for (int j = 0; j < K; ++j) ap.idx[j] = (a + j * d) % P;
                // Keep all (a, d)
                int id = (int)aps.size();
                aps.push_back(ap);
                // deduplicate vertex membership in adj
                for (int j = 0; j < K; ++j) {
                    int v = ap.idx[j];
                    if (adj[v].empty() || adj[v].back() != id) adj[v].push_back(id);
                }
                (void)dup;
            }
        }
        int nAP = (int)aps.size();

        // Also test algebraic candidates: gcd-free & base-q digit avoidance!
        auto try_word = [&](const std::vector<int> &w) {
            int ones = 0;
            for (int x : w) ones += x;
            double dens = (double)ones / P;
            if (dens <= bestDens + 1e-12 && !(dens >= bestDens - 1e-12 && P < bestP)) return;
            int fap = first_ap_step(w, K, std::max(D, 2 * P));
            if (fap == -1 || fap > D) {
                if (dens > bestDens + 1e-12 || (dens >= bestDens - 1e-12 && (fap > bestFap || (fap == bestFap && P < bestP)))) {
                    bestDens = dens; bestP = P; bestW = ones; bestFap = fap;
                    bestWord.clear();
                    for (int x : w) bestWord.push_back(x ? '1' : '0');
                }
            }
        };

        // Greedy randomized hitting-set (minimum zeros to hit every cyclic K-AP of step 1..D)
        for (int r = 0; r < restarts; ++r) {
            std::vector<int> w(P, 1);
            std::vector<int> zeroCount(nAP, 0);
            int uncovered = nAP;
            // Start with 1 random zero
            int z0 = (int)(rng() % P);
            w[z0] = 0;
            for (int id : adj[z0]) {
                if (zeroCount[id] == 0) uncovered--;
                zeroCount[id]++;
            }
            while (uncovered > 0) {
                int bestV = -1, bestGain = -1, ties = 0;
                for (int v = 0; v < P; ++v) {
                    if (!w[v]) continue;
                    int gain = 0;
                    for (int id : adj[v]) if (zeroCount[id] == 0) gain++;
                    if (gain > bestGain) { bestGain = gain; bestV = v; ties = 1; }
                    else if (gain == bestGain) {
                        ties++;
                        if ((int)(rng() % ties) == 0) bestV = v;
                    }
                }
                if (bestV == -1 || bestGain == 0) break;
                w[bestV] = 0;
                for (int id : adj[bestV]) {
                    if (zeroCount[id] == 0) uncovered--;
                    zeroCount[id]++;
                }
            }
            // Local search: try flipping a zero back to 1 (redundant zero removal), then 2-for-1 swaps!
            bool improved = true;
            while (improved) {
                improved = false;
                for (int v = 0; v < P; ++v) {
                    if (w[v]) continue;
                    bool canRestore = true;
                    for (int id : adj[v]) if (zeroCount[id] <= 1) { canRestore = false; break; }
                    if (canRestore) {
                        w[v] = 1;
                        for (int id : adj[v]) zeroCount[id]--;
                        improved = true;
                    }
                }
                if (improved) continue;
                // Try 2 zeros -> 1 zero swap
                std::vector<int> zeros;
                for (int v = 0; v < P; ++v) if (!w[v]) zeros.push_back(v);
                std::shuffle(zeros.begin(), zeros.end(), rng);
                for (size_t i = 0; i < zeros.size() && !improved; ++i) {
                    for (size_t j = i + 1; j < zeros.size() && !improved; ++j) {
                        int u = zeros[i], v = zeros[j];
                        std::vector<int> broken;
                        for (int id : adj[u]) zeroCount[id]--;
                        for (int id : adj[v]) zeroCount[id]--;
                        for (int id : adj[u]) if (zeroCount[id] == 0) broken.push_back(id);
                        for (int id : adj[v]) if (zeroCount[id] == 0) broken.push_back(id);
                        // Find a single 1 that hits all broken
                        int fixer = -1;
                        for (int cand = 0; cand < P; ++cand) {
                            if (!w[cand] || cand == u || cand == v) continue;
                            bool hitsAll = true;
                            for (int bid : broken) {
                                bool found = false;
                                for (int t = 0; t < K; ++t) if (aps[bid].idx[t] == cand) { found = true; break; }
                                if (!found) { hitsAll = false; break; }
                            }
                            if (hitsAll) { fixer = cand; break; }
                        }
                        if (fixer != -1) {
                            w[u] = 1; w[v] = 1; w[fixer] = 0;
                            for (int id : adj[fixer]) zeroCount[id]++;
                            improved = true;
                        } else {
                            for (int id : adj[u]) zeroCount[id]++;
                            for (int id : adj[v]) zeroCount[id]++;
                        }
                    }
                }
            }
            try_word(w);
        }
    }
    std::printf("BEST k=%d D=%2d => %d/%d (%.6f) first_ap=%d word=%s\n",
                K, D, bestW, bestP, bestDens, bestFap, bestWord.c_str());
    std::fflush(stdout);
}

int main() {
    std::vector<int> ps;
    for (int p = 7; p <= 90; ++p) ps.push_back(p);
    std::printf("=== Periodic Witness Search: k=9 D=7..14 ===\n");
    for (int D = 7; D <= 14; ++D) search_KD(9, D, ps, 60);
    std::printf("=== Periodic Witness Search: k=8 D=10..14 ===\n");
    for (int D = 10; D <= 14; ++D) search_KD(8, D, ps, 60);
    return 0;
}
