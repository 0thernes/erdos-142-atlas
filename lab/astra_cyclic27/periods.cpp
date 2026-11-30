// A cyclic-density decision procedure with a ballot-prefix rotation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
using Mask = unsigned __int128;  // GCC or Clang, for periods up to 126
Mask bit(int i) { return Mask{1} << i; }
int first(Mask m) {
    Word lo = static_cast<Word>(m);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<Word>(m >> 64));
}

class CyclicSearch {
    static constexpr int chunk = 6;
    using Chunk = std::array<Mask, 1 << chunk>;
    int n, cutoff, goal, chunks;
    std::vector<std::vector<Chunk>> completions;
    std::vector<Mask> conflicts, deadline;
    Mask all;
    bool possible = true;
    std::uint64_t nodes = 0;

    bool dfs(Mask selected, int size, Mask available) {
        ++nodes;
        if (size == goal) return true;
        Mask next = available & deadline[size];
        while (next) {
            int x = first(next);
            next &= next - 1;
            available &= available - 1;
            Mask forbidden = conflicts[x];
            Mask s = selected;
            for (int i = 0; s; ++i, s >>= chunk)
                forbidden |= completions[x][i][static_cast<unsigned>(s) & 63u];
            if (dfs(selected | bit(x), size + 1, available & ~forbidden)) return true;
        }
        return false;
    }

public:
    CyclicSearch(int p, int dmax, int m): n(p), cutoff(dmax), goal(m), chunks((p+5)/6),
        completions(n, std::vector<Chunk>(chunks)), conflicts(n), deadline(goal), all(bit(n)-1) {
        if (n < 1 || n > 126 || cutoff < 1 || goal < 1 || goal > n)
            throw std::invalid_argument("cyclic instance outside supported range");
        for (int size = 0; size < goal; ++size)
            deadline[size] = bit(size * n / goal + 1) - 1;
        std::vector<std::vector<Mask>> pair(n, std::vector<Mask>(n));
        for (int i = 0; i < n; ++i) for (int d = 1; d <= cutoff; ++d) {
            int j = (i + d) % n, k = (j + d) % n;
            if (i == j) { possible = false; continue; } // the whole period is forbidden
            if (i == k) { conflicts[i] |= bit(j); conflicts[j] |= bit(i); continue; }
            std::array<int,3> edge{i,j,k};
            for (int a : edge) for (int b : edge) if (a != b)
                pair[a][b] |= bit(i + j + k - a - b);
        }
        for (int x = 0; x < n; ++x)
            for (int i = 0; i < chunks; ++i)
                for (unsigned msk = 1; msk < 64; ++msk) {
                    int y = 6*i + std::countr_zero(msk);
                    completions[x][i][msk] = completions[x][i][msk & (msk-1)] |
                        (y < n ? pair[x][y] : 0);
                }
    }
    bool run() { return possible && dfs(0, 0, all); }
    std::uint64_t visits() const { return nodes; }
};

bool brute(int p, int cutoff, int m) {
    for (unsigned mask = 0; mask < (1u << p); ++mask) {
        if (std::popcount(mask) != m) continue;
        bool ok = true;
        for (int i = 0; i < p && ok; ++i) for (int d = 1; d <= cutoff; ++d) {
            unsigned edge = (1u << i) | (1u << ((i+d) % p)) | (1u << ((i+2*d) % p));
            if ((mask & edge) == edge) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}
int main(int argc, char** argv) {
    int limit = argc == 2 ? std::stoi(argv[1]) : 100;
    if (limit < 28 || limit > 126 || argc > 2) throw std::invalid_argument("period limit 28..126");
    for (int p = 1; p <= 13; ++p) for (int d = 1; d <= 6; ++d)
        for (int m = 1; m <= p; ++m)
            if (CyclicSearch(p,d,m).run() != brute(p,d,m)) throw std::runtime_error("small case");
    std::cout << "Checked all targets at periods 1..13 and cutoffs 1..6." << std::endl;
    std::cout << "period,target,attainable,search_nodes" << std::endl;
    for (int p = 28; p <= limit; ++p) {
        int m = 2*p/7 + 1;
        if (1321*m > 384*p) continue;
        CyclicSearch s(p,27,m);
        bool feasible = s.run();
        std::cout << p << ',' << m << ',' << feasible << ',' << s.visits() << std::endl;
        if (feasible) return 1;
    }
}
