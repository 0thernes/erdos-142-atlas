// Fast bitboard extractor of ALL extremal 3-AP-free sets for N = 100 (r3=27),
// N = 104 (r3=28, UNIQUE c_28 = 1 causing world-record top-tail log-concavity failure!),
// and N = 105 (r3=28, c_28 = 2).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

struct U128 {
    uint64_t lo, hi;
    inline bool empty() const { return (lo | hi) == 0; }
    inline int popcnt() const {
        return __builtin_popcountll(lo) + __builtin_popcountll(hi);
    }
    inline int msb() const {
        if (hi) return 64 + (63 - __builtin_clzll(hi));
        return 63 - __builtin_clzll(lo);
    }
    inline void clear_bit(int b) {
        if (b < 64) lo &= ~(1ULL << b);
        else hi &= ~(1ULL << (b - 64));
    }
    inline void set_bit(int b) {
        if (b < 64) lo |= (1ULL << b);
        else hi |= (1ULL << (b - 64));
    }
    inline U128 andnot(const U128& o) const { return {lo & ~o.lo, hi & ~o.hi}; }
};

static int N_cur;
static int R_target;
static int r3_exact[128] = {
    0,1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,9,
    9,9,9,10,10,11,11,11,11,12,12,13,13,13,13,14,14,14,14,15,
    16,16,16,16,16,16,16,16,16,16,17,17,17,18,18,18,18,19,19,19,
    19,19,20,20,20,20,20,20,20,20,21,21,21,22,22,22,22,22,22,22,
    22,23,23,24,24,24,24,24,24,24,24,25,25,25,26,26,26,26,26,27,
    27,27,27,28,28,28,28,28,28,28,28,29
};
static U128 forbid_pair[128][128];
static std::vector<std::vector<int>> found_sets;
static int chosen[40];

static void dfs(int depth, U128 avail) {
    if (depth == R_target) {
        std::vector<int> s(chosen, chosen + depth);
        // Sort ascending 1-indexed
        for (int i = 0; i < (int)s.size(); ++i)
            for (int j = i + 1; j < (int)s.size(); ++j)
                if (s[j] < s[i]) std::swap(s[i], s[j]);
        found_sets.push_back(s);
        return;
    }
    int need = R_target - depth;
    while (!avail.empty()) {
        int b = avail.msb();
        if (r3_exact[b + 1] < need) return;
        if (avail.popcnt() < need) return;
        avail.clear_bit(b);
        U128 next_avail = avail;
        for (int i = 0; i < depth; ++i) {
            next_avail = next_avail.andnot(forbid_pair[chosen[i]][b]);
        }
        chosen[depth] = b;
        dfs(depth + 1, next_avail);
    }
}

static void extract_for(int N, int target) {
    N_cur = N;
    R_target = target;
    found_sets.clear();
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            forbid_pair[i][j] = {0, 0};
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            if (i == j) continue;
            // Given i and j already chosen, forbid any k < min(i,j) or any k forming 3-AP
            int k1 = 2 * i - j;
            if (k1 >= 0 && k1 < N) forbid_pair[i][j].set_bit(k1);
            int k2 = 2 * j - i;
            if (k2 >= 0 && k2 < N) forbid_pair[i][j].set_bit(k2);
            if (((i + j) & 1) == 0) {
                int k3 = (i + j) >> 1;
                if (k3 >= 0 && k3 < N) forbid_pair[i][j].set_bit(k3);
            }
        }
    }
    U128 all = {0, 0};
    for (int i = 0; i < N; ++i) all.set_bit(i);
    dfs(0, all);
    std::printf("{\"N\": %d, \"r3\": %d, \"count\": %zu, \"sets_0idx\": [", N, target, found_sets.size());
    for (size_t si = 0; si < found_sets.size(); ++si) {
        if (si) std::printf(", ");
        std::printf("[");
        for (size_t j = 0; j < found_sets[si].size(); ++j) {
            if (j) std::printf(",");
            std::printf("%d", found_sets[si][j]);
        }
        std::printf("]");
    }
    std::printf("]}\n");
}

int main() {
    std::printf("[\n");
    extract_for(100, 27);
    std::printf(",\n");
    extract_for(104, 28);
    std::printf(",\n");
    extract_for(105, 28);
    std::printf("]\n");
    return 0;
}
