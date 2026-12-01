// AI-assisted working code, not peer-reviewed.
// Written for the user by claude-fable-5-2 (delta update, reader "lab-other"), 2026-12-01 PT.
// Own implementation; no code of any other team is used or run.
//
// Inclusion-maximal k-AP-free subsets of I_N = {0, ..., N-1} (APs with positive common difference,
// k distinct terms).  For every N in [1, Nmax] the program enumerates every k-AP-free subset S of
// I_N, keeps the inclusion-maximal ones (no point of I_N \ S can be added), and for each maximal S
// checks the claims under test:
//   (cover)  every x in I_N is 2u - v for some u, v in S            [claimed for k >= 4]
//   (square) N <= |S|^2
//   (parity) for each parity b: |{x in I_N : x = b mod 2}| <= |S| * |{v in S : v = b mod 2}|
//   (odd)    if |S| is odd then N <= |S|(|S|-1) + 1
// Output: one JSON object with, per N, the number of maximal sets, the minimum size, the number of
// maximal sets of minimum size, and the number of violations of each claim.
//
// Usage: sat_check k Nmax        (Nmax <= 26)

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

typedef uint32_t U32;

static int K, N;
static std::vector<U32> aps;                 // masks of all k-APs inside I_N
static std::vector<std::vector<U32>> endAt;  // APs whose largest term is x
static unsigned long long n_free, n_max, n_min, v_cover, v_square, v_parity, v_odd;
static int min_size;

static void finish(U32 S) {
    ++n_free;
    // blocked points: x not in S such that some AP has all its other terms in S
    U32 blocked = 0;
    for (U32 a : aps) {
        U32 miss = a & ~S;
        if (miss && !(miss & (miss - 1))) blocked |= miss;
    }
    U32 all = (N == 32) ? 0xffffffffu : ((1u << N) - 1);
    if ((S | blocked) != all) return;        // some point can still be added
    ++n_max;
    int s = __builtin_popcount(S);
    if (s < min_size) { min_size = s; n_min = 0; }
    if (s == min_size) ++n_min;
    // cover
    U32 cov = 0;
    for (int u = 0; u < N; ++u) if ((S >> u) & 1u)
        for (int v = 0; v < N; ++v) if ((S >> v) & 1u) {
            int x = 2 * u - v;
            if (x >= 0 && x < N) cov |= 1u << x;
        }
    if (cov != all) ++v_cover;
    if (N > s * s) ++v_square;
    int sb[2] = {0, 0}, ib[2] = {0, 0};
    for (int x = 0; x < N; ++x) { ++ib[x & 1]; if ((S >> x) & 1u) ++sb[x & 1]; }
    if (ib[0] > s * sb[0] || ib[1] > s * sb[1]) ++v_parity;
    if ((s & 1) && N > s * (s - 1) + 1) ++v_odd;
}

static void rec(int x, U32 S) {
    if (x == N) { finish(S); return; }
    rec(x + 1, S);
    bool ok = true;
    for (U32 a : endAt[x]) if (((a & ~(1u << x)) & ~S) == 0) { ok = false; break; }
    if (ok) rec(x + 1, S | (1u << x));
}

int main(int argc, char** argv) {
    if (argc != 3) { std::fprintf(stderr, "usage: sat_check k Nmax\n"); return 2; }
    K = std::atoi(argv[1]);
    int nmax = std::atoi(argv[2]);
    if (K < 3 || K > 8 || nmax < 1 || nmax > 26) return 2;
    std::printf("{\"k\": %d, \"rows\": [", K);
    unsigned long long total = 0, tv = 0;
    for (N = 1; N <= nmax; ++N) {
        aps.clear(); endAt.assign(N, std::vector<U32>());
        for (int d = 1; (K - 1) * d <= N - 1; ++d)
            for (int a = 0; a + (K - 1) * d <= N - 1; ++a) {
                U32 m = 0;
                for (int j = 0; j < K; ++j) m |= 1u << (a + j * d);
                aps.push_back(m);
                endAt[a + (K - 1) * d].push_back(m);
            }
        n_free = n_max = n_min = v_cover = v_square = v_parity = v_odd = 0;
        min_size = 1000;
        rec(0, 0);
        total += n_max;
        tv += v_cover + v_square + v_parity + v_odd;
        std::printf("%s{\"N\": %d, \"free_sets\": %llu, \"maximal_sets\": %llu, \"min_size\": %d, \"min_count\": %llu, "
                    "\"viol_cover\": %llu, \"viol_square\": %llu, \"viol_parity\": %llu, \"viol_odd\": %llu}",
                    N == 1 ? "" : ", ", N, n_free, n_max, min_size, n_min, v_cover, v_square, v_parity, v_odd);
    }
    std::printf("], \"maximal_sets_total\": %llu, \"violations_total\": %llu}\n", total, tv);
    return 0;
}
