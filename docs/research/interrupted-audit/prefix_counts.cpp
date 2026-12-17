// All intervals share one search. An independent set with largest element
// t first occurs at length t+1. It is maximal until its first legal extension
// enters the interval, including possible extensions to the left of t.
#include <cstdint>
#include <iostream>
using Bits = std::uint64_t;
constexpr int N = 40;
constexpr Bits bit(int x) { return Bits(1) << x; }
constexpr Bits universe = bit(N) - 1;
Bits completes[N][N];
std::int64_t counts[N+2][N+1], maximal[N+2][N+1];

void visit(Bits members, Bits available, int start, int size) {
    ++counts[start][size];
    int stop = available ? __builtin_ctzll(available) : N;
    if (start <= stop) {
        ++maximal[start][size];
        --maximal[stop+1][size];
    }
    for (Bits more = available & ~(bit(start)-1); more; more &= more-1) {
        int x = __builtin_ctzll(more);
        Bits blocked = bit(x);
        for (Bits rest = members; rest; rest &= rest-1)
            blocked |= completes[__builtin_ctzll(rest)][x];
        visit(members | bit(x), available & ~blocked, x+1, size+1);
    }
}

int main() {
    for (int i = 0; i < N; ++i)
        for (int d = 1; i+2*d < N; ++d) {
            completes[i][i+d] |= bit(i+2*d);
            completes[i][i+2*d] |= bit(i+d);
            completes[i+d][i+2*d] |= bit(i);
        }
    visit(0, universe, 0, 0);
    for (int n = 1; n <= N; ++n)
        for (int k = 0; k <= n; ++k) {
            counts[n][k] += counts[n-1][k];
            maximal[n][k] += maximal[n-1][k];
            std::cout << n << ' ' << k << ' ' << counts[n][k] << ' ' << maximal[n][k] << '\n';
        }
}
