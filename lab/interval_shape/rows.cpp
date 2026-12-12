// All coefficients of the independence polynomial of the 3-AP hypergraph
// on every [1,n] up to a supplied limit. C++20, single thread, no libraries.
// g++ -std=c++20 -O3 -march=native rows.cpp -o rows
// ./rows 58 > rows.csv
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using word = std::uint64_t;
constexpr int cap = 64;  // even binom(64,32) fits in a word
static word by_span[cap+1][cap+1];

// Selected minimum 0, maximum m, cardinality k. In back, bit i denotes
// that m-i was chosen. In next, positive bit i says that m+i fits the
// interval and forms no 3-AP with any two already chosen terms.
static void extend(int m, int k, word back, word next) {
    while (next != 0) {
        const int d = std::countr_zero(next);
        next &= next-1;
        ++by_span[k+1][m+d];
        if (!next) break;
        // Recenter both masks at m+d. Exactly the new obstructions are
        // the reflections of previously chosen terms in m+d.
        const word seen = (back << d) | 1;
        const word allowed = (next >> d) & ~seen;
        if (allowed) extend(m+d, k+1, seen, allowed);
    }
}

int main(int argc, char **argv) {
    const int limit = argc == 2 ? std::atoi(argv[1]) : 0;
    if (limit < 1 || limit > cap) {
        std::fprintf(stderr,"usage: rows LIMIT (1 to %d)\n",cap);
        return 2;
    }
    by_span[1][0] = 1;
    extend(0,1,1,(~word(0) >> (cap-limit)) & ~word(1));
    std::puts("n,k,count");
    for (int n=0; n<=limit; ++n) {
        std::printf("%d,0,1\n",n);
        for (int k=1; k<=n; ++k) {
            // Each normalized set of span s has exactly n-s translations.
            word t = 0;
            for (int s=0; s<n; ++s) t += by_span[k][s]*(n-s);
            std::printf("%d,%d,%llu\n",n,k,(unsigned long long)t);
            if (!t) break;  // hereditary property forces all later zeros
        }
    }
}
