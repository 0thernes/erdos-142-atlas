// SPDX-License-Identifier: Apache-2.0
// Exact k=5 periodic test. Build: c++ -O3 -std=c++20 -mpopcnt period5.cpp -o period5
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask one(int i) { return Mask(1) << i; }
static int period, target;
static Mask all;
static std::vector<Mask> inc[64];
static std::uint64_t visits;

// Choose exactly need more elements in increasing order. Free contains only
// future sites and excludes all sites completing an edge with chosen.
static bool search(Mask chosen, Mask free, int need) {
    ++visits;
    if (!need) {
        std::printf("counterexample period=%d:", period);
        for (int i=0;i<period;++i) if (chosen & one(i)) std::printf(" %d",i);
        std::puts("");
        return true;
    }
    while (std::popcount(free) >= need) {
        int i = std::countr_zero(free);
        free &= free-1;
        Mask next = free;
        for (Mask rest : inc[i]) {
            Mask holes = rest & ~chosen;
            if (!holes) { std::fprintf(stderr, "invalid branch\n"); std::exit(2); }
            if (!(holes & (holes-1))) next &= ~holes;
        }
        if (search(chosen|one(i),next,need-1)) return true;
    }
    return false;
}

// All unit steps are equivalent if the permitted unoriented steps include
// every nonzero residue up to sign, possibly except the unique involution.
// Otherwise only use translations and reversal.
static bool check(int n,int d,int r) {
    period=n;
    target=5*n/9+1;
    all=one(n)-1;
    bool units = 2*d+2>=n;
    std::vector<Mask> edges;
    for (int h=1;h<=d;++h) {
        bool normalized = h==1 || (units && std::gcd(h,n)==1);
        for (int i=0;i<n;++i) {
            Mask e=0;
            for (int j=0;j<(normalized?r+1:5);++j) e |= one((i+h*j)%n);
            edges.push_back(e);
        }
    }
    std::sort(edges.begin(),edges.end());
    edges.erase(std::unique(edges.begin(),edges.end()),edges.end());
    for (auto &v:inc) v.clear();
    Mask chosen=one(r)-1;
    Mask free=all^chosen;
    for (Mask e:edges) {
        Mask holes=e&~chosen;
        if (!holes) return false;
        if (std::has_single_bit(holes)) free &= ~holes;
        for (Mask m=holes;m;m&=m-1) {
            int i=std::countr_zero(m);
            inc[i].push_back(holes^one(i));
        }
    }
    return search(chosen, free, target-r);
}

int main(int argc,char**argv) {
    // At p <= D a point repeats at step p, so the support is empty.
    // At even p <= 2D antipodal pairs are forbidden, so density <= 1/2.
    // Extra optional tests allow 53,54 at D=25. Maximum supported p=63.
    int last=argc>1?std::atoi(argv[1]):52;
    int first=argc>2?std::atoi(argv[2]):26;
    int D=argc>3?std::atoi(argv[3]):25;
    if (D<25 || D>26 || first<26 || last>63 || first>last) return 2;
    for (int n=first;n<=last;++n) {
        if (n<=D || (n%2==0 && n/2<=D)) continue;
        std::printf("D=%d period=%d threshold=%d nodes",D,n,5*n/9+1);
        for (int r=4;r>=2;--r) {
            visits=0;
            if (check(n,D,r)) return 1;
            std::printf(" %llu",(unsigned long long)visits);
            std::fflush(stdout);
        }
        std::puts(" excluded");
        std::fflush(stdout);
    }
}
