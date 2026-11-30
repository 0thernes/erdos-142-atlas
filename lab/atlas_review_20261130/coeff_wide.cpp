// Size-refined integral interval counts by increasing-site enumeration.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word=unsigned __int128;
using Half=std::uint64_t;
constexpr unsigned width=15;
constexpr unsigned mask=(1u<<width)-1;
std::array<std::uint8_t,1u<<width> bound{};
std::array<std::array<Half,128>,128> counts{};
Half nodes=0;
unsigned minimum_size=0;

unsigned first(Word w) {
    return Half(w) ? std::countr_zero(Half(w)) : 64+std::countr_zero(Half(w>>64));
}
unsigned capacity(Word w) {
    unsigned sum=0;
    while(w) { sum+=bound[unsigned(w)&mask]; w >>= width; }
    return sum;
}
void search(Word options, Word reflected, unsigned size) {
    ++nodes;
    while(options) {
        unsigned i=first(options);
        if(size<minimum_size && size+capacity(options >> i)<minimum_size) return;
        options &= options-1;
        Word excluded=i<=63 ? reflected >> (127-2*i) : reflected << (2*i-127);
        if(size+1>=minimum_size) ++counts[i+1][size+1];
        search(options & ~excluded,reflected | (Word(1)<<(127-i)),size+1);
    }
}
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    unsigned n=std::atoi(argv[1]), low=std::atoi(argv[3]);
    minimum_size=std::atoi(argv[2]);
    if(n<1 || n>125 || minimum_size<1 || minimum_size>n || low<1 || low>n) return 2;
    for(unsigned m=1;m<=mask;++m) {
        bool valid=true;
        for(unsigned d=1;2*d<width;++d) if(m & (m>>d) & (m>>(2*d))) valid=false;
        if(valid) bound[m]=std::popcount(m);
        else for(unsigned a=m;a;a&=a-1) bound[m]=std::max(bound[m],bound[m & ~(a & -a)]);
    }
    search((Word(1)<<n)-1,0,0);
    for(unsigned i=1;i<=n;++i) for(unsigned j=minimum_size;j<=n;++j) counts[i][j]+=counts[i-1][j];
    std::cout<<"n,cardinality,count\n";
    for(unsigned i=low;i<=n;++i) for(unsigned j=minimum_size;j<=n;++j)
        if(counts[i][j]) std::cout<<i<<','<<j<<','<<counts[i][j]<<'\n';
    std::cerr<<nodes<<" recursion nodes\n";
}
