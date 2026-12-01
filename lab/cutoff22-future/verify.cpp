// SPDX-License-Identifier: Apache-2.0
// Independent AP4BLOCK reader. Rebuild each internal word using its last 3D bits.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <stdexcept>
#include <tuple>
#include <vector>
using U64 = std::uint64_t;
using U32 = std::uint32_t;
using History = unsigned __int128;

struct Row { U64 occupied; U32 forbidden, label; };
auto key(const Row& r) { return std::tie(r.occupied, r.forbidden); }

U64 integer(std::istream& in, unsigned bytes) {
    U64 value = 0;
    for (unsigned i=0;i<bytes;++i) {
        int next = in.get();
        if (next==std::char_traits<char>::eof()) throw std::runtime_error("truncated integer");
        value |= U64(next) << (8*i);
    }
    return value;
}

class Verifier {
    U32 d, p, q, initial, stride, cap;
    History historyMask;
    U64 recentMask, visits = 0, leaves = 0;
    U32 maxSeen = 0;
    std::vector<Row> rows;

    // For step e, the old sites lie at ages e-g, 2e-g, 3e-g.
    bool completes(History word, U32 gap) const {
        if (gap>d) return false;
        U64 candidates = static_cast<U64>(word) & ((U64{1} << (d-gap+1))-1);
        while (candidates) {
            U32 a = __builtin_ctzll(candidates);
            candidates &= candidates-1;
            U32 e = a+gap;
            if (((word>>(a+e))&1) && ((word>>(a+2*e))&1)) return true;
        }
        return false;
    }
    void check(History word, U32 inherited, U32 value, U32 remaining) {
        ++visits;
        if (value>cap) throw std::runtime_error("interior score exceeds claimed cap");
        maxSeen=std::max(maxSeen,value);
        if (remaining==0) {
            ++leaves;
            U32 forbidden=inherited;
            for (U32 t=1;t<=d;++t) if (completes(word,t)) forbidden |= U32{1}<<(t-1);
            Row target{static_cast<U64>(word)&recentMask,forbidden,value};
            auto it=std::lower_bound(rows.begin(),rows.end(),target,
                [](const Row& a,const Row& b){return key(a)<key(b);});
            if (it==rows.end() || key(*it)!=key(target) || it->label<value)
                throw std::runtime_error("missing or underlabelled checkpoint");
            return;
        }
        for (U32 g=1; p*(g-1)<value; ++g) {
            if (g<=d && (inherited & (U32{1}<<(g-1)))) continue;
            if (completes(word,g)) continue;
            History next = g>=3*d ? 1 : ((word<<g)&historyMask)|1;
            check(next,g<d ? inherited>>g : 0,value+q-p*g,remaining-1);
        }
    }
public:
    explicit Verifier(const char* path) {
        std::ifstream f(path,std::ios::binary|std::ios::ate);
        if (!f) throw std::runtime_error("cannot open file");
        auto size=f.tellg(); f.seekg(0);
        char magic[8]; f.read(magic,8);
        if (!f || std::string(magic,8)!="AP4BLOCK") throw std::runtime_error("bad format");
        d=integer(f,4); p=integer(f,4); q=integer(f,4); initial=integer(f,4);
        stride=integer(f,4); cap=integer(f,4);
        U64 n=integer(f,4);
        if (d<1 || d>26 || p<1 || p>=q || q>10000 || initial>128 || stride<1 || stride>64 ||
            cap<q-p || cap>100000 || size!=std::streamoff(36+16*n))
            throw std::runtime_error("invalid parameters or length");
        historyMask=(History{1}<<(3*d))-1; recentMask=(U64{1}<<(2*d))-1;
        rows.reserve(n);
        for (U64 i=0;i<n;++i) {
            Row r{integer(f,8),static_cast<U32>(integer(f,4)),static_cast<U32>(integer(f,4))};
            if (!(r.occupied&1) || r.occupied>recentMask || r.forbidden>=(U32{1}<<d) ||
                r.label<1 || r.label>cap) throw std::runtime_error("invalid checkpoint");
            rows.push_back(r);
        }
        const auto byKey = [](const Row& a, const Row& b) { return key(a) < key(b); };
        // Earlier AP4BLOCK files used hash-slot order.
        if (!std::is_sorted(rows.begin(), rows.end(), byKey))
            std::sort(rows.begin(), rows.end(), byKey);
        for (std::size_t i=1;i<rows.size();++i) if (key(rows[i-1])==key(rows[i]))
            throw std::runtime_error("duplicate checkpoint");
    }
    void verify() {
        check(1,0,q-p,initial);
        for (const Row& r: rows) check(r.occupied,r.forbidden,r.label,stride);
        if (maxSeen!=cap) throw std::runtime_error("incorrect recorded maximum");
        std::printf("VERIFIED D=%u p=%u q=%u max=%u checkpoints=%zu checked=%llu leaves=%llu\n",
             d,p,q,cap,rows.size(),static_cast<unsigned long long>(visits),static_cast<unsigned long long>(leaves));
    }
};
int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::invalid_argument("usage: verify certificate");
        Verifier(argv[1]).verify(); return 0;
    } catch (const std::exception& e) {std::fprintf(stderr,"%s\n",e.what()); return 1;}
}
