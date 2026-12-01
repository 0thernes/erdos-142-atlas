// SPDX-License-Identifier: Apache-2.0
// Positive-prefix certificates with checkpoints after blocks of occupied sites.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <fstream>
#include <stdexcept>
#include <string_view>
#include <tuple>
#include <vector>

using U64 = std::uint64_t;
using U32 = std::uint32_t;

struct State { U64 recent; U32 blocked; U32 score; };
constexpr U32 queued = U32{1} << 31;
constexpr U32 valueMask = queued - 1;
U64 mask(int n) { return (U64{1} << n) - 1; }

// Bit i of the result is bit 2i of w.
U32 evenPositions(U64 w) {
    w &= 0x5555555555555555ULL;
    w = (w | (w >> 1)) & 0x3333333333333333ULL;
    w = (w | (w >> 2)) & 0x0f0f0f0f0f0f0f0fULL;
    w = (w | (w >> 4)) & 0x00ff00ff00ff00ffULL;
    w = (w | (w >> 8)) & 0x0000ffff0000ffffULL;
    return static_cast<U32>(w | (w >> 16));
}

U64 mix(U64 x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

class Search {
    int d, p, q, firstDepth, blockDepth;
    U64 recentMask, futureMask;
    std::vector<State> table;
    std::deque<U32> work;
    bool verifying = false;
    U32 count = 0, peak = 0;
    U64 generated = 0, checked = 0, leaves = 0;

    U32 find(U64 recent, U32 blocked) const {
        U32 slotMask = static_cast<U32>(table.size()-1);
        U32 i = static_cast<U32>(mix(recent ^ (U64(blocked)*0x9e3779b97f4a7c15ULL))) & slotMask;
        while (table[i].score && (table[i].recent != recent || table[i].blocked != blocked))
            i = (i+1) & slotMask;
        return i;
    }
    void checkpoint(U64 recent, U32 blocked, U32 score) {
        U32 j = find(recent, blocked);
        State& entry = table[j];
        if (verifying) {
            ++leaves;
            if ((entry.score & valueMask) < score) throw std::logic_error("uncovered checkpoint");
            return;
        }
        if (!entry.score) {
            if (count == (table.size()/8)*7) throw std::length_error("checkpoint table");
            ++count;
            entry = {recent,blocked,0};
        }
        if (score > (entry.score & valueMask)) {
            if (!(entry.score & queued)) work.push_back(j);
            entry.score = score | queued;
        }
    }
    void walk(U64 recent, U32 blocked, U32 score, int depth) {
        if (verifying) {
            ++checked;
            if (score > peak) throw std::logic_error("intermediate score exceeds cap");
        } else {
            ++generated;
            if (score > 100000) throw std::length_error("score budget");
            peak = std::max(peak,score);
        }
        if (!depth) { checkpoint(recent,blocked,score); return; }
        int maxGap = 1 + (score-1)/p;
        for (int g=1; g<=maxGap; ++g) {
            if (g<=d && ((blocked>>(g-1))&1)) continue;
            // At the new one, a previous pair of ages e and 2e blocks
            // the future point e. Every previously blocked point shifts by g.
            U64 shifted = g<=2*d ? recent<<g : 0;
            U32 fresh = static_cast<U32>(((shifted & evenPositions(shifted))>>1) & futureMask);
            U32 old = g<d ? blocked>>g : 0;
            walk(1 | (shifted & recentMask),old | fresh,score + q - static_cast<U32>(p)*g,depth-1);
        }
    }

public:
    Search(int d, int p, int q, int first, int block, int bits) :
        d(d),p(p),q(q),firstDepth(first),blockDepth(block),
        recentMask(mask(2*d)),futureMask(mask(d)),table(U32{1}<<bits) {}
    void writeCertificate(const char* path) const {
        std::ofstream out(path,std::ios::binary|std::ios::trunc);
        out.exceptions(std::ios::failbit|std::ios::badbit);
        out.write("AP4BLOCK",8);
        auto write = [&](U64 value,int bytes) {
            for (int i=0;i<bytes;++i) { out.put(static_cast<char>(value & 255)); value >>= 8; }
        };
        for (U32 x : {U32(d),U32(p),U32(q),U32(firstDepth),U32(blockDepth),peak,count}) write(x,4);
        // Hash slots depend on table capacity. Numeric key order is canonical
        // and puts similar consecutive occupancy masks near each other for XZ.
        std::vector<State> rows;
        rows.reserve(count);
        for (const State& row : table)
            if (row.score) rows.push_back(row);
        std::sort(rows.begin(), rows.end(), [](const State& a, const State& b) {
            return std::tie(a.recent, a.blocked) < std::tie(b.recent, b.blocked);
        });
        for (const State& s : rows) {
            write(s.recent,8); write(s.blocked,4); write(s.score,4);
        }
        out.close();
    }
    int run(const char* output) {
        try {
            walk(1,0,q-p,firstDepth);
            while (!work.empty()) {
                U32 i=work.front(); work.pop_front();
                State& s=table[i]; s.score &= valueMask;
                walk(s.recent,s.blocked,s.score,blockDepth);
            }
        } catch (const std::length_error& e) {
            std::printf("LIMIT reason=%s states=%u generated=%llu max=%u\n",e.what(),count,
                        static_cast<unsigned long long>(generated),peak);
            return 1;
        }
        // A second pass starts from every stored label, checks every internal
        // score, and demands a dominating stored successor at all block ends.
        verifying=true;
        walk(1,0,q-p,firstDepth);
        for (const State& s: table) {
            if (s.score & queued) throw std::logic_error("pending checkpoint");
            if (s.score) walk(s.recent,s.blocked,s.score,blockDepth);
        }
        std::printf("UPPER D=%d p=%d q=%d first=%d block=%d checkpoints=%u generated=%llu checked=%llu leaves=%llu max=%u\n",
                    d,p,q,firstDepth,blockDepth,count,static_cast<unsigned long long>(generated),
                    static_cast<unsigned long long>(checked),static_cast<unsigned long long>(leaves),peak);
        if (output) writeCertificate(output);
        return 0;
    }
};

int arg(const char* s) {
    std::string_view v(s); int n=0;
    auto [end,error]=std::from_chars(v.data(),v.data()+v.size(),n);
    if (error!=std::errc{} || end!=v.data()+v.size()) throw std::invalid_argument("invalid integer");
    return n;
}

int main(int argc,char** argv) {
    try {
        if (argc!=7 && argc!=8) throw std::invalid_argument("usage: checkpoint D p q first_depth block_depth log2_capacity [certificate]");
        int d=arg(argv[1]),p=arg(argv[2]),q=arg(argv[3]),f=arg(argv[4]),b=arg(argv[5]),bits=arg(argv[6]);
        if (d<1 || d>26 || p<1 || q<=p || q>10000 || f<0 || f>128 || b<1 || b>64 || bits<3 || bits>29)
            throw std::invalid_argument("require 1<=D<=26, 0<p<q<=10000, first=0..128, block=1..64, bits=3..29");
        return Search(d,p,q,f,b,bits).run(argc==8 ? argv[7] : nullptr);
    } catch (const std::exception& e) { std::fprintf(stderr,"%s\n",e.what()); return 2; }
}
