// SPDX-License-Identifier: Apache-2.0
// Standalone positive-strategy checker. No search engine or external libraries.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>
#include <utility>

using Mask = std::uint32_t;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr char alphabet[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdef";

struct Replay {
    std::vector<Mask> lines;
    std::unordered_set<std::uint64_t> seen;
    std::string row;
    std::size_t pos=0, replies=0, immediate=0, forks=0;

    int n;
    explicit Replay(int size) : n(size) {
        // Enumerate by endpoints, independently of the generator.
        for (int lo=0; lo<n; ++lo) for (int hi=lo+4; hi<n; hi+=4) {
            Mask line=0;
            for (int i=lo; i<=hi; i+=(hi-lo)/4) line |= bit(i);
            lines.push_back(line);
        }
        if (lines.size()!=(n==32 ? 112u : 105u)) throw std::runtime_error("wrong edge count");
    }

    // At the start of a Maker turn a missing singleton wins immediately.
    // Two distinct missing pairs sharing a cell give a two-move win.
    bool tactical(Mask m, Mask b) {
        std::array<Mask,32> partners{};
        for (Mask edge : lines) {
            if (edge & b) continue;
            Mask need = edge & ~m;
            int count = std::popcount(need);
            if (count<=1) { ++immediate; return true; }
            if (count==2) {
                int u = std::countr_zero(need);
                int v = 31 - std::countl_zero(need);
                partners[u] |= bit(v);
                partners[v] |= bit(u);
                if (std::popcount(partners[u])>=2 || std::popcount(partners[v])>=2) {
                    ++forks;
                    return true;
                }
            }
        }
        return false;
    }

    void visit(Mask m, Mask b) {
        if (tactical(m,b)) return;
        // Strict growth of m on recursive calls rules out cyclic dependencies.
        if (!seen.insert((std::uint64_t{b}<<32)|m).second) return;
        if (pos==row.size()) throw std::runtime_error("missing Maker move");
        auto x = std::string_view(alphabet).find(row[pos++]);
        if (x>=std::size_t(n) || ((m|b)&bit(int(x)))) throw std::runtime_error("illegal Maker move");
        m |= bit(int(x));
        Mask free = ~(m|b) & (n==32 ? UINT32_MAX : bit(31)-1);
        if (!free) throw std::runtime_error("no reply and no win");
        for (int y=0; y<n; ++y) if (free&bit(y)) {
            ++replies;
            visit(m,b|bit(y));
        }
    }
};

int main(int argc, char** argv) {
    bool counter=argc==3 && std::string_view(argv[2])=="--counter";
    if (argc!=2 && !counter) return 2;
    std::ifstream in(argv[1]);
    if (!in) return 2;
    int b=0;
    try {
        Replay v(counter ? 31 : 32);
        // The file supplies only moves. The checker fixes every required root.
        std::vector<std::pair<int,int>> roots{{7,15},{7,17},{7,21},{11,21}};
        for (int y=1; y<=31; ++y) {
            if (y!=9 && y!=16 && y!=11 && y!=15) roots.emplace_back(9,y);
        }
        if (roots.size()!=31) throw std::runtime_error("bad obstruction");
        const int rows=counter ? int(roots.size()) : 16;
        std::size_t moves=0;
        for (; b<rows; ++b) {
            if (!std::getline(in,v.row)) throw std::runtime_error("missing opening");
            if (!v.row.empty() && v.row.back()=='\r') v.row.pop_back();
            v.seen.clear();
            v.pos=0;
            auto [x,y] = roots[b];
            if (counter) v.visit(bit(x-1), bit(15) | bit(y-1));
            else v.visit(0,bit(b));
            if (v.pos!=v.row.size()) throw std::runtime_error("unused moves");
            moves+=v.pos;
            if (v.row.empty()) throw std::runtime_error("empty row");
            if (counter) std::cout<<"B1=16 M1="<<x<<" B2="<<y<<" M2=";
            else std::cout<<"B1="<<b+1<<" M1=";
            std::cout<<std::string_view(alphabet).find(v.row[0])+1
                     <<" moves="<<v.pos<<'\n';
        }
        if (std::getline(in,v.row) || !in.eof()) throw std::runtime_error("trailing data or read failure");
        std::cout<<"PASS openings="<<rows<<" moves="<<moves<<" replies="<<v.replies
                 <<" immediate="<<v.immediate<<" forks="<<v.forks<<'\n';
    } catch (std::exception const& e) {
        std::cerr<<"FAIL opening "<<b+1<<": "<<e.what()<<'\n';
        return 1;
    }
}
