// Exact maximum independent-set certificate for four-term right progressions in H_4.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
Mask bit(int x) { return Mask{1} << x; }
using Edge = std::array<int,4>;

int mul(int u, int v, int m) {
    int x = u/(m*m), y = (u/m)%m, z = u%m;
    int a = v/(m*m), b = (v/m)%m, c = v%m;
    return (((x+a)%m)*m + (y+b)%m)*m + (z+c+x*b)%m;
}

std::set<Edge> supports(int m) {
    std::set<Edge> out, rev, rot;
    int ordered = 0, n = m*m*m;
    for (int g = 1; g < n; ++g) for (int a = 0; a < n; ++a) {
        Edge word{a};
        for (int j = 1; j <= 3; ++j) word[j] = mul(word[j-1],g,m);
        auto edge = word;
        std::sort(edge.begin(),edge.end());
        if (std::adjacent_find(edge.begin(),edge.end()) != edge.end()) continue;
        ++ordered;
        out.insert(edge);
        auto opposite = word;
        std::reverse(opposite.begin(),opposite.end());
        rev.insert(std::min(word,opposite));
        auto canon = word;
        for (int i=1; i<4; ++i) {
            std::rotate(word.begin(),word.begin()+1,word.end());
            canon=std::min(canon,word);
        }
        rot.insert(canon);
    }
    std::cout << "H" << m << " ordered=" << ordered << " rotations=" << rot.size()
              << " reversals=" << rev.size() << " supports=" << out.size() << std::endl;
    return out;
}

using TriplesBySite = std::array<std::vector<Mask>,32>;
using PairsBySite = std::array<Mask,32>;
class Certificate {
    TriplesBySite internal[2];
    std::vector<std::pair<Mask,Mask>> crossing;
    std::array<std::uint64_t,33> heavy{};
    std::array<int,2> internal_count{};
    std::uint64_t right_nodes=0,left_nodes=0;

    Mask next_candidates(int side, int x, Mask chosen, Mask available) {
        for (Mask other : internal[side][x]) {
            Mask missing = other & ~chosen;
            if (std::has_single_bit(missing)) available &= ~missing;
        }
        return available;
    }

    bool extend_right(const PairsBySite& conflicts, Mask chosen, Mask available, int need) {
        ++right_nodes;
        if (need == 0) return true;
        while (std::popcount(available) >= need) {
            int x = std::countr_zero(available); available &= available - 1;
            Mask next = next_candidates(1,x,chosen,available & ~conflicts[x]);
            if (extend_right(conflicts,chosen|bit(x),next,need-1)) return true;
        }
        return false;
    }

    void test_left(Mask chosen, int size) {
        ++heavy[size];
        PairsBySite conflicts{};
        for (auto [even,odd] : crossing) if ((chosen & even) == even) {
            int x=std::countr_zero(odd), y=std::countr_zero(odd & (odd-1));
            conflicts[x] |= bit(y); conflicts[y] |= bit(x);
        }
        if (extend_right(conflicts,0,~Mask{0},33-size))
            throw std::runtime_error("found a feasible set of size 33");
    }

    void extend_left(Mask chosen, Mask available, int size) {
        ++left_nodes;
        if (size >= 17) test_left(chosen,size);
        while (available && size + std::popcount(available) >= 17) {
            int x=std::countr_zero(available); available &= available-1;
            extend_left(chosen|bit(x),next_candidates(0,x,chosen,available),size+1);
        }
    }

public:
    explicit Certificate(const std::set<Edge>& edges) {
        for (auto e : edges) {
            Mask sides[2]{};
            for (int v:e) {
                int x=v/16, y=v/4%4, z=v%4;
                sides[y%2] |= bit(8*x+4*(y/2)+z);
            }
            if (sides[0] && sides[1]) {
                if (std::popcount(sides[0])!=2 || std::popcount(sides[1])!=2)
                    throw std::runtime_error("invalid crossing edge form");
                crossing.emplace_back(sides[0],sides[1]);
            } else {
                int side=sides[0] ? 0 : 1;
                ++internal_count[side];
                for (Mask rest=sides[side];rest;rest &= rest-1) {
                    int x=std::countr_zero(rest);
                    internal[side][x].push_back(sides[side]^bit(x));
                }
            }
        }
    }
    void run() {
        std::cout << "internal=" << internal_count[0] << ',' << internal_count[1]
                  << " crossing=" << crossing.size() << std::endl;
        extend_left(0,~Mask{0},0);
        for (int j=17;j<=32;++j) if(heavy[j]) std::cout << "heavy["<<j<<"]="<<heavy[j]<<" ";
        std::cout << "\nleft nodes="<<left_nodes<<" right nodes="<<right_nodes<<"\n";
    }
};

int main() {
    supports(3); auto edges=supports(4); supports(5);
    std::set<int> witness{0,4,5,6,9,11,12,13,14,16,18,20,21,22,24,26,
                          33,35,36,37,38,40,44,45,46,48,50,56,58,60,61,62};
    if(witness.size()!=32) throw std::runtime_error("incorrect lower witness size");
    for(auto e:edges)
        if(std::all_of(e.begin(),e.end(),[&](int v){ return witness.count(v)!=0; }))
            throw std::runtime_error("invalid lower witness");
    Certificate(edges).run();
    std::cout << "H4 optimum 32/64\n";
}
