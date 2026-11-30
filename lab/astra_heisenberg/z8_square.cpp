// Exact maximum independent-set certificate for four distinct progression terms in (Z/8)^2.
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


std::set<Edge> generate() {
 std::set<Edge> seen;
 for (int x=0;x<8;++x) for (int y=0;y<8;++y)
 for (int u=0;u<8;++u) for (int v=0;v<8;++v) {
  Edge edge;
  for(int i=0;i<4;++i) edge[i]=8*((x+i*u)%8)+(y+i*v)%8;
  std::sort(edge.begin(),edge.end());
  if(std::adjacent_find(edge.begin(),edge.end())==edge.end()) seen.insert(edge);
 }
 return seen;
}
constexpr int target = 29;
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
        if (extend_right(conflicts,0,~Mask{0},target-size))
            throw std::runtime_error("A legal 29-site witness refutes the upper bound");
    }

    void extend_left(Mask chosen, Mask available, int size) {
        ++left_nodes;
        if (size >= (target+1)/2) test_left(chosen,size);
        while (available && size + std::popcount(available) >= (target+1)/2) {
            int x=std::countr_zero(available); available &= available-1;
            extend_left(chosen|bit(x),next_candidates(0,x,chosen,available),size+1);
        }
    }

public:
    explicit Certificate(const std::set<Edge>& edges) {
        for (auto e : edges) {
            Mask sides[2]{};
            for (int v:e) {
                int x=v/8,y=v%8;
                sides[y%2] |= bit(4*x+y/2);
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
        for (int j=(target+1)/2;j<=32;++j) if(heavy[j]) std::cout << "heavy["<<j<<"]="<<heavy[j]<<" ";
        std::cout << "\nleft nodes="<<left_nodes<<" right nodes="<<right_nodes<<"\n";
    }
};


int main() {
    auto edges = generate();
    std::set<int> witness{0,1,3,4,5,9,10,12,13,14,16,17,19,20,21,27,31,35,41,42,44,45,46,48,49,52,53,55};
    if (edges.size()!=1632 || witness.size()!=28)
        throw std::runtime_error("Incorrect dimensions.");
    for (const auto &edge : edges)
        if (std::all_of(edge.begin(), edge.end(), [&](int v){ return witness.count(v)!=0; }))
            throw std::runtime_error("Invalid lower witness.");
    std::cout << "Z8^2 supports " << edges.size() << " legal witness size " << witness.size() << std::endl;
    Certificate(edges).run();
    std::cout << "Z8^2 optimum 28/64\n";
}
