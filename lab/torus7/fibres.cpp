// SPDX-License-Identifier: Apache-2.0
// Exact, deterministic census of reducible 19-sets in F_7^2 and the
// three-fibre obstruction in F_7^2 x F_3. No external data or solver.
// Compile with a C++20 compiler: g++ -O3 -std=c++20 fibres.cpp -o fibres
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

using Mask = std::uint64_t;
using Counter = std::uint64_t;
constexpr Mask pt(int x, int y=0) { return Mask{1} << (x+7*y); }
constexpr Mask all = pt(49)-1;
int first(Mask a) { return std::countr_zero(a); }
int sizeOf(Mask a) { return std::popcount(a); }
void require(bool cond, const char *msg) {
    if (!cond) { std::cerr << "FAILED " << msg << '\n'; std::exit(1); }
}
Mask midpoint[49][49], reflection[49][49];
void init() {
    for(int i=0;i<49;++i) for(int j=0;j<49;++j) {
        midpoint[i][j] = pt((4*(i%7+j%7))%7,(4*(i/7+j/7))%7);
        reflection[i][j] = pt((2*(i%7)+7-j%7)%7,(2*(i/7)+7-j/7)%7);
    }
    for(int i=0;i<49;++i) for(int j=0;j<49;++j)
        require(midpoint[j][first(reflection[i][j])] == pt(i),"reflection");
}
Mask reflect(Mask a, int p) {
    Mask r=0;
    for(;a;a&=a-1) r |= reflection[p][first(a)];
    return r;
}
Mask internal(Mask m) {
    Mask r=0;
    for(Mask i=m;i;i&=i-1) {
        for(Mask j=i&(i-1);j;j&=j-1) r |= midpoint[first(i)][first(j)];
        if ((r&m)==m) break;
    }
    return r&m;
}
Mask cross(Mask a,Mask b) {
    Mask r=0;
    for(;a;a&=a-1)
        for(Mask j=b;j;j&=j-1) r |= midpoint[first(a)][first(j)];
    return r;
}
bool reduces(Mask m) {
    while(m) {
        Mask next=internal(m);
        if(next==m) return false;
        m=next;
    }
    return true;
}
bool reducesTriple(Mask a,Mask b,Mask c) {
    while(a||b||c) {
        Mask x=internal(a)|(a&cross(b,c));
        Mask y=internal(b)|(b&cross(a,c));
        Mask z=internal(c)|(c&cross(a,b));
        if(x==a && y==b && z==c) return false;
        a=x; b=y; c=z;
    }
    return true;
}
bool lineCaps(Mask m) {
    for(int k=0;k<7;++k) {
        int count[7]={};
        for(Mask t=m;t;t&=t-1) {
            int a=first(t);
            if(++count[(a%7+k*(a/7))%7]>4) return false;
        }
    }
    return true;
}

// Normalize the first two points of a valid peel to 0 and (1,0).
// Test the horizontal lines as rows, and all other lines by lineCaps.
std::array<std::vector<Mask>,7> pairs;
std::set<Mask> normal;
Counter candidates, lines, valid;
void visit(Mask m,int row,int left) {
    if(row==4) {
        require(left==0,"size");
        ++candidates;
        if(!lineCaps(m)) return;
        ++lines;
        if(!reduces(m^3)) return;
        ++valid;
        require(!(internal(m)&1) && !(internal(m^1)&2),"first two anchors");
        normal.insert(m);
        return;
    }
    for(int t=std::max(0,left-6*(3-row));t<=std::min(6,left);++t)
        for(Mask pair:pairs[t]) {
            Mask place=((pair&127)<<(7*row))|((pair>>7)<<(7*(7-row)));
            visit(m|place,row+1,left-t);
        }
}
void census(int n) {
    candidates=lines=valid=0;
    for(Mask row=3;row<128;row+=4) {
        if(sizeOf(row)>4) continue;
        if(internal(row)&1) continue;
        if(internal(row^1)&2) continue;
        visit(row,1,n-sizeOf(row));
    }
    std::cout<<"size "<<n<<" candidates "<<candidates<<" line caps "<<lines
             <<" reducible "<<valid<<'\n';
}
void enumerate() {
    for(Mask a=0;a<128;++a) for(Mask b=0;b<128;++b) {
        if(sizeOf(a)>4||sizeOf(b)>4) continue;
        Mask opposite=(a<<7)|(b<<42);
        Mask ref=reflect(opposite,0)|reflect(opposite,1);
        if(opposite&ref) continue;
        int t=sizeOf(a)+sizeOf(b);
        require(t<=6,"pair size");
        pairs[t].push_back(a|(b<<7));
    }
    census(20);
    require(candidates==6473439 && valid==0,"20 census");
    census(19);
    require(candidates==36640632 && lines==148960 && valid==5460 &&
            normal.size()==valid,"19 census");
}
std::vector<Mask> reps, extrema;
std::array<std::vector<Mask>,49> exposed;
void orbits() {
    int one=0,two=0,shortOrbit=0;
    while(!normal.empty()) {
        Mask m=*normal.begin();
        reps.push_back(m);
        std::vector<Mask> orbit;
        for(int u=0;u<49;++u) for(int v=0;v<49;++v) {
            if(((u%7)*(v/7)-(u/7)*(v%7))%7==0) continue;
            for(int a=0;a<49;++a) {
                Mask r=0;
                for(Mask i=m;i;i&=i-1) {
                    int t=first(i), x=t%7, y=t/7;
                    r |= pt((a%7+x*(u%7)+y*(v%7))%7,(a/7+x*(u/7)+y*(v/7))%7);
                }
                orbit.push_back(r);
            }
        }
        require(orbit.size()==98784,"affine group");
        std::sort(orbit.begin(),orbit.end());
        orbit.erase(std::unique(orbit.begin(),orbit.end()),orbit.end());
        if(orbit.size()==49392) ++shortOrbit;
        else require(orbit.size()==98784,"orbit size");
        for(Mask r:orbit) normal.erase(r);
        extrema.insert(extrema.end(),orbit.begin(),orbit.end());
        int nf=sizeOf(m^internal(m));
        if(nf==1) ++one;
        else if(nf==2) ++two;
        else require(false,"free points");
    }
    std::sort(extrema.begin(),extrema.end());
    require(std::adjacent_find(extrema.begin(),extrema.end())==extrema.end(),"orbits overlap");
    for(Mask a:extrema)
        for(Mask f=a^internal(a);f;f&=f-1) exposed[first(f)].push_back(a);
    std::cout<<"orbits "<<reps.size()<<" one free "<<one<<" two free "<<two
             <<" short orbits "<<shortOrbit<<" total sets "<<extrema.size()<<'\n';
    require(reps.size()==89 && one==69 && two==20 && shortOrbit==1 &&
            extrema.size()==8742384,"orbit census");
    for(const auto& e:exposed) require(e.size()==217728,"free-point incidence");
}
void excludeTriple() {
    // Label fibres by order of first removal: A then B then C.
    // An affine change in F_7^2 takes B to its representative.
    Counter noGap=0,oneGap=0,probes=0,checked=0;
    for(Mask b:reps) {
        Mask r[49];
        for(int i=0;i<49;++i) r[i]=reflect(b,i);
        Mask freeB=b^internal(b);
        for(Mask c:extrema) {
            Mask gaps=0;
            for(int i=0;i<49;++i) gaps |= Mask{(r[i]&c)==0}<<i;
            if(!gaps) { ++noGap; continue; }
            ++oneGap;
            require(sizeOf(gaps)==1 && gaps==(all^cross(b,c)),"missing midpoints");
            // Exactly one A point (g) can be removed before the first B.
            // No common projection in all three fibres is possible in F_3.
            for(Mask ib=freeB;ib;ib&=ib-1) {
                Mask ban=(b&c)|(reflect(c,first(ib))&~gaps);
                if(gaps&ban) continue;
                for(Mask a:exposed[first(gaps)]) {
                    ++probes;
                    if(a&ban) continue;
                    ++checked;
                    require(!reducesTriple(a,b,c),"reducible triple found");
                }
            }
        }
    }
    std::cout<<"zero gaps "<<noGap<<" one gap "<<oneGap<<" probes "<<probes
             <<" full peel tests "<<checked<<'\n';
    require(noGap==778069726 && oneGap==2450 && probes==682795008 &&
            checked==227,"triple census");
}
int main() {
    init();
    enumerate();
    orbits();
    excludeTriple();
    std::cout<<"PASS M(7,2)=19 and M(21,2)<=166\n";
    return 0;
}
