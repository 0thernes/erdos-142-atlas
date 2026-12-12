// SPDX-License-Identifier: Apache-2.0
// Independent full-key DFS for the 31-cell lower boundary.
#include <cstdint>
#include <string_view>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
using U=uint32_t;
using W=uint64_t;
using namespace std;
static constexpr U L=1u<<25;
static vector<W> tt(L);
static W nodes,hits,esHits,forced,stop;
static U full;
static inline U indexOf(U x) {return __builtin_ctz(x);}
static inline U countOf(U x) {return __builtin_popcount(x);}
static constexpr U bit(int i) {return U(1)<<i;}
struct Edges { U a[110],n; };
struct Score {
  int d[32]{};
  U total=0, top=0;
  void add(U e) {
    U w=bit(5-countOf(e)); total+=w;
    for(;e;e&=e-1){int &v=d[indexOf(e)]; v+=w; top=max(top,(U)v);}
  }
  U pick(U free) const {
    int best=-1;U b=0;
    while(free){int i=indexOf(free);if(d[i]>best){best=d[i];b=bit(i);}free&=free-1;}
    return b;
  }
};
struct Limit{};
static bool maker(U m,U b,const Edges& es);
// After a Maker move, a residual singleton must be claimed. Two distinct
// singletons guarantee Maker a win on the following move.
static bool defend(U m,U b,const Edges& prior,U last,U &reply) {
  Edges es;es.n=0;U need=0;Score degrees;
  for(U i=0;i<prior.n;i++) {
    U a=prior.a[i]&~last;
    if(!a)return true;
    if(!(a&(a-1))) {need|=a;if(need&(need-1))return true;}
    es.a[es.n++]=a;
    degrees.add(a);
  }
  if(!es.n || degrees.total<32) {++esHits;reply=(full&~(m|b));reply&=-reply;return false;}
  if(need)++forced;
  U choices=need?need:full&~(m|b);
  while(choices) {
    U x=degrees.pick(choices);choices^=x;
    Edges next;next.n=0;
    for(U i=0;i<es.n;i++)if(!(es.a[i]&x))next.a[next.n++]=es.a[i];
    if(!maker(m,b|x,next)) {reply=x;return false;}
  }
  return true;
}
static bool maker(U m,U b,const Edges& es){
  if(++nodes>stop)throw Limit{};
  W key=W(m)|(W(b)<<31);
  U idx=(key*0x9e3779b97f4a7c15ull)>>(64-25);
  W val=tt[idx]; if(val && (val>>1)==key) {++hits;return val&1;}
  Score degrees; U twice=0;
  for(U i=0;i<es.n;i++){
    U a=es.a[i]; U k=countOf(a);
    if(k<2) return true;
    if(k==2){if(a&twice){for(U j=0;j<i;j++)if(es.a[j]!=a&&(a&es.a[j])&&countOf(es.a[j])==2)return true;}twice|=a;}
    degrees.add(a);
  }
  // The next Maker move adds at most the largest incident weight.
  // Each subsequent Breaker/Maker pair can only decrease potential if
  // Breaker chooses a point of maximum residual incident weight.
  if(degrees.total+degrees.top<32) {++esHits;return false;}
  U choices=full&~(m|b);
  while(choices) {
    U x=degrees.pick(choices);choices^=x;
    U reply=0;
    if(defend(m|x,b,es,x,reply)){tt[idx]=(key<<1)|1;return true;}
  }
  tt[idx]=key<<1;return false;
}

// With at most 8 free cells compare to plain recursion. No transpositions,
// potential, pruning, or response hints in this reference implementation.
static bool plain(U m, U b, bool turn, const Edges &edges) {
    for(U i=0;i<edges.n;++i) if(!(edges.a[i]&~m)) return true;
    U free=full&~(m|b);
    if(!free) return false;
    while(free) {
        U x=free & -free; free^=x;
        if((turn ? plain(m|x,b,false,edges) : plain(m,b|x,true,edges))==turn)
            return turn;
    }
    return !turn;
}
static Edges lines() {
    Edges e{};
    for(int i=0;i<31;i++) for(int j=i+4;j<31;j+=4) {
        U a=0;
        for(int v=i;v<=j;v+=(j-i)/4) a|=bit(v);
        e.a[e.n++]=a;
    }
    return e;
}
static Edges remaining(const Edges &all, U m, U b) {
    Edges r{};
    for(U i=0;i<all.n;i++) if(!(all.a[i]&b)) r.a[r.n++]=all.a[i]&~m;
    return r;
}
static bool test(const Edges& all) {
    U seed=14219, wins=0;
    auto sample=[&](){ seed=1664525u*seed+1013904223u; return seed; };
    for(int t=0;t<1024;++t) {
        U m=0,b=bit(15);
        int cells[31];
        for(int i=0;i<31;i++) cells[i]=i;
        for(int i=30;i>=1;i--) swap(cells[i],cells[sample()%(i+1)]);
        int occupied=22+2*(t%4);
        for(int i=0,j=0;j<occupied;i++) if(cells[i]!=15) {
            (j%2?b:m)|=bit(cells[i]);
            ++j;
        }
        bool exact=plain(m,b,true,all);
        if(maker(m,b,remaining(all,m,b))!=exact) return false;
        wins+=exact;
    }
    printf("PASS reference=1024 Maker=%u Breaker=%u\n",wins,1024-wins);
    return wins>0 && wins<1024;
}
int main(int argc,char** argv) {
    full=bit(31)-1;
    stop=250000000ull;
    auto all=lines();
    U center=bit(15);
    if(all.n!=105 || remaining(all,0,center).n!=82) return 2;
    if(argc==2 && std::string_view(argv[1])=="--test") return test(all)?0:1;
    if(argc!=1) return 2;
    // Each row fixes Breaker's second move. Coordinates are one-based.
    constexpr int responses[]={15,15,15,15,15,15,13,15,15,15,15,15,15,17,17};
    static_assert(sizeof(responses)/sizeof(int)==15);
    W total=0;
    // The last case is the reflection of M1=25, B2=13.
    for(int row=0;row<16;row++) {
        int i=row==15 ? 6 : row;
        int r=row==15 ? 19 : responses[i];
        if(r<1 || r>31 || r==16 || r==i+1) return 2;
        U m=bit(i), b=center | bit(r-1);
        nodes=hits=forced=esHits=0;
        try {
            if(maker(m,b,remaining(all,m,b))) {
                fprintf(stderr,"Maker wins for M1=%d B2=%d\n",i+1,r);
                return 1;
            }
        } catch(Limit&) {
            fprintf(stderr,"Inconclusive search at M1=%d B2=%d\n",i+1,r);
            return 3;
        }
        printf("M1=%d B2=%d winner=B nodes=%llu\n",i+1,r,(unsigned long long)nodes);
        fflush(stdout);
        total+=nodes;
    }
    printf("PASS B1=16 cases=16 nodes=%llu\n",(unsigned long long)total);
}
