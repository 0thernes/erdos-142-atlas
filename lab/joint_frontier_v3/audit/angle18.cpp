// Exact 44-site neighbourhood search. g++ -std=c++20 -O3 -march=native angle18.cpp -o angle18
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=std::uint64_t;
constexpr int N=215, S=43, O=N-S, C=(S+7)/8;
std::array<int,S> seed={3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,75,76,91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,202,204,205,207,211};
std::array<int,O> outside;
struct Bits {
    U a=0,b=0,c=0;
    void put(int k){if(k<64)a|=U(1)<<k;else if(k<128)b|=U(1)<<(k-64);else c|=U(1)<<(k-128);}
    int pop(){if(a){int i=std::countr_zero(a);a&=a-1;return i;}
        if(b){int i=std::countr_zero(b);b&=b-1;return i+64;}
        int i=std::countr_zero(c);c&=c-1;return i+128;}
    int count()const{return std::popcount(a)+std::popcount(b)+std::popcount(c);}
    bool any()const{return a|b|c;}
    void drop(Bits m){a&=~m.a;b&=~m.b;c&=~m.c;}
    void intersect(Bits m){a&=m.a;b&=m.b;c&=m.c;}
    Bits operator|(Bits m)const{return {a|m.a,b|m.b,c|m.c};}
    void erase(int i){Bits t;t.put(i);drop(t);}
};
Bits all;
bool ap(int a,int b,int c){return a+b==2*c||a+c==2*b||b+c==2*a;}
Bits forbid[S][C][256], adjacent[O][C][256], core[O][O];
U nodes[S+1],budgetHits[S+1],small[S+1],colors[S+1],leaves[S+1],checked[S+1];

void init(){
    // Shift the original 43-site witness from [3,211] to [4,212].
    for(int &s:seed)s++;
    int m=0;
    for(int x=1;x<=N;x++)if(std::find(seed.begin(),seed.end(),x)==seed.end()){
        if(m>=O)std::abort();
        all.put(m);outside[m++]=x;
    }
    if(m!=O)std::abort();
    for(int i=0;i<S;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        if(ap(seed[i],seed[j],seed[k]))std::abort();
    // Choose a deterministic ordering favouring diverse blocked sites early.
    int hits[O]={};
    for(int k=1;k<S;k++){
        int best=-1,idx=k;
        for(int i=k;i<S;i++){
            int score=0;
            for(int j=0;j<k;j++)for(int x=0;x<O;x++)if(ap(seed[i],seed[j],outside[x]))
                score+=65536>>std::min(hits[x],16);
            if(score>best){best=score;idx=i;}
        }
        std::swap(seed[k],seed[idx]);
        for(int j=0;j<k;j++)for(int x=0;x<O;x++)if(ap(seed[k],seed[j],outside[x]))hits[x]++;
    }
    for(int i=0;i<S;i++)for(int j=0;j<i;j++)for(int x=0;x<O;x++)
        if(ap(seed[i],seed[j],outside[x]))forbid[i][j/8][1<<(j%8)].put(x);
    for(int x=0;x<O;x++)for(int y=0;y<O;y++)if(x!=y){
        for(int i=0;i<S;i++)if(ap(outside[x],outside[y],seed[i]))adjacent[x][i/8][1<<(i%8)].put(y);
        for(int z=0;z<O;z++)if(ap(outside[x],outside[y],outside[z]))core[x][y].put(z);
    }
    auto aggregate=[](auto &table){for(auto &row:table)for(auto &chunk:row)for(int v=1;v<256;v++)
        chunk[v]=chunk[v&(v-1)]|chunk[v&-v];};
    aggregate(forbid);aggregate(adjacent);
}
inline Bits ban(Bits row[C][256],U kept){
    Bits out;
    for(int r=0;r<C;r++)out=out|row[r][(kept>>(8*r))&255];
    return out;
}
// Each group produced is pairwise incompatible because of a retained seed site.
inline bool enough(Bits v,U kept,int need){
    int count=v.count();
    if(count<need)return false;
    if(count>need*4 || need<3)return true;
    while(v.any()){
        if(--need==0)return true;
        int x=v.pop();
        Bits options=ban(adjacent[x],kept);options.intersect(v);
        while(options.any()){
            int y=options.pop();v.erase(y);
            options.intersect(ban(adjacent[y],kept));
        }
        if(v.count()<need)return false;
    }
    return false;
}
int chosen[S+1];
void finish(U kept,int d,Bits candidates,int q){
    if(q==d+1){
        std::cout<<"WITNESS ";
        for(int i=0;i<S;i++)if(kept>>i&1)std::cout<<seed[i]<<" ";
        for(int i=0;i<q;i++)std::cout<<outside[chosen[i]]<<" ";
        std::cout<<std::endl;std::exit(7);
    }
    while(candidates.count()>=d+1-q){
        int x=candidates.pop();chosen[q]=x;
        Bits rem=candidates;rem.drop(ban(adjacent[x],kept));
        for(int j=0;j<q;j++)rem.drop(core[x][chosen[j]]);
        checked[d]++;
        finish(kept,d,rem,q+1);
    }
}
void search(int k,U kept,int deleted,int budget,Bits v){
    nodes[deleted]++;
    if(v.count()<=deleted){small[deleted]++;return;}
    if(deleted==budget){
        budgetHits[deleted]++;
        for(;k<S;k++){
            v.drop(ban(forbid[k],kept));
            if(v.count()<=deleted)return;
            kept|=U(1)<<k;
        }
    }
    if(k==S){
        leaves[deleted]++;finish(kept,deleted,v,0);return;
    }
    if(!enough(v,kept,deleted+1)){colors[deleted]++;return;}
    Bits nv=v;nv.drop(ban(forbid[k],kept));
    search(k+1,kept|(U(1)<<k),deleted,budget,nv);
    search(k+1,kept,deleted+1,budget,v);
}
int main(int argc,char**argv){
    int budget=argc>1?std::atoi(argv[1]):12;
    if(budget<0||budget>S)return 2;
    init();
    std::cout<<"interval=[1,215] normalized seed=[4,212] size=43\n";
    std::cout<<"d nodes survivors-pruned clique-pruned forced-suffix leaves extension-branches\n";
    search(0,0,0,budget,all);
    for(int d=0;d<=budget;d++)std::cout<<d<<' '<<nodes[d]<<' '<<small[d]<<' '<<colors[d]<<' '<<budgetHits[d]<<' '<<leaves[d]<<' '<<checked[d]<<'\n';
    std::cout<<"No 44-site witness with at most "<<budget<<" seed deletions.\n";
}
