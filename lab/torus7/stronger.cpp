// SPDX-License-Identifier: Apache-2.0
#define main fibre_main
#include "fibres.cpp"
#undef main
#include <ctime>
using std::cout;
using std::endl;
constexpr int need=18;
Mask reflTable[49][7][128];
Mask flip(Mask a, int c) {
    Mask r=0;
    for(int i=0;i<7;i++) r|=reflTable[c][i][(a>>(7*i))&127];
    return r;
}
struct GapTable {
    Mask rows[7][128];
    void init(Mask b) {
        for(int i=0;i<7;++i)for(int m=0;m<128;++m)
            rows[i][m]=all^cross(b,Mask(m)<<(7*i));
    }
    Mask operator()(Mask c) const {
        Mask x=all;
        for(int i=0;i<7;++i) x&=rows[i][(c>>(7*i))&127];
        return x;
    }
};
struct Step {Mask v,free;GapTable gap;};
Mask B,C;
Counter nodes[58],hit[58],chooseCount,fullTest;
void finish(Mask a,Mask u,int n) {
    ++chooseCount;
    if(n==0){
        ++fullTest;
        if(reducesTriple(a,B,C)){
            cout<<"VIABLE "<<std::hex<<a<<" "<<B<<" "<<C<<endl;
            std::exit(3);
        }
        return;
    }
    if(sizeOf(u)<n)return;
    Mask p=u&-u;
    finish(a|p,u^p,n-1);
    finish(a,u^p,n);
}
void walk(Mask a,Mask b,Mask c,Mask u,int n,Mask fb,Mask fc,int depth,Mask gaps){
    ++nodes[depth];
    // a is the set of A points already removed. The remaining n points
    // must all be in u. Small residual search is checked from the start.
    if(depth>=6 && (sizeOf(u)<=n+3 || depth>=18)){
        finish(a,u,n);
        return;
    }
    if(gaps==~Mask(0)){
        gaps=0;
        for(Mask i=u;i;i&=i-1) if(!(flip(b,first(i))&c)) gaps|=i&-i;
    }
    for(Mask i=gaps&u;i;i&=i-1){
        int g=first(i);
        Mask v=u^pt(g);
        for(Mask p=a;p;p&=p-1)v&=~reflection[first(p)][g];
        if(sizeOf(v)-sizeOf(v&flip(v,g))/2<n-1)continue;
        ++hit[depth];
        walk(a|pt(g),b,c,v,n-1,fb,fc,depth+1,gaps);
    }
    for(Mask i=fb;i;i&=i-1){
        Mask v=u&~flip(c,first(i));
        if(sizeOf(v)<n)continue;
        Mask bb=b^(i&-i);
        walk(a,bb,c,v,n,bb^internal(bb),fc,depth+1,~Mask(0));
    }
    for(Mask i=fc;i;i&=i-1){
        Mask v=u&~flip(b,first(i));
        if(sizeOf(v)<n)continue;
        Mask cc=c^(i&-i);
        walk(a,b,cc,v,n,fb,cc^internal(cc),depth+1,~Mask(0));
    }
}
int main() {
    init();
    enumerate();
    orbits();
    for(int i=0;i<49;++i)for(int j=0;j<7;++j)for(int m=0;m<128;++m)
        reflTable[i][j][m]=reflect(Mask(m)<<(7*j),i);
    std::vector<Mask> fcs;
    for(Mask c:extrema)fcs.push_back(c^internal(c));
    GapTable base;
    int k=0;
    for(Mask b:reps){
        B=b; ++k;
        Mask fb=b^internal(b);
        base.init(b);
        for(Mask i=fb;i;i&=i-1){
           Step firstB;
           firstB.v=b^(i&-i);
           firstB.free=firstB.v^internal(firstB.v);
           firstB.gap.init(firstB.v);
           for(size_t j=0;j<extrema.size();++j){
               Mask c=C=extrema[j],g=base(c);
               require(sizeOf(g)<=1,"gap");
               Mask u=all^(b&c),v=u&~flip(c,first(i));
               if(sizeOf(v)<need-1)continue;
               Mask gaps=firstB.gap(c);
               if(g&u){
                   Mask r=v&~g;
                   if(sizeOf(r)-sizeOf(r&flip(r,first(g)))/2>=need-1)
                       walk(g,firstB.v,c,r,need-1,firstB.free,fcs[j],2,gaps);
               }
               if(sizeOf(v)>=need)
                   walk(0,firstB.v,c,v,need,firstB.free,fcs[j],1,gaps);
           }
        }
        cout<<k<<" "<<double(clock())/CLOCKS_PER_SEC<<"s tested "<<fullTest<<" reached ";
        for(int t=1;t<58&&nodes[t];++t)cout<<nodes[t]<<":"<<hit[t]<<" ";
        cout<<endl;
    }
    cout<<"PASS 18+19+19 excluded"<<endl;
}
