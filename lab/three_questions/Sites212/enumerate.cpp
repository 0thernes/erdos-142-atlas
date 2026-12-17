#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
using namespace std;
using u=__uint128_t;
using ll=unsigned long long;
constexpr u bit(int i){return (u)1<<i;}
int lsb(u w){return (ll)w?__builtin_ctzll((ll)w):64+__builtin_ctzll(w>>64);}
int pc(u w){return __builtin_popcountll(w)+__builtin_popcountll(w>>64);}
constexpr int T=20;
unsigned char R[1<<T];
int r[128];
ll nodes[128],cases;
u lastseen;
void ranks(){
  for(int m=1;m<1<<T;++m){
    int t=0;
    for(int d=1;d*2<T;++d) if((t=(m&(m>>d)&(m>>(2*d))))){
      int b=t&-t;
      R[m]=max({R[m^b],R[m^(b<<d)],R[m^(b<<(2*d))]});
      break;
    }
    if(!t)R[m]=__builtin_popcount(m);
  }
  for(int k=0;k<=T;k++)r[k]=R[(1<<k)-1];
  for(int k=T+1;k<128;++k)
    r[k]=min(r[k-1]+1,r[k-T]+r[T]);
}
// Relative to the new origin, past records each chosen site at distance j on bit j.
// The reflected forbidden positions relative to a selected site are precisely its past distances.
template<class F> void dfs(int end,u free,u past,int k,int N,F& emit){
  ++nodes[k];
  while(free){
    int i=lsb(free);
    free>>=i;past<<=i;end-=i;
    if(end<k || r[end]<k)return;
    if(end<=T){if(R[(int)free]<k)return;}
    else if(R[free&((1<<T)-1)]+r[end-T]<k)return;
    if(k==1)emit((past|1)<<(end-1));
    else dfs(end-1,(free&~past)>>1,(past|1)<<1,k-1,N,emit);
    free^=1;
  }
}
int main(int argc,char**argv){
  int N=argc>1?atoi(argv[1]):71;
  int target=argc>2?atoi(argv[2]):18;
  ranks();
  for(int n=T+1;n<=N;n++){
    for(int K=r[n-1]+1;K>=r[n-1];--K){
      cases=0;fill_n(nodes,128,0);
      auto st=chrono::steady_clock::now();
      auto collect=[&](u w){++cases;lastseen=w;};
      if(n==N)K=target;
      dfs(n,bit(n)-1,0,K,n,collect);
      double t=chrono::duration<double>(chrono::steady_clock::now()-st).count();
      ll count=0;for(auto v:nodes)count+=v;
      if(n>=60||n==N)printf("%d %d %llu %llu %.3f\n",n,K,cases,count,t);fflush(stdout);
      if(n==N||cases){r[n]=K;break;}
    }
  }
}
