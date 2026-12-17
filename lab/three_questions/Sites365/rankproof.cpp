// Regenerate upper bounds from scratch by proof by induction on the number of positions.
// No external rank table. A direct witness at each jump proves tightness.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <ctime>
using namespace std;
using U=unsigned __int128;
using ull=unsigned long long;
constexpr int W=21,M=(1<<W)-1;
unsigned char alpha[M+1];
int rankfull[123];
inline U bit(int j){return U(1)<<j;}
inline int lo(U x){return ull(x)?__builtin_ctzll(ull(x)):64+__builtin_ctzll(ull(x>>64));}
inline int hi(U x){return ull(x>>64)?127-__builtin_clzll(ull(x>>64)):63-__builtin_clzll(ull(x));}
inline int pc(U x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
ull nodes,leaves;
int endpoint;
U sampleMask;
void init(){
 for(int mask=1;mask<=M;mask++){
  int z=-1;
  for(int d=1;2*d<W;++d)if(int starts=mask&(mask>>d)&(mask>>(2*d))){
   int b=starts&-starts;
   z=max({alpha[mask-b],alpha[mask-(b<<d)],alpha[mask-(b<<(2*d))]});break;
  }
  alpha[mask]=z<0?__builtin_popcount(mask):z;
 }
 for(int i=1;i<=W;++i)rankfull[i]=alpha[(1<<i)-1];
}
bool impossible(U x,int k){
 if(pc(x)<k)return true;
 while(x){
  int l=lo(x),n=hi(x)-l+1;
  if(rankfull[n]<k)return true;
  x>>=l;k-=alpha[unsigned(x)&M];x>>=W;
  if(k<=0)return false;
 }
 return true;
}
bool dfs(U pool,U mirror,int k,U chosen,bool stop){
 ++nodes;
 if(k==0){++leaves;sampleMask=chosen;if(!stop)printf("mask %016llx%016llx\n",ull(chosen>>64),ull(chosen));return stop;}
 if(impossible(pool,k))return false;
 while(pool){
  const int i=lo(pool);
  if(rankfull[hi(pool)-i+1]<k)return false;
  pool^=bit(i);
  U bad=i>=64?mirror<<(2*i-127):mirror>>(127-2*i);
  if(stop && (i+endpoint)%2==0)bad|=bit((i+endpoint)/2);
  if(dfs(pool&~bad,mirror|bit(127-i),k-1,chosen|bit(i),stop))return true;
 }
 return false;
}
int main(int argc,char** argv){
 init();int nmax=argc>1?atoi(argv[1]):122;
 assert(nmax>W&&nmax<=122);
 for(int n=W+1;n<=nmax;n++){
  // A larger set would need both endpoints, by applying the previous bound at each end.
  int k=1+rankfull[n-1];
  endpoint=n-1;
  rankfull[n]=k;
  U pool=(bit(n)-1)^bit(0)^bit(n-1);
  if(n%2==1)pool^=bit((n-1)/2);
  nodes=leaves=0;
  if(!dfs(pool,bit(127),k-2,bit(0)|bit(n-1),true))--rankfull[n];
  printf("%d %d %llu %llu %016llx%016llx %.2f\n",n,rankfull[n],nodes,leaves,ull(sampleMask>>64),ull(sampleMask),clock()/double(CLOCKS_PER_SEC));fflush(stdout);
 }
 nodes=leaves=0;
 dfs(bit(nmax)-1,0,rankfull[nmax],0,false);
 printf("census %d %d %llu %llu %.2f\n",nmax,rankfull[nmax],nodes,leaves,clock()/double(CLOCKS_PER_SEC));
}
