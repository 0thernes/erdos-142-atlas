// A self-contained replay of the residual search conditional on the interval
// ranks in Dybizbanski, Electron. J. Combin. 19(2) P15, Tables 1--3.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using Mask = unsigned __int128;
using U64 = unsigned long long;
constexpr int W=20,F=(1<<W)-1;
constexpr int span[]={0,1,2,4,5,9,11,13,14,20,24,26,30,32,36,40,41,51,54,58,63,71,74,82,84,92,95,100,104,111,114,121,122};
unsigned char rank21[F+1],rankAll[123];
inline int low(Mask a){return U64(a)?__builtin_ctzll(U64(a)):64+__builtin_ctzll(U64(a>>64));}
inline int high(Mask a){return U64(a>>64)?127-__builtin_clzll(U64(a>>64)):63-__builtin_clzll(U64(a));}
inline int sizeOf(Mask a){return __builtin_popcountll(U64(a))+__builtin_popcountll(U64(a>>64));}
inline Mask bit(int i){return Mask(1)<<i;}
void init(){
 for(int i=1;i<=F;i++){
  int v=__builtin_popcount(i);
  for(int d=1;2*d<W;d++){
   int a=i&(i>>d)&(i>>(2*d));
   if(!a)continue;
   int b=a&-a;
   v=max({rank21[i-b],rank21[i-(b<<d)],rank21[i-(b<<(2*d))]});break;
  }
  rank21[i]=v;
 }
 for(int i=1;i<=32;i++)for(int t=span[i];t<=122;t++)rankAll[t]=i;
}
// Bound by successively cutting W-site pieces off on the left.
inline int upper(Mask a){
 if(!a)return 0;
 int ans=sizeOf(a),s=0;
 while(a){
  int j=low(a);
  ans=min(ans,s+rankAll[high(a)-j+1]);
  a>>=j;
  s+=rank21[unsigned(a)&F];
  if(s>=ans)return ans;
  a>>=W;
 }
 return s;
}
inline Mask forbidden(Mask rev,int x){return x>=64?rev<<(2*x-127):rev>>(127-2*x);}
Mask seed,conflict[122];
int b,c,nb,nc;
U64 calls[17],trials[17],lastCalls[17],lastNodes;
bool last(Mask cs,Mask rev,int k,Mask placed){
 ++lastNodes;
 if(!k){printf("C %016llx%016llx\n",U64(placed>>64),U64(placed));return true;}
 if(upper(cs)<k)return false;
 while(cs){
  int z=low(cs);
  if(high(cs)-z+1<span[k])return false;
  cs^=bit(z);
  if(last(cs&~forbidden(rev,z),rev|bit(127-z),k-1,placed|bit(z)))return true;
 }
 return false;
}
void extend(Mask bs,Mask rev,Mask cs,int i,Mask placed){
 calls[i]++;
 int u=upper(cs);
 if(u<17)return;
 if(i && i+u>=33){
  lastCalls[i]++;
  if(last(cs,0,33-i,0)){
   printf("B %016llx%016llx\n",U64(placed>>64),U64(placed));fflush(stdout);exit(42);
  }
 }
 if(i==16 || i+u+upper(bs)<33)return;
 // Every future B site must leave room for 17 C sites.
 Mask t=bs;
 for(;t;t&=t-1){
  int y=low(t);
  Mask n=cs&~conflict[y];
  if(sizeOf(n)<17 || (i>=2 && upper(n)<17))bs^=bit(y);
 }
 if(i+u+upper(bs)<33)return;
 trials[i]++;
 while(bs){
  int y=low(bs);
  if(i+u+sizeOf(bs)<33)return;
  bs^=bit(y);
  extend(bs&~forbidden(rev,y),rev|bit(127-y),cs&~conflict[y],i+1,placed|bit(y));
 }
}
int main(){
 init();
 seed=1;
 for(int d=1;d<=81;d*=3)seed|=seed<<d;
 assert(sizeOf(seed)==32 && high(seed)==121);
 printf("seed %016llx%016llx\n",U64(seed>>64),U64(seed));
 for(b=1;b<=2;b++){
  c=3-b;nb=b==1?122:121;nc=243-nb;
  fill(calls,calls+17,0);fill(trials,trials+17,0);fill(lastCalls,lastCalls+17,0);lastNodes=0;
  for(int y=0;y<nb;y++){
   conflict[y]=0;
   for(int z=0;z<nc;z++){
    int j=3*y+b,k=3*z+c;
    for(Mask s=seed;s;s&=s-1){
     int a=3*low(s);
     if(a+j==2*k || a+k==2*j || j+k==2*a){conflict[y]|=bit(z);break;}
    }
   }
  }
  printf("B %d C %d\n",b,c);fflush(stdout);
  extend(bit(nb)-1,0,bit(nc)-1,0,0);
  for(int i=0;i<=16;i++)printf("%d %llu %llu %llu\n",i,calls[i],trials[i],lastCalls[i]);
  printf("lastNodes %llu\n",lastNodes);fflush(stdout);
 }
 puts("EXHAUSTED");
}
