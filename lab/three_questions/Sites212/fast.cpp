// Exact search in one residue class and two complementary classes modulo three.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <bit>
#include <vector>
#include <ctime>
using u=__uint128_t;
using ll=unsigned long long;
constexpr int W=20, M=(1<<W)-1;
constexpr u bit(int i){return u(1)<<i;}
inline int lo(u a){return (ll)a ? std::countr_zero((ll)a):64+std::countr_zero((ll)(a>>64));}
inline int hi(u a){return (ll)(a>>64)?127-std::countl_zero((ll)(a>>64)):63-std::countl_zero((ll)a);}
inline int pc(u a){return std::popcount((ll)a)+std::popcount((ll)(a>>64));}
int rankfull[81];
uint8_t rankmask[1<<W];
void init(){
  for(int m=1;m<=M;++m){
    rankmask[m]=std::popcount((unsigned)m);
    for(int d=1;2*d<W;++d) if(int t=m&(m>>d)&(m>>(2*d))){
      int b=t&-t;
      rankmask[m]=std::max({rankmask[m^b],rankmask[m^(b<<d)],rankmask[m^(b<<(2*d))]});
      break;
    }
  }
  for(int i=1;i<=W;++i)rankfull[i]=rankmask[(1<<i)-1];
}
inline int upper(u x){
  if(!x)return 0;
  int v=0;
  do{x>>=lo(x);v+=rankmask[x&M];x>>=W;}while(x);
  return v;
}
// For a candidate x in ascending order, deleting 2x-y for earlier y is sufficient.
inline u after(u avail,u mirror,int x){
  return avail & ~(x<64 ? (mirror>>(127-2*x)):(mirror<<(2*x-127)));
}
ll ranksizes[81],ranknodes;
template<class F> bool enumsets(u free,u mirror,u chosen,int k,F& accept){
  ++ranknodes;
  if(k<=0)return accept(chosen);
  if(pc(free)<k)return false;
  if(upper(free)<k)return false;
  while(free){
    int x=lo(free);
    if(rankfull[hi(free)-x+1]<k)return false;
    free^=bit(x);
    if(enumsets(after(free,mirror,x),mirror|bit(127-x),chosen|bit(x),k-1,accept))return true;
  }
  return false;
}
void tables(int n){
  init();
  for(int i=W+1;i<=n;++i){
    rankfull[i]=rankfull[i-1]+1;
    auto hit=[&](u){return true;};
    if(!enumsets(bit(i)-1,0,0,rankfull[i],hit))--rankfull[i];
  }
  printf("rank");for(int i=1;i<=n;++i) printf(" %d",rankfull[i]);puts("");fflush(stdout);
}
int N,goal,n[3],a,b,c,aa,resid,minB,capC;
u forbidden[3][3][72][72],allow[72],core;
ll tried,frontier[24],passed[24],checked[24],sat;
void dump(int t,u mask){
  for(;mask;mask&=mask-1)printf(" %d",lo(mask)*3+t);
}
int gen(int x,int y){return (2*x-y);}
void initgraph(){
 for(a=0;a<3;++a)for(c=0;c<3;++c)if(a!=c){
  b=3-a-c;
  for(int i=0;i<n[a];++i)for(int j=0;j<n[c];++j){
    int x=3*i+a,y=3*j+c;
    for(int z:{gen(x,y),gen(y,x),(x+y)%2?-1:(x+y)/2})
      if(z>=0&&z<N&&z%3==b)forbidden[a][c][i][j]|=bit(z/3);
  }
 }
}
bool test(u Y,u Z,u mir,u chosen,int t){
 ++frontier[t];
 int need=resid-t;
 if(need<=rankfull[n[b]]&&pc(Y)>=need&&upper(Y)>=need){
   ++checked[t];
   auto witness=[&](u set){
     ++sat; printf("WITNESS %d %d %d : ",aa,need,t);dump(a,core);dump(b,set);dump(c,chosen);puts("");fflush(stdout);return true;
   };
   if(enumsets(Y,0,0,need,witness))return true;
 }
 if(t==capC||!Z)return false;
 if(t>=2){
   u possible=0;
   int best=0;
   for(u q=Z;q;q&=q-1){
      int i=lo(q);
      u avail=Y&allow[i];
      if(pc(avail)<minB)continue;
      int h=upper(avail);
      if(h>=minB){possible|=bit(i);best=std::max(h,best);}
   }
   if(!possible||best+std::min(capC-t,upper(possible))<need)return false;
   Z=possible;
 }
 while(Z){
   int x=lo(Z);
   Z^=bit(x);
   u next=Y&allow[x];
   if(t<2 && (pc(next)<minB || upper(next)<minB))continue;
   ++passed[t];
   if(test(next,after(Z,mir,x),mir|bit(127-x),chosen|bit(x),t+1))return true;
 }
 return false;
}
void describe(){
 printf("class %d size %d visited %llu cpu %.3f hits %llu\n",a,aa,tried,double(clock())/CLOCKS_PER_SEC,sat);
 for(int i=0;i<=capC;++i)printf("depth %d %llu %llu %llu\n",i,frontier[i],passed[i],checked[i]);
 fflush(stdout);
}
int main(int argc,char**argv){
 if(argc<5)return 2;
 N=atoi(argv[1]);goal=atoi(argv[2]);int low=atoi(argv[3]),high=atoi(argv[4]);
 ll limit=argc>5?atoll(argv[5]):0; int start=argc>6?atoi(argv[6]):1,end=argc>7?atoi(argv[7]):999999999,which=argc>8?atoi(argv[8]):-1;
 assert(N>=6&&N<=216&&low>=1&&high<=22&&goal<=46&&high<goal);
 for(int i=0;i<3;++i)n[i]=(N+2-i)/3;
 printf("range %d %d class %d n %d goal %d interval %d %d\n",start,end,which,N,goal,low,high); tables(n[0]);initgraph();
 for(aa=high;aa>=low;--aa)for(a=0;a<3;++a){
  if(N%3!=0&&a>(N-1-a+3)%3)continue; // reflect the entire interval
  if(aa>rankfull[n[a]] || (which>=0&&which!=a))continue;
  tried=0;resid=goal-aa;minB=(resid+1)/2;capC=resid/2;
  std::fill_n(frontier,24,0);std::fill_n(passed,24,0);std::fill_n(checked,24,0);
  auto check=[&](u A){
    core=A;
    ++tried; if(tried<(ll)start || tried>(ll)end)return false;
    if(tried%25==0){printf("partial %d %d %llu %.3f\n",a,aa,tried,double(clock())/CLOCKS_PER_SEC);fflush(stdout);}
    for(c=0;c<3;++c)if(c!=a){
      b=3-a-c;
      std::fill_n(allow,n[c],bit(n[b])-1);
      for(u w=A;w;w&=w-1){
        u* row=forbidden[a][c][lo(w)];
        for(int j=0;j<n[c];++j)allow[j]&=~row[j];
      }
      if(test(bit(n[b])-1,bit(n[c])-1,0,0,0))return true;
    }
    return limit && tried>=limit;
  };
  bool stop=enumsets(bit(n[a])-1,0,0,aa,check);
  describe();if(stop){puts(sat?"FOUND":"LIMIT");return sat?0:3;}
 }
 puts("EXHAUSTED");
}

