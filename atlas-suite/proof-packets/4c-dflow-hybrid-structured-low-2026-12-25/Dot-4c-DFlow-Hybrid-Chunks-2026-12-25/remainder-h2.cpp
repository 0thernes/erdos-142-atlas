#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int main(){
 constexpr int h=2,q=2,rem=1,N=h*q,s=2;
 vector<int> adj[N][N][N][3];
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)for(int z=0;z<N;z++)for(int c=-1;c<=1;c++)
  for(int cp=-1;cp<=1;cp++)
   {int num=rem*cp-c-x%q-z%q+2*(y%q),D=h*cp-(x/q+z/q-2*(y/q));
if(num%q==0 && (abs(D)<=1 || (D==2&&num/q==-2) || (D==-2&&num/q==2)))adj[x][y][z][c+1].push_back(cp);}
 int total=1;for(int i=0;i<N*s;i++)total*=s+1;
 int reach_count=0,safe_count=0,max_safe_scc=0;set<array<int,4>> matrices;
 for(int code=0;code<total;code++){
  int g=code,E[s][N],M[s][s]={{0,0},{0,0}};
  for(int u=0;u<s;u++)for(int x=0;x<N;x++){E[u][x]=g%(s+1)-1;g/=s+1;if(E[u][x]>=0)M[u][E[u][x]]++;}
  if(M[0][1]==0)continue;reach_count++;
  // Encode reachability product: 3 automaton states (2 each), carry3, flag2.
  bool seen[48]={};int queue[48],len=0,head=0;uint8_t bad=0;
  auto encode=[](int a,int b,int c,int k,int f){return ((((a*2+b)*2+c)*3+(k+1))*2+f);};
  int start=encode(0,0,0,0,0);seen[start]=true;queue[len++]=start;
  while(head<len){
   int id=queue[head++],f=id%2;id/=2;int k=id%3-1;id/=3;int c=id%2;id/=2;int b=id%2,a=id/2;
   if(k==0&&f){int m=(1<<a)|(1<<b)|(1<<c);bad|=(1<<m);}
   for(int x=0;x<N;x++)if(E[a][x]>=0)for(int y=0;y<N;y++)if(E[b][y]>=0)for(int z=0;z<N;z++)if(E[c][z]>=0)
    for(int cp:adj[x][y][z][k+1]){
     int nx=encode(E[a][x],E[b][y],E[c][z],cp,f||cp!=0);
     if(!seen[nx]){seen[nx]=true;assert(len<48);queue[len++]=nx;}
    }
  }
  for(int F=1;F<4;F++){
   bool safe=true;for(int m=1;m<4;m++)if((bad>>m&1)&&(m&F)==m)safe=false;
   if(!safe)continue;safe_count++;
   // State0 reaches both; co-reachable to F may only contain state0.
   bool co1=(F&2)||((F&1)&&M[1][0]>0);
   if(!co1){
    if(2*M[0][0]>N){cout<<"GAIN SINGLE "<<code<<","<<F<<"\n";return 0;} matrices.insert({M[0][0],0,0,-1});continue;
   }
   if(M[1][0]==0){
    if(2*M[0][0]>N||2*M[1][1]>N){cout<<"GAIN DIAG "<<code<<","<<F<<"\n";return 0;}
    matrices.insert({M[0][0],0,0,-1});matrices.insert({M[1][1],0,0,-1});continue;
   }
   // Irreducible 2x2: Gershgorin not sufficient; exact PF root <=3
   // iff diagonal<=3 and the characteristic polynomial at 3 >=0.
   if(2*M[0][0]>N||2*M[1][1]>N){cout<<"GAIN DIAG "<<code<<","<<F<<"\n";return 0;}
   if((N-2*M[0][0])*(N-2*M[1][1])<4*M[0][1]*M[1][0]){cout<<"GAIN SCC "<<code<<","<<F<<" M "<<M[0][0]<<","<<M[0][1]<<","<<M[1][0]<<","<<M[1][1]<<"\n";return 0;}
   array<int,4> A={M[0][0],M[0][1],M[1][0],M[1][1]};
   array<int,4> B={M[1][1],M[1][0],M[0][1],M[0][0]};matrices.insert(min(A,B));
  }
 }
 cout<<"h="<<h<<" q="<<q<<" remainder="<<rem<<" two-state exact graphs "<<total<<" reachable "<<reach_count<<" safe accepting subsets "<<safe_count<<" SCC matrices "<<matrices.size()<<"\n";
 for(auto m:matrices)cout<<m[0]<<","<<m[1]<<","<<m[2]<<","<<m[3]<<"\n";
 // One-state cases are contained by adding a reachable transient state with
 // a copy of the same outgoing labels, but verify separately.
 int safe1=0;
 for(int mask=1;mask<(1<<N);mask++){
  bool seen[6]={};vector<pair<int,int>> Q={{0,0}};seen[2]=true;
  for(size_t i=0;i<Q.size();i++){
   auto [c,f]=Q[i];
   for(int x=0;x<N;x++)if(mask>>x&1)for(int y=0;y<N;y++)if(mask>>y&1)for(int z=0;z<N;z++)if(mask>>z&1)
    for(int cp:adj[x][y][z][c+1]){
     int fp=f||cp!=0,j=(cp+1)*2+fp;
     if(!seen[j]){seen[j]=true;Q.push_back({cp,fp});}
    }
  }
  if(!seen[3]){safe1++;if(2*__builtin_popcount((unsigned)mask)>N){cout<<"GAIN 1-state "<<mask<<"\n";return 0;}}
 }
 cout<<"one-state nonempty safe alphabets "<<safe1<<"\nEXACT ENUMERATION PASS\n";
}
