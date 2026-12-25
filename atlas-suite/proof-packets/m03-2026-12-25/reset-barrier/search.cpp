#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
int main(){
 const int P=65537,m=P/4; vector<int> w(P); int64_t ws=0,ws2=0,score=0;
 for(int x=0;x<P;++x){int r=int(int64_t(x)*x%P),d=min(r,P-r);w[x]=max(0,m-d);
 ws+=w[x]; ws2+=int64_t(w[x])*w[x]; score+=int64_t(w[x])*(2*w[x]-m);}
 int best=0,ba=0,bq=0;int64_t bs=0,steps=0;int last=0;
 for(int q=1;q<P && (best==0 || int64_t(q)*best<=P-1);++q){
 last=q;
 for(int a=0;a<q;++a){
  vector<int64_t>s{0};for(int x=a;x<P;x+=q){s.push_back(s.back()+2*w[x]-m);++steps;}
  vector<int> lows;for(int i=0;i<int(s.size());++i)if(lows.empty()||s[i]<s[lows.back()])lows.push_back(i);
  for(int j=int(s.size())-1;j>=0&&!lows.empty();--j){
   while(!lows.empty()&&s[j]>s[lows.back()]){
    int i=lows.back();lows.pop_back();if(j-i>best){best=j-i;ba=a+i*q;bq=q;bs=s[j]-s[i];}
   }
  }
 }
 }
 assert(score>0&&best>0&&bs>0&&ba+int64_t(bq)*(best-1)<P);
 cout<<"{\"P\":"<<P<<",\"m\":"<<m<<",\"weight_sum\":"<<ws<<",\"weight_square_sum\":"<<ws2<<",\"score_numerator\":"<<score<<",\"max_length\":"<<best<<",\"a\":"<<ba<<",\"q\":"<<bq<<",\"witness_signed_sum\":"<<bs<<",\"q_scanned\":"<<last<<",\"points_scanned\":"<<steps<<"}\n";
}
