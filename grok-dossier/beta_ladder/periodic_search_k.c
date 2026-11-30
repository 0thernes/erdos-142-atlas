/* Grok periodic lower witnesses for beta_k([D]): period-P cyclic words with no k-term progression
   a, a+d, ..., a+(k-1)d (mod P) fully occupied, 1<=d<=D.  DFS with x_0=1 and a linear-window prune
   ones(r) <= floor((pu*r+Mu)/qu).  usage: lowerk k D Pmin Pmax pu qu Mu lo_num lo_den [budget] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int K,D,P,T,found; static long pu,qu,Mu; static int x[2048],sol[2048];
static int *cnt,*st,*oth; static long long nodes,budget;
static int ub(int r){return (int)((pu*(long)r+Mu)/qu);}
static int dfs(int i,int c){ if(++nodes>budget)return -1; if(c+ub(P-i)<T)return 0;
  if(i==P){ if(c>=T){found=1;memcpy(sol,x,sizeof(int)*P);return 1;} return 0; }
  int ok=1; for(int t=st[i];t<st[i]+cnt[i]&&ok;t++){ int all=1; for(int j=0;j<K-1;j++){int o=oth[t*(K-1)+j]; if(o!=i && !x[o]){all=0;break;}} if(all)ok=0; }
  if(ok){x[i]=1;int r=dfs(i+1,c+1);x[i]=0;if(r)return r;}
  return dfs(i+1,c); }
int main(int c,char**v){ K=atoi(v[1]);D=atoi(v[2]);int Pmin=atoi(v[3]),Pmax=atoi(v[4]);pu=atol(v[5]);qu=atol(v[6]);Mu=atol(v[7]);
  long ln=atol(v[8]),ld=atol(v[9]); budget=c>10?atoll(v[10]):500000000LL;
  for(P=Pmin;P<=Pmax;P++){ if(P<=D)continue;
    int n=P*D; cnt=calloc(P,sizeof(int)); st=malloc(sizeof(int)*P); oth=malloc(sizeof(int)*n*(K-1)); int *mx=malloc(sizeof(int)*n);
    for(int a=0;a<P;a++)for(int d=1;d<=D;d++){int m=0; for(int j=0;j<K;j++){int u=(a+j*d)%P; if(u>m)m=u;} mx[a*D+d-1]=m; cnt[m]++;}
    int acc=0; for(int i=0;i<P;i++){st[i]=acc;acc+=cnt[i];} int *f=calloc(P,sizeof(int));
    for(int a=0;a<P;a++)for(int d=1;d<=D;d++){int m=mx[a*D+d-1]; int t=st[m]+f[m]++; int jj=0; int usedself=0;
      for(int j=0;j<K;j++){int u=(a+j*d)%P; if(u==m && !usedself){usedself=1;continue;} oth[t*(K-1)+jj++]=u;} }
    T=(int)((ln*(long)P)/ld)+1; int status=0;
    while(1){found=0;nodes=0;memset(x,0,sizeof(int)*P);x[0]=1; int r=dfs(1,1); if(r<0){status=-1;break;} if(!found)break;
      printf("P=%d ones=%d word=",P,T); for(int i=0;i<P;i++)putchar('0'+sol[i]); printf("\n"); fflush(stdout); ln=T;ld=P;T++; }
    if(status<0){printf("P=%d BUDGET at %d\n",P,T);fflush(stdout);}
    free(cnt);free(st);free(oth);free(mx);free(f); }
  printf("best lower %ld/%ld\n",ln,ld); return 0; }
