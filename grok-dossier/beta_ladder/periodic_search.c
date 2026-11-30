/* Grok periodic lower witnesses for beta_3([D]): search period-P binary words (cyclic) with no
   x_a=x_{a+d}=x_{a+2d}=1 (indices mod P) for 1<=d<=D, maximizing the number of ones.
   Pruning: ones in any linear window of length r are <= floor((pu*r+Mu)/qu) (an upper certificate
   for cutoff D or smaller, passed on the command line).  usage: lower D Pmin Pmax pu qu Mu [lo_num lo_den] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int D,P; static long pu,qu,Mu; static int x[1024]; static int T; static int found; static int sol[1024];
static int npair[1024]; static int (*pairs)[2];  static int *pstart;
static long long budget, nodes;
static int ub(int r){ return (int)((pu*(long)r+Mu)/qu); }
static int dfs(int i,int cnt){
  if(++nodes>budget) return -1;
  if(cnt+ub(P-i) < T) return 0;
  if(i==P){ if(cnt>=T){found=1;memcpy(sol,x,sizeof(int)*P);return 1;} return 0; }
  /* try 1 */
  int ok=1; for(int t=pstart[i];t<pstart[i]+npair[i];t++){ if(x[pairs[t][0]]&&x[pairs[t][1]]){ok=0;break;} }
  if(ok){ x[i]=1; int r=dfs(i+1,cnt+1); x[i]=0; if(r)return r; }
  return dfs(i+1,cnt);
}
int main(int c,char**v){
  D=atoi(v[1]); int Pmin=atoi(v[2]),Pmax=atoi(v[3]); pu=atol(v[4]);qu=atol(v[5]);Mu=atol(v[6]);
  long ln=c>8?atol(v[7]):0, ld=c>8?atol(v[8]):1; budget=c>9?atoll(v[9]):2000000000LL;
  for(P=Pmin;P<=Pmax;P++){
    if(P<=D) continue;
    /* build pair lists: for each triple {a,a+d,a+2d} mod P, register at its max index the other two */
    int cap=P*D*3+10; pairs=malloc(sizeof(int[2])*cap*2); pstart=malloc(sizeof(int)*P); 
    int (*tmp)[3]=malloc(sizeof(int[3])*cap*2); int nt=0;
    memset(npair,0,sizeof(npair));
    for(int a=0;a<P;a++)for(int d=1;d<=D;d++){ int u=a,w=(a+d)%P,z=(a+2*d)%P; int m=u; if(w>m)m=w; if(z>m)m=z;
       int o1,o2; if(m==u){o1=w;o2=z;} else if(m==w){o1=u;o2=z;} else {o1=u;o2=w;}
       tmp[nt][0]=m;tmp[nt][1]=o1;tmp[nt][2]=o2;nt++; npair[m]++; }
    int acc=0; for(int i=0;i<P;i++){pstart[i]=acc;acc+=npair[i];}
    int *fill=calloc(P,sizeof(int)); for(int t=0;t<nt;t++){int m=tmp[t][0]; int k=pstart[m]+fill[m]++; pairs[k][0]=tmp[t][1]; pairs[k][1]=tmp[t][2]; }
    /* self-conflicts: triple with m==o1 or m==o2 means x_m and other => handled as pair with itself: x[m] is 0 when testing, so fix: */
    for(int i=0;i<P;i++)for(int t=pstart[i];t<pstart[i]+npair[i];t++){ if(pairs[t][0]==i)pairs[t][0]=pairs[t][1]; if(pairs[t][1]==i)pairs[t][1]=pairs[t][0]; }
    /* x[i] is still 0 while testing, so pairs referencing i become (o,o): requires x[o]=1 */
    T = (int)((ln*(long)P)/ld)+1; /* need density strictly above lo */
    int bestT=-1; long long totn=0; int status=0;
    while(1){ found=0; nodes=0; memset(x,0,sizeof(int)*P); x[0]=1; 
      /* x0=1 fixed by rotation (some one exists) */
      int r=dfs(1,1); totn+=nodes; if(r<0){status=-1;break;} if(!found)break; bestT=T; 
      printf("P=%d ones=%d density=%d/%d word=",P,T,T,P); for(int i=0;i<P;i++)putchar('0'+sol[i]); printf("\n"); fflush(stdout);
      ln=T; ld=P; T++; }
    if(status<0) printf("P=%d BUDGET-EXHAUSTED at target %d\n",P,T);
    free(pairs);free(pstart);free(tmp);free(fill); fflush(stdout);
  }
  printf("best lower %ld/%ld\n",ln,ld); return 0; }
