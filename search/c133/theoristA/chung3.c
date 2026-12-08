#include "common.h"
static const Graph*GG; static int pathv[64]; static int thru[64], bal[64];
static void rec(int len){ for(int i=0;i<len;i++){ int x=pathv[i]; if(len>thru[x]) thru[x]=len; int b=i<len-1-i?i:len-1-i; if(b>bal[x]) bal[x]=b; } }
static void dfs(int end,u64 inpath,u64 forb,int len){ rec(len); u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; pathv[len]=v; dfs(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
int main(int argc,char**argv){
  long cnt=0,fa=0,fb=0;
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc);
    for(int x=0;x<n;x++){thru[x]=0;bal[x]=0;}
    for(int s=0;s<n;s++){ pathv[0]=s; dfs(s,1ULL<<s,0,1); }
    int okA=0, okB=0;
    for(int x=0;x<n;x++){ if(thru[x]>=2*ecc[x]-1) okA=1; if(bal[x]>=ecc[x]-1) okB=1; }
    cnt++; fa+=!okA; fb+=!okB;
    if(!okB && fb<=3){ printf("Cstar-mid fails r=%d: ",r); printg(&G);} 
  ENDG
  printf("graphs=%ld CstarFail=%ld CstarMidFail=%ld\n",cnt,fa,fb);
}
