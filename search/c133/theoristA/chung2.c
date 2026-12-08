#include "common.h"
// enumerate all induced paths; for each vertex x record: thru[x]=max |Q| with x in Q ; bal[x] = max over Q containing x of min(#before, #after) 
static const Graph*GG; static int pathv[64]; static int thru[64], bal[64];
static void rec(int len){ for(int i=0;i<len;i++){ int x=pathv[i]; if(len>thru[x]) thru[x]=len; int b=i<len-1-i?i:len-1-i; if(b>bal[x]) bal[x]=b; } }
static void dfs(int end,u64 inpath,u64 forb,int len){ rec(len); u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; pathv[len]=v; dfs(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
int main(int argc,char**argv){
  long cnt=0,f1=0,f4=0,f5=0;
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc);
    for(int x=0;x<n;x++){thru[x]=0;bal[x]=0;}
    for(int s=0;s<n;s++){ pathv[0]=s; dfs(s,1ULL<<s,0,1); }
    int b1=0,b4=0,b5=0;
    for(int x=0;x<n;x++){ if(thru[x]<2*r-1) b1=1; if(ecc[x]==r && thru[x]<2*r-1) b4=1; if(ecc[x]==r && bal[x]<r-1) b5=1; }
    cnt++; f1+=b1; f4+=b4; f5+=b5;
    if(b5 && f5<=3){ printf("T5 fails r=%d: ",r); printg(&G);} 
  ENDG
  printf("graphs=%ld T1fail=%ld T4fail=%ld T5fail=%ld\n",cnt,f1,f4,f5);
}
