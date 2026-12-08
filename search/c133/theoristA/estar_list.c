#include "common.h"
static const Graph*GG; static int bestext; static int D[64][64];
static void extdfs(int end,u64 inpath,u64 forb,int len){ if(len>bestext) bestext=len;
  u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; extdfs(v,inpath|(1ULL<<v), forb|(GG->adj[end]&~(1ULL<<v)), len+1);} }
static int W;
static void geo(int cur,u64 path,u64 forb){ if(cur==W){ extdfs(W,path,forb,0); return; }
  u64 nx=GG->adj[cur]; while(nx){int y=ctz(nx); nx&=nx-1; if(D[W][y]==D[W][cur]-1) geo(y,path|(1ULL<<y),forb|GG->adj[cur]);} }
int main(int argc,char**argv){
  int T=atoi(argv[2]);
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc);
    for(int v=0;v<n;v++) distrow(&G,v,D[v]);
    int Es=0;
    for(int w=0;w<n && Es<=T;w++){ W=w; for(int z=0;z<n;z++) if(D[w][z]==ecc[w]){ bestext=0; geo(z,1ULL<<z,0); if(bestext>Es) Es=bestext; } }
    if(Es!=T) continue;
    int S=0; for(int v=0;v<n;v++) S+=lloc(&G,v); int P=pathnum(&G);
    int m=0; for(int v=0;v<n;v++) m+=popc(G.adj[v]); m/=2;
    int Tr=0; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(G.adj[a]>>b&1) Tr+=popc(G.adj[a]&G.adj[b]&~((2ULL<<b)-1));
    printf("r=%d P=%d S=%d m=%d T=%d : ",r,P,S,m,Tr); printg(&G);
  ENDG
}
