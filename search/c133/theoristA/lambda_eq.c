#include "common.h"
// Lambda(v) = ecc(v)+1+ext(v); test sum l <= sum (Lambda(v)-r)
static const Graph*GG; static int bestext; static int D[64][64];
static void extdfs(int end,u64 inpath,u64 forb,int len){ if(len>bestext) bestext=len;
  u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; extdfs(v,inpath|(1ULL<<v), forb|(GG->adj[end]&~(1ULL<<v)), len+1);} }
static int W;
static void geo(int cur,u64 path,u64 forb){ if(cur==W){ extdfs(W,path,forb,0); return; }
  u64 nx=GG->adj[cur]; while(nx){int y=ctz(nx); nx&=nx-1; if(D[W][y]==D[W][cur]-1) geo(y,path|(1ULL<<y),forb|GG->adj[cur]);} }
int main(int argc,char**argv){
  long cnt=0,bad=0; int worst=-1000;
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc);
    for(int v=0;v<n;v++) distrow(&G,v,D[v]);
    int S=0, B=0;
    for(int w=0;w<n;w++){ W=w; int e=0; for(int z=0;z<n;z++) if(D[w][z]==ecc[w]){ bestext=0; geo(z,1ULL<<z,0); if(bestext>e) e=bestext; } B+=ecc[w]+1+e-r; S+=lloc(&G,w); }
    cnt++; if(S-B>worst) worst=S-B;
    if(S>=B){ bad++; if(bad<=5){ printf("BAD S=%d B=%d r=%d: ",S,B,r); printg(&G);} }
  ENDG
  printf("graphs=%ld bad=%ld worst(S-B)=%d\n",cnt,bad,worst);
}
