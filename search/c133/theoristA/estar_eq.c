#include "common.h"
// E*(G) = max over w, far z (d(z,w)=ecc(w)), geodesic Gam z->w, of longest induced extension beyond w.
// test: sum l <= n*(1+E*)
static const Graph*GG; static int bestext; static int D[64][64];
static void extdfs(int end,u64 inpath,u64 forb,int len){ if(len>bestext) bestext=len;
  u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand); cand&=cand-1; extdfs(v,inpath|(1ULL<<v), forb|(GG->adj[end]&~(1ULL<<v)), len+1);} }
static int W,Z;
static void geo(int cur,u64 path,u64 forb){ // cur: current vertex on geodesic from z towards w; path includes cur
  if(cur==W){ // forb = N(path\{w}) 
    extdfs(W,path,forb,0); return; }
  u64 nx=GG->adj[cur]; while(nx){int y=ctz(nx); nx&=nx-1; if(D[W][y]==D[W][cur]-1) geo(y,path|(1ULL<<y),forb|GG->adj[cur]);} }
int main(int argc,char**argv){
  long cnt=0,bad=0,eqk=0;
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc); int P=pathnum(&G); int k=P-r;
    for(int v=0;v<n;v++) distrow(&G,v,D[v]);
    int S=0; for(int v=0;v<n;v++) S+=lloc(&G,v);
    int Es=0;
    for(int w=0;w<n;w++){ W=w; for(int z=0;z<n;z++) if(D[w][z]==ecc[w]){ bestext=0; geo(z,1ULL<<z,0); if(bestext>Es) Es=bestext; } }
    cnt++; if(1+Es==k) eqk++;
    if(S>=n*(1+Es)-0){ bad++; if(bad<=3){ printf("BAD S=%d n=%d E*=%d k=%d P=%d r=%d: ",S,n,Es,k,P,r); printg(&G);} }
  ENDG
  printf("graphs=%ld bad=%ld (1+E*==k in %ld)\n",cnt,bad,eqk);
}
