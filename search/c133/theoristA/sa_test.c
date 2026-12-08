#include "common.h"
// S_a: sum l <= sum (a(v)-r), a(v)=max induced path with endpoint v. report tight cases
static int bestp; static const Graph*GG;
static void ext2(int end,u64 inpath,u64 forb,int len){ if(len>bestp) bestp=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; ext2(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
int main(int argc,char**argv){
  long cnt=0,bad=0,tight=0; int worst=-1000;
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc);
    int S=0,B=0; for(int z=0;z<n;z++){ bestp=0; ext2(z,1ULL<<z,0,1); B+=bestp-r; S+=lloc(&G,z); }
    cnt++; if(S-B>worst) worst=S-B; if(S==B){ tight++; if(tight<=4){printf("TIGHT n=%d r=%d: ",n,r); printg(&G);} } if(S>B) bad++;
  ENDG
  printf("graphs=%ld bad=%ld tight=%ld worst(S-B)=%d\n",cnt,bad,tight,worst);
}
