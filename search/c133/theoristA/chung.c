#include "common.h"
// a(z) = max #vertices of induced path with endpoint z.
static int bestp; static const Graph*GG;
static void ext2(int end,u64 inpath,u64 forb,int len){ if(len>bestp) bestp=len; u64 cand=GG->adj[end]&~inpath&~forb; while(cand){int v=ctz(cand);cand&=cand-1; ext2(v,inpath|(1ULL<<v),forb|(GG->adj[end]&~(1ULL<<v)),len+1);} }
int D[64][64];
int main(int argc,char**argv){
  long cnt=0,f1=0,f3=0,f5=0;
  FORG(argv[1])
    GG=&G; int n=G.n; int ecc[64]; int r=eccs(&G,ecc); for(int v=0;v<n;v++) distrow(&G,v,D[v]);
    int a[64]; for(int z=0;z<n;z++){ bestp=0; ext2(z,1ULL<<z,0,1); a[z]=bestp; }
    int bad1=0,bad3=0,bad5=0;
    for(int c=0;c<n;c++) for(int z=0;z<n;z++){
      if(ecc[c]==r && D[c][z]==r && a[z]<2*r-1) bad1=1;
      if(D[c][z]==ecc[c] && a[z]<2*r-1) bad3=1;
      if(D[c][z]==ecc[c] && a[z]<ecc[c]+r-1) bad5=1; }
    cnt++; f1+=bad1; f3+=bad3; f5+=bad5;
    if(bad1 && f1<=3){ printf("S1 fails: r=%d ",r); printg(&G);} 
  ENDG
  printf("graphs=%ld S1fail=%ld S3fail=%ld S5fail=%ld\n",cnt,f1,f3,f5);
}
