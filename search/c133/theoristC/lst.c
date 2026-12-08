// list graphs with given r,p and lavg >= thr
#include "lib.h"
int main(int argc,char**argv){ int R=atoi(argv[1]),P=atoi(argv[2]); double thr=atof(argv[3]); char line[256]; long cnt=0,sel=0; double mx=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); Info I; info(&g,&I,1); if(I.rad!=R||I.p!=P) continue; cnt++; double la=(double)I.L/g.n; if(la>mx)mx=la;
    if(la>=thr){ sel++; printf("%s n=%d L=%ld lavg=%.3f diam=%d degs:",line,g.n,I.L,la,I.diam); for(int v=0;v<g.n;v++) printf("%d",I.deg[v]); printf(" l:"); for(int v=0;v<g.n;v++) printf("%d",I.l[v]); printf(" ecc:"); for(int v=0;v<g.n;v++) printf("%d",I.ecc[v]); printf("\n"); } }
  printf("r=%d p=%d: %ld graphs, max lavg %.4f, listed %ld\n",R,P,cnt,mx,sel); }
