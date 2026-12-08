#include "lib.h"
int main(){ char line[256];
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.p>6) continue; int core=1; for(int v=0;v<n;v++) if(2*I.l[v]-I.t[v]<4) core=0; if(!core) continue;
    printf("%s n=%d m=%d L=%ld L-3n=%ld p=%d r=%d degs:",line,n,I.m,I.L,I.L-3*n,I.p,I.rad); for(int v=0;v<n;v++) printf("%d",I.deg[v]); printf(" T=%d\n",I.T); } }
