#include "lib.h"
// output per graph: n m T rad diam p L(sum l) maxl mindeg maxdeg
int main(){ Graph g; Info I; char line[256];
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1);
    int maxl=0,mind=99,maxd=0; for(int v=0;v<I.n;v++){ if(I.l[v]>maxl)maxl=I.l[v]; if(I.deg[v]<mind)mind=I.deg[v]; if(I.deg[v]>maxd)maxd=I.deg[v]; }
    printf("%d %d %d %d %d %d %ld %d %d %d %s\n",I.n,I.m,I.T,I.rad,I.diam,I.p,I.L,maxl,mind,maxd,line); }
}
