#include "lib.h"
// test: p >= ecc(v*) + lavg  for v* = vertex of max l (worst tie), also max deg
int main(){ Graph g; Info I; char line[256]; long cnt=0,bad1=0,bad2=0; double w1=1e9,w2=1e9; char e1[256],e2[256];
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); cnt++;
    int ml=0,md=0; for(int v=0;v<I.n;v++){ if(I.l[v]>ml) ml=I.l[v]; if(I.deg[v]>md) md=I.deg[v]; }
    int e1max=0,e2max=0; for(int v=0;v<I.n;v++){ if(I.l[v]==ml && I.ecc[v]>e1max) e1max=I.ecc[v]; if(I.deg[v]==md && I.ecc[v]>e2max) e2max=I.ecc[v]; }
    double la=(double)I.L/I.n; double s1=I.p-e1max-la, s2=I.p-e2max-la;
    if(s1<w1){w1=s1; strcpy(e1,line);} if(s1<-1e-9) bad1++;
    if(s2<w2){w2=s2; strcpy(e2,line);} if(s2<-1e-9) bad2++; }
  printf("graphs=%ld  maxl: bad=%ld worst=%.4f [%s]   maxdeg: bad=%ld worst=%.4f [%s]\n",cnt,bad1,w1,e1,bad2,w2,e2);
}
