#include "lib.h"
int main(int argc,char**argv){ char line[256]; double thr=atof(argv[1]); int shown=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=3||I.p>6) continue; if((double)I.L/n<thr) continue;
    printf("%s n=%d L=%ld lavg=%.3f diam=%d\n",line,n,I.L,(double)I.L/n,I.diam); printg(&g);
    for(int c=0;c<n;c++){ if(I.ecc[c]!=3) continue; int l2=0,l3=0; for(int v=0;v<n;v++){ if(I.d[c][v]==2) l2++; if(I.d[c][v]==3) l3++; } printf("  c=%d deg=%d l=%d |L2|=%d |L3|=%d\n",c,I.deg[c],I.l[c],l2,l3); }
    if(++shown>=6) break; }
}
