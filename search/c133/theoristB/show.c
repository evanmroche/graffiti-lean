#include "lib.h"
int main(){ Graph g; Info I; char line[256]; while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); printf("%s rad=%d diam=%d p=%d L=%ld ",line,I.rad,I.diam,I.p,I.L); printg(&g); printf("  deg:"); for(int v=0;v<g.n;v++) printf(" %d",I.deg[v]); printf("  ecc:"); for(int v=0;v<g.n;v++) printf(" %d",I.ecc[v]); printf("\n"); } }
