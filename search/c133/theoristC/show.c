#include "lib.h"
int main(int argc,char**argv){ Graph g; readg6(argv[1],&g); Info I; info(&g,&I,1); printg(&g); printf("n=%d m=%d T=%d L=%ld p=%d r=%d diam=%d\n",I.n,I.m,I.T,I.L,I.p,I.rad,I.diam); for(int v=0;v<g.n;v++) printf("v%d deg=%d l=%d ecc=%d\n",v,I.deg[v],I.l[v],I.ecc[v]); }
