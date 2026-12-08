#include "lib.h"
// read "n e1 e2 ..." edges as a-b tokens from argv, print graph6-free info
int main(int argc,char**argv){ Graph g; memset(&g,0,sizeof g); g.n=atoi(argv[1]); for(int i=2;i<argc;i++){ int a,b; if(sscanf(argv[i],"%d-%d",&a,&b)==2) addE(&g,a,b);} Info I; info(&g,&I,1);
 printf("n=%d m=%d T=%d L=%ld lavg=%.3f p=%d r=%d diam=%d C4=%d\n",I.n,I.m,I.T,I.L,(double)I.L/I.n,I.p,I.rad,I.diam,hasC4(&g)); for(int v=0;v<g.n;v++) printf("v%d deg=%d l=%d ecc=%d\n",v,I.deg[v],I.l[v],I.ecc[v]); }
