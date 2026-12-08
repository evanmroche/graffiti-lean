#include "lib.h"
#include <time.h>
int main(int argc,char**argv){ int N=atoi(argv[1]), K=atoi(argv[2]); int sets[64]; int ns=0; for(int m=0;m<(1<<N);m++) if(__builtin_popcount(m)==K){ if(ns>=64){printf("too many\n"); return 1;} sets[ns++]=m; }
  Graph g; memset(&g,0,sizeof g); g.n=ns; for(int i=0;i<ns;i++) for(int j=i+1;j<ns;j++) if(!(sets[i]&sets[j])) addE(&g,i,j);
  Info I; info(&g,&I,0); time_t t0=time(0); int p=pathnum(&g); printf("K(%d,%d): n=%d m=%d C4=%d r=%d diam=%d L=%ld lavg=%.3f p=%d (%lds)\n",N,K,ns,I.m,hasC4(&g),I.rad,I.diam,I.L,(double)I.L/ns,p,time(0)-t0); }
