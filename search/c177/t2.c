#include "common.h"
// Q1: for every maximal independent A: gc <= |B| + alpha(G[B]) - sigma
// Q3: for every independent A (any): gc <= |B| + alpha(G[B]) - sigma ?
int main(){ char line[256]; long cnt=0, f1=0, f3=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int gc=n; for(u64 S=1;S<=all;S++){int c=popc(S); if(isCD[S]&&c<gc)gc=c;}
  int sg=sigma2(&g); int bad1=0,bad3=0;
  for(u64 A=1;A<=all;A++){ if(!isInd[A]) continue; int maximal = (dom(&g,A)==all); u64 B=all&~A; int aB=0;
    for(u64 S=B;;S=(S-1)&B){ int c=popc(S); if(c>aB && isInd[S]) aB=c; if(!S)break; }
    int p = gc <= popc(B)+aB-sg; if(!p){ if(maximal){ if(!bad1 && f1<5) printf("Q1 fail %s A=%llx gc=%d aB=%d s=%d\n",line,(unsigned long long)A,gc,aB,sg); bad1=1;} if(!bad3 && f3<3) printf("Q3 fail %s A=%llx\n",line,(unsigned long long)A); bad3=1; } }
  f1+=bad1; f3+=bad3; }
 printf("graphs=%ld Q1fail=%ld Q3fail=%ld\n",cnt,f1,f3); }
