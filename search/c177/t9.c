#include "common.h"
// For every maximal independent A (|A|>=2), k = min deg in A:
// GOOD: exists a0 in A, X subset B, |X|=k-1, G-X connected, every x in X adjacent to a0 or to B\X.
// GOODmax: same but a0 must be ANY given vertex of A (test for all a0)
int main(int argc,char**argv){ char line[256]; long cnt=0, f=0, fall=0, tested=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int deg[64]; for(int v=0;v<n;v++){deg[v]=popc(g.adj[v]);}
  int bad=0,badall=0;
  for(u64 A=1;A<=all;A++){ if(!isInd[A] || dom(&g,A)!=all) continue; if(popc(A)<2) continue; u64 B=all&~A;
    int k=99; for(int v=0;v<n;v++) if(A>>v&1) if(deg[v]<k) k=deg[v];
    tested++; int some=0, every=1;
    for(int a0=0;a0<n;a0++) if(A>>a0&1){ int ok=0;
      for(u64 X=B;;X=(X-1)&B){ if(popc(X)==k-1 && conn(&g,all&~X)){ int good=1; u64 t=X; while(t){int x=ctz(t);t&=t-1; if(!((g.adj[x]>>a0)&1) && !(g.adj[x]&B&~X)){good=0;break;}} if(good){ok=1;break;} } if(!X)break; }
      if(ok) some=1; else every=0; }
    if(!some){ if(!bad && f<4) printf("GOOD fail %s A=%llx k=%d\n",line,(unsigned long long)A,k); bad=1; }
    if(!every){ if(!badall && fall<3) printf("GOOD-every-a0 fail %s A=%llx k=%d\n",line,(unsigned long long)A,k); badall=1; } }
  f+=bad; fall+=badall; }
 printf("graphs=%ld tested=%ld GOODfail=%ld GOODeveryfail=%ld\n",cnt,tested,f,fall); }
