#include "construct.h"
// For every independent A with |A|>=2 and every w in A, k = min_{A\w} deg: run construction, check |D| <= |B|+alpha(G[B])-k.
static int alphaS(const Graph*g,u64 S){ return mis(g,S); }
int main(){ char line[256]; long cnt=0, tested=0, fails=0, tight=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  u64 all=(1ULL<<n)-1; int deg[64]; for(int v=0;v<n;v++) deg[v]=popc(g.adj[v]);
  for(u64 A=1;A<=all;A++){ if(popc(A)<2 || !indep(&g,A)) continue; u64 B=all&~A; int aB=alphaS(&g,B);
   for(int w=0;w<n;w++) if(A>>w&1){ int k=99; for(int v=0;v<n;v++) if((A>>v&1)&&v!=w&&deg[v]<k) k=deg[v];
     tested++; u64 D,X; int a0; int e=construct(&g,A,w,k,&D,&X,&a0);
     if(e){ fails++; if(fails<10) printf("FAIL[%s] %s A=%llx w=%d k=%d\n",ERR[e],line,(unsigned long long)A,w,k); continue; }
     int bound=popc(B)+aB-k; if(popc(D)>bound){ fails++; if(fails<10) printf("FAIL[size] %s A=%llx w=%d |D|=%d bound=%d\n",line,(unsigned long long)A,w,popc(D),bound); }
     if(popc(D)==bound) tight++; } } }
 printf("graphs=%ld tested(A,w)=%ld fails=%ld tightD=%ld\n",cnt,tested,fails,tight); }
