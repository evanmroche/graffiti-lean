#include "construct.h"
// Conjecture-level check: for every connected graph (n>=3), every maximum independent set A (or first only if argv[1]=="1"),
// w = a min-degree vertex of A, k = sigma (2nd smallest degree of G). If alpha==1 check complete graph case.
// Verify construction succeeds, |D| <= |B|+alpha(G[B])-sigma, and n-|D| >= 2 alpha - b + sigma with exact b.
int main(int argc,char**argv){ int firstOnly = argc>1 && argv[1][0]=='1'; char line[256]; long cnt=0, tested=0, fails=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  u64 all=(1ULL<<n)-1; int deg[64]; for(int v=0;v<n;v++) deg[v]=popc(g.adj[v]);
  int sg=sigma2(&g); int alpha=mis(&g,all);
  int b=0; for(u64 S=all;S;S=(S-1)&all){ if(popc(S)>b && bip(&g,S)) b=popc(S); }
  if(alpha==1){ // complete graph: L=n-1 (star), b=2, sigma=n-1
    int ok=1; for(int v=0;v<n;v++) if(deg[v]!=n-1) ok=0; if(!ok||b!=2||(n-1)+b<2*alpha+sg){fails++; printf("FAIL complete %s\n",line);} continue; }
  for(u64 A=1;A<=all;A++){ if(popc(A)!=alpha || !indep(&g,A)) continue; u64 B=all&~A;
    int w=-1; for(int v=0;v<n;v++) if(A>>v&1) if(w<0||deg[v]<deg[w]) w=v;
    for(int v=0;v<n;v++) if((A>>v&1)&&v!=w&&deg[v]<sg){ fails++; printf("FAIL sigma premise %s\n",line); }
    tested++; u64 D,X; int a0; int e=construct(&g,A,w,sg,&D,&X,&a0);
    if(e){ fails++; if(fails<10) printf("FAIL[%s] %s\n",ERR[e],line); continue; }
    int aB=mis(&g,B); if(popc(D)>popc(B)+aB-sg){ fails++; if(fails<10) printf("FAIL size %s\n",line); }
    if(n-popc(D) < 2*alpha-b+sg){ fails++; if(fails<10) printf("FAIL conj %s\n",line); }
    if(firstOnly) break; } }
 printf("graphs=%ld tested(A)=%ld fails=%ld\n",cnt,tested,fails); }
