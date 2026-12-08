#include "g6.h"
// check: alpha2 <= |L| + ceil((e(H)-1)/2) and the intermediate inequality 2|S∩H| <= 2|L\S| + e(H) for all 2-independent S
int main(){ char line[256]; long cnt=0,bad=0,badmid=0,tight=0;
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; cnt++;
    u64 H=0; for(int v=0;v<n;v++) if(popc(g.adj[v])>=3) H|=1ULL<<v; u64 L=((1ULL<<n)-1)&~H;
    int eH=0; for(int v=0;v<n;v++) if(H>>v&1) eH+=popc(g.adj[v]&H); eH/=2;
    int a2=0;
    for(u64 S=0;S<(1ULL<<n);S++){ int ok=1; u64 t=S; while(t){int v=ctz(t); t&=t-1; if(popc(g.adj[v]&S)>1){ok=0;break;}} if(!ok) continue;
      int c=popc(S); if(c>a2) a2=c;
      if(2*popc(S&H) > 2*popc(L&~S)+eH) badmid++; }
    int rhs=popc(L)+ (eH/2); // floor(e/2) = ceil((e-1)/2)
    if(a2>rhs) bad++; if(a2==rhs) tight++; }
  printf("graphs=%ld violations=%ld mid-ineq violations=%ld tight=%ld\n",cnt,bad,badmid,tight); }
