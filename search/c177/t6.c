#include "common.h"
// For every independent A with |A|>=2, k = 2nd smallest deg in A, aB = alpha(G-A).
// U1: for every a0 in A with deg(a0)>=k: exists conn dom D containing a0 with |D| <= |B| + aB - k
// U2: for every a0 in A with max degree in A: same
int main(){ char line[256]; long cnt=0, f1=0,f2=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int gcv[64]; for(int v=0;v<n;v++) gcv[v]=n;
  for(u64 S=1;S<=all;S++) if(isCD[S]){ int c=popc(S); u64 t=S; while(t){int v=ctz(t); t&=t-1; if(c<gcv[v]) gcv[v]=c;} }
  int deg[64]; for(int v=0;v<n;v++){deg[v]=popc(g.adj[v]);}
  int b1=0,b2=0;
  for(u64 A=1;A<=all;A++){ if(!isInd[A]||popc(A)<2) continue; u64 B=all&~A; int aB=0;
    for(u64 S=B;;S=(S-1)&B){ int c=popc(S); if(c>aB && isInd[S]) aB=c; if(!S)break; }
    int m1=99,m2=99,mx=0; for(int v=0;v<n;v++) if(A>>v&1){ int d=deg[v]; if(d>mx)mx=d; if(d<m1){m2=m1;m1=d;} else if(d<m2) m2=d; }
    int k=m2; if(k<2) continue; int bound=popc(B)+aB-k;
    for(int v=0;v<n;v++) if(A>>v&1){ if(deg[v]>=k && gcv[v]>bound){ if(!b1 && f1<3) printf("U1 fail %s A=%llx a0=%d\n",line,(unsigned long long)A,v); b1=1; }
       if(deg[v]==mx && gcv[v]>bound){ if(!b2 && f2<3) printf("U2 fail %s A=%llx a0=%d\n",line,(unsigned long long)A,v); b2=1; } } }
  f1+=b1; f2+=b2; }
 printf("graphs=%ld U1=%ld U2=%ld\n",cnt,f1,f2); }
