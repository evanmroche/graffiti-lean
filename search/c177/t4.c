#include "common.h"
// For every nonempty independent A, B=V\A, aB = alpha(G[B]); L = n - gc
// S1: L >= |A| - aB + Delta
// S2: L >= |A| - aB + max_{a in A} deg(a)
// S3: L >= |A| - aB + min_{a in A} deg(a)
// S4: L >= |A| - aB + max_{u in B} deg(u)
int main(){ char line[256]; long cnt=0, f[5]={0};
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int gc=n; for(u64 S=1;S<=all;S++){int c=popc(S); if(isCD[S]&&c<gc)gc=c;}
  int L=n-gc; int deg[64],D=0; for(int v=0;v<n;v++){deg[v]=popc(g.adj[v]); if(deg[v]>D)D=deg[v];}
  int bad[5]={0};
  for(u64 A=1;A<=all;A++){ if(!isInd[A]) continue; u64 B=all&~A; int aB=0;
    for(u64 S=B;;S=(S-1)&B){ int c=popc(S); if(c>aB && isInd[S]) aB=c; if(!S)break; }
    int mxA=0,mnA=99,mxB=0; for(int v=0;v<n;v++){ if(A>>v&1){ if(deg[v]>mxA)mxA=deg[v]; if(deg[v]<mnA)mnA=deg[v]; } else if(deg[v]>mxB) mxB=deg[v]; }
    int base=popc(A)-aB; int rhs[5]={0,base+D,base+mxA,base+mnA,base+mxB};
    for(int k=1;k<5;k++) if(L<rhs[k]){ if(!bad[k] && f[k]<2) printf("S%d fail %s A=%llx L=%d base=%d\n",k,line,(unsigned long long)A,L,base); bad[k]=1; } }
  for(int k=1;k<5;k++) f[k]+=bad[k]; }
 printf("graphs=%ld S1=%ld S2=%ld S3=%ld S4=%ld\n",cnt,f[1],f[2],f[3],f[4]); }
