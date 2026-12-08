#include "common.h"
// For every independent A with |A|>=2, B=V\A, aB = alpha(G[B]); L = n - gc
// S3: L >= |A| - aB + min_{a in A} deg(a)
// S5: L >= |A| - aB + secondmin_{a in A} deg(a)
// S6: L >= |A| - aB + max_{a in A} deg(a) - 1 ?
int main(){ char line[256]; long cnt=0, f[8]={0}, tight3=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int gc=n; for(u64 S=1;S<=all;S++){int c=popc(S); if(isCD[S]&&c<gc)gc=c;}
  int L=n-gc; int deg[64]; for(int v=0;v<n;v++){deg[v]=popc(g.adj[v]);}
  int bad[8]={0};
  for(u64 A=1;A<=all;A++){ if(!isInd[A]||popc(A)<2) continue; u64 B=all&~A; int aB=0;
    for(u64 S=B;;S=(S-1)&B){ int c=popc(S); if(c>aB && isInd[S]) aB=c; if(!S)break; }
    int m1=99,m2=99,mx=0; for(int v=0;v<n;v++) if(A>>v&1){ int d=deg[v]; if(d>mx)mx=d; if(d<m1){m2=m1;m1=d;} else if(d<m2) m2=d; }
    int base=popc(A)-aB; int rhs[8]={0,0,0,base+m1,0,base+m2,base+mx-1,0};
    for(int k=3;k<7;k++) if(k!=4 && L<rhs[k]){ if(!bad[k] && f[k]<2) printf("S%d fail %s A=%llx L=%d base=%d\n",k,line,(unsigned long long)A,L,base); bad[k]=1; } }
  for(int k=1;k<8;k++) f[k]+=bad[k]; }
 printf("graphs=%ld S3=%ld S5=%ld S6=%ld\n",cnt,f[3],f[5],f[6]); }
