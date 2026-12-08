#include "common.h"
// for every nonempty independent A, B=V\A:
// R1: gc <= |B| + i(G[B]) - sigma  (i = independent domination number of G[B])
// R2: gc <= |B| + gamma(G[B]) - sigma
// R3: gc <= |B| + comps(G[B]) - sigma
int main(){ char line[256]; long cnt=0, f1=0, f2=0, f3=0, f1m=0,f2m=0,f3m=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; if(n<3) continue; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int gc=n,a=0; for(u64 S=1;S<=all;S++){int c=popc(S); if(isCD[S]&&c<gc)gc=c; if(isInd[S]&&c>a)a=c;}
  int sg=sigma2(&g); int b1=0,b2=0,b3=0,m1=0,m2=0,m3=0;
  for(u64 A=1;A<=all;A++){ if(!isInd[A]) continue; u64 B=all&~A; int iB=99,gB=99; int ismax=popc(A)==a;
    for(u64 S=B;;S=(S-1)&B){ int c=popc(S); if(c<gB || c<iB){ u64 d=S; u64 t=S; while(t){int v=ctz(t);t&=t-1; d|=g.adj[v]&B;} if(d==B){ if(c<gB)gB=c; if(c<iB && isInd[S]) iB=c; } } if(!S)break; }
    int cB=ncomp(&g,B); int nb=popc(B);
    if(gc>nb+iB-sg){ b1=1; if(ismax) m1=1;} if(gc>nb+gB-sg){ if(!b2 && f2<3) printf("R2 fail %s A=%llx\n",line,(unsigned long long)A); b2=1; if(ismax) m2=1;} if(gc>nb+cB-sg){ b3=1; if(ismax){ if(!m3 && f3m<3) printf("R3 fail (max A) %s A=%llx\n",line,(unsigned long long)A); m3=1;}} }
  f1+=b1; f2+=b2; f3+=b3; f1m+=m1; f2m+=m2; f3m+=m3; }
 printf("graphs=%ld R1fail=%ld(maxA %ld) R2fail=%ld(maxA %ld) R3fail=%ld(maxA %ld)\n",cnt,f1,f1m,f2,f2m,f3,f3m); }
