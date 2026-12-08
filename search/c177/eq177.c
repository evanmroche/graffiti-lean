#include "common.h"
// For each connected graph (n>=2): compute L (n - gamma_c for n>=3; 2 for K2), b, alpha, sigma.
// Report violations of 177 and count equality cases.
int main(){ char line[256]; long cnt=0, eq=0, viol=0; int printed=0;
 while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; cnt++;
  tables(&g); u64 all=(1ULL<<n)-1; int deg[64]; for(int v=0;v<n;v++) deg[v]=popc(g.adj[v]);
  int gc=n; for(u64 S=1;S<=all;S++) if(isCD[S]&&popc(S)<gc) gc=popc(S);
  int L = (n==2)?2:n-gc;
  int a=0,b=0; for(u64 S=1;S<=all;S++){ if(isInd[S]&&popc(S)>a) a=popc(S); if(isBip[S]&&popc(S)>b) b=popc(S);} 
  int d1=99,d2=99; for(int v=0;v<n;v++){ if(deg[v]<d1){d2=d1;d1=deg[v];} else if(deg[v]<d2) d2=deg[v]; }
  int lhs=L+b, rhs=2*a+d2;
  if(lhs<rhs){viol++; printf("VIOL %s\n",line);} if(lhs==rhs){eq++; if(printed<5 && n>=5){printed++; printf("eq %s n=%d L=%d b=%d a=%d s=%d\n",line,n,L,b,a,d2);} }
 }
 printf("graphs=%ld violations=%ld equality=%ld\n",cnt,viol,eq); }
