#include "ginv.h"
#include "big.h"
int main(){ char line[128]; while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; G_t g; readg6(line,&g); basic(&g); int n=g.n; SubInv si; subsetInv(&g,&si); BG b; breadg6(line,&b);
 int Td[MAXN],T[MAXN],Tdmax=0,Tmax=0,fr=0; for(int v=0;v<n;v++){ Td[v]=0; for(int w=0;w<n;w++) Td[v]+=g.dist[v][w]; if(Td[v]>Tdmax) Tdmax=Td[v]; T[v]=edgesIn(&g,g.adj[v]); if(T[v]>Tmax) Tmax=T[v]; } for(int v=0;v<n;v++) if(T[v]==Tmax) fr++;
 printf("%s n=%d m=%d gamma2(subset-enum)=%d gamma2(B&B)=%d Tdist=[",line,n,g.m,si.gamma2,twoDom(&b)); for(int v=0;v<n;v++) printf("%d%s",Td[v],v<n-1?",":""); printf("] T=["); for(int v=0;v<n;v++) printf("%d%s",T[v],v<n-1?",":"");
 printf("] Tdistmax=%d Tmax=%d freq=%d RHS=floor(3*%d/%d)=%d => %s\n",Tdmax,Tmax,fr,Tdmax,fr,(3*Tdmax)/fr, si.gamma2>(3*Tdmax)/fr?"VIOLATED":"ok"); } }
