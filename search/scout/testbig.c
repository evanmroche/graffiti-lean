#include "ginv.h"
#include "big.h"
int main(){ char line[128]; long c=0,bad=0; while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; G_t g; readg6(line,&g); basic(&g); SubInv si; subsetInv(&g,&si); BG b; breadg6(line,&b);
 int t=totalDom(&b), t2=twoDom(&b), ls=leafNumber(&b), A=annihilationB(&b); int Ls=(g.n>=3)? g.n-si.gammac:2; int tr=traceableB(&b); int tr2=traceable(&g);
 c++; if(t!=si.gammat||t2!=si.gamma2||ls!=Ls||A!=annihilation(g.deg,g.n,g.m)||tr!=tr2){ bad++; if(bad<5) printf("BAD %s %d/%d %d/%d %d/%d\n",line,t,si.gammat,t2,si.gamma2,ls,Ls);} }
 printf("checked %ld bad %ld\n",c,bad); }
