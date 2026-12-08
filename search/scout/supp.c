// supplementary: 399b  gamma2 <= WP(Gc) + floor(3/alpha(G[A3]))  (skip if A3 empty)
#include "ginv.h"
int main(int argc,char**argv){ char line[128]; long app=0,viol=0; double ms=1e9; char ex[128]="";
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; G_t g; readg6(line,&g); basic(&g); int n=g.n; if(n<3) continue;
  u32 A3=0; for(int v=0;v<n;v++) if(g.deg[v]>=3) A3|=1u<<v; if(!A3) continue; int a=misG(&g,A3);
  int ds[MAXN]; memcpy(ds,g.deg,sizeof(int)*n); qsort(ds,n,sizeof(int),cmpint); int WP=0; for(int k=1;k<=n;k++) if(k+ds[k-1]<=n) WP=k;
  SubInv si; subsetInv(&g,&si); double s=WP+3/a - si.gamma2; app++; if(s<ms){ms=s; strcpy(ex,line);} if(s<0){ viol++; if(viol<5) printf("VIOL %s\n",line);} }
 printf("399b app=%ld viol=%ld minslack=%.1f ex=%s\n",app,viol,ms,ex); }
