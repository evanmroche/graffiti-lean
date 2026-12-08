// list graphs with C4 where gt == A (tight for 298), and C4-free with gt == A+1
#include "ginv.h"
int main(int argc,char**argv){ char line[128]; long c1=0,c2=0; while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; G_t g; readg6(line,&g); basic(&g); int n=g.n; if(n<3) continue; SubInv si; subsetInv(&g,&si); int A=annihilation(g.deg,n,g.m);
 int c4=0; for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(popc(g.adj[a]&g.adj[b])>=2) c4=1;
 if(c4 && si.gammat>=A){ c1++; if(argc>1) printf("C4tight %s gt=%d A=%d m=%d\n",line,si.gammat,A,g.m); }
 if(!c4 && si.gammat>=A+1){ c2++; if(argc>2) printf("C4freeTight %s gt=%d A=%d\n",line,si.gammat,A); } }
 fprintf(stderr,"C4tight=%ld C4freeTight=%ld\n",c1,c2); }
