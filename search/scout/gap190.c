// among non-traceable connected graphs: min of (Ls+1)/2 - sigma ; also delta version
#include "ginv.h"
int main(){ char line[128]; double best=1e9, bestd=1e9; char ex[128]="",exd[128]=""; long nt=0;
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; G_t g; readg6(line,&g); basic(&g); int n=g.n; if(traceable(&g)) continue; nt++;
  SubInv si; subsetInv(&g,&si); int Ls=n-si.gammac; int ds[MAXN]; memcpy(ds,g.deg,sizeof(int)*n); qsort(ds,n,sizeof(int),cmpint);
  double h=(Ls+1)/2.0-ds[1], hd=(Ls+1)/2.0-ds[0]; if(h<best){best=h; strcpy(ex,line);} if(hd<bestd){bestd=hd; strcpy(exd,line);} }
 printf("nontraceable=%ld min((Ls+1)/2-sigma)=%.2f ex=%s  min((Ls+1)/2-delta)=%.2f ex=%s\n",nt,best,ex,bestd,exd); }
