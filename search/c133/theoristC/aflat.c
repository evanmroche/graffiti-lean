// (A-flat): lavg <= max(3, ceil(p/2)); report min slack and tight cases; also (A): 2L <= n(p+1)
#include "lib.h"
int main(){ char line[256]; long cnt=0, f=0, tight=0; double mins=1e9; char w[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); cnt++;
    int bnd = (I.p+1)/2; if(bnd<3) bnd=3; long s = (long)bnd*n - I.L; if(s<0){f++; printf("FAIL %s\n",line);} if(s==0){tight++; printf("tight %s p=%d L=%ld\n",line,I.p,I.L);} double ss=(double)s/n; if(ss<mins){mins=ss; strcpy(w,line);} }
  printf("graphs %ld fails %ld tight %ld min slack/n %.4f [%s]\n",cnt,f,tight,mins,w); }
