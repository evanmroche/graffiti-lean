#include "lib.h"
// Checks of the lemmas used in proof_B.md
int main(){ Graph g; Info I; char line[256]; long cnt=0;
  long fA=0,fG=0,fE4=0,fS2=0,fL32=0,fL33=0,fT3=0; 
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); cnt++;
    int n=g.n, minl=99, maxl=0; for(int v=0;v<n;v++){ if(I.l[v]<minl)minl=I.l[v]; if(I.l[v]>maxl)maxl=I.l[v];
      if(I.l[v]>=2 && I.p < I.ecc[v]+2) fA++; }                      // Lemma A
    if(minl>=2 && I.p < minl+2) fG++;                                   // greedy lemma (H=G)
    if(I.rad>=3 && I.diam>=4 && I.p<6) fE4++;                           // Lemma E4
    if(I.rad==3 && I.diam==3 && I.p<=5 && maxl>2) fS2++;                // Lemma S (self-centred)
    if(I.rad==2 && I.p==4 && I.L>2L*n) fL32++;                          // Lemma R2
    if(I.rad==3 && I.p<=5 && I.L>2L*n) fL33++;                          // Lemma R3
    if(I.L<=3L*n && (long)n*(I.p-I.rad) < I.L) fT3++;                   // Theorem (lavg<=3)
  }
  printf("graphs=%ld  LemmaA_fail=%ld greedy_fail=%ld E4_fail=%ld S_fail=%ld R2_fail=%ld R3_fail=%ld Thm3_fail=%ld\n",cnt,fA,fG,fE4,fS2,fL32,fL33,fT3);
}
