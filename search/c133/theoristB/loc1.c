#include "lib.h"
// test local lemmas: for each vertex v: conditions -> p >= ecc(v)+3
int main(int argc,char**argv){ Graph g; Info I; char line[256]; long cnt=0; long bad[8]={0}; char ex[8][256]; 
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); cnt++;
    for(int v=0;v<g.n;v++){ int e=I.ecc[v];
      int c[8]; c[0]= (I.deg[v]>=3 && e>=3); c[1]=(I.l[v]>=3 && e>=3); c[2]=(I.deg[v]>=3 && e>=3 && I.p<e+3);
      c[3]=(I.l[v]>=2 && I.deg[v]>=3 && e>=2); // deg>=3, ecc>=2
      for(int k=0;k<4;k++) if(k!=2 && c[k] && I.p<e+3){ if(!bad[k]) strcpy(ex[k],line); bad[k]++; }
    } }
  printf("graphs=%ld  deg>=3&ecc>=3: bad=%ld [%s]  l>=3&ecc>=3: bad=%ld [%s]  deg>=3&ecc>=2: bad=%ld [%s]\n",cnt,bad[0],bad[0]?ex[0]:"",bad[1],bad[1]?ex[1]:"",bad[3],bad[3]?ex[3]:"");
}
