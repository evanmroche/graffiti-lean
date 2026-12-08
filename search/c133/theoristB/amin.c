#include "lib.h"
int main(){ Graph g; Info I; char line[256]; long cnt=0,b1=0,b2=0,b3=0; long hist[10]={0};
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); cnt++;
    int ml=99; for(int v=0;v<g.n;v++) if(I.l[v]<ml) ml=I.l[v]; if(ml<10) hist[ml]++;
    if(ml>=2 && I.p < 2*ml-1) b1++;            // A_min
    if(ml>=2 && I.p < I.rad + 2*ml - 3) b2++;  // (D)-min
    if(ml>=2 && I.p < I.rad + ml) b3++;        // conj-min
  }
  printf("graphs=%ld A_min bad=%ld  Dmin bad=%ld conjmin bad=%ld  minl hist: 1:%ld 2:%ld 3:%ld 4:%ld\n",cnt,b1,b2,b3,hist[1],hist[2],hist[3],hist[4]);
}
