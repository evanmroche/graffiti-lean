#include "lib.h"
// slack table: for each graph: lavg, p-r ; report min slack (p-r-lavg) per (rad, floor-bucket of lavg)
int main(int argc,char**argv){ Graph g; Info I; static double best[20][20]; static long cnt[20][20]; static char ex[20][20][256];
  for(int i=0;i<20;i++)for(int j=0;j<20;j++)best[i][j]=1e9;
  char line[256];
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); info(&g,&I,1); double la=(double)I.L/I.n; int b=(int)(la*2); double s=(I.p-I.rad)-la; int r=I.rad;
    cnt[r][b]++; if(s<best[r][b]){best[r][b]=s; snprintf(ex[r][b],256,"%s p=%d n=%d",line,I.p,I.n);} }
  for(int r=0;r<20;r++)for(int b=0;b<20;b++) if(cnt[r][b]) printf("rad=%d lavg in [%.1f,%.1f): %8ld graphs, min slack %.4f  [%s]\n",r,b/2.0,(b+1)/2.0,cnt[r][b],best[r][b],ex[r][b]);
}
