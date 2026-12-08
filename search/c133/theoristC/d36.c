// S(3,6) discharging tests on r=3,p<=6 graphs.
// D1: each v with l>=4 sends 1 to each nbr u with l(u)<=2. Check final <= 3 everywhere.
// D2: each v with l>=4 sends (l(v)-3)/#lownbrs to each low nbr (l<=2). check final<=3 (needs #low>=1)
#include "lib.h"
int main(){ char line[256]; long cnt=0,f1=0,f2=0,fi=0,fii=0; char w1[256]="",w2[256]="";
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; Graph g; readg6(line,&g); int n=g.n; Info I; info(&g,&I,1); if(I.rad!=3||I.p>6) continue; cnt++;
    double fin1[64], fin2[64]; for(int v=0;v<n;v++){fin1[v]=fin2[v]=I.l[v];}
    int bad1=0,bad2=0;
    for(int v=0;v<n;v++){ if(I.l[v]<4) continue; int low=0; u64 t=g.adj[v]; while(t){int u=ctz(t); t&=t-1; if(I.l[u]<=2) low++;}
      if(low < I.l[v]-3){ fi++; } 
      t=g.adj[v]; while(t){int u=ctz(t); t&=t-1; if(I.l[u]<=2){ fin1[u]+=1; fin1[v]-=1; if(low>0){ fin2[u]+=(double)(I.l[v]-3)/low; fin2[v]-=(double)(I.l[v]-3)/low; } } } }
    for(int v=0;v<n;v++){ if(fin1[v]>3+1e-9) bad1=1; if(fin2[v]>3+1e-9) bad2=1; }
    if(bad1){ f1++; if(f1<=3) printf("D1 fail %s\n",line);} if(bad2){ f2++; if(f2<=3) printf("D2 fail %s\n",line);} }
  printf("graphs %ld: D1 fails %ld, D2 fails %ld, (#low < l-3) occurrences %ld\n",cnt,f1,f2,fi);
}
