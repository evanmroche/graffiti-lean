#include "lib.h"
// T2(G) = max over v of 1+|W|+|Y| for two non-touching descending (BFS-from-v) paths W,Y.
// Report graphs where T2 < r + lavg (i.e. n*(T2-r) < L).
static Info I; static const Graph*G;
#define MAXP 200000
static u64 pv[MAXP]; static int pl[MAXP]; static u64 pnb[MAXP]; static int np;
static void enumd(int v, int x, int depth, u64 set, u64 nb){ // x current end at layer depth
  pv[np]=set; pl[np]=depth; pnb[np]=nb; np++; if(np>=MAXP){fprintf(stderr,"overflow\n");exit(1);}
  u64 c=G->adj[x]; while(c){int y=ctz(c); c&=c-1; if(I.d[v][y]==depth+1) enumd(v,y,depth+1,set|(1ULL<<y),nb|G->adj[y]|(1ULL<<y)); }
}
int main(int argc,char**argv){ Graph g; char line[256]; long cnt=0,bad=0; double worst=1e9; char wl[256]="";
  int mode = argc>1? atoi(argv[1]) : 0; // mode 0: all v ; mode 1: only centres
  while(fgets(line,256,stdin)){ line[strcspn(line,"\n")]=0; readg6(line,&g); G=&g; info(&g,&I,0); cnt++;
    int best=0;
    for(int v=0;v<g.n;v++){ if(mode==1 && I.ecc[v]!=I.rad) continue;
      np=0; u64 c=g.adj[v]; while(c){int y=ctz(c); c&=c-1; enumd(v,y,1,1ULL<<y,g.adj[y]|(1ULL<<y)); }
      int bv=1; for(int a=0;a<np;a++){ if(1+pl[a]>bv) bv=1+pl[a]; for(int b=a+1;b<np;b++){ if(pl[a]+pl[b]+1<=bv) continue; if(pnb[a]&pv[b]) continue; bv=pl[a]+pl[b]+1; } }
      if(bv>best) best=bv; }
    double s = (double)best - I.rad - (double)I.L/I.n;
    if(s<worst){worst=s; strcpy(wl,line);} if(s< -1e-9){ bad++; if(bad<=5) printf("BAD %s T2=%d r=%d lavg=%.3f\n",line,best,I.rad,(double)I.L/I.n);} }
  printf("graphs=%ld bad=%ld worst slack=%.4f [%s]\n",cnt,bad,worst,wl);
}
